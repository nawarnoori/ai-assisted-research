//! Checks against known values, and checks of the different routes against each other.
//!
//! Run with `cargo test`; it takes well under a minute. The stored values and where they come from:
//! * small knots: the usual tables; torus links: the formulas quoted at the tests;
//! * 17nh_1956596: the diagram was exported by Regina, and the polynomial was confirmed with Regina,
//!   SageMath and two programs of the project (paper A);
//! * the knot for P1, the torus link T(8,8) and the knot with 61 crossings: SageMath's braid code
//!   (paper D; the project's files M3_hits_sage_P1.txt and M7_sage_braid.txt);
//! * Chen's link: two programs of the project, one of them in SageMath (paper D).

use jones_mod_p::braid::{jones_of_braid, TemperleyLieb};
use jones_mod_p::contract::Engine;
use jones_mod_p::diagram::Diagram;
use jones_mod_p::ring::{Exact64, Mod8};
use jones_mod_p::search::Search;
use jones_mod_p::table::Output;
use jones_mod_p::three_moves::{Class, ThreeMoves};
use jones_mod_p::Jones;
use std::collections::BTreeSet;

fn poly(low2: i32, coefficients: &[i128]) -> Jones {
    Jones::new(low2, coefficients.to_vec())
}

/// The word (1 2 ... p-1)^q, whose closure is the torus link T(p, q).
fn torus(p: i32, q: usize) -> Vec<i32> {
    (0..q).flat_map(|_| 1..p).collect()
}

/// A repeatable source of random numbers.
struct Random(u64);
impl Random {
    fn below(&mut self, n: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 20) % n
    }
    fn word(&mut self, strands: usize, length: usize) -> Vec<i32> {
        (0..length)
            .map(|_| (self.below(strands as u64 - 1) as i32 + 1) * if self.below(2) == 0 { 1 } else { -1 })
            .collect()
    }
}

/// Compute by braid and by diagram, exactly and modulo several m, and insist that all agree.
fn all_routes(strands: usize, word: &[i32]) -> Jones {
    let algebra = TemperleyLieb::new(strands);
    let mut engine = Engine::new();
    let diagram = Diagram::from_braid(strands, word).unwrap();
    let exact = algebra.jones(word).unwrap();
    assert_eq!(exact, engine.jones(&diagram).unwrap(), "braid and diagram differ for {word:?}");
    assert_eq!(exact.mirror(), engine.jones(&diagram.mirror()).unwrap(), "the mirror image of {word:?}");
    for m in [2, 3, 5, 9, 128, 1000, 1 << 31] {
        assert_eq!(exact.reduce(m), algebra.jones_mod(word, m).unwrap(), "braid modulo {m}: {word:?}");
        assert_eq!(exact.reduce(m), engine.jones_mod(&diagram, m).unwrap(), "diagram modulo {m}: {word:?}");
    }
    exact
}

#[test]
fn small_knots_and_links() {
    assert_eq!(all_routes(1, &[]), Jones::one());
    assert_eq!(all_routes(2, &[1]), Jones::one());
    assert_eq!(all_routes(2, &[1, 1, 1]), poly(2, &[1, 0, 1, -1]));
    assert_eq!(all_routes(3, &[1, -2, 1, -2]), poly(-4, &[1, -1, 1, -1, 1]));
    assert_eq!(all_routes(2, &[1, 1]), poly(1, &[-1, 0, -1]));
    // The trivial links with 2 and 3 components, and the Borromean rings.
    assert_eq!(all_routes(2, &[]), poly(-1, &[-1, -1]));
    assert_eq!(all_routes(3, &[]), poly(-2, &[1, 2, 1]));
    assert_eq!(all_routes(3, &[1, -2, 1, -2, 1, -2]), poly(-6, &[-1, 3, -2, 4, -2, 3, -1]));
    assert_eq!(jones_of_braid(2, &[1, 1, 1]).unwrap().to_string(), "t + t^3 - t^4");
}

#[test]
fn planar_diagram_codes() {
    let mut engine = Engine::new();
    // The left-handed trefoil and the figure eight knot in Rolfsen's table, as in KnotInfo.
    let trefoil = Diagram::from_pd_text("X[1,4,2,5] X[3,6,4,1] X[5,2,6,3]").unwrap();
    assert_eq!(engine.jones(&trefoil).unwrap(), poly(-8, &[-1, 1, 0, 1]));
    let eight = Diagram::from_pd_text("X[4,2,5,1] X[8,6,1,5] X[6,3,7,4] X[2,7,3,8]").unwrap();
    assert_eq!(engine.jones(&eight).unwrap(), poly(-4, &[1, -1, 1, -1, 1]));
    // One crossing, in the two ways in which a loop can be drawn.
    for code in [[1, 1, 2, 2], [1, 2, 2, 1]] {
        assert_eq!(engine.jones(&Diagram::from_pd(&[code]).unwrap()).unwrap(), Jones::one());
    }
    assert!(Diagram::from_pd_text("X[1,2,3,4]").is_err());
    assert!(Diagram::from_signature("not a signature").is_err());
}

/// V of the torus knot T(p, q) is t^((p-1)(q-1)/2) (1 - t^(p+1) - t^(q+1) + t^(p+q)) / (1 - t^2).
#[test]
fn torus_knots_by_formula() {
    for (p, q) in [(2, 7), (3, 4), (3, 7), (4, 5), (5, 6), (5, 9), (6, 7), (7, 8)] {
        let mut numerator = vec![0i128; p + q + 1];
        for (power, c) in [(0, 1), (p + 1, -1), (q + 1, -1), (p + q, 1)] {
            numerator[power] += c;
        }
        for i in 2..numerator.len() {
            numerator[i] += numerator[i - 2];
        }
        let expected = Jones::new(((p - 1) * (q - 1)) as i32, numerator);
        assert_eq!(all_routes(p, &torus(p as i32, q)), expected, "T({p},{q})");
    }
}

#[test]
fn seventeen_crossing_knot_with_v_one_modulo_five() {
    let expected = poly(0, &[1, -5, 15, -30, 45, -55, 60, -55, 45, -30, 15, -5]);
    let signature = Diagram::from_signature("rabcdefgahijklhmndckjnopeblimqgfpoqNOwUYc-l14-p").unwrap();
    let code = Diagram::from_pd_text(
        "3 17 4 16  4 24 5 23  6 30 7 29  7 1 8 34  8 13 9 14  10 19 11 20  12 26 13 25  15 20 16 21
         17 3 18 2  18 11 19 12  22 32 23 31  24 2 25 1  26 10 27 9  27 15 28 14  30 6 31 5
         32 22 33 21  33 29 34 28",
    )
    .unwrap();
    let mut engine = Engine::new();
    for diagram in [signature, code] {
        let jones = engine.jones(&diagram).unwrap();
        assert!(jones == expected || jones.mirror() == expected, "{jones}");
        assert!(jones.is_one_mod(5) && !jones.is_one_mod(2) && !jones.is_one_mod(3));
        assert_eq!(jones.gcd_of_v_minus_one(), 5);
        assert_eq!(jones.unit_mod(5), Some((1, 0)));
        assert_eq!(engine.jones_mod(&diagram, 5).unwrap(), Jones::one());
    }
}

#[test]
fn chens_link() {
    let jones = all_routes(5, &torus(5, 10));
    let c = jones.expansion_at_minus_one(5).unwrap();
    // The stored values modulo 27 belong to V up to its sign and up to a factor t^k.
    assert_eq!(&c[..2], &[0, 0]);
    assert!(c[2] % 3 == 0 && c[2] % 9 != 0 && c[3] % 3 == 0 && c[4] % 3 == 0);
    assert_eq!(jones.lickorish_millett_d(), Some(4));
    // The order of vanishing at t = -1 modulo 3 is 9.
    let c = jones.expansion_at_minus_one(10).unwrap();
    assert_eq!(c.iter().position(|x| x % 3 != 0), Some(9));
}

#[test]
fn torus_link_8_8() {
    let jones = all_routes(8, &torus(8, 8));
    let low = [1, 0, 1, 0, 1, 0, 1, 0, 1, 6, 1, 6, 1, 6, 1, 6, 14, 6, 14, 6, 14, 14, 14, 14];
    assert_eq!(jones, poly(49, &low.map(|c| -c)));
    assert_eq!(jones.coefficients.iter().sum::<i128>(), -128);
    assert_eq!(jones.lickorish_millett_d(), Some(6));
    let c = jones.expansion_at_minus_one(9).unwrap();
    let stored = [0, 0, 0, -1680, 20160, -122192, 490208, -1447292, 3323288];
    assert!(c == stored || c == stored.map(|x: i128| -x), "{c:?}");
}

#[test]
fn knot_for_p1() {
    let word = [1, 1, 1, 1, 2, 1, -3, -2, 1, -2, 4, -3, 2, -1, -1, -3, -2, 1, 4, 3, -2, 1, 3, -2, 4, -3];
    let jones = all_routes(5, &word);
    let expected = poly(-12, &[-3, 15, -33, 46, -45, 24, 14, -54, 90, -113, 111, -90, 60, -27, 9, -3]);
    assert_eq!(jones, expected);
    assert_eq!(jones.reduce(3), poly(-6, &[1, 0, 0, 2, 0, 0, 1]));
    assert_eq!(jones.lickorish_millett_d(), Some(4));
}

#[test]
fn knot_with_61_crossings() {
    let mut word = [2, 3, 1, 2, 4, 5, 3, 4, 6, 7, 5, 6].repeat(4);
    word.extend([-1, -3, -5, -7, 2, 2, 2, 4, 4, 4, 6, 6, 6]);
    let expected = [
        1, 0, 1, 0, 1, 0, -3, 6, -15, 23, -21, 14, 13, -61, 118, -176, 200, -151, 25, 159, -377, 565, -678, 705,
        -633, 491, -338, 200, -100, 44, -15, 4, -1,
    ];
    let jones = all_routes(8, &word);
    assert_eq!(jones, poly(46, &expected));
    assert_eq!(jones.lickorish_millett_d(), Some(6));
    let c = [-3645, 89181, -1038987, 7703934, -40997610, 167351261, -546575723, 1470284195, -3326250742];
    assert_eq!(jones.expansion_at_minus_one(9).unwrap(), c);
}

#[test]
fn random_braids_agree_on_all_routes() {
    let mut random = Random(20261225);
    for round in 0..400 {
        let strands = 2 + random.below(6) as usize;
        // Short words often leave strands without crossings, long ones need larger numbers.
        let length = random.below(if round % 4 == 0 { 100 } else { 30 }) as usize;
        let word = random.word(strands, length);
        let jones = all_routes(strands, &word);
        // V(1) = (-2)^(components - 1), and d is defined for every link.
        let components = jones_mod_p::braid::components(strands, &word) as u32;
        assert_eq!(jones.coefficients.iter().sum::<i128>(), (-2i128).pow(components - 1));
        assert_eq!(Diagram::from_braid(strands, &word).unwrap().components, components as usize);
        assert!(jones.lickorish_millett_d().is_some());
    }
}

/// A planar diagram code does not hold the direction of the strands or the signs, so reading it
/// back has to find them again.
#[test]
fn directions_are_found_from_the_code() {
    let mut random = Random(7);
    for _ in 0..200 {
        // Rows of one kind of crossing would allow components that are always on top.
        let word = random.word(4, 25);
        let diagram = Diagram::from_braid(4, &word).unwrap();
        if diagram.components > 1 {
            continue;
        }
        let code: Vec<[u32; 4]> = diagram.crossings.iter().map(|c| c.map(|arc| arc as u32)).collect();
        assert_eq!(Diagram::from_pd(&code).unwrap(), diagram);
    }
}

#[test]
fn helpers() {
    let trefoil = jones_of_braid(2, &[1, 1, 1]).unwrap();
    assert_eq!(trefoil.mirror().mirror(), trefoil);
    assert_eq!(trefoil.times_unit(-1, 3), poly(5, &[-1, 0, -1, 1]));
    assert_eq!(trefoil.expansion_at_minus_one(5).unwrap(), [3, -5, 4, -1, 0]);
    assert_eq!(trefoil.lickorish_millett_d(), Some(1));
    assert_eq!(poly(4, &[5, 0, 9]).unit_mod(5), Some((-1, 8)));
    assert_eq!(poly(4, &[5, 0, 8]).unit_mod(5), None);
    assert_eq!(Jones::one().gcd_of_v_minus_one(), 0);
    assert_eq!(trefoil.table_form(), "1|1 0 1 -1");
}

/// The smaller of a polynomial and its mirror image, in a form that can be sorted.
fn up_to_mirror(jones: Jones) -> (i32, Vec<i128>) {
    let mirror = jones.mirror();
    (jones.low2, jones.coefficients).min((mirror.low2, mirror.coefficients))
}

/// The search must meet every polynomial that a plain run through all words meets.
#[test]
fn search_misses_nothing() {
    for (strands, length) in [(3, 6), (3, 7), (4, 6), (4, 7), (5, 6)] {
        let algebra = TemperleyLieb::new(strands);
        let letters = 2 * (strands - 1);
        let words = |length: u32| {
            (0..letters.pow(length)).map(move |number| {
                let digits = (0..length).map(|i| number / letters.pow(i) % letters);
                digits.map(|d| (d as i32 / 2 + 1) * if d % 2 == 0 { 1 } else { -1 }).collect::<Vec<i32>>()
            })
        };
        let shorter: BTreeSet<_> =
            words(length as u32 - 2).map(|word| up_to_mirror(algebra.jones(&word).unwrap())).collect();
        let mut plain = BTreeSet::new();
        let mut plain_mod3 = BTreeSet::new();
        for word in words(length as u32) {
            // The search leaves out words in which a letter stands next to its inverse, and starts
            // with the letter 1.
            if word[0] != 1 || (0..length).any(|i| word[i] == -word[(i + 1) % length]) {
                continue;
            }
            let jones = algebra.jones(&word).unwrap();
            plain_mod3.insert(up_to_mirror(jones.reduce(3)));
            plain.insert(up_to_mirror(jones));
        }
        for parts in [1, 7] {
            let search = Search { algebra: &algebra, length, knots_only: false, class: None, parts };
            let (mut found, mut found_mod3) = (BTreeSet::new(), BTreeSet::new());
            for part in 0..parts {
                search
                    .run(Exact64, part, |leaf| {
                        assert_eq!(leaf.jones(), algebra.jones(&leaf.word()).unwrap());
                        found.insert(up_to_mirror(leaf.jones()));
                    })
                    .unwrap();
                search.run(Mod8::new(3), part, |leaf| {
                    found_mod3.insert(up_to_mirror(leaf.jones().reduce(3)));
                })
                .unwrap();
            }
            // Words that can be shortened after exchanging commuting letters are left out as well,
            // so a few polynomials of simple links may be missing; they come from shorter words.
            for missing in plain.difference(&found) {
                assert!(shorter.contains(missing), "missing for {strands} strands, {length} letters");
            }
            assert!(found.is_subset(&plain) && found_mod3.is_subset(&plain_mod3));
        }
    }
}

/// The finite groups of Coxeter have 24, 648 and 155520 elements, and the class search agrees with a
/// check of every word.
#[test]
fn three_move_classes() {
    for (strands, order) in [(3, 24), (4, 648), (5, 155520)] {
        assert_eq!(ThreeMoves::new(strands, Class::Trivial).unwrap().order(), order);
    }
    // No 5-strand knot of the class of Chen's link has fewer than 24 letters. With 24 there are
    // some, also in the one of 200 parts that is searched here, and by the theorem behind the search all of them have d = 4.
    let algebra = TemperleyLieb::new(5);
    let class = ThreeMoves::new(5, Class::Chen).unwrap();
    for (length, parts, some) in [(20, 1, false), (22, 1, false), (24, 200, true)] {
        let search = Search { algebra: &algebra, length, knots_only: true, class: Some(&class), parts };
        let mut knots = 0;
        search
            .run(Mod8::new(3), 0, |leaf| {
                if knots % 500 == 0 {
                    assert_eq!(algebra.jones(&leaf.word()).unwrap().lickorish_millett_d(), Some(4));
                }
                knots += 1;
            })
            .unwrap();
        assert_eq!(knots > 0, some, "{length} letters");
    }
}

/// A run that was cut off in the middle of a block goes on and ends with the same results.
#[test]
fn interrupted_run_is_continued() {
    let path = std::env::temp_dir().join(format!("jones-mod-p-test-{}", std::process::id()));
    let path = path.to_str().unwrap();
    let _ = std::fs::remove_file(path);
    let run = || {
        let work = |_: &mut (), number: usize, _: (), out: &mut Vec<u8>| {
            out.extend(format!("result {}\n", number * number).bytes());
            "one".to_string()
        };
        Output::file(path, "squares").unwrap().run(3, (0..20).map(|n| (n, ())), || (), work).unwrap();
        let mut lines: Vec<String> = std::fs::read_to_string(path).unwrap().lines().map(String::from).collect();
        lines.sort();
        lines
    };
    let complete = run();
    assert_eq!(complete.len(), 41);
    let text = std::fs::read_to_string(path).unwrap();
    std::fs::write(path, &text[..text.len() * 2 / 3]).unwrap();
    assert_eq!(run(), complete);
    assert!(Output::file(path, "cubes").is_err());
    std::fs::remove_file(path).unwrap();
}
