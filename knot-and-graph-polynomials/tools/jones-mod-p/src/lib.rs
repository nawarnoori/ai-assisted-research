//! Fast Jones polynomials of braid closures and of link diagrams.
//!
//! * [`laurent::Jones`] is the result type, with the helpers used across the project: reduction
//!   modulo m, the test "V is 1 modulo m", the expansion at t = -1, the number d of Lickorish and
//!   Millett, multiplication by units and the mirror image.
//! * [`diagram::Diagram`] is a link diagram. It is read from a planar diagram code, from a knot
//!   signature of the census tables, or built from a braid word.
//! * [`contract::Engine`] computes the polynomial of a diagram, crossing by crossing.
//! * [`braid`] computes the polynomial of a closed braid in the Temperley-Lieb algebra.
//! * [`search`] lists braid words up to the obvious symmetries, and [`three_moves`] restricts such
//!   a search to words that act trivially on 3-colourings.
//! * [`table`] runs work on the lines of a large table in parallel, in resumable chunks.
//!
//! Conventions: the closure of a positive braid is a positive link, and the right-handed trefoil,
//! the closure of the braid word 1 1 1, has V = t + t^3 - t^4. The unknot has V = 1.

pub mod braid;
pub mod contract;
pub mod diagram;
pub mod laurent;
pub mod options;
pub mod ring;
pub mod search;
pub mod table;
pub mod three_moves;

pub use laurent::Jones;
