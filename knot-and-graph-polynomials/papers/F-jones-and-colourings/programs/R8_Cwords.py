for n in (2,4,6,8,10):
    for m in range(1,{2:9,4:9,6:7,8:5,10:4}[n]): print(f"T({n},{n*m})",n,*([f"{i}:1" for i in range(1,n)]*(n*m)))
