import json,pathlib,re,sys
home=pathlib.Path(__file__).parent
weights=json.loads(pathlib.Path(sys.argv[1]).read_text()) if len(sys.argv)>1 else [[0]*11 for _ in range(12)]
assert len(weights)==12 and all(len(row)==11 and all(type(x) is int and abs(x)<=100000 for x in row) for row in weights)
line="def modelWeights : Array (Array Int) := #[" + ",".join("#["+ ",".join(str(x) for x in row)+"]" for row in weights) + "]"
tail,n=re.subn(r"^def modelWeights : Array \(Array Int\) := .*$",lambda _:line,(home/"Search.tail.lean").read_text(),flags=re.M)
assert n==1
fixture=pathlib.Path(sys.argv[2]).read_text() if len(sys.argv)>2 else (home/"ExistingHard.tail.lean").read_text()
print((home/"Features.lean").read_text()+tail+fixture)
