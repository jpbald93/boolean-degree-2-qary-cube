# r2q Lean development — completion receipt (2026-12-01 21:45Z)

Machine: jack `jackagent@100.72.132.55`, tree `~/r2q` (package `R2Q`, Lean 4.33.1,
Mathlib pin `0df444a360` at `~/paperN/.lake/packages/mathlib`; identical pin on john).

Result: `R2Q.main_bound` — a Boolean function of degree at most two on the q-ary cube has at most
`max (q+1) 4` relevant variables — proved, no `sorry`/`admit`/`native_decide` in `R2Q/`.

- `lake build`: `Build completed successfully (8730 jobs).`
- `#print axioms R2Q.main_bound`: `[propext, Classical.choice, Quot.sound]`
- modules: 23 files under `R2Q/` (plus the root `R2Q.lean`), 2,405 lines.

The assembly (`R2Q/Assembly.lean`) was developed in parallel on john (`~/r2q`, same pin) and copied
back; john's build of the shared tree: 8,725 jobs at Stage H.

## sha256 of the tree

05bda69974f9bcdb218d6533df96c138524012fe738553cb7cab0c0f3c17a641 R2Q/GridLines.lean
102b8ae903d45f7933247f9960318cdd999be9f6a850b72457f9ae040c6ff8a0 R2Q/LinkAdditive.lean
1a695fde7e4d176b61389db55e17376786c51bdb03709a16060ce34ae2c7bb7b R2Q/LinkBound.lean
26541b20f681645fe9fa9790d51f8129847101b15ebe28ea3a2d921182c0c27c R2Q/DegreeBound.lean
2eb43afe1e8fbf5bf9b09919866ce45debfea1b136ad9a6e55cc3dbba46c9bbc lakefile.toml
3585880b3a5c27b47f0b2d3c443412075d78e2b5b2a781a05230b03ddcc0dbdd R2Q/CommonNeighbours.lean
40b4813f8a60e4b922a4457994f293be84211b19790685ea6ab85d4fc7fe14e1 R2Q/Restrict.lean
522f2d33cacd22b15843b2de3aab470ba6017c0c2a11eb9d0f6aa4b316066712 R2Q/NoP4.lean
682df75138dbc7b6754a99f6fd71867890a201e787d9c004deae44b87793cde0 R2Q/SecLine.lean
68c7791abd957ee019625d0282d2164992855fd7d3a32a785943ec3d1f026ca7 R2Q/Defs.lean
6cb031912693fa2a8d6b1cb07918935999b51dcec975252ebfca46abd3149f04 R2Q/Rows.lean
7473ef608125c21969433f5977a09f6a7d48cec1db175f66810ca3a0407da897 R2Q/Seinsche.lean
8c2fa35d8e18a6c39b6200d5682e3fd1c37aadc6c37605badfd56c6634250b8f R2Q/LinkTwoCoord.lean
8f58165e2c065d1642bcd73587ee4c023849081a213309d451d99be044e4d116 R2Q/Disjoint.lean
992cd17c6260039b65f6d358e28dc1802194c95a80b7f42f1251cccb6c6e8fb0 R2Q/LinkSupport.lean
9ac2c0d89f10d056492c9fde9381cd52b8521e7129137b6a9c0d105d009d360c R2Q.lean
b3d79ff0465c62424e4f65f9d57939620b450fa217532f81b5c0a036302c04be R2Q/Statements.lean
c0022c7151cd5174de209cda6c009a2ad2fdd9a1cf524eb634be5e24bad57841 R2Q/Grid.lean
d3238cc90cb2503ec89c4d2ca73d8cdaa1e1785259aacba42f4c1ed439c4d201 R2Q/Activity.lean
da380ea7f4ff7ccd596dc1fba091e0eaf9acf5af18ac2cdd33c5f41fbd461467 R2Q/LinkGraph.lean
db4fe71e3504526b1709c10218cdcc0a7aac6b79f99b7314501a570be29ffc9a R2Q/ThreeSumset.lean
dd5f3a24135ec35520c8fa75f502f162aaa69b3fa73a08de893c8fac9be04087 R2Q/DegOneStructure.lean
f106f92ddb09aae6d24c6dc1eaf3f6bda4f3e2b81c29438256a8966355f3ff7f R2Q/Graph.lean
f535fc97b396fe6fe354f8a67163c7edb51cab82613dfd3a0f10b64fe2b26992 R2Q/Main.lean
fd366498a7c52d8f668266fecf4ab64b7ebc0d00e866da4983c73daac3e8f906 R2Q/Assembly.lean

`lake build` re-run after the copy of `Assembly.lean`: 8730 jobs, exit 0.

Local copy of this receipt: `AFM/PaperR2Q/LEAN_RECEIPT_2026-12-01.md`.
