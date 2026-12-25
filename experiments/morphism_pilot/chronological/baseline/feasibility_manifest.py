"""Proof-inspected examples only, never hidden evaluation tasks.
All source strings are propositions, not proofs or gold mapping terms.
No local Lean executable; statement elaboration and origin audit pending.
"""
import json,hashlib
from pathlib import Path
out=Path(__file__).parent
rows=[]
def add(id,fam,B,A,date,tool,path,name,body,req,kind='theorem-transfer',extra=''):
 module=path.removesuffix('.lean').replace('/','.')
 stmt='import '+module+'\n'+extra+'\n\ndef Goal : Prop :=\n  '+body.strip()+'\n'
 d={'task_id':id,'split':'val','family':fam,'mathlib_A_sha':A,'mathlib_B_sha':B,'lean_toolchain_A':tool,'lean_toolchain_B':tool,
 'target_module':module,'target_decl':name,'added_commit_sha':B,'added_commit_utc':date,'statement_source':stmt,
 'statement_hash':hashlib.sha256(stmt.encode()).hexdigest(),'required_decl_names':req,'statement_elaborates_in_A':None,
 'old_equivalent_statement':None,'source_decl_audit':[{'name':x,'module':None,'introduced_sha':None,'introduced_date':None}for x in req],
 'selection':'proof-inspected-feasibility','source_dependency_audited':False,'task_kind':kind,
 'source_url':'https://github.com/leanprover-community/mathlib4/commit/'+B,
 'warning':'Original diff inspected by human/agent, so not blind test. Goal body is header-derived; Lean elaboration pending. No cached source from newer B may be imported.'}
 rows.append(d)
B='e1545ebed97594477bbd88b2fe948ffce56e5af2';A='2270f87f5f84941dcce91d6dcfd8e9b91b63275e';date='2026-11-12T08:21:06Z';tool='leanprover/lean4:v4.36.0-rc2';path='Mathlib/GroupTheory/Abelianization/Defs.lean';fam='abelianization-quotient'
req=['Group.Abelianization.of','Group.Abelianization.map','MonoidHom.ker','Subgroup.map','Function.Surjective']
add('abi-ker-le',fam,B,A,date,tool,path,'Group.Abelianization.map_ker_le_ker_map','∀ {G H : Type*} [Group G] [Group H] (f : G →* H),\n    f.ker.map Group.Abelianization.of ≤ (Group.Abelianization.map f).ker',req)
add('abi-ker-eq',fam,B,A,date,tool,path,'Group.Abelianization.map_ker_eq_ker_map','∀ {G H : Type*} [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f),\n    f.ker.map Group.Abelianization.of = (Group.Abelianization.map f).ker',req)
add('abi-quotient-natural-bridge',fam,B,A,date,tool,path,'Group.Abelianization.quotientMulEquiv','∀ {G : Type*} [Group G] (N : Subgroup G) [N.Normal],\n    ∃ e : Abelianization (G ⧸ N) ≃* (Abelianization G ⧸ N.map Abelianization.of),\n      ∀ x : G, e (Abelianization.of (x : G ⧸ N)) =\n        (Abelianization.of x : Abelianization G ⧸ N.map Abelianization.of)',
 req+['Group.Abelianization.lift','QuotientGroup.mk\'','QuotientGroup.lift','MulEquiv'],'morphism-plus-naturality','open Group')
B='718a85326b4a6cf8a553c1714b388c3ea1cd76ca';A='d568c8c09630de097a046763c17b9ea99f95f950';date='2026-05-29T15:08:01Z';tool='leanprover/lean4:v4.31.0-rc1';path='Mathlib/FieldTheory/Galois/IsGaloisGroup.lean';fam='galois-equivariance'
add('galois-algequiv',fam,B,A,date,tool,path,'IsGaloisGroup.of_algEquiv','∀ (G A B B\' : Type*) [Group G] [CommSemiring A] [Semiring B] [Algebra A B]\n    [MulSemiringAction G B] [IsGaloisGroup G A B] [Semiring B\'] [Algebra A B\']\n    [MulSemiringAction G B\'] (e : B ≃ₐ[A] B\')\n    (he : ∀ (g : G) (x : B), e (g • x) = g • e x),\n    IsGaloisGroup G A B\'', ['IsGaloisGroup','AlgEquiv','MulSemiringAction','FaithfulSMul','Algebra.IsInvariant'])
add('galois-ringequiv',fam,B,A,date,tool,path,'IsGaloisGroup.of_ringEquiv','∀ (G A A\' B : Type*) [Group G] [CommSemiring A] [Semiring B] [Algebra A B]\n    [MulSemiringAction G B] [IsGaloisGroup G A B] [CommSemiring A\'] [Algebra A\' B]\n    (e : A ≃+* A\') (he : ∀ a, algebraMap A\' B (e a) = algebraMap A B a),\n    IsGaloisGroup G A\' B',['IsGaloisGroup','RingEquiv','Algebra.smul_def','Algebra.IsInvariant'])
B='7a524f0f25c8ff458b96e5bbc3cd1b547d47b3b5';A='196c5943d1af9553dc818e99a03e8e0646b12e32';date='2026-11-27T11:33:33Z';tool='leanprover/lean4:v4.37.0-rc1'
add('galois-restrict-unique',fam,B,A,date,tool,path,'IsGaloisGroup.restrictHom_eq_of_algebraMap_smul','∀ (G G\' A B C : Type*) [Group G] [Group G\'] [CommRing A] [CommRing B]\n    [CommRing C] [IsDomain C] [Algebra A B] [Algebra A C] [Algebra B C]\n    [FaithfulSMul B C] [IsScalarTower A B C] [Finite G] [Finite G\']\n    [MulSemiringAction G C] [IsGaloisGroup G A C] [MulSemiringAction G\' B]\n    [IsGaloisGroup G\' A B] (f : G →* G\')\n    (hf : ∀ g x, algebraMap B C (f g • x) = g • algebraMap B C x),\n    IsGaloisGroup.restrictHom G G\' A B C = f',['IsGaloisGroup.restrictHom','IsGaloisGroup.algebraMap_restrictHom_smul','FaithfulSMul.algebraMap_injective','MonoidHom.ext'])
B='70cebc908bcbecd2c276fe4992b1772a296c6f77';A='9a4f164603e49a733b11970e56a41d9e9e68f280';date='2026-11-19T15:11:47Z';tool='leanprover/lean4:v4.36.0';path='Mathlib/Topology/Homeomorph/Lemmas.lean';fam='disjoint-union-topology'
add('homeomorph-disjoint-union-iff',fam,B,A,date,tool,path,'Set.isHomeomorph_unionEqSigmaOfDisjoint_iff','∀ {X ι : Type*} [TopologicalSpace X] {s : ι → Set X} (hs : Pairwise (Disjoint on s)),\n    IsHomeomorph (unionEqSigmaOfDisjoint hs) ↔\n      ∀ i, ∃ u ∈ 𝓝ˢ (s i), ∀ j ≠ i, Disjoint u (s j)',
 ['Set.unionEqSigmaOfDisjoint','IsHomeomorph','Equiv.isHomeomorph_iff','inducing_sigma','mem_nhdsSet'],'upgrade-existing-equivalence','open Filter Function Set Topology')
add('homeomorph-disjoint-union-natural-bridge',fam,B,A,date,tool,path,'Homeomorph.Set.iUnion','∀ {X ι : Type*} [TopologicalSpace X] {s : ι → Set X}\n    (hs : ∀ i, ∃ u ∈ 𝓝ˢ (s i), ∀ j ≠ i, Disjoint u (s j)),\n    ∃ e : (⋃ i, s i) ≃ₜ (Σ i, s i), ∀ x : (⋃ i, s i), ((e x).snd : X) = x',
 ['Set.unionEqSigmaOfDisjoint','Homeomorph','IsInducing','Set.disjoint_iff'],'morphism-plus-naturality','open Filter Function Set Topology')
B='081e83047682782dcc8575deb3863c800c3f53c4';A='78ce48549f1a43acb7fb364910afa04206f408ea';date='2025-12-31T13:57:29Z';tool='leanprover/lean4:v4.27.0-rc1';fam='endomorphism-conjugation-invariants'
for invariant,pname in [('det','Determinant'),('trace','Trace')]:
 path='Mathlib/LinearAlgebra/'+pname+'.lean'
 outl='(f x).det = x.det' if invariant=='det' else '(f x).trace K W = x.trace K V'
 add('linear-'+invariant+'-equiv',fam,B,A,date,tool,path,'LinearMap.'+invariant+'_map',
 '∀ {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]\n    [Module K W] {F : Type*} [EquivLike F (End K V) (End K W)]\n    [AlgEquivClass F K _ _] (f : F) (x : End K V), '+outl,
 ['Module.End','AlgEquivClass','LinearEquiv.conjAlgEquiv','AlgEquiv.eq_linearEquivConjAlgEquiv','LinearMap.'+invariant],'theorem-transfer',
 'import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv\nopen Module LinearMap Matrix')
 add('matrix-'+invariant+'-equiv',fam,B,A,date,tool,path,'Matrix.'+invariant+'_map',
 '∀ {K m n : Type*} [Field K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]\n    {F : Type*} [EquivLike F (Matrix m m K) (Matrix n n K)]\n    [AlgEquivClass F K _ _] (f : F) (x : Matrix m m K), (f x).'+invariant+' = x.'+invariant,
 ['Matrix.toLinAlgEquiv\'','Matrix.toMatrixAlgEquiv\'','AlgEquivClass','LinearEquiv.conjAlgEquiv','Matrix.'+invariant],'theorem-transfer',
 'import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv\nopen Module Matrix LinearMap')
B='55ad1c56adc88131d141e9f625f9a9b4b28ce941';A='d5331d6fd7302656853f1c2cd8cbb994504e74d9';date='2026-06-20T17:52:00Z';tool='leanprover/lean4:v4.32.0-rc1';path='Mathlib/Topology/Algebra/Group/Torsor.lean'
add('torsor-point-reflection','torsor-topology',B,A,date,tool,path,'Homeomorph.pointReflection','∀ {V P : Type*} [AddGroup V] [TopologicalSpace V] [AddTorsor V P]\n    [TopologicalSpace P] [IsTopologicalAddTorsor P] (p : P),\n    ∃ e : P ≃ₜ P, ∀ q : P, e q = Equiv.pointReflection p q',['Equiv.pointReflection','Homeomorph','Homeomorph.vaddConst','IsTopologicalAddTorsor'],'upgrade-existing-equivalence')
B='5b9fcab5dee0561c06eda8391bff16113cc422e1';A='ea11968e8fe65da43cb8e1bf15ca4159e762e4b9';date='2026-06-06T21:53:49Z';tool='leanprover/lean4:v4.31.0-rc1';path='Mathlib/LinearAlgebra/Matrix/Reindex.lean'
add('matrix-reindex-ringequiv','matrix-reindex',B,A,date,tool,path,'Matrix.reindexRingEquiv','∀ {R m n : Type*} [Mul R] [AddCommMonoid R] [Fintype m] [Fintype n]\n    (e : m ≃ n), ∃ f : Matrix m m R ≃+* Matrix n n R,\n      ∀ A : Matrix m m R, f A = Matrix.reindex e e A',
 ['Matrix.reindex','Matrix.submatrix_mul_equiv','RingEquiv','Equiv'],'morphism-plus-naturality','open Matrix')
B='3524024421292a0ad9337a7f7108563a4150c3d4';A='e1beb09d4e10d32901d02045b844ef8489ba01ab';date='2026-11-03T04:18:24Z';tool='leanprover/lean4:v4.36.0-rc2';path='Mathlib/Order/Hom/Basic.lean'
add('order-prod-congr','order-product-control',B,A,date,tool,path,'OrderIso.prodCongr','∀ {α β γ δ : Type*} [LE α] [LE β] [LE γ] [LE δ]\n    (e₁ : α ≃o γ) (e₂ : β ≃o δ),\n    ∃ f : α × β ≃o γ × δ, ∀ p : α × β, f p = (e₁ p.1, e₂ p.2)',
 ['Equiv.prodCongr','OrderIso.toEquiv','Prod.le_def','OrderIso'],'morphism-plus-naturality')
# New proof-inspected tasks are never a hidden test. Exact parent snapshots and source URL retained.
(out/'feasibility.json').write_text(json.dumps(rows,ensure_ascii=False,indent=2)+'\n')
(out/'statements').mkdir(exist_ok=True)
for r in rows:(out/'statements'/(r['task_id']+'.lean')).write_text(r['statement_source'])
print(len(rows),'proof-inspected tasks;',len({r['family']for r in rows}),'families;',len({r['mathlib_A_sha']for r in rows}),'parent snapshots')
