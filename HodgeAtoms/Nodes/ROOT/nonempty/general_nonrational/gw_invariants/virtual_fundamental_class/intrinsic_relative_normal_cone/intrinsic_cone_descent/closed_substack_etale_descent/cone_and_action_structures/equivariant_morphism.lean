module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false

local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "pullScalar(" A ", " q ", " p ", " f ", " c ", " x ")" =>
  scalarActionPullbackAt q p (A).action f c ((A).restrictSection f c) x

set_option maxHeartbeats 1000000 in
/-- An equivariant morphism between two stacks with pointed contracting
`A¹`-actions (part of (2)): a strong transformation over `X` together with a
compatible zero-section modification and an action-intertwining modification,
respecting the unit, zero and associativity modifications. -/
structure EquivariantMorphism {S : Scheme.{u}} {X Z₁ Z₂ : StackInGroupoids.{u}}
    {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (HodgeAtoms.Stack.schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z₁ πZ₁ πX)
    (B : PointedContractingA1Action X Z₂ πZ₂ πX) where
  /-- The underlying strong transformation over `X`. -/
  φ : Z₁.toSchPseudofunctor ⟶ Z₂.toSchPseudofunctor
  /-- `φ` is over `X`. -/
  overX : φ ≫ πZ₂ ≅ πZ₁
  /-- The compatible zero modification `φ ∘ e_A ≅ e_B`. -/
  zeroMod : A.zeroSection ≫ φ ≅ B.zeroSection
  /-- Intertwining isomorphisms for arbitrary functions on each test. -/
  actMod : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
    A.m T s ⋙ atTest(φ, T) ≅ atTest(φ, T) ⋙ B.m T s
  /-- Intertwining commutes with restriction of the test and the scalar. -/
  actMod_natural : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    (z : fibre(Z₁, T)),
    let u₁ := (Z₁.toSchPseudofunctor.map f.op.toLoc).toFunctor
    let u₂ := (Z₂.toSchPseudofunctor.map f.op.toLoc).toFunctor
    let φf := (φ.naturality f.op.toLoc).hom.toNatTrans
    (actMod T' (f.appTop s)).hom.app (u₁.obj z) ≫
      (B.m T' (f.appTop s)).map (φf.app z) ≫
      pullScalar(B, πZ₂, πX, f, s, atTest(φ, T).obj z) =
    atTest(φ, T').map (pullScalar(A, πZ₁, πX, f, s, z)) ≫
      φf.app ((A.m T s).obj z) ≫ u₂.map ((actMod T s).hom.app z)
  /-- `φ` respects the unit comparison. -/
  respectUnit : ∀ (T : Scheme.{u}) (z : fibre(Z₁, T)),
    atTest(φ, T).map ((A.unitIso T).hom.app z) ≫ (actMod T 1).hom.app z =
      (B.unitIso T).hom.app (atTest(φ, T).obj z)
  /-- `φ` respects the zero comparison. -/
  respectZero : ∀ (T : Scheme.{u}) (z : fibre(Z₁, T)),
    atTest(φ, T).map ((A.zeroIso T).hom.app z) ≫
      (zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(πZ₁, T).obj z) =
    (actMod T 0).hom.app z ≫ (B.zeroIso T).hom.app (atTest(φ, T).obj z) ≫
      atTest(B.zeroSection, T).map ((overX.hom.as.app ⟨op T⟩).toNatTrans.app z)
  /-- `φ` respects the associative comparison. -/
  respectAssoc : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre(Z₁, T)),
    (actMod T (s * t)).hom.app z ≫ (B.assocIso T s t).hom.app (atTest(φ, T).obj z) =
    atTest(φ, T).map ((A.assocIso T s t).hom.app z) ≫
      (actMod T s).hom.app ((A.m T t).obj z) ≫ (B.m T s).map ((actMod T t).hom.app z)

end HodgeAtoms.Cones
