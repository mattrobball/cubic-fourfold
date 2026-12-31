module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

/-- An equivariant 2-isomorphism between equivariant morphisms: an
isomorphism of strong transformations compatible with the zero modification
and the action-intertwining modification. -/
structure EquivariantIso {S : Scheme.{u}} {X Z₁ Z₂ : StackInGroupoids.{u}}
    {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (HodgeAtoms.Stack.schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z₁ πZ₁ πX}
    {B : PointedContractingA1Action X Z₂ πZ₂ πX}
    (M₁ M₂ : EquivariantMorphism A B) where
  /-- The underlying isomorphism of strong transformations. -/
  iso : M₁.φ ≅ M₂.φ
  /-- Compatibility with the zero modifications. -/
  zeroCompat : (A.zeroSection ◁ iso.hom) ≫ M₂.zeroMod.hom = M₁.zeroMod.hom
  /-- Compatibility with intertwining of every scalar section on a test. -/
  actCompat : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤))
    (z : Z₁.toSchPseudofunctor.obj ⟨op T⟩),
    (M₁.actMod T s).hom.app z ≫ (B.m T s).map ((iso.hom.as.app ⟨op T⟩).toNatTrans.app z) =
      (iso.hom.as.app ⟨op T⟩).toNatTrans.app ((A.m T s).obj z) ≫ (M₂.actMod T s).hom.app z

end HodgeAtoms.Cones
