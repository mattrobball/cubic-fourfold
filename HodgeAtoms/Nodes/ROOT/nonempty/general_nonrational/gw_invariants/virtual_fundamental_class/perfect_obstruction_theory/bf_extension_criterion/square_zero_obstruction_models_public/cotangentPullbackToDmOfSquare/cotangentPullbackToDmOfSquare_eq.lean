module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The square source model uses the chosen common refinement, then transports
its comparison map along the target refinement isomorphism. -/
theorem cotangentPullbackToDmOfSquare_eq
    {X S Y Z : StackInGroupoids.{u}}
    (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    (hY : IsDeligneMumford Y) (hZ : IsAlgebraicStack Z)
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (q : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : Z.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ q ≫ h)
    (A : RelativeDmCotangentPresentation p) (B : RelativeDmCotangentPresentation q)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))] :
    cotangentPullbackToDmOfSquare (Y := Y) (Z := Z) hX hS hY hZ p q g h γ A B =
      let H := relativeDmCotangentCommonRefinement A B g h γ
      let P := H.choose_spec.1.some
      let Q := H.choose_spec.2.choose
      letI : AlgebraicGeometry.Flat Q.baseMap := H.choose_spec.2.choose_spec.1
      let k := P.cotangentPullbackToDm hX hY hS hZ
      let j := (dmDerivedPullbackIdentityIso Y hY).inv.app (B.cotangentObject hY hZ)
      letI : IsIso (Q.cotangentMap hY hY hZ hZ) :=
        relativeDmCotangentRefinement_isIso Q H.choose_spec.2.choose_spec.2 hY hZ
      let r := j ≫ Q.cotangentMap hY hY hZ hZ
      letI : IsIso r := by dsimp only [r, j]; infer_instance
      ⟨k.1, k.2 ≫ inv r⟩ := by
  rfl

end HodgeAtoms.Stack
