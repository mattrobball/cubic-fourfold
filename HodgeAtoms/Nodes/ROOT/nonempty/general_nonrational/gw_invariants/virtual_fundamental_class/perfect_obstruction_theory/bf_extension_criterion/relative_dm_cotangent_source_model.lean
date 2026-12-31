module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare.cotangentPullbackToDm_sourceModel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare.cotangentPullbackToDmOfSquare_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

universe u

local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

/-- On a compatible presentation square, the Čech source model is identified with
the small étale pullback of the original cotangent object, and this identification
respects the descended cotangent comparison map. -/
theorem relativeDmCotangentSourceModel
    {X S Y Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (hY : IsDeligneMumford Y) (hZ : IsAlgebraicStack Z)
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (q : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : Z.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ q ≫ h)
    (A : RelativeDmCotangentPresentation p)
    (B : RelativeDmCotangentPresentation q)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing Y))] :
    let k := cotangentPullbackToDmOfSquare (Y := Y) (Z := Z)
      hX.isAlgebraicStack hS hY hZ p q g h γ A B
    let bc := RelativeDmCotangentDescent hX hY hS hZ p q g h γ A B
    ∃ e : (dmStackDerivedPullback g hX hY).obj (A.cotangentObject hX hS) ≅ k.1,
      e.hom ≫ k.2 = bc.val := by
  change ∃ e : (dmStackDerivedPullback g hX hY).obj (A.cotangentObject hX hS) ≅
      (cotangentPullbackToDmOfSquare hX.isAlgebraicStack hS hY hZ p q g h γ A B).1,
    e.hom ≫ (cotangentPullbackToDmOfSquare
      hX.isAlgebraicStack hS hY hZ p q g h γ A B).2 =
      (RelativeDmCotangentDescent hX hY hS hZ p q g h γ A B).val
  let H := relativeDmCotangentCommonRefinement A B g h γ
  let C := H.choose
  let P := H.choose_spec.1.some
  let Q := H.choose_spec.2.choose
  letI : AlgebraicGeometry.Flat Q.baseMap := H.choose_spec.2.choose_spec.1
  let k := P.cotangentPullbackToDm hX.isAlgebraicStack hY hS hZ
  let r := (dmDerivedPullbackIdentityIso Y hY).inv.app (B.cotangentObject hY hZ) ≫
    Q.cotangentMap hY hY hZ hZ
  haveI : IsIso (Q.cotangentMap hY hY hZ hZ) :=
    relativeDmCotangentRefinement_isIso Q H.choose_spec.2.choose_spec.2 hY hZ
  haveI : IsIso r := by dsimp only [r]; infer_instance
  obtain ⟨e₀, he₀⟩ := P.cotangentPullbackToDm_sourceModel hX hY hS hZ
  have hsquare : cotangentPullbackToDmOfSquare
      hX.isAlgebraicStack hS hY hZ p q g h γ A B = ⟨k.1, k.2 ≫ inv r⟩ := by
    rw [cotangentPullbackToDmOfSquare_eq]
  cases hsquare
  have href : (RelativeDmCotangentDescent hX hY hS hZ p q g h γ A B).val ≫ r =
      P.cotangentMap hX hY hS hZ := by
    simpa only [r] using
      (relativeDmCotangentDescent_refinement (hX := hX) (hX' := hY)
        (hS := hS) (hS' := hZ) (g := g) (h := h) (e := γ) (A := A) (A' := B)
        C P Q)
  refine ⟨e₀, ?_⟩
  apply (cancel_mono r).mp
  calc
    (e₀.hom ≫ k.2 ≫ inv r) ≫ r = e₀.hom ≫ k.2 := by simp [Category.assoc]
    _ = P.cotangentMap hX hY hS hZ := he₀
    _ = (RelativeDmCotangentDescent hX hY hS hZ p q g h γ A B).val ≫ r := href.symm

end HodgeAtoms.Stack
