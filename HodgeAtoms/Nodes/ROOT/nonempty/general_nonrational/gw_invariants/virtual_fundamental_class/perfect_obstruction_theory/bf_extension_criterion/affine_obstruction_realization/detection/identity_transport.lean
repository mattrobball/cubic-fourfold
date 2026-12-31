module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleHomRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleHomRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.pushout_iso

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- Surjectivity on modules lifts to maps from a nonpositive complex
into a module in degree zero. -/
public theorem affineObstruction_restriction_surjective (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {M : SheafOfModules.{w} (ringCatSheaf R)} {N : SheafOfModules.{w} (ringCatSheaf S)}
    (c : (modulePullback _ _ φ).obj M ⟶ N)
    (hc : ∀ Z, Function.Surjective (fun g : Z ⟶ M => (modulePullback _ _ φ).map g ≫ c))
    {L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))} (hL : L.IsLE 0) :
    Function.Surjective (fun d : L ⟶ (DerivedCategory.singleFunctor _ 0).obj M =>
      (ringedToposTotalLeftPullback _ _ φ).map d ≫ ringedToposSinglePullbackComparison φ 0 M ≫
        (DerivedCategory.singleFunctor _ 0).map c) := by
  intro b
  have hF := (derivedPullbackTopHomology_isIso φ L 0 hL).choose
  let e := derivedPullbackTopHomologyIso φ L 0 hL
  obtain ⟨g, hg⟩ := hc _ (e.inv ≫ homologyToSingleAddEquiv _ 0 hF N b)
  refine ⟨(homologyToSingleAddEquiv L 0 hL M).symm g, ?_⟩
  apply (homologyToSingleAddEquiv _ 0 hF N).injective
  dsimp only at hg ⊢
  rw [← Category.assoc, homologyToSingleAddEquiv_comp_single,
    homologyToSingleAddEquiv_pullback φ 0 hL, AddEquiv.apply_symm_apply, Category.assoc, hg]
  exact e.hom_inv_id_assoc _

open AlgebraicGeometry CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Restriction to the identity square of an affine thickening is
surjective on differences from any nonpositive complex. -/
public theorem affineObstruction_identity_transport
    {U T : Scheme.{u}} [IsAffine U] {i : U ⟶ T} (hi : IsSquareZeroThickening i)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))]
    (K : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor))))
    (hK : K.IsLE 0) :
    Function.Surjective (squareZeroEtaleHomRestriction hi hi
      (IsPushout.id_vert i).w.symm (K := K) (Iso.refl _) 0) := by
  intro b
  obtain ⟨d, hd⟩ := affineObstruction_restriction_surjective _
    (squareZeroEtaleCoefficientMap hi hi (IsPushout.id_vert i).w.symm)
    (fun Z => (pushout_coefficient_iso hi hi (IsPushout.id_vert i) Z).2) hK b
  refine ⟨d, ?_⟩
  rw [squareZeroEtaleHomRestriction_eq, Iso.refl_inv, Category.id_comp]
  exact hd

end HodgeAtoms.Stack
