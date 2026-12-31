module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.ringed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.ringed_topos_total_left_pullback_on_cochains
import StacksFrontier.Homology.PseudoCoherent.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.shift_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transport

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

set_option backward.isDefEq.respectTransparency false in
/-- Detection in the form used by conormal base change. The comparison to
ordinary pullback is taken directly in degree minus one. -/
public theorem ringedTopos_conormal_evaluation_injective (φ : RingedToposMorphism R S)
    [(moduleDirectImage φ).Additive]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) [L.IsLE 0]
    (M : SheafOfModules.{w} (ringCatSheaf R)) (N : SheafOfModules.{w} (ringCatSheaf S))
    (k : (modulePullback R S φ).obj M ⟶ N)
    (hk : IsIso ((modulePullbackDirectImageAdjunction R S φ).homEquiv M N k)) :
    let P := ringedToposTotalLeftPullback R S φ
    Function.Injective (fun ξ : L ⟶ (DerivedCategory.singleFunctor _ (-1)).obj M =>
      P.map ξ ≫ ringedToposSinglePullbackComparison φ (-1) M ≫
        (DerivedCategory.singleFunctor _ (-1)).map k) := by
  intro P
  let F := modulePullback R S φ
  letI : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let α := ringedToposPullbackCochainComparison R S φ
  let W := HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)
  haveI : P.IsLeftDerivedFunctor α W := ringedToposTotalLeftPullback_onCochains R S φ
  letI := Stacks.StacksDraft.PseudoCoherence.leftDerivedCommShift P α W ℤ
  haveI : NatTrans.CommShift α ℤ :=
    Stacks.StacksDraft.PseudoCoherence.leftDerivedCommShift_compatibility P α W ℤ
  let a := ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).app M
  let b := ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).app N
  let v := ringedToposSinglePullbackComparison φ (-1) M ≫ (DerivedCategory.singleFunctor _ (-1)).map k
  let u := (P.commShiftIso (1 : ℤ)).hom.app ((DerivedCategory.singleFunctor _ 0).obj M) ≫
    (ringedToposSinglePullbackComparison φ 0 M ≫
      (DerivedCategory.singleFunctor _ 0).map k)⟦(1 : ℤ)⟧'
  have h : P.map a.hom ≫ v = u ≫ b.hom := by
    dsimp only [u]
    rw [Category.assoc]
    exact derivedEvaluation_shift_one F P α M N k
  have hi := ringedTopos_degreeOne_evaluation_injective (R := R) (S := S) φ L M N k hk
  have hdet := evaluation_injective_of_iso P L a b u v h hi
  intro ξ η he
  exact @hdet ξ η he

end HodgeAtoms.Stack
