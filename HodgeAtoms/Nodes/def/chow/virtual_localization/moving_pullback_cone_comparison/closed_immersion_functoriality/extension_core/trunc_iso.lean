module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack
universe u
variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {B : Sheaf J CommRingCat.{u + 1}} {B' : Sheaf K CommRingCat.{u + 1}}
  (g : RingedToposMorphism B B')
variable [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]

theorem coneSpecialization_truncIso
    {L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B))}
    {M : SheafOfModules.{u + 1} (ringCatSheaf B)}
    (e : (DerivedCategory.TStructure.t.truncGE (-1)).obj L ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    {N : SheafOfModules.{u + 1} (ringCatSheaf B')}
    {L' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B'))}
    (e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj L' ≅
      ((DerivedCategory.singleFunctor _ 0).obj N)⟦(1 : ℤ)⟧)
    (f : (ringedToposTotalLeftPullback B B' g).obj L ⟶ L') [IsIso f] :
    ∃ c : (modulePullback B B' g).obj M ⟶ N, IsIso c ∧ f ≫ conormalTruncationMap e' =
      (ringedToposTotalLeftPullback B B' g).map (conormalTruncationMap e) ≫
      ringedToposSinglePullbackComparison g (-1) M ≫
      (DerivedCategory.singleFunctor _ (-1)).map c := by
  let d := f ≫ conormalTruncationMap e'
  have hL := isLE_of_conormalTruncation e
  have hF := (derivedPullbackTopHomology_isIso g L (-1) hL).choose
  let t := (ringedToposTotalLeftPullback B B' g).map (conormalTruncationMap e) ≫
    ringedToposSinglePullbackComparison g (-1) M
  have hi : IsIso (homologyToSingleAddEquiv L (-1) hL M (conormalTruncationMap e)) := by
    rw [homologyToSingleAddEquiv_apply, conormalTruncationMap_def,
      Functor.map_comp, Functor.map_comp]
    have : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) :=
      DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app _ le_rfl
    infer_instance
  have ht : IsIso (homologyToSingleAddEquiv _ (-1) hF _ t) := by
    unfold t
    rw [homologyToSingleAddEquiv_pullback g (-1) hL hF]
    infer_instance
  refine ⟨inv (homologyToSingleAddEquiv _ (-1) hF _ t) ≫ homologyToSingleAddEquiv _ (-1) hF _ d, ?_, ?_⟩
  · have hi' : IsIso (homologyToSingleAddEquiv _ (-1) hF _ d) := by
      unfold d
      rw [homologyToSingleAddEquiv_apply, conormalTruncationMap_def]
      simp only [Functor.map_comp]
      have : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map
          ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L')) :=
        DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app _ le_rfl
      infer_instance
    infer_instance
  apply (homologyToSingleAddEquiv _ (-1) hF _).injective
  rw [← Category.assoc, homologyToSingleAddEquiv_comp_single]
  exact (IsIso.hom_inv_id_assoc _ _).symm

end HodgeAtoms.Stack
