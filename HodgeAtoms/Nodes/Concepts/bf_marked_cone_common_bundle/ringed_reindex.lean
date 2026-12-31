module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.derived_dual_on_slices
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.reindex_ringed_topos
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.section_order_chart_slice_comparison_normalized
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_total_left_pullback_qc_equivalence
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence
import TauCeti.CategoryTheory.Monoidal.Closed.Equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison.api

public section
open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- For a reindexing that is an equivalence on modules, keep the normalized
module comparison and preserve internal duals of arbitrary derived objects. -/
theorem markedRingedReindex
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (F : D ⥤ C) [F.IsContinuous K J] [F.IsCocontinuous K J]
    (a : F.op ⋙ R.obj ≅ S.obj) :
    let t : ringCatSheaf S ⟶ (F.sheafPushforwardContinuous RingCat.{w} K J).obj (ringCatSheaf R) :=
      ⟨Functor.whiskerRight a.inv (forget₂ CommRingCat RingCat.{w})⟩
    let N := SheafOfModules.pushforward.{w} t
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    N.IsEquivalence →
    ∃ (φ : Sheaf.RingedToposMorphism R S)
      (e : φ.geometric.L ≅ F.sheafPushforwardContinuous (Type w) K J)
      (Φ : Sheaf.modulePullback R S φ ≅ N),
      IsIso φ.structureMap ∧
      (∀ V z, φ.structureMap.hom.app V z =
        a.hom.app V ((e.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj R)).hom.app V z)) ∧
      (∀ (adj : Sheaf.modulePullback R S φ ⊣ Sheaf.moduleDirectImage φ),
      adj = Sheaf.modulePullbackDirectImageAdjunction R S φ → ∀ M,
      HEq (U.map (adj.homEquiv M (N.obj M)
        (Φ.hom.app M)) ≫ (eqToIso (Sheaf.moduleDirectImage_comp_underlying φ)).hom.app (N.obj M))
        (φ.geometric.adj.homEquiv (U.obj M) _ (e.hom.app (U.obj M)))) ∧
      letI := derived_monoidal_structure R
      letI := derived_monoidal_structure S
      letI := derived_symmetric_monoidal_tensor R
      letI := derived_symmetric_monoidal_tensor S
      letI := derivedSheafMonoidalClosedData R
      letI := derivedSheafMonoidalClosedData S
      let P := Sheaf.ringedToposTotalLeftPullback R S φ
      letI : P.Braided := Sheaf.pullback_symmetric_monoidal R S φ
      ∀ X, IsIso (monoidalInternalDualComparison P X) := by
  intro t N U hN
  obtain ⟨φ,hL,_,hs,h,_⟩ := exists_reindexRingedTopos R S F a
  obtain ⟨Φ,hΦ⟩ := IntegralSubstack.markedReindexModuleIso φ F (eqToIso hL) a h
  refine ⟨φ,eqToIso hL,Φ,hs,h,hΦ,?_⟩
  let := derived_monoidal_structure R
  let := derived_monoidal_structure S
  let := derived_symmetric_monoidal_tensor R
  let := derived_symmetric_monoidal_tensor S
  let := derivedSheafMonoidalClosedData R
  let := derivedSheafMonoidalClosedData S
  intro P X
  let : P.Braided := Sheaf.pullback_symmetric_monoidal R S φ
  have : N.mapDerivedCategory.IsEquivalence := Stacks.Injectives.mapDerivedCategory_isEquivalence N
  obtain ⟨i⟩ := stacks08F4TotalLeftPullbackIsoMapDerivedCategory R S φ N Φ
  have : P.IsEquivalence := CategoryTheory.Functor.isEquivalence_of_iso i.symm
  have := P.ihomComparison_isIso_of_equivalence X
  rw [monoidalInternalDualComparison_eq]
  infer_instance

end HodgeAtoms.Stack
