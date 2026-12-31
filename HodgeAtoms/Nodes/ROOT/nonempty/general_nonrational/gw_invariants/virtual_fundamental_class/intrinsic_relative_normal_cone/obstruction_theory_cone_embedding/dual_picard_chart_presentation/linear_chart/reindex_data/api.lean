module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.reindex_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_picard_restricted

public section

open CategoryTheory Opposite Bicategory

namespace HodgeAtoms.Stack

/-- The linear structure transported along an equivalence has the
same scalar comparisons on the underlying fibres. -/
theorem chartScalarReindexSite {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (e : C ≌ D) (hJ : e.functor.inducedTopology K = J)
    (R : Sheaf J CommRingCat.{1}) (O : Sheaf K CommRingCat.{1})
    (ρ : R.obj ≅ e.functor.op ⋙ O.obj)
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat) (L : StructureSheafLinearPicardStack K O P) :
    ChartScalarReindex e.functor R O ρ.hom P L
      (linearPicard_siteEquivalence e hJ R O ρ P L).choose := by
  obtain ⟨_, ⟨hs⟩, hm, _, _, hr, _, hz, hm', _⟩ :=
    (linearPicard_siteEquivalence e hJ R O ρ P L).choose_spec
  refine ⟨hs, hm, ?_, ?_, ?_⟩
  · intro c x
    rw [hz c x hs hm]
    exact (eqToHom_comp_heq _ _).trans ((eqToHom_comp_heq _ _).trans
      (comp_eqToHom_heq _ _))
  · intro c s t x
    rw [hm' c s t x hs]
    refine (eqToHom_comp_heq _ _).trans ((eqToHom_comp_heq _ _).trans ?_)
    erw [eqToHom_trans, eqToHom_trans, eqToHom_trans]
    exact comp_eqToHom_heq _ _
  · intro c d f s x
    have h := hr f s x (ConcreteCategory.congr_hom (ρ.hom.naturality f.op).symm s) hs
    exact (comp_eqToHom_heq _ _).symm.trans ((heq_of_eq h).trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)))

/-- Restriction to a slice reads all the scalar comparisons at the
underlying objects and arrows. -/
theorem chartScalarReindexSlice {D : Type*} [Category* D]
    {K : GrothendieckTopology D} (Y : D) (O : Sheaf K CommRingCat.{1})
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat) (L : StructureSheafLinearPicardStack K O P) :
    ChartScalarReindex (Over.forget Y) (O.over Y) O (𝟙 _) P L
      (chartPicardRestrictedLinear Y P L) := by
  constructor <;> intros <;> rfl

end HodgeAtoms.Stack
