module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.atlas
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_marked_curve_chart.space_rep_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- The change to symmetric cone coordinates preserves the two atlas properties. -/
theorem dualPicardChartAtlas_isRepresentable {U : Scheme.{0}}
    {F₀ F₁ : FiniteLocallyFreeSheaf U} (d : F₀ ⟶ F₁)
    (hD : SheafOfModules.IsCoherent
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F₁.dual).obj) :
    IsRepresentableWith (HoldsViaSome @Smooth) (dualPicardChartAtlas d hD) ∧
    IsRepresentableWith (HoldsViaSome @Surjective) (dualPicardChartAtlas d hD) := by
  let e := dualPicardChartConeSchemeIsoTotalSpace F₁ hD
  let f := schemeStackMap e.hom
  have hf : ∀ a, (f.app a).toFunctor.IsEquivalence := schemeStackMap_isEquivalence e.hom
  let E := f.equivalenceOfIsEquivalence
  obtain ⟨hs, ht⟩ := vectorBundleTranslationQuotient_quotientAtlasMap_isRepresentable d
  exact ⟨hs.comp_equivalence E, ht.comp_equivalence E⟩

end HodgeAtoms
