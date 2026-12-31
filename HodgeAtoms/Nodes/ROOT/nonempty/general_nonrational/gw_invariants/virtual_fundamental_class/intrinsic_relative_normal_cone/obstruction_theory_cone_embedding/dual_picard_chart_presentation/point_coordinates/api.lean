module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.atlas.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.fibre_translation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_quotient_point
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_cone_action
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- The point in the atlas comparison is the tautological slice object, and
the coordinate arrow is the underlying map of the isomorphism over U. -/
theorem dualPicardChartAtlas_point_coordinates {U : Scheme.{0}}
    {F₀ F₁ : FiniteLocallyFreeSheaf U} (d : F₀ ⟶ F₁)
    (hD : SheafOfModules.IsCoherent
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F₁.dual).obj) :
    let A := vectorBundleTranslationAction d
    let G := A.1.X
    let P := A.2.X
    let _hG : GrpObj G := A.1.grp
    let _hP : ModObj G P := A.2.mod
    let _hS : Smooth G.hom := SmoothAmbientConeQuotient.smooth_totalSpaceScheme F₀
    (dualPicardChartConeSchemeIsoTotalSpace F₁ hD).hom =
        (dualPicardChartConeSchemeTotalSpaceOverIso F₁ hD).hom.left ∧
      vectorBundleTranslationQuotientTrivialPoint d =
        SliceExtension.mk (F := quotientSlice G P) P.hom (trivialQuotientStackObj G P) := by
  exact ⟨rfl, rfl⟩

end HodgeAtoms
