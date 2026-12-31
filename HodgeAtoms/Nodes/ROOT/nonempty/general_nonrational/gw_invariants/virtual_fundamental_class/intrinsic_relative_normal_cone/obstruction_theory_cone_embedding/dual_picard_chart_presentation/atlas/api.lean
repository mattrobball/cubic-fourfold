module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.atlas
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_quotient_point
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_quotient_point
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- The point represented by the cone atlas is the pullback of the universal
trivial torsor along the cone coordinates. -/
theorem dualPicardChartAtlas_point {U : Scheme.{0}}
    {F₀ F₁ : FiniteLocallyFreeSheaf U} (d : F₀ ⟶ F₁)
    (hD : SheafOfModules.IsCoherent
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F₁.dual).obj) :
    let B := dualPicardChartSymmetricConeAlgebra
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F₁.dual) hD
    let C := gradedConeScheme B
    let e := (dualPicardChartConeSchemeIsoTotalSpace F₁ hD).hom
    let X := (vectorBundleTranslationQuotient d).X.toSchPseudofunctor
    ((dualPicardChartAtlas d hD).app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩ =
      (X.map e.op.toLoc).toFunctor.obj (vectorBundleTranslationQuotientTrivialPoint d) := by
  intro B C e X
  let A := vectorBundleTranslationAction d
  let _ : GrpObj A.1.X := A.1.grp
  let _ : ModObj A.1.X A.2.X := A.2.mod
  let _ : IsAffineHom A.1.X.hom := ((totalSpaceScheme U).obj F₀).prop
  let _ : Smooth A.1.X.hom := SmoothAmbientConeQuotient.smooth_totalSpaceScheme F₀
  change ((quotientAtlasMap A.1.X A.2.X).app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C ≫ e⟩⟩ = _
  refine (congrArg (fun j : C ⟶ A.2.X.left =>
    ((quotientAtlasMap A.1.X A.2.X).app ⟨op C⟩).toFunctor.obj ⟨⟨j⟩⟩) (Category.id_comp e)).trans ?_
  rfl

end HodgeAtoms
