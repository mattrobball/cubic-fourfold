module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_cone_translation_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_quotient_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.noetherian_cover
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.add_action_groupoid_presentation.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans DirectSum

open CategoryTheory.Limits

namespace HodgeAtoms


/-- The trivial torsor atlas in symmetric algebra coordinates. -/
noncomputable def dualPicardChartAtlas {U : Scheme.{0}}
    {F₀ F₁ : FiniteLocallyFreeSheaf U} (d : F₀ ⟶ F₁)
    (hD : SheafOfModules.IsCoherent
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F₁.dual).obj) :
    (schemeStack (gradedConeScheme (dualPicardChartSymmetricConeAlgebra
      ((FiniteLocallyFreeSheaf.toQuasicoherent U).obj F₁.dual) hD))).toSchPseudofunctor ⟶
      (vectorBundleTranslationQuotient d).X.toSchPseudofunctor :=
  let A := vectorBundleTranslationAction d
  letI : GrpObj A.1.X := A.1.grp
  letI : ModObj A.1.X A.2.X := A.2.mod
  letI : IsAffineHom A.1.X.hom := ((totalSpaceScheme U).obj F₀).prop
  letI : Smooth A.1.X.hom := SmoothAmbientConeQuotient.smooth_totalSpaceScheme F₀
  schemeStackMap (dualPicardChartConeSchemeIsoTotalSpace F₁ hD).hom ≫
    quotientAtlasMap A.1.X A.2.X

end HodgeAtoms
