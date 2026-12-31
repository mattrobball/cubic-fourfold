module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- The realization of a quasi-coherent sheaf at two equal objects of the site. -/
theorem flatChart_obj_eq {Base U : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite Base F)
    {q q' : AsSmall.{1} F.CoGrothendieck} (h : q = q')
    (hq : (AsSmall.down.obj q).base.left = U) (hq' : (AsSmall.down.obj q').base.left = U)
    {M M' : QuasicoherentSheaf U} (hM : M = M') :
    let O := site.structureSheafAsSmall.{0, 1, 1}
    let toFlat : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      hq ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let toFlat' : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q')) :=
      hq' ▸ (flatSlice_vectorModuleRealization F site q').choose_spec.choose
    HEq (toFlat.obj M) (toFlat'.obj M') := by
  subst h
  obtain rfl : hq = hq' := rfl
  subst hM
  with_reducible exact HEq.rfl

set_option backward.isDefEq.respectTransparency false in
/-- The realization of a map of quasi-coherent sheaves at two equal objects of the site. -/
theorem flatChart_map_heq {Base U : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite Base F)
    {q q' : AsSmall.{1} F.CoGrothendieck} (h : q = q')
    (hq : (AsSmall.down.obj q).base.left = U) (hq' : (AsSmall.down.obj q').base.left = U)
    {M M' G G' : QuasicoherentSheaf U} (hM : M = M') (hG : G = G')
    {d : M ⟶ G} {d' : M' ⟶ G'} (hd : HEq d d') :
    let O := site.structureSheafAsSmall.{0, 1, 1}
    let toFlat : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      hq ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let toFlat' : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q')) :=
      hq' ▸ (flatSlice_vectorModuleRealization F site q').choose_spec.choose
    HEq (toFlat.map d) (toFlat'.map d') := by
  subst h
  obtain rfl : hq = hq' := rfl
  subst hM
  subst hG
  cases hd
  with_reducible exact HEq.rfl

set_option backward.isDefEq.respectTransparency false in
/-- The dual arrow of modules at two equal objects of the site. -/
theorem flatChart_dual_heq {Base U : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite Base F)
    {q q' : AsSmall.{1} F.CoGrothendieck} (h : q = q')
    (hq : (AsSmall.down.obj q).base.left = U) (hq' : (AsSmall.down.obj q').base.left = U)
    {M M' G G' : QuasicoherentSheaf U} (hM : M = M') (hG : G = G')
    {d : M ⟶ G} {d' : M' ⟶ G'} (hd : HEq d d') :
    let O := site.structureSheafAsSmall.{0, 1, 1}
    let toFlat : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      hq ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let toFlat' : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q')) :=
      hq' ▸ (flatSlice_vectorModuleRealization F site q').choose_spec.choose
    HEq (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
      (𝟙_ (SheafOfModules.{1} (ringCatSheaf (O.over q))))).map (toFlat.map d).op))
      (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
      (𝟙_ (SheafOfModules.{1} (ringCatSheaf (O.over q'))))).map (toFlat'.map d').op)) := by
  subst h
  obtain rfl : hq = hq' := rfl
  subst hM
  subst hG
  cases hd
  with_reducible exact HEq.rfl

set_option backward.isDefEq.respectTransparency false in
/-- The underlying additive dual arrow at two equal objects of the site. -/
theorem flatChart_dualSheaf_heq {Base U : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite Base F)
    {q q' : AsSmall.{1} F.CoGrothendieck} (h : q = q')
    (hq : (AsSmall.down.obj q).base.left = U) (hq' : (AsSmall.down.obj q').base.left = U)
    {M M' G G' : QuasicoherentSheaf U} (hM : M = M') (hG : G = G')
    {d : M ⟶ G} {d' : M' ⟶ G'} (hd : HEq d d') :
    let O := site.structureSheafAsSmall.{0, 1, 1}
    let toFlat : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      hq ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let toFlat' : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q')) :=
      hq' ▸ (flatSlice_vectorModuleRealization F site q').choose_spec.choose
    HEq ((SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
      (𝟙_ (SheafOfModules.{1} (ringCatSheaf (O.over q))))).map (toFlat.map d).op)))
      ((SheafOfModules.toSheaf (ringCatSheaf (O.over q'))).mapArrow.obj (Arrow.mk ((MonoidalClosed.internalHom.flip.obj
      (𝟙_ (SheafOfModules.{1} (ringCatSheaf (O.over q'))))).map (toFlat'.map d').op))) := by
  subst h
  obtain rfl : hq = hq' := rfl
  subst hM
  subst hG
  cases hd
  with_reducible exact HEq.rfl

/-- The tests of a chart at two equal objects of the site. -/
theorem flatChart_tests_heq {Base U : Scheme.{0}}
    (F : LocallyDiscrete (Over Base)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    {q q' : AsSmall.{1} F.CoGrothendieck} (h : q = q')
    (hq : (AsSmall.down.obj q).base.left = U) (hq' : (AsSmall.down.obj q').base.left = U) :
    HEq (normalSheafChartTests F q hq) (normalSheafChartTests F q' hq') := by
  subst h
  obtain rfl : hq = hq' := rfl
  with_reducible exact HEq.rfl

end HodgeAtoms.Stack.CotangentLocal
