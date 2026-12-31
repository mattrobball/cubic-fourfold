module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_line_basechange_incl_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.canonical_proj_basechange_pointwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.scheme_tautological_line_basechange_incl_point
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautologicalInclAtPoint
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]
  (Y : StackOver (Spec (CommRingCat.of K)))
  (hY : IsDeligneMumford Y.X ∧
    dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
  (Y' : StackOver (Spec (CommRingCat.of K)))
  (hY' : IsDeligneMumford Y'.X ∧
    dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
  (u : StackOver.Hom Y' Y)
  (F : StackFiniteLocallyFreeModule Y.X)
  {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
    (F.pullback x).rank t = ρ)



/-- The tautological inclusion at the point of the projective bundle given by a test object and
a section, written out. -/
private theorem tautologicalInclAtPoint_of_section
    {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck)
    (sA : {s : x.base ⟶ (projectiveBundleTestFun hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).obj x //
        s ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent
          (projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
            (projectiveBundlePoint x))).obj : x.base.Modules) = 𝟙 x.base}) :
    let E := projectiveBundleTestModule hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) (projectiveBundlePoint x)
    let LE := (InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalLine (dualQuasicoherent E))
    let π := Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : x.base.Modules)
    tautologicalInclAtPoint Y hY F hF
        (Pseudofunctor.CoGrothendieck.mk x.base
          (Pseudofunctor.CoGrothendieck.mk x.fiber (ULift.up (Discrete.mk sA)))) =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj sA.1 LE) ≫
        (Scheme.Modules.pullback sA.1).map (schemeTautologicalIncl E) ≫
        (Scheme.Modules.pullbackComp sA.1 π).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr sA.2).hom.app E.obj ≫
        (Scheme.Modules.pullbackId x.base).hom.app E.obj ≫
        (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x).hom.hom := by
  intro E LE π
  rfl

/-- The tautological inclusion at a point equal to the point given by a test object and a
section is, up to heterogeneous equality, the written-out inclusion for that section. -/
private theorem tautologicalInclAtPoint_heq_of_eq_section
    (x : Y.X.toSchPseudofunctor.CoGrothendieck)
    (sA : {s : x.base ⟶ (projectiveBundleTestFun hY.1 (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)).obj x //
        s ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent
          (projectiveBundleTestModule hY.1 (stackFiniteLocallyFree_toEtale F)
            (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)
            (projectiveBundlePoint x))).obj : x.base.Modules) = 𝟙 x.base})
    (z : (stackProjectiveBundleStack Y hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF)).X.toSchPseudofunctor.CoGrothendieck)
    (hz : z = Pseudofunctor.CoGrothendieck.mk x.base
      (Pseudofunctor.CoGrothendieck.mk x.fiber (ULift.up (Discrete.mk sA)))) :
    let E := projectiveBundleTestModule hY.1 (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF) (projectiveBundlePoint x)
    let LE := (InvertibleSheaf.toFiniteLocallyFree _).obj
      (schemeTautologicalLine (dualQuasicoherent E))
    let π := Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : x.base.Modules)
    HEq (tautologicalInclAtPoint Y hY.1 F hF z)
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj sA.1 LE) ≫
        (Scheme.Modules.pullback sA.1).map (schemeTautologicalIncl E) ≫
        (Scheme.Modules.pullbackComp sA.1 π).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr sA.2).hom.app E.obj ≫
        (Scheme.Modules.pullbackId x.base).hom.app E.obj ≫
        (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY.1 F hF x).hom.hom) := by
  intro E LE π
  subst hz
  exact heq_of_eq (tautologicalInclAtPoint_of_section Y hY.1 F hF x sA)

/-- The pointwise identification of tautological lines under the canonical projective-bundle
base-change morphism intertwines the tautological inclusions: the pulled-back inclusion at
the image point, followed by the ambient test-module identification, equals the base-change
line isomorphism followed by the inclusion at the source point. -/
@[blueprint "canonicalProjBaseChange_tautLineObjIso_incl"]
theorem canonicalProjBaseChange_tautLineObjIso_incl :
    let uF := stackFiniteLocallyFree_pullback u.left F
    let huF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (uF.pullback x).rank t = ρ :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map u.left).obj x) t
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
    let uF_et := stackFiniteLocallyFree_toEtale uF
    let huF_et := stackFiniteLocallyFree_toEtale_hasRank hY'.1 uF ρ huF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let p := (stackProjectiveBundleProj Y hY.1 F_et hF_et)
    let P' := (stackProjectiveBundleStack Y' hY'.1 uF_et huF_et)
    let p' := (stackProjectiveBundleProj Y' hY'.1 uF_et huF_et)
    let Gsec : (Pseudofunctor.CoGrothendieck Y'.toOver.left.toSchPseudofunctor)ᵒᵖ ⥤ Type u :=
      stackProjectiveBundleSections hY'.1 uF_et huF_et
    let Fsec : (Pseudofunctor.CoGrothendieck Y.toOver.left.toSchPseudofunctor)ᵒᵖ ⥤ Type u :=
      stackProjectiveBundleSections hY.1 F_et hF_et
    let α := projectiveBundleNativePullbackSections_isoData Y Y' hY.1 hY'.1 u F hF
    ∀ (L : P'.X ⟶ P.X) (hcan : L = totalStackPresheafBaseChangeMap u.left Gsec Fsec α.hom)
      (y : P'.X.toSchPseudofunctor.CoGrothendieck),
      HEq ((canonicalProjBaseChange_tautLineObjIso Y hY Y' hY' u F hF L hcan y).hom.hom ≫
          tautologicalInclAtPoint Y' hY'.1 uF huF y)
        (tautologicalInclAtPoint Y hY.1 F hF
          ((Pseudofunctor.CoGrothendieck.map L).obj y)) := by
  intro uF huF F_et hF_et uF_et huF_et P p P' p' Gsec Fsec α L hcan y
  let testMap := Pseudofunctor.CoGrothendieck.map L
  let y₀ := stackProjTestPoint Y' hY'.1 uF_et huF_et y
  let x₀ := (Pseudofunctor.CoGrothendieck.map u.left).obj y₀
  let E' := projectiveBundleTestModule hY'.1 uF_et huF_et (projectiveBundlePoint y₀)
  let E := projectiveBundleTestModule hY.1 F_et hF_et (projectiveBundlePoint x₀)
  let c' : E' ≅ F.pullback x₀ :=
    stackProjectiveBundle_testModuleIsoPullbackCompatible Y' hY'.1 uF huF y₀
  let c : E ≅ F.pullback x₀ :=
    stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY.1 F hF x₀
  let pbMap := (projectiveBundleTestPullbackPoint u.left hY'.1 hY.1
    uF_et F_et huF_et hF_et y₀ (c' ≪≫ c.symm)).val.hom
  let s' := y.fiber.fiber.down.as
  have hs₂ : (s'.1 ≫ pbMap) ≫ Scheme.Modules.projectiveBundleπ
      ((dualQuasicoherent E).obj : x₀.base.Modules) = 𝟙 y.base :=
    testSection_comp_testPullbackPoint u.left hY'.1 hY.1 uF_et F_et huF_et hF_et y₀
      (c' ≪≫ c.symm) s'
  let sA' : {s : y.base ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj x₀ //
      s ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : x₀.base.Modules) =
        𝟙 y.base} :=
    ⟨s'.1 ≫ pbMap, hs₂⟩
  let yA' : P.X.toSchPseudofunctor.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.mk y.base
      (Pseudofunctor.CoGrothendieck.mk x₀.fiber (ULift.up (Discrete.mk sA')))
  have hfiber : (testMap.obj y).fiber = yA'.fiber :=
    canonicalProjBaseChange_image_fiber Y hY Y' hY' u F hF L hcan y
  have hLy : testMap.obj y = yA' := by
    apply Pseudofunctor.CoGrothendieck.ext
    · rfl
    · exact heq_of_eq hfiber
  have hline : tautologicalLineObj Y hY.1 F_et hF_et (testMap.obj y) =
      (FiniteLocallyFreeSheaf.pullback (s'.1 ≫ pbMap)).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E))) :=
    canonicalProjBaseChange_lineObj_eq Y hY Y' hY' u F hF L hcan y
  have hiA : HEq (tautologicalInclAtPoint Y hY.1 F hF (testMap.obj y))
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (s'.1 ≫ pbMap)
          ((InvertibleSheaf.toFiniteLocallyFree _).obj
            (schemeTautologicalLine (dualQuasicoherent E)))) ≫
        (Scheme.Modules.pullback (s'.1 ≫ pbMap)).map (schemeTautologicalIncl E) ≫
        (Scheme.Modules.pullbackComp (s'.1 ≫ pbMap)
          (Scheme.Modules.projectiveBundleπ
            ((dualQuasicoherent E).obj : x₀.base.Modules))).hom.app E.obj ≫
        (Scheme.Modules.pullbackCongr hs₂).hom.app E.obj ≫
        (Scheme.Modules.pullbackId x₀.base).hom.app E.obj ≫ c.hom.hom) :=
    tautologicalInclAtPoint_heq_of_eq_section Y hY F hF x₀ sA' (testMap.obj y) hLy
  have hi' : tautologicalInclAtPoint Y' hY'.1 uF huF y =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s'.1
          ((InvertibleSheaf.toFiniteLocallyFree _).obj
            (schemeTautologicalLine (dualQuasicoherent E')))) ≫
        (Scheme.Modules.pullback s'.1).map (schemeTautologicalIncl E') ≫
        (Scheme.Modules.pullbackComp s'.1
          (Scheme.Modules.projectiveBundleπ
            ((dualQuasicoherent E').obj : x₀.base.Modules))).hom.app E'.obj ≫
        (Scheme.Modules.pullbackCongr s'.2).hom.app E'.obj ≫
        (Scheme.Modules.pullbackId x₀.base).hom.app E'.obj ≫ c'.hom.hom :=
    tautologicalInclAtPoint_of_section Y' hY'.1 uF huF y₀ s'
  exact schemeTautologicalLineBaseChange_incl_point (T := x₀.base) E E' (F.pullback x₀) c' c pbMap
    (testPullbackPoint_val_hom_eq_dualMap u.left hY'.1 hY.1 uF_et F_et huF_et hF_et y₀
      (c' ≪≫ c.symm))
    s'.1 s'.2 hs₂ _ hline
    (canonicalProjBaseChange_tautLineObjIso Y hY Y' hY' u F hF L hcan y)
    (canonicalProjBaseChange_tautLineObjIso_eq Y hY Y' hY' u F hF L hcan y)
    _ hiA _ hi'

end HodgeAtoms.Stack
