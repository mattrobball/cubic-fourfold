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



/-- The projected test point of the image of a test point of `P(u^*F)` under a morphism
`L : P(u^*F) ⟶ P(F)` commuting with the projections is the image under `u` of the projected
test point. -/
@[blueprint "canonicalProjBaseChange_testPoint_eq"]
theorem canonicalProjBaseChange_testPoint_eq :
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
    let projG := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} Gsec)
    let projF := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} Fsec)
    ∀ (L : P'.X ⟶ P.X), L ≫ p.left = p'.left ≫ u.left →
      ∀ (y : P'.X.toSchPseudofunctor.CoGrothendieck),
        (Pseudofunctor.CoGrothendieck.map projF).obj
            ((Pseudofunctor.CoGrothendieck.map L).obj y) =
          (Pseudofunctor.CoGrothendieck.map u.left).obj
            (stackProjTestPoint Y' hY'.1 uF_et huF_et y) := by
  intro uF huF F_et hF_et uF_et huF_et P p P' p' Gsec Fsec projG projF L hproj y
  let y₀ := stackProjTestPoint Y' hY'.1 uF_et huF_et y
  have hproj' : L ≫ projF = projG ≫ u.left := by
    change L ≫ p.left = p'.left ≫ u.left
    exact hproj
  change (Pseudofunctor.CoGrothendieck.map projF).obj
      ((Pseudofunctor.CoGrothendieck.map L).obj y) =
    (Pseudofunctor.CoGrothendieck.map u.left).obj
      ((Pseudofunctor.CoGrothendieck.map projG).obj y)
  calc
    _ = (Pseudofunctor.CoGrothendieck.map (L ≫ projF)).obj y :=
      (congrArg (fun F => F.obj y)
        (Pseudofunctor.CoGrothendieck.map_comp_eq L projF)).symm
    _ = (Pseudofunctor.CoGrothendieck.map (projG ≫ u.left)).obj y :=
      congrArg (fun F => F.obj y)
        (congrArg Pseudofunctor.CoGrothendieck.map hproj')
    _ = (Pseudofunctor.CoGrothendieck.map u.left).obj
          ((Pseudofunctor.CoGrothendieck.map projG).obj y) :=
      congrArg (fun F => F.obj y)
        (Pseudofunctor.CoGrothendieck.map_comp_eq projG u.left)

/-- The section carried by the image of a test point of `P(u^*F)` under the canonical
projective-bundle base-change morphism `L` is the image of the point's section under the
canonical test-pullback identification, transported along the projected-point equality. -/
@[blueprint "canonicalProjBaseChange_section_eq"]
theorem canonicalProjBaseChange_section_eq :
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
        let y₀ := stackProjTestPoint Y' hY'.1 uF_et huF_et y
        let x₀ := (Pseudofunctor.CoGrothendieck.map u.left).obj y₀
        let E' := projectiveBundleTestModule hY'.1 uF_et huF_et (projectiveBundlePoint y₀)
        let E := projectiveBundleTestModule hY.1 F_et hF_et (projectiveBundlePoint x₀)
        let θ : E' ≅ E :=
          stackProjectiveBundle_testModuleIsoPullbackCompatible Y' hY'.1 uF huF y₀ ≪≫
            (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY.1 F hF x₀).symm
        let pbMap := (projectiveBundleTestPullbackPoint u.left hY'.1 hY.1
          uF_et F_et huF_et hF_et y₀ θ).val.hom
        ((Pseudofunctor.CoGrothendieck.map L).obj y).fiber.fiber.down.as.1 =
          (y.fiber.fiber.down.as.1 ≫ pbMap) ≫
            eqToHom (congrArg (projectiveBundleTestFun hY.1 F_et hF_et).obj
              (canonicalProjBaseChange_testPoint_eq Y hY Y' hY' u F hF L
                (by
                  rw [hcan]
                  exact totalStackPresheafBaseChangeMap_proj u.left Gsec Fsec α.hom) y).symm) := by
  intro uF huF F_et hF_et uF_et huF_et P p P' p' Gsec Fsec α L hcan y
  dsimp only
  let y₀ := stackProjTestPoint Y' hY'.1 uF_et huF_et y
  let hproj : L ≫ p.left = p'.left ≫ u.left := by
    rw [hcan]
    exact totalStackPresheafBaseChangeMap_proj u.left Gsec Fsec α.hom
  let hbase := canonicalProjBaseChange_testPoint_eq Y hY Y' hY' u F hF L hproj y
  let x₀ := (Pseudofunctor.CoGrothendieck.map u.left).obj y₀
  let E' := projectiveBundleTestModule hY'.1 uF_et huF_et (projectiveBundlePoint y₀)
  let E := projectiveBundleTestModule hY.1 F_et hF_et (projectiveBundlePoint x₀)
  let θ : E' ≅ E :=
    stackProjectiveBundle_testModuleIsoPullbackCompatible Y' hY'.1 uF huF y₀ ≪≫
      (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY.1 F hF x₀).symm
  let pbMap := (projectiveBundleTestPullbackPoint u.left hY'.1 hY.1
    uF_et F_et huF_et hF_et y₀ θ).val.hom
  let sectionP := ((Pseudofunctor.CoGrothendieck.map L).obj y).fiber.fiber.down.as
  let sectionP' := y.fiber.fiber.down.as
  let projF := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} Fsec)
  let xA := (Pseudofunctor.CoGrothendieck.map projF).obj ((Pseudofunctor.CoGrothendieck.map L).obj y)
  have map_heq_transport {x x' : Y.X.toSchPseudofunctor.CoGrothendieck}
      (hxx' : x = x') {T : Scheme.{u}}
      {s : T ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj x}
      {s' : T ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj x'}
      (hs : HEq s s') :
      s = s' ≫ eqToHom
        (congrArg (projectiveBundleTestFun hY.1 F_et hF_et).obj hxx'.symm) := by
    cases hxx'
    exact eq_of_heq hs
  have hsec_heq : HEq sectionP (α.hom.app (op y₀) sectionP') := by
    change HEq
      (((Pseudofunctor.CoGrothendieck.map L).obj y).fiber.fiber.down.as)
      (α.hom.app (op y₀) sectionP')
    rw [hcan]
    exact totalStackPresheafBaseChangeMap_obj_section u.left Gsec Fsec α.hom y
  have hα₀ : (α.hom.app (op y₀) sectionP').1 = sectionP'.1 ≫ pbMap := by
    change (α.hom.app (op y₀) sectionP').1 = sectionP'.1 ≫
      (projectiveBundleTestPullbackPoint u.left hY'.1 hY.1
        uF_et F_et huF_et hF_et y₀ θ).val.hom
    exact projectiveBundleNativePullbackSections_isoData_app_val
      Y Y' hY.1 hY'.1 u F hF y₀ sectionP'
  have hbase' : xA = x₀ := hbase
  have hα : (y.base ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj xA) =
      (y.base ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj x₀) :=
    congrArg (fun x => y.base ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj x) hbase'
  have hpq : (fun s : (y.base ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj xA) =>
        s ≫ (projectiveBundleTestπ hY.1 F_et hF_et).app xA = 𝟙 y.base) ≍
      (fun s : (y.base ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj x₀) =>
        s ≫ (projectiveBundleTestπ hY.1 F_et hF_et).app x₀ = 𝟙 y.base) :=
    hbase'.rec (motive := fun (x : Y.X.toSchPseudofunctor.CoGrothendieck) _ =>
      HEq (fun s : (y.base ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj xA) =>
          s ≫ (projectiveBundleTestπ hY.1 F_et hF_et).app xA = 𝟙 y.base)
        (fun s : (x.base ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj x) =>
          s ≫ (projectiveBundleTestπ hY.1 F_et hF_et).app x =
            𝟙 x.base)) HEq.rfl
  have hval : HEq sectionP.1 (α.hom.app (op y₀) sectionP').1 :=
    (Subtype.heq_iff_coe_heq hα hpq).mp hsec_heq
  have hsec_eq := map_heq_transport hbase hval
  exact hsec_eq.trans
    (congrArg (fun s => s ≫
      eqToHom (congrArg (projectiveBundleTestFun hY.1 F_et hF_et).obj hbase.symm)) hα₀)

/-- The underlying map of the test projective-bundle pullback point is the projective-bundle
map of the dual comparison, written with the identity pullback comparison. -/
theorem testPullbackPoint_val_hom_eq_dualMap
    {Y₁ X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Y₁ X)
    (hY₁ : IsDeligneMumford Y₁) (hX : IsDeligneMumford X)
    (G : SheafOfModules.{u + 1} (structureSheaf Y₁.toSchPseudofunctor))
    (F₁ : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    {r : ℕ} (hG : EtaleModuleHasRank G r) (hF₁ : EtaleModuleHasRank F₁ r)
    (y : Y₁.toSchPseudofunctor.CoGrothendieck)
    (θ : projectiveBundleTestModule hY₁ G hG (projectiveBundlePoint y) ≅
      projectiveBundleTestModule hX F₁ hF₁
        (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map p).obj y))) :
    let E' := projectiveBundleTestModule hY₁ G hG (projectiveBundlePoint y)
    let E := projectiveBundleTestModule hX F₁ hF₁
      (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map p).obj y))
    let ε : (FiniteLocallyFreeSheaf.pullback (𝟙 y.base)).obj E ≅ E' :=
      (FiniteLocallyFreeSheaf.pullbackId y.base).app E ≪≫ θ.symm
    let eD : (Scheme.Modules.pullback (𝟙 y.base)).obj (dualQuasicoherent E).obj ≅
        (dualQuasicoherent E').obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y.base) E.dual).symm ≪≫
        (Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 y.base) E ≪≫
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm)
    (projectiveBundleTestPullbackPoint p hY₁ hX G F₁ hG hF₁ y θ).val.hom =
      @Scheme.Modules.projectiveBundleMap.{u} y.base y.base (𝟙 y.base)
        (dualQuasicoherent E).obj (dualQuasicoherent E').obj
        (dualQuasicoherent E).property (dualQuasicoherent E').property
        eD.hom (@IsIso.epi_of_iso _ _ _ _ eD.hom (Iso.isIso_hom eD)) := by
  intro E' E ε eD
  refine (projectiveBundleTestPullbackPoint_val_hom p hY₁ hX G F₁ hG hF₁ y θ).trans ?_
  have hmap : ∀ (a b : (Scheme.Modules.pullback (𝟙 y.base)).obj (dualQuasicoherent E).obj ⟶
        (dualQuasicoherent E').obj) (ha : Epi a) (hb : Epi b), a = b →
      @Scheme.Modules.projectiveBundleMap.{u} y.base y.base (𝟙 y.base)
          (dualQuasicoherent E).obj (dualQuasicoherent E').obj
          (dualQuasicoherent E).property (dualQuasicoherent E').property a ha =
        @Scheme.Modules.projectiveBundleMap.{u} y.base y.base (𝟙 y.base)
          (dualQuasicoherent E).obj (dualQuasicoherent E').obj
          (dualQuasicoherent E).property (dualQuasicoherent E').property b hb := by
    intro a b ha hb h
    subst h
    rfl
  exact hmap _ _ _ _
    (congrArg Iso.hom (schemeTautologicalLineBaseChange_dualIso_id E E' θ)).symm

/-- A section of the source test projective bundle, composed with the pullback point, is a
section of the target test projective bundle. -/
theorem testSection_comp_testPullbackPoint
    {Y₁ X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom Y₁ X)
    (hY₁ : IsDeligneMumford Y₁) (hX : IsDeligneMumford X)
    (G : SheafOfModules.{u + 1} (structureSheaf Y₁.toSchPseudofunctor))
    (F₁ : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    {r : ℕ} (hG : EtaleModuleHasRank G r) (hF₁ : EtaleModuleHasRank F₁ r)
    (y : Y₁.toSchPseudofunctor.CoGrothendieck)
    (θ : projectiveBundleTestModule hY₁ G hG (projectiveBundlePoint y) ≅
      projectiveBundleTestModule hX F₁ hF₁
        (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map p).obj y)))
    (s : {s : y.base ⟶ (projectiveBundleTestFun hY₁ G hG).obj y //
      s ≫ (projectiveBundleTestπ hY₁ G hG).app y = 𝟙 y.base}) :
    (s.1 ≫ (projectiveBundleTestPullbackPoint p hY₁ hX G F₁ hG hF₁ y θ).val.hom) ≫
        Scheme.Modules.projectiveBundleπ ((dualQuasicoherent
          (projectiveBundleTestModule hX F₁ hF₁
            (projectiveBundlePoint ((Pseudofunctor.CoGrothendieck.map p).obj y)))).obj :
          y.base.Modules) = 𝟙 y.base := by
  have h : (projectiveBundleTestPullbackPoint p hY₁ hX G F₁ hG hF₁ y θ).val.hom ≫
      (projectiveBundleTestπ hX F₁ hF₁).app ((Pseudofunctor.CoGrothendieck.map p).obj y) =
      (projectiveBundleTestπ hY₁ G hG).app y :=
    (projectiveBundleTestPullbackPoint p hY₁ hX G F₁ hG hF₁ y θ).property
  exact (Category.assoc s.1 _ _).trans ((congrArg (s.1 ≫ ·) h).trans s.property)

/-- The fibre of the image of a test point under the canonical base-change morphism is the
fibre of the point built from the projected image point and the transported section. -/
theorem canonicalProjBaseChange_image_fiber :
    let uF := stackFiniteLocallyFree_pullback u.left F
    let huF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (uF.pullback x).rank t = ρ :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map u.left).obj x) t
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
    let uF_et := stackFiniteLocallyFree_toEtale uF
    let huF_et := stackFiniteLocallyFree_toEtale_hasRank hY'.1 uF ρ huF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let P' := (stackProjectiveBundleStack Y' hY'.1 uF_et huF_et)
    let Gsec : (Pseudofunctor.CoGrothendieck Y'.toOver.left.toSchPseudofunctor)ᵒᵖ ⥤ Type u :=
      stackProjectiveBundleSections hY'.1 uF_et huF_et
    let Fsec : (Pseudofunctor.CoGrothendieck Y.toOver.left.toSchPseudofunctor)ᵒᵖ ⥤ Type u :=
      stackProjectiveBundleSections hY.1 F_et hF_et
    let α := projectiveBundleNativePullbackSections_isoData Y Y' hY.1 hY'.1 u F hF
    ∀ (L : P'.X ⟶ P.X) (hcan : L = totalStackPresheafBaseChangeMap u.left Gsec Fsec α.hom)
      (y : P'.X.toSchPseudofunctor.CoGrothendieck),
      let y₀ := stackProjTestPoint Y' hY'.1 uF_et huF_et y
      let x₀ := (Pseudofunctor.CoGrothendieck.map u.left).obj y₀
      let E' := projectiveBundleTestModule hY'.1 uF_et huF_et (projectiveBundlePoint y₀)
      let E := projectiveBundleTestModule hY.1 F_et hF_et (projectiveBundlePoint x₀)
      let θ : E' ≅ E :=
        stackProjectiveBundle_testModuleIsoPullbackCompatible Y' hY'.1 uF huF y₀ ≪≫
          (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY.1 F hF x₀).symm
      let pbMap := (projectiveBundleTestPullbackPoint u.left hY'.1 hY.1
        uF_et F_et huF_et hF_et y₀ θ).val.hom
      let s' := y.fiber.fiber.down.as
      ((Pseudofunctor.CoGrothendieck.map L).obj y).fiber =
        (Pseudofunctor.CoGrothendieck.mk y.base
          (Pseudofunctor.CoGrothendieck.mk x₀.fiber (ULift.up (Discrete.mk
            ⟨s'.1 ≫ pbMap, testSection_comp_testPullbackPoint u.left hY'.1 hY.1 uF_et F_et
              huF_et hF_et y₀ θ s'⟩))) :
          P.X.toSchPseudofunctor.CoGrothendieck).fiber := by
  intro uF huF F_et hF_et uF_et huF_et P P' Gsec Fsec α L hcan y y₀ x₀ E' E θ pbMap s'
  let testMap := Pseudofunctor.CoGrothendieck.map L
  let projF := totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} Fsec)
  let hproj : L ≫ (stackProjectiveBundleProj Y hY.1 F_et hF_et).left =
      (stackProjectiveBundleProj Y' hY'.1 uF_et huF_et).left ≫ u.left := by
    rw [hcan]
    exact totalStackPresheafBaseChangeMap_proj u.left Gsec Fsec α.hom
  let hbase := canonicalProjBaseChange_testPoint_eq Y hY Y' hY' u F hF L hproj y
  let xA := (Pseudofunctor.CoGrothendieck.map projF).obj (testMap.obj y)
  let sectionP := (testMap.obj y).fiber.fiber.down.as
  let sA' : {s : y.base ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj x₀ //
      s ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : y₀.base.Modules) =
        𝟙 y.base} :=
    ⟨s'.1 ≫ pbMap, testSection_comp_testPullbackPoint u.left hY'.1 hY.1 uF_et F_et
      huF_et hF_et y₀ θ s'⟩
  let yA' : P.X.toSchPseudofunctor.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.mk y.base
      (Pseudofunctor.CoGrothendieck.mk x₀.fiber (ULift.up (Discrete.mk sA')))
  show (testMap.obj y).fiber = yA'.fiber
  apply Pseudofunctor.CoGrothendieck.ext
  · show xA.fiber = x₀.fiber
    exact eq_of_heq ((show xA = x₀ from hbase).rec
      (motive := fun (x : Y.X.toSchPseudofunctor.CoGrothendieck) _ => HEq xA.fiber x.fiber)
      HEq.rfl)
  · have hsec : sectionP.1 =
        (s'.1 ≫ pbMap) ≫ eqToHom (congrArg (projectiveBundleTestFun hY.1 F_et hF_et).obj
          (canonicalProjBaseChange_testPoint_eq Y hY Y' hY' u F hF L hproj y).symm) :=
      canonicalProjBaseChange_section_eq Y hY Y' hY' u F hF L hcan y
    have hval : HEq sectionP.1 sA'.1 := by
      rw [hsec]
      exact CategoryTheory.comp_eqToHom_heq _ _
    have hbase' : xA = x₀ := hbase
    have hα : (y.base ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj xA) =
        (y.base ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj x₀) :=
      congrArg (fun x => y.base ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj x) hbase'
    have hpq : (fun s : (y.base ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj xA) =>
          s ≫ (projectiveBundleTestπ hY.1 F_et hF_et).app xA = 𝟙 y.base) ≍
        (fun s : (y.base ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj x₀) =>
          s ≫ (projectiveBundleTestπ hY.1 F_et hF_et).app x₀ = 𝟙 y.base) :=
      hbase'.rec (motive := fun (x : Y.X.toSchPseudofunctor.CoGrothendieck) _ =>
        HEq (fun s : (y.base ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj xA) =>
            s ≫ (projectiveBundleTestπ hY.1 F_et hF_et).app xA = 𝟙 y.base)
          (fun s : (x.base ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj x) =>
            s ≫ (projectiveBundleTestπ hY.1 F_et hF_et).app x =
              𝟙 x.base)) HEq.rfl
    have hs_heq : HEq sectionP sA' := (Subtype.heq_iff_coe_heq hα hpq).mpr hval
    exact HEq.rec (motive := fun {γ : Type u} (t : γ) _ =>
      HEq (ULift.up (Discrete.mk sectionP)) (ULift.up (Discrete.mk t))) HEq.rfl hs_heq

/-- The tautological line object at the image of a test point under the canonical
base-change morphism is the pullback of the tautological line along the transported section. -/
theorem canonicalProjBaseChange_lineObj_eq :
    let uF := stackFiniteLocallyFree_pullback u.left F
    let huF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (uF.pullback x).rank t = ρ :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map u.left).obj x) t
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
    let uF_et := stackFiniteLocallyFree_toEtale uF
    let huF_et := stackFiniteLocallyFree_toEtale_hasRank hY'.1 uF ρ huF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let P' := (stackProjectiveBundleStack Y' hY'.1 uF_et huF_et)
    let Gsec : (Pseudofunctor.CoGrothendieck Y'.toOver.left.toSchPseudofunctor)ᵒᵖ ⥤ Type u :=
      stackProjectiveBundleSections hY'.1 uF_et huF_et
    let Fsec : (Pseudofunctor.CoGrothendieck Y.toOver.left.toSchPseudofunctor)ᵒᵖ ⥤ Type u :=
      stackProjectiveBundleSections hY.1 F_et hF_et
    let α := projectiveBundleNativePullbackSections_isoData Y Y' hY.1 hY'.1 u F hF
    ∀ (L : P'.X ⟶ P.X) (hcan : L = totalStackPresheafBaseChangeMap u.left Gsec Fsec α.hom)
      (y : P'.X.toSchPseudofunctor.CoGrothendieck),
      let y₀ := stackProjTestPoint Y' hY'.1 uF_et huF_et y
      let x₀ := (Pseudofunctor.CoGrothendieck.map u.left).obj y₀
      let E' := projectiveBundleTestModule hY'.1 uF_et huF_et (projectiveBundlePoint y₀)
      let E := projectiveBundleTestModule hY.1 F_et hF_et (projectiveBundlePoint x₀)
      let θ : E' ≅ E :=
        stackProjectiveBundle_testModuleIsoPullbackCompatible Y' hY'.1 uF huF y₀ ≪≫
          (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY.1 F hF x₀).symm
      let pbMap := (projectiveBundleTestPullbackPoint u.left hY'.1 hY.1
        uF_et F_et huF_et hF_et y₀ θ).val.hom
      let s' := y.fiber.fiber.down.as
      tautologicalLineObj Y hY.1 F_et hF_et ((Pseudofunctor.CoGrothendieck.map L).obj y) =
        (FiniteLocallyFreeSheaf.pullback (s'.1 ≫ pbMap)).obj
          ((InvertibleSheaf.toFiniteLocallyFree _).obj
            (schemeTautologicalLine (dualQuasicoherent E))) := by
  intro uF huF F_et hF_et uF_et huF_et P P' Gsec Fsec α L hcan y y₀ x₀ E' E θ pbMap s'
  let testMap := Pseudofunctor.CoGrothendieck.map L
  let LE := (InvertibleSheaf.toFiniteLocallyFree _).obj
    (schemeTautologicalLine (dualQuasicoherent E))
  let sA' : {s : y.base ⟶ (projectiveBundleTestFun hY.1 F_et hF_et).obj x₀ //
      s ≫ Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : y₀.base.Modules) =
        𝟙 y.base} :=
    ⟨s'.1 ≫ pbMap, testSection_comp_testPullbackPoint u.left hY'.1 hY.1 uF_et F_et
      huF_et hF_et y₀ θ s'⟩
  let yA' : P.X.toSchPseudofunctor.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.mk y.base
      (Pseudofunctor.CoGrothendieck.mk x₀.fiber (ULift.up (Discrete.mk sA')))
  have hfiber : (testMap.obj y).fiber = yA'.fiber :=
    canonicalProjBaseChange_image_fiber Y hY Y' hY' u F hF L hcan y
  show tautologicalLineObj Y hY.1 F_et hF_et (testMap.obj y) =
    (FiniteLocallyFreeSheaf.pullback (s'.1 ≫ pbMap)).obj LE
  have hCongrLine {a b : P.X.toSchPseudofunctor.obj ⟨op y.base⟩} (hab : a = b) :
      tautologicalLineObj Y hY.1 F_et hF_et ⟨y.base, a⟩ =
        tautologicalLineObj Y hY.1 F_et hF_et ⟨y.base, b⟩ := by
    cases hab
    rfl
  have htestPoint_yA' : stackProjTestPoint Y hY.1 F_et hF_et yA' = x₀ := rfl
  have htestSection_yA' : stackProjTestSection Y hY.1 F_et hF_et yA' = sA' := rfl
  have hline : tautologicalLineObj Y hY.1 F_et hF_et (testMap.obj y) =
      (FiniteLocallyFreeSheaf.pullback (s'.1 ≫ pbMap)).obj LE := by
    have step : tautologicalLineObj Y hY.1 F_et hF_et yA' =
        (FiniteLocallyFreeSheaf.pullback (s'.1 ≫ pbMap)).obj LE := by
      show (FiniteLocallyFreeSheaf.pullback
            (stackProjTestSection Y hY.1 F_et hF_et yA').1).obj
          ((InvertibleSheaf.toFiniteLocallyFree _).obj
            (schemeTautologicalLine (dualQuasicoherent
              (projectiveBundleTestModule hY.1 F_et hF_et
                (projectiveBundlePoint (stackProjTestPoint Y hY.1 F_et hF_et yA')))))) =
        (FiniteLocallyFreeSheaf.pullback (s'.1 ≫ pbMap)).obj LE
      have hSigma : (Sigma.mk (stackProjTestPoint Y hY.1 F_et hF_et yA')
            (stackProjTestSection Y hY.1 F_et hF_et yA') :
          Σ x : Y.X.toSchPseudofunctor.CoGrothendieck,
            (stackProjectiveBundleSections hY.1 F_et hF_et).obj (op x)) =
        Sigma.mk x₀ sA' :=
        Sigma.ext_iff.mpr ⟨htestPoint_yA', heq_of_eq htestSection_yA'⟩
      exact eq_of_heq (hSigma.rec (motive := fun
          (p : Σ x : Y.X.toSchPseudofunctor.CoGrothendieck,
            (stackProjectiveBundleSections hY.1 F_et hF_et).obj (op x)) _ =>
        HEq ((FiniteLocallyFreeSheaf.pullback p.2.1).obj
          ((InvertibleSheaf.toFiniteLocallyFree _).obj
            (schemeTautologicalLine (dualQuasicoherent
              (projectiveBundleTestModule hY.1 F_et hF_et (projectiveBundlePoint p.1))))))
          ((FiniteLocallyFreeSheaf.pullback (s'.1 ≫ pbMap)).obj LE)) HEq.rfl)
    exact (hCongrLine hfiber).trans step
  exact hline

/-- The pointwise identification of tautological line objects at a test point of
`P(u^*F)` and its image under the canonical projective-bundle base-change morphism `L`:
both are pullbacks of the scheme tautological line along corresponding sections, identified
by the scheme tautological line base-change isomorphism over the identity. -/
@[blueprint "canonicalProjBaseChange_tautLineObjIso"]
noncomputable def canonicalProjBaseChange_tautLineObjIso :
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
      tautologicalLineObj Y hY.1 F_et hF_et ((Pseudofunctor.CoGrothendieck.map L).obj y) ≅
        tautologicalLineObj Y' hY'.1 uF_et huF_et y := by
  intro uF huF F_et hF_et uF_et huF_et P p P' p' Gsec Fsec α L hcan y
  let y₀ := stackProjTestPoint Y' hY'.1 uF_et huF_et y
  let x₀ := (Pseudofunctor.CoGrothendieck.map u.left).obj y₀
  let E' := projectiveBundleTestModule hY'.1 uF_et huF_et (projectiveBundlePoint y₀)
  let E := projectiveBundleTestModule hY.1 F_et hF_et (projectiveBundlePoint x₀)
  let θ : E' ≅ E :=
    stackProjectiveBundle_testModuleIsoPullbackCompatible Y' hY'.1 uF huF y₀ ≪≫
      (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY.1 F hF x₀).symm
  let ε : (FiniteLocallyFreeSheaf.pullback (𝟙 y₀.base)).obj E ≅ E' :=
    (FiniteLocallyFreeSheaf.pullbackId y₀.base).app E ≪≫ θ.symm
  let eD : (Scheme.Modules.pullback (𝟙 y₀.base)).obj (dualQuasicoherent E).obj ≅
      (dualQuasicoherent E').obj :=
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y₀.base) E.dual).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree y₀.base).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 y₀.base) E ≪≫
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm)
  let pbMap := (projectiveBundleTestPullbackPoint u.left hY'.1 hY.1
    uF_et F_et huF_et hF_et y₀ θ).val.hom
  let s' := y.fiber.fiber.down.as
  exact eqToIso (canonicalProjBaseChange_lineObj_eq Y hY Y' hY' u F hF L hcan y) ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp s'.1 pbMap).symm.app
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E))) ≪≫
      (FiniteLocallyFreeSheaf.pullback s'.1).mapIso
        (finiteLocallyFreePullbackCongr
            (testPullbackPoint_val_hom_eq_dualMap u.left hY'.1 hY.1 uF_et F_et huF_et hF_et y₀ θ)
            ((InvertibleSheaf.toFiniteLocallyFree _).obj
              (schemeTautologicalLine (dualQuasicoherent E))) ≪≫
          schemeTautologicalLineBaseChange (𝟙 y₀.base)
            (dualQuasicoherent E) (dualQuasicoherent E') eD)

/-- The pointwise identification of tautological line objects, written out. -/
theorem canonicalProjBaseChange_tautLineObjIso_eq :
    let uF := stackFiniteLocallyFree_pullback u.left F
    let huF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (uF.pullback x).rank t = ρ :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map u.left).obj x) t
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
    let uF_et := stackFiniteLocallyFree_toEtale uF
    let huF_et := stackFiniteLocallyFree_toEtale_hasRank hY'.1 uF ρ huF
    let P := (stackProjectiveBundleStack Y hY.1 F_et hF_et)
    let P' := (stackProjectiveBundleStack Y' hY'.1 uF_et huF_et)
    let Gsec : (Pseudofunctor.CoGrothendieck Y'.toOver.left.toSchPseudofunctor)ᵒᵖ ⥤ Type u :=
      stackProjectiveBundleSections hY'.1 uF_et huF_et
    let Fsec : (Pseudofunctor.CoGrothendieck Y.toOver.left.toSchPseudofunctor)ᵒᵖ ⥤ Type u :=
      stackProjectiveBundleSections hY.1 F_et hF_et
    let α := projectiveBundleNativePullbackSections_isoData Y Y' hY.1 hY'.1 u F hF
    ∀ (L : P'.X ⟶ P.X) (hcan : L = totalStackPresheafBaseChangeMap u.left Gsec Fsec α.hom)
      (y : P'.X.toSchPseudofunctor.CoGrothendieck),
      let y₀ := stackProjTestPoint Y' hY'.1 uF_et huF_et y
      let x₀ := (Pseudofunctor.CoGrothendieck.map u.left).obj y₀
      let E' := projectiveBundleTestModule hY'.1 uF_et huF_et (projectiveBundlePoint y₀)
      let E := projectiveBundleTestModule hY.1 F_et hF_et (projectiveBundlePoint x₀)
      let θ : E' ≅ E :=
        stackProjectiveBundle_testModuleIsoPullbackCompatible Y' hY'.1 uF huF y₀ ≪≫
          (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY.1 F hF x₀).symm
      let pbMap := (projectiveBundleTestPullbackPoint u.left hY'.1 hY.1
        uF_et F_et huF_et hF_et y₀ θ).val.hom
      let s' := y.fiber.fiber.down.as
      let ε : (FiniteLocallyFreeSheaf.pullback (𝟙 y₀.base)).obj E ≅ E' :=
        (FiniteLocallyFreeSheaf.pullbackId y₀.base).app E ≪≫ θ.symm
      let eD : (Scheme.Modules.pullback (𝟙 y₀.base)).obj (dualQuasicoherent E).obj ≅
          (dualQuasicoherent E').obj :=
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y₀.base) E.dual).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree y₀.base).ι.mapIso
            (FiniteLocallyFreeSheaf.pullbackDualIso (𝟙 y₀.base) E ≪≫
              (FiniteLocallyFreeSheaf.dualFunctor.mapIso ε.op).symm)
      canonicalProjBaseChange_tautLineObjIso Y hY Y' hY' u F hF L hcan y =
        (eqToIso (canonicalProjBaseChange_lineObj_eq Y hY Y' hY' u F hF L hcan y) ≪≫
      (FiniteLocallyFreeSheaf.pullbackComp s'.1 pbMap).symm.app
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E))) ≪≫
      (FiniteLocallyFreeSheaf.pullback s'.1).mapIso
        (finiteLocallyFreePullbackCongr
            (testPullbackPoint_val_hom_eq_dualMap u.left hY'.1 hY.1 uF_et F_et huF_et hF_et y₀ θ)
            ((InvertibleSheaf.toFiniteLocallyFree _).obj
              (schemeTautologicalLine (dualQuasicoherent E))) ≪≫
          schemeTautologicalLineBaseChange (𝟙 y₀.base)
            (dualQuasicoherent E) (dualQuasicoherent E') eD)) := by
  intro uF huF F_et hF_et uF_et huF_et P P' Gsec Fsec α L hcan y y₀ x₀ E' E θ pbMap s' ε eD
  rfl

end HodgeAtoms.Stack
