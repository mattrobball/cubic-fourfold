module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarMap
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas.elim.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators.projections.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Limits
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped MonObj CartesianMonoidalCategory
variable {U B : Scheme.{0}} (ground : U ⟶ B) {M G : QuasicoherentSheaf U}
    (d : M ⟶ G) (hG : Scheme.Modules.isFiniteLocallyFree U G.obj)

private theorem comp_conormalZeroPoint {U : Scheme.{0}} (N : QuasicoherentSheaf U)
    {T' T : Over U} (g : T' ⟶ T) :
    g ≫ conormalZeroPoint N T = conormalZeroPoint N T' := by
  rw [← conormalScalePoint_zero N T (conormalZeroPoint N T),
    ← conormalScalePoint_restrict N g 0 (conormalZeroPoint N T),
    map_zero, conormalScalePoint_zero]

set_option backward.isDefEq.respectTransparency false in
private theorem conormalZeroPoint_smul {U : Scheme.{0}} (G : QuasicoherentSheaf U)
    {E : Over U}
    [letI := conormalTranslationGrpObjAdapter G; ModObj ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X E]
    {W : Over U} (e : W ⟶ E) :
    letI := conormalTranslationGrpObjAdapter G
    CartesianMonoidalCategory.lift (conormalZeroPoint G W) e ≫
      γ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X, E] = e := by
  let _ := conormalTranslationGrpObjAdapter G
  let grp := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X
  have hzero : conormalZeroPoint G W = CartesianMonoidalCategory.toUnit W ≫ η[grp] := by
    apply (relativeSpecSymmetricAlgebraPullbackHomAddEquiv G W).injective
    have h1 : relativeSpecSymmetricAlgebraPullbackHomAddEquiv G W (conormalZeroPoint G W) = 0 := by
      rw [relativeSpecSymmetricAlgebraPullbackHomAddEquiv_apply,
        ← conormalScalePoint_zero G W (conormalZeroPoint G W),
        conormalScalePoint_pullbackHomEquiv, Scheme.Modules.globalSectionsSmul_zero,
        Limits.comp_zero]
    have h2 : relativeSpecSymmetricAlgebraPullbackHomAddEquiv G W
        (CartesianMonoidalCategory.toUnit W ≫ η[grp]) = 0 := by
      change relativeSpecSymmetricAlgebraPullbackHomAddEquiv G W
        (CartesianMonoidalCategory.toUnit W ≫ AddMonObj.zero) = 0
      rw [← Hom.zero_def, map_zero]
    exact h1.trans h2.symm
  rw [hzero]
  have hlift : CartesianMonoidalCategory.lift (CartesianMonoidalCategory.toUnit W ≫ η[grp]) e =
      CartesianMonoidalCategory.lift (CartesianMonoidalCategory.toUnit W) e ≫
        MonoidalCategory.whiskerRight η[grp] E := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hlift, Category.assoc, ModObj.one_smul_self, CartesianMonoidalCategory.lift_leftUnitor_hom]

set_option backward.isDefEq.respectTransparency false in
private theorem quotientSlice_pullbackSection {U : Scheme.{0}} {A C : Over U}
    [GrpObj A] [ModObj A C] {x y : (quotientSlice A C).CoGrothendieck}
    (m : x ⟶ y) (s : y.base ⟶ y.fiber.E) (hs : s ≫ y.fiber.π = 𝟙 y.base) :
    ∃ t : x.base ⟶ x.fiber.E,
      t ≫ x.fiber.π = 𝟙 x.base ∧
      t ≫ normalQuotientCarrierMap m = m.base ≫ s ∧
      ∀ {T : Over U} (α β : T ⟶ x.fiber.E),
        α ≫ x.fiber.π = β ≫ x.fiber.π →
        α ≫ normalQuotientCarrierMap m = β ≫ normalQuotientCarrierMap m →
        α = β := by
  let u : x.fiber ⟶ QuotientStack.pullbackObj m.base y.fiber := m.fiber
  let t : x.base ⟶ x.fiber.E :=
    pullback.lift (m.base ≫ s) (𝟙 x.base)
      (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]) ≫
      inv u.u
  refine ⟨t, ?_, ?_, ?_⟩
  · dsimp only [t]
    rw [Category.assoc, ← u.overT, IsIso.inv_hom_id_assoc]
    exact pullback.lift_snd _ _ _
  · dsimp only [t]
    change (pullback.lift (m.base ≫ s) (𝟙 x.base) _ ≫ inv u.u) ≫
      (u.u ≫ pullback.fst y.fiber.π m.base) = m.base ≫ s
    rw [Category.assoc, IsIso.inv_hom_id_assoc]
    exact pullback.lift_fst _ _ _
  · intro T α β hπ hk
    apply (cancel_mono u.u).mp
    apply pullback.hom_ext
    · exact (Category.assoc α u.u _).trans (hk.trans (Category.assoc β u.u _).symm)
    · change (α ≫ u.u) ≫ (QuotientStack.pullbackObj m.base y.fiber).π =
        (β ≫ u.u) ≫ (QuotientStack.pullbackObj m.base y.fiber).π
      rw [Category.assoc, Category.assoc, u.overT]
      exact hπ

set_option backward.isDefEq.respectTransparency false in
private theorem schemeStack_zero_retract {U V : Scheme.{0}} {Z : StackInGroupoids.{0}}
    (π : Z.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (zero : U ⟶ V) (proj : V ⟶ U) (hw : zero ≫ proj = 𝟙 U)
    (atlas : (schemeStack V).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (φ : Z.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hφ : φ ≫ π = π)
    (hOver : (atlas ≫ φ) ≫ π ≅ HodgeAtoms.schemeStackMap proj) :
    ∃ (z : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      (_ : z ≫ π ≅ 𝟙 (schemeStack U).toSchPseudofunctor),
      (∀ (T : Scheme.{0}) (a : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
        ((π.app ⟨op T⟩).toFunctor.obj ((z.app ⟨op T⟩).toFunctor.obj a)).down.as = a.down.as) ∧
      ((Pseudofunctor.CoGrothendieck.map z).obj ⟨U, ⟨⟨𝟙 U⟩⟩⟩ : Z.toSchPseudofunctor.CoGrothendieck) =
        ⟨U, (atlas.app ⟨op U⟩).toFunctor.obj ⟨⟨zero⟩⟩⟩ := by
  let sZero : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap zero
  let eAtlas : atlas ≫ π ≅ HodgeAtoms.schemeStackMap proj :=
    eqToIso (congrArg (atlas ≫ ·) hφ.symm) ≪≫
      (Pseudofunctor.StrongTrans.associator atlas φ π).symm ≪≫ hOver
  let hz : (sZero ≫ atlas) ≫ π ≅ 𝟙 (schemeStack U).toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.associator sZero atlas π ≪≫
      Bicategory.whiskerLeftIso sZero eAtlas ≪≫
      (Pseudofunctor.ofPresheafMapComp (yoneda.map zero) (yoneda.map proj)).symm ≪≫
      eqToIso (by
        rw [← yoneda.map_comp, hw]
        exact congrArg Pseudofunctor.ofPresheafMap (yoneda.map_id U)) ≪≫
      Pseudofunctor.ofPresheafMapId (yoneda.obj U)
  refine ⟨sZero ≫ atlas, hz, fun T a => ?_, ?_⟩
  · have hm := (hz.hom.as.app ⟨op T⟩).toNatTrans.app a
    exact Pseudofunctor.ofPresheaf.eq_of_hom (X := op T) hm
  · have hpt : (sZero.app ⟨op U⟩).toFunctor.obj
        (show (schemeStack U).toSchPseudofunctor.obj ⟨op U⟩ from ⟨⟨𝟙 U⟩⟩) =
        (show (schemeStack V).toSchPseudofunctor.obj ⟨op U⟩ from ⟨⟨zero⟩⟩) :=
      ULift.ext (Discrete.ext (Category.id_comp zero))
    exact congrArg (fun p => (⟨U, (atlas.app ⟨op U⟩).toFunctor.obj p⟩ :
      Z.toSchPseudofunctor.CoGrothendieck)) hpt

set_option backward.isDefEq.respectTransparency false in
private theorem coGrothendieck_retract_cone {U : Scheme.{0}} {Z : StackInGroupoids.{0}}
    (π : Z.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
    (z : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hπz : ∀ (T : Scheme.{0}) (a : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
      ((π.app ⟨op T⟩).toFunctor.obj ((z.app ⟨op T⟩).toFunctor.obj a)).down.as = a.down.as) :
    let F := Pseudofunctor.CoGrothendieck.map (π ≫ z)
    let u₀ : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U, ⟨⟨𝟙 U⟩⟩⟩
    let z₀ : Z.toSchPseudofunctor.CoGrothendieck := (Pseudofunctor.CoGrothendieck.map z).obj u₀
    (∀ x, ((π.app ⟨op (F.obj x).base⟩).toFunctor.obj (F.obj x).fiber).down.as =
      ((π.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as) ∧
    ∃ k : ∀ x, F.obj x ⟶ z₀,
      (∀ {x y} (f : x ⟶ y), F.map f ≫ k y = k x) ∧
      ∀ (C : Z.toSchPseudofunctor.CoGrothendieck → Type 0)
        (pull : ∀ w, (w ⟶ z₀) → C w),
      ∃ t : ∀ w, C ((Pseudofunctor.CoGrothendieck.map z).obj w),
        ∀ x, pull (F.obj x) (k x) = t ((Pseudofunctor.CoGrothendieck.map π).obj x) := by
  intro F u₀ z₀
  obtain ⟨term⟩ := nonempty_isTerminal_schemeStack_id U
  refine ⟨fun x => hπz x.base ((π.app ⟨op x.base⟩).toFunctor.obj x.fiber),
    fun x => (Pseudofunctor.CoGrothendieck.map z).map
      (term.from ((Pseudofunctor.CoGrothendieck.map π).obj x)), ?_,
    fun C pull => ⟨fun w => pull _ ((Pseudofunctor.CoGrothendieck.map z).map (term.from w)), fun _ => rfl⟩⟩
  intro x y f
  rw [coGrothendieckMap_comp_map π z f, ← (Pseudofunctor.CoGrothendieck.map z).map_comp]
  congr 1
  exact term.hom_ext _ _

private theorem sliceToBase_base_hom {U : Scheme.{0}}
    (F : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    {T : Scheme.{0}}
    (a : (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.totalProj F).Fiber T) :
    eqToHom a.2 ≫ (((sliceToBase F).app ⟨op T⟩).toFunctor.obj a).down.as = a.1.base.hom := by
  rcases a with ⟨A, rfl⟩
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
def conormalZeroCompatible
    (z : (schemeStack U).toSchPseudofunctor ⟶ (conormalTranslationQuotient d).X.toSchPseudofunctor) :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    let Q := conormalQuotientTotal d
    let π := (conormalTranslationQuotient d).toBase
    let F := Pseudofunctor.CoGrothendieck.map (π ≫ z)
    (∀ x, (Q.obj x).fiber.E ⟶ (Q.obj (F.obj x)).fiber.E) → Prop := by
  intro Q π F v
  let _ := conormalTranslationGrpObjAdapter G
  let _ := conormalTranslationAction d
  exact ∃ t : ∀ w, (Q.obj ((Pseudofunctor.CoGrothendieck.map z).obj w)).base ⟶
      (Q.obj ((Pseudofunctor.CoGrothendieck.map z).obj w)).fiber.E,
    ∀ x, ∃ a : (Q.obj x).base ⟶ (Q.obj (F.obj x)).base,
      a.left = eqToHom (x.fiber.2.trans (F.obj x).fiber.2.symm) ∧
      v x = (Q.obj x).fiber.π ≫ a ≫ t ((Pseudofunctor.CoGrothendieck.map π).obj x)

set_option backward.isDefEq.respectTransparency false in
private theorem conormalScalarZero_build
    (z : (schemeStack U).toSchPseudofunctor ⟶ (conormalTranslationQuotient d).X.toSchPseudofunctor) :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X
    let π := (conormalTranslationQuotient d).toBase
    let z₀ : Z.toSchPseudofunctor.CoGrothendieck :=
      (Pseudofunctor.CoGrothendieck.map z).obj ⟨U, ⟨⟨𝟙 U⟩⟩⟩
    (∀ (T : Scheme.{0}) (a : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
      ((π.app ⟨op T⟩).toFunctor.obj ((z.app ⟨op T⟩).toFunctor.obj a)).down.as = a.down.as) →
    ∀ (s₀ : (Q.obj z₀).base ⟶ (Q.obj z₀).fiber.E),
      s₀ ≫ (Q.obj z₀).fiber.π = 𝟙 (Q.obj z₀).base →
      s₀ ≫ (Q.obj z₀).fiber.eps = conormalZeroPoint M (Q.obj z₀).base →
    let F := Pseudofunctor.CoGrothendieck.map (π ≫ z)
    ∃ v : ∀ x, (Q.obj x).fiber.E ⟶ (Q.obj (F.obj x)).fiber.E,
      (∀ x, conormalScalarMap d x (F.obj x) (𝟙 x.base) 0 (v x)) ∧ conormalZeroCompatible d z v ∧
      ∀ {x y} (f : x ⟶ y), normalQuotientCarrierMap (Q.map f) ≫ v y =
        v x ≫ normalQuotientCarrierMap (Q.map (F.map f)) := by
  intro Q Z π z₀ hπz s₀ hs₀π hs₀eps F
  let _ := conormalTranslationGrpObjAdapter G
  let _ := conormalTranslationAction d
  let cone := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X
  let grp := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X
  obtain ⟨hπF, k, hk, heq⟩ := coGrothendieck_retract_cone π z hπz

  have a_hom (x : Z.toSchPseudofunctor.CoGrothendieck) :
      eqToHom (x.fiber.2.trans (F.obj x).fiber.2.symm) ≫ (Q.obj (F.obj x)).base.hom =
        (Q.obj x).base.hom := by
    have h1 : eqToHom (F.obj x).fiber.2 ≫
        (((π.app ⟨op (F.obj x).base⟩).toFunctor.obj (F.obj x).fiber).down.as) =
        (Q.obj (F.obj x)).base.hom :=
      sliceToBase_base_hom (quotientSlice grp cone) (F.obj x).fiber
    have h2 : eqToHom x.fiber.2 ≫
        (((π.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as) =
        (Q.obj x).base.hom :=
      sliceToBase_base_hom (quotientSlice grp cone) x.fiber
    rw [← h1, hπF x, ← Category.assoc, eqToHom_trans, h2]
  let a (x : Z.toSchPseudofunctor.CoGrothendieck) : (Q.obj x).base ⟶ (Q.obj (F.obj x)).base :=
    Over.homMk (eqToHom (x.fiber.2.trans (F.obj x).fiber.2.symm)) (a_hom x)
  have ht_ex := fun (w : Z.toSchPseudofunctor.CoGrothendieck) (j : w ⟶ z₀) =>
    quotientSlice_pullbackSection (Q.map j) s₀ hs₀π
  choose t₀ htπ₀ htk₀ carrier_ext₀ using ht_ex
  let t := fun x => t₀ (F.obj x) (k x)
  have htπ := fun x => htπ₀ (F.obj x) (k x)
  have htk := fun x => htk₀ (F.obj x) (k x)
  have hteps (x : Z.toSchPseudofunctor.CoGrothendieck) :
      t x ≫ (Q.obj (F.obj x)).fiber.eps = conormalZeroPoint M (Q.obj (F.obj x)).base := by
    rw [← (normalQuotientCarrierMap_laws (Q.map (k x))).2, ← Category.assoc, htk x,
      Category.assoc, hs₀eps]
    exact comp_conormalZeroPoint M (Q.map (k x)).base
  let v (x : Z.toSchPseudofunctor.CoGrothendieck) :
      (Q.obj x).fiber.E ⟶ (Q.obj (F.obj x)).fiber.E :=
    (Q.obj x).fiber.π ≫ a x ≫ t x
  refine ⟨v, ?_, ?_, ?_⟩
  · intro x
    rw [conormalScalarMap_iff]
    refine ⟨⟨a x, ?_, ?_⟩, ?_⟩
    · simp only [a, Over.homMk_left, eqToHom_trans, eqToHom_refl]
    · dsimp only [v]
      rw [Category.assoc, Category.assoc, htπ x, Category.comp_id]
    · intro W w e s
      have hs : s = 0 := map_zero _
      rw [hs, conormalScalePoint_zero, conormalScalePoint_zero]
      constructor
      · dsimp only [v]
        rw [Category.assoc (Q.obj x).fiber.π, Category.assoc (a x), hteps x,
          ← Category.assoc, ← Category.assoc]
        exact comp_conormalZeroPoint M _
      · rw [conormalZeroPoint_smul G (e ≫ v x)]
        dsimp only [v]
        rw [Category.assoc, ← Category.assoc γ[grp, (Q.obj x).fiber.E],
          (Q.obj x).fiber.isTorsor.actOver, Category.assoc,
          ← Category.assoc (CartesianMonoidalCategory.lift w e),
          CartesianMonoidalCategory.lift_snd]
  · unfold conormalZeroCompatible
    obtain ⟨t', ht'⟩ := heq (fun w => (Q.obj w).base ⟶ (Q.obj w).fiber.E) t₀
    refine ⟨t', fun x => ⟨a x, rfl, ?_⟩⟩
    exact congrArg (fun j => (Q.obj x).fiber.π ≫ a x ≫ j) (ht' x)
  · intro x y f
    have ha_nat : (Q.map f).base ≫ a y = a x ≫ (Q.map (F.map f)).base := by
      apply Over.OverMorphism.ext
      apply (cancel_epi (eqToHom x.fiber.2.symm)).mp
      apply (cancel_mono (eqToHom (F.obj y).fiber.2)).mp
      have h1 : eqToHom x.fiber.2.symm ≫ (Q.map f).base.left ≫ eqToHom y.fiber.2 = f.base :=
        HodgeAtoms.sliceExtensionTotalComparison_map_base_left _ f
      have h2 : eqToHom (F.obj x).fiber.2.symm ≫ (Q.map (F.map f)).base.left ≫
          eqToHom (F.obj y).fiber.2 = f.base :=
        HodgeAtoms.sliceExtensionTotalComparison_map_base_left _ (F.map f)
      simp only [Over.comp_left, a, Over.homMk_left, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
      exact h1.trans h2.symm
    apply carrier_ext₀ (F.obj y) (k y)
    · have hvy : v y ≫ (Q.obj (F.obj y)).fiber.π = (Q.obj y).fiber.π ≫ a y := by
        dsimp only [v]
        rw [Category.assoc, Category.assoc, htπ y, Category.comp_id]
      have hvx : v x ≫ (Q.obj (F.obj x)).fiber.π = (Q.obj x).fiber.π ≫ a x := by
        dsimp only [v]
        rw [Category.assoc, Category.assoc, htπ x, Category.comp_id]
      rw [Category.assoc (normalQuotientCarrierMap (Q.map f)), hvy,
        ← Category.assoc (normalQuotientCarrierMap (Q.map f)),
        (normalQuotientCarrierMap_laws (Q.map f)).1,
        Category.assoc (v x), (normalQuotientCarrierMap_laws (Q.map (F.map f))).1,
        ← Category.assoc (v x), hvx, Category.assoc, Category.assoc, ha_nat]
    · have hk_comp : normalQuotientCarrierMap (Q.map (F.map f)) ≫
          normalQuotientCarrierMap (Q.map (k y)) = normalQuotientCarrierMap (Q.map (k x)) := by
        rw [← normalQuotientCarrierMap_comp, ← Q.map_comp, hk f]
      have hkb_comp : (Q.map (F.map f)).base ≫ (Q.map (k y)).base = (Q.map (k x)).base := by
        have h := congrArg Pseudofunctor.CoGrothendieck.Hom.base (Q.map_comp (F.map f) (k y))
        rw [hk f] at h
        exact h.symm
      rw [Category.assoc (v x), hk_comp, Category.assoc (normalQuotientCarrierMap (Q.map f))]
      dsimp only [v]
      rw [Category.assoc (Q.obj y).fiber.π, Category.assoc (a y), htk y,
        ← Category.assoc (normalQuotientCarrierMap (Q.map f)),
        (normalQuotientCarrierMap_laws (Q.map f)).1,
        Category.assoc (Q.obj x).fiber.π, ← Category.assoc (Q.map f).base, ha_nat,
        Category.assoc (a x), ← Category.assoc (Q.map (F.map f)).base, hkb_comp,
        Category.assoc (Q.obj x).fiber.π, Category.assoc (a x), htk x]

set_option backward.isDefEq.respectTransparency false in
include hG in
theorem conormalScalarZero :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X
    let π := (conormalTranslationQuotient d).toBase
    ∃ (z : (schemeStack U).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      (_ : z ≫ π ≅ 𝟙 (schemeStack U).toSchPseudofunctor),
    let F := Pseudofunctor.CoGrothendieck.map (π ≫ z)
    ∃ v : ∀ x, (Q.obj x).fiber.E ⟶ (Q.obj (F.obj x)).fiber.E,
      (∀ x, conormalScalarMap d x (F.obj x) (𝟙 x.base) 0 (v x)) ∧ conormalZeroCompatible d z v ∧
      ∀ {x y} (f : x ⟶ y), normalQuotientCarrierMap (Q.map f) ≫ v y =
        v x ≫ normalQuotientCarrierMap (Q.map (F.map f)) := by
  intro Q Z π
  let _ := conormalTranslationGrpObjAdapter G
  let _ := conormalTranslationAction d
  let cone := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X
  obtain ⟨atlas, atlasSection, hatlas, -, -, -, hsec⟩ := conormalTranslationQuotient_chartAtlas d hG
  obtain ⟨φ, hφ⟩ := isConormalQuotientAtlas_exists d (conormalTranslationQuotient d) atlas hatlas
  obtain ⟨hOverBase⟩ := hφ.overBase
  let zero : Over.mk (𝟙 U) ⟶ cone := conormalZeroPoint M (Over.mk (𝟙 U))
  obtain ⟨z, hz, hπz, hz₀⟩ := schemeStack_zero_retract (U := U) (V := cone.left) (Z := Z)
    π zero.left cone.hom (Over.w zero) atlas φ.left (Over.w φ) hOverBase
  let z₀ : Z.toSchPseudofunctor.CoGrothendieck :=
    (Pseudofunctor.CoGrothendieck.map z).obj ⟨U, ⟨⟨𝟙 U⟩⟩⟩
  have hs₀_ex : ∃ s₀ : (Q.obj z₀).base ⟶ (Q.obj z₀).fiber.E,
      s₀ ≫ (Q.obj z₀).fiber.π = 𝟙 (Q.obj z₀).base ∧
      s₀ ≫ (Q.obj z₀).fiber.eps = conormalZeroPoint M (Q.obj z₀).base := by
    have key : ∀ w : Z.toSchPseudofunctor.CoGrothendieck,
        w = ⟨U, (atlas.app ⟨op U⟩).toFunctor.obj ⟨⟨zero.left⟩⟩⟩ →
        ∃ s : (Q.obj w).base ⟶ (Q.obj w).fiber.E,
          s ≫ (Q.obj w).fiber.π = 𝟙 (Q.obj w).base ∧
          s ≫ (Q.obj w).fiber.eps = conormalZeroPoint M (Q.obj w).base := by
      rintro w rfl
      let w₀ : Z.toSchPseudofunctor.CoGrothendieck :=
        ⟨U, (atlas.app ⟨op U⟩).toFunctor.obj ⟨⟨zero.left⟩⟩⟩
      let sRaw := atlasSection (Over.mk (𝟙 U)) zero
      have hRaw := hsec (Over.mk (𝟙 U)) zero
      have hov : eqToHom (rfl : (Over.mk (𝟙 U)).left = U).symm ≫
          (sRaw ≫ (Q.obj w₀).fiber.π).left ≫ eqToHom w₀.fiber.2 = 𝟙 U := by
        rw [eqToHom_refl, Category.id_comp, Over.comp_left]
        exact hRaw.1
      obtain ⟨hb, hb'⟩ := conormalScalarMap_over (sRaw ≫ (Q.obj w₀).fiber.π) rfl w₀.fiber.2 hov
      refine ⟨eqToHom hb ≫ sRaw, ?_, ?_⟩
      · apply (cancel_mono (eqToHom hb)).mp
        rw [Category.assoc, Category.assoc, ← Category.assoc sRaw, hb', Category.comp_id,
          Category.id_comp]
      · rw [Category.assoc]
        have heps : sRaw ≫ (Q.obj w₀).fiber.eps = zero := Over.OverMorphism.ext hRaw.2
        rw [heps]
        exact comp_conormalZeroPoint M (eqToHom hb)
    exact key z₀ hz₀
  obtain ⟨s₀, hs₀π, hs₀eps⟩ := hs₀_ex
  exact ⟨z, hz, conormalScalarZero_build d z hπz s₀ hs₀π hs₀eps⟩

end HodgeAtoms.Stack.CotangentLocal
