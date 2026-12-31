module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientScalarModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.arrows
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_scaling
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped MonObj CartesianMonoidalCategory
variable {U B : Scheme.{0}} (ground : U ⟶ B) {M G : QuasicoherentSheaf U}
    (d : M ⟶ G) (hG : Scheme.Modules.isFiniteLocallyFree U G.obj)


set_option backward.isDefEq.respectTransparency false in
def conormalScalarMap :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X
    ∀ (x y : Z.toSchPseudofunctor.CoGrothendieck) (p : x.base ⟶ y.base)
      (s : Γ(x.base, ⊤)) (u : (Q.obj x).fiber.E ⟶ (Q.obj y).fiber.E), Prop := by
  intro Q Z x y p s u
  letI := conormalTranslationGrpObjAdapter G
  letI := conormalTranslationAction d
  exact
      (∃ a : (Q.obj x).base ⟶ (Q.obj y).base,
        eqToHom x.fiber.2.symm ≫ a.left ≫ eqToHom y.fiber.2 = p ∧
        u ≫ (Q.obj y).fiber.π = (Q.obj x).fiber.π ≫ a) ∧
      letI := (Q.obj x).fiber.act
      letI := (Q.obj y).fiber.act
      ∀ (W : Over U) (v : W ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X)
        (e : W ⟶ (Q.obj x).fiber.E),
        let t := ((e ≫ (Q.obj x).fiber.π).left ≫ eqToHom x.fiber.2).appTop s
        e ≫ u ≫ (Q.obj y).fiber.eps = conormalScalePoint M W t (e ≫ (Q.obj x).fiber.eps) ∧
        (CartesianMonoidalCategory.lift v e ≫ γ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X, (Q.obj x).fiber.E]) ≫ u =
          CartesianMonoidalCategory.lift (conormalScalePoint G W t v) (e ≫ u) ≫
            γ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X, (Q.obj y).fiber.E]

set_option backward.isDefEq.respectTransparency false in
theorem conormalScalarMap_iff :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X
    ∀ (x y : Z.toSchPseudofunctor.CoGrothendieck) (p : x.base ⟶ y.base)
      (s : Γ(x.base, ⊤)) (u : (Q.obj x).fiber.E ⟶ (Q.obj y).fiber.E),
    conormalScalarMap d x y p s u ↔
      (∃ a : (Q.obj x).base ⟶ (Q.obj y).base,
        eqToHom x.fiber.2.symm ≫ a.left ≫ eqToHom y.fiber.2 = p ∧
        u ≫ (Q.obj y).fiber.π = (Q.obj x).fiber.π ≫ a) ∧
      letI := (Q.obj x).fiber.act
      letI := (Q.obj y).fiber.act
      ∀ (W : Over U) (v : W ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X)
        (e : W ⟶ (Q.obj x).fiber.E),
        let t := ((e ≫ (Q.obj x).fiber.π).left ≫ eqToHom x.fiber.2).appTop s
        e ≫ u ≫ (Q.obj y).fiber.eps = conormalScalePoint M W t (e ≫ (Q.obj x).fiber.eps) ∧
        (CartesianMonoidalCategory.lift v e ≫ γ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X, (Q.obj x).fiber.E]) ≫ u =
          CartesianMonoidalCategory.lift (conormalScalePoint G W t v) (e ≫ u) ≫
            γ[((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X, (Q.obj y).fiber.E] := by
  intros
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem conormalScalarMap_arrow :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X
    ∀ {x y : Z.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y),
    conormalScalarMap d x y f.base 1 (normalQuotientCarrierMap (Q.map f)) := by
  intro Q Z x y f
  letI := conormalTranslationGrpObjAdapter G
  letI := conormalTranslationAction d
  rw [conormalScalarMap_iff]
  refine ⟨⟨(Q.map f).base, HodgeAtoms.sliceExtensionTotalComparison_map_base_left _ f,
    (normalQuotientCarrierMap_laws (Q.map f)).1⟩, ?_⟩
  intro W v e t
  have ht : t = 1 := map_one _
  rw [ht, conormalScalePoint_one, conormalScalePoint_one]
  exact ⟨congrArg (e ≫ ·) (normalQuotientCarrierMap_laws (Q.map f)).2,
    quotientSlice_carrier_smul (Q.map f) v e⟩

set_option backward.isDefEq.respectTransparency false in
theorem conormalScalarMap_comp :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X
    ∀ {x y z : Z.toSchPseudofunctor.CoGrothendieck}
      {p : x.base ⟶ y.base} {q : y.base ⟶ z.base}
      {s : Γ(x.base, ⊤)} {t : Γ(y.base, ⊤)}
      {u : (Q.obj x).fiber.E ⟶ (Q.obj y).fiber.E}
      {v : (Q.obj y).fiber.E ⟶ (Q.obj z).fiber.E},
    conormalScalarMap d x y p s u → conormalScalarMap d y z q t v →
    conormalScalarMap d x z (p ≫ q) (p.appTop t * s) (u ≫ v) := by
  intro Q Z x y z p q s t u v hu hv
  letI := conormalTranslationGrpObjAdapter G
  letI := conormalTranslationAction d
  rw [conormalScalarMap_iff] at hu hv ⊢
  obtain ⟨⟨a, rfl, ha⟩, hu⟩ := hu
  obtain ⟨⟨b, rfl, hb⟩, hv⟩ := hv
  refine ⟨⟨a ≫ b, by simp [Category.assoc], by rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc]⟩, ?_⟩
  intro W w e r
  let l := ((e ≫ (Q.obj x).fiber.π).left ≫ eqToHom x.fiber.2).appTop s
  let k := (((e ≫ u) ≫ (Q.obj y).fiber.π).left ≫ eqToHom y.fiber.2).appTop t
  have hr : r = k * l := by
    dsimp only [r, k, l]
    rw [map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc e, ha]
    simp only [Over.comp_left, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  obtain ⟨he, hw⟩ := hu W w e
  obtain ⟨he', hw'⟩ := hv W (conormalScalePoint G W l w) (e ≫ u)
  rw [hr, conormalScalePoint_mul, conormalScalePoint_mul]
  constructor
  · rw [Category.assoc u, ← Category.assoc e, he', Category.assoc e u (Q.obj y).fiber.eps, he]
  · rw [← Category.assoc, hw, hw', Category.assoc e u v]

set_option backward.isDefEq.respectTransparency false in
theorem conormalScalarMap_over {X Y : Over U} (a : X ⟶ Y) {T : Scheme.{0}}
    (e : X.left = T) (f : Y.left = T)
    (h : eqToHom e.symm ≫ a.left ≫ eqToHom f = 𝟙 T) :
    ∃ hb : Y = X, a ≫ eqToHom hb = 𝟙 X := by
  subst T
  have ha : a.left = eqToHom f.symm := by
    apply (cancel_mono (eqToHom f)).mp
    simpa using h
  have hb : Y = X := by
    have he : eqToHom f.symm ≫ Y.hom = X.hom := ha ▸ Over.w a
    suffices ∀ (V W : Scheme.{0}) (g : V ⟶ U) (k : W ⟶ U) (i : W = V),
        eqToHom i.symm ≫ k = g → Over.mk k = Over.mk g from
      this X.left Y.left X.hom Y.hom f he
    intro V W g k i
    subst W
    simp only [eqToHom_refl, Category.id_comp]
    exact fun e => congrArg Over.mk e
  subst Y
  exact ⟨rfl, Over.OverMorphism.ext (by simpa using ha)⟩

set_option backward.isDefEq.respectTransparency false in
theorem conormalScalarMap_post :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X
    ∀ {x y z : Z.toSchPseudofunctor.CoGrothendieck}
      {p : x.base ⟶ y.base} {s : Γ(x.base, ⊤)}
      {u : (Q.obj x).fiber.E ⟶ (Q.obj y).fiber.E},
    conormalScalarMap d x y p s u → ∀ f : y ⟶ z,
    conormalScalarMap d x z (p ≫ f.base) s (u ≫ normalQuotientCarrierMap (Q.map f)) := by
  intro Q Z x y z p s u hu f
  have w := conormalScalarMap_comp d hu (conormalScalarMap_arrow d f)
  rwa [map_one, one_mul] at w

end HodgeAtoms.Stack.CotangentLocal
