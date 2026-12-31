module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.extendScalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_scaling.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped MonObj CartesianMonoidalCategory
variable {U B : Scheme.{0}} (ground : U ⟶ B) {M G : QuasicoherentSheaf U}
    (d : M ⟶ G) (hG : Scheme.Modules.isFiniteLocallyFree U G.obj)


open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option backward.isDefEq.respectTransparency false in
private theorem conormalScalePoint_group_mul (W : Over U) (s : Γ(W.left, ⊤))
    (a b : W ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X) :
    letI := conormalTranslationGrpObjAdapter G
    let f : (W ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X) →
        (W ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X) := conormalScalePoint G W s
    f (a * b) = f a * f b := by
  dsimp only
  rw [conormalScalePoint_apply, conormalScalePoint_apply, conormalScalePoint_apply]
  exact lift_add_right_comp_relativeSpecSymmetricAlgebraSMul G _ a b

set_option backward.isDefEq.respectTransparency false in
include hG in
private theorem conormalScalarSlice (T : Over U) (s : Γ(T.left, ⊤)) :
    let A := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X
    let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    ∀ x : QuotientStackObj A C T, ∃ (y : QuotientStackObj A C T) (u : x.E ⟶ y.E),
      u ≫ y.π = x.π ∧
      letI := x.act
      letI := y.act
      ∀ (W : Over U) (v : W ⟶ A) (e : W ⟶ x.E),
        let t := (e ≫ x.π).left.appTop s
        e ≫ u ≫ y.eps = conormalScalePoint M W t (e ≫ x.eps) ∧
        (v • e) ≫ u = CartesianMonoidalCategory.lift (conormalScalePoint G W t v) (e ≫ u) ≫ γ[A, y.E] := by
  intro A C x
  letI := conormalTranslationGrpObjAdapter G
  letI := conormalTranslationAction d
  letI : Smooth A.hom := (conormalGroup_smooth G hG).1
  letI : IsAffineHom A.hom := ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
  letI := x.act
  letI : IsModHom A x.eps := x.isEquivariant
  let φ {W : Over U} (p : W ⟶ T) (a : W ⟶ A) : W ⟶ A := conormalScalePoint G W (p.left.appTop s) a
  let c : x.E ⟶ C := conormalScalePoint M x.E (x.π.left.appTop s) x.eps
  have hc {W : Over U} (e : W ⟶ x.E) :
      e ≫ c = conormalScalePoint M W ((e ≫ x.π).left.appTop s) (e ≫ x.eps) := by
    rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact (conormalScalePoint_restrict M e _ _).symm
  have hn {W V : Over U} (k : V ⟶ W) (p : W ⟶ T) (a : W ⟶ A) :
      φ (k ≫ p) (k ≫ a) = k ≫ φ p a := by
    dsimp only [φ]
    rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact conormalScalePoint_restrict G k _ _
  have he {W : Over U} (a : W ⟶ A) (e : W ⟶ x.E) :
      (a • e) ≫ c = φ (e ≫ x.π) a • (e ≫ c) := by
    have h : (a • e) ≫ x.π = e ≫ x.π := by
      rw [Hom.smul_def, Category.assoc, x.isTorsor.actOver, CartesianMonoidalCategory.lift_snd_assoc]
    have hε : (a • e) ≫ x.eps = a • (e ≫ x.eps) :=
      IsModHom.map_smul (M := A) x.eps a e
    rw [hc, h, hε, hc]
    exact conormalScalePoint_vadd d W ((e ≫ x.π).left.appTop s) a (e ≫ x.eps)
  obtain ⟨y, u, hp, hu, hv⟩ := quotientSlice_extend_scalar x (@φ) (@hn)
    (fun {W} p a b => conormalScalePoint_group_mul W _ a b) c (@he)
  exact ⟨y, u, hp, fun W v e => ⟨(congrArg (e ≫ ·) hu).trans (hc e), hv v e⟩⟩

set_option backward.isDefEq.respectTransparency false in
include hG in
theorem conormalScalarObject :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X
    let π := (conormalTranslationQuotient d).toBase
    ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
    ∃ (y : Z.toSchPseudofunctor.obj ⟨op x.base⟩)
      (_ : (π.app ⟨op x.base⟩).toFunctor.obj y ⟶ (π.app ⟨op x.base⟩).toFunctor.obj x.fiber)
      (u : (Q.obj x).fiber.E ⟶ (Q.obj ⟨x.base, y⟩).fiber.E),
      conormalScalarMap d x ⟨x.base, y⟩ (𝟙 x.base) s u := by
  intro Q Z π x s
  letI := conormalTranslationGrpObjAdapter G
  letI := conormalTranslationAction d
  let F := quotientSlice ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X
    ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X
  rcases x with ⟨T, x⟩
  have key : ∀ (g : T ⟶ U) (a : F.obj ⟨op (Over.mk g)⟩),
      let x := SliceExtension.mk (F := F) g a
      ∃ (y : Z.toSchPseudofunctor.obj ⟨op T⟩)
        (_ : (π.app ⟨op T⟩).toFunctor.obj y ⟶ (π.app ⟨op T⟩).toFunctor.obj x)
        (u : (Q.obj ⟨T, x⟩).fiber.E ⟶ (Q.obj ⟨T, y⟩).fiber.E),
        conormalScalarMap d ⟨T, x⟩ ⟨T, y⟩ (𝟙 T) s u := by
    intro g a z
    obtain ⟨b, u, hp, hv⟩ := conormalScalarSlice d hG (Over.mk g) s a
    let y := SliceExtension.mk (F := F) g b
    refine ⟨y, ?_, u, (conormalScalarMap_iff d _ _ _ _ _).mpr ⟨⟨𝟙 _, ?_, ?_⟩, ?_⟩⟩
    · exact 𝟙 _
    · exact Category.id_comp _ |>.trans (Category.id_comp _)
    · exact hp.trans (Category.comp_id _).symm
    · intro W v e t
      have h := hv W v e
      dsimp only [t]
      simp only [Category.comp_id, eqToHom_refl]
      exact h
  obtain ⟨g, a, rfl⟩ : ∃ (g : T ⟶ U) (a : F.obj ⟨op (Over.mk g)⟩),
      x = SliceExtension.mk (F := F) g a := ⟨_, _, (SliceExtension.mk_eta (F := F) x).symm⟩
  exact key g a

end HodgeAtoms.Stack.CotangentLocal
