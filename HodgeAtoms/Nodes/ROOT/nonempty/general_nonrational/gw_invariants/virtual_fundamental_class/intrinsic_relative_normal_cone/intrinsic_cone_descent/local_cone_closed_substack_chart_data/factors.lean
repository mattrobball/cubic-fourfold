module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_quotient_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_substack

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

/-- In a quotient object with a trivialization at `b`, the map to `B` factors through `H`
exactly when `b` does, provided the family of points of `H` is injective, natural and stable
under translation by the image of `d`. -/
private theorem normalConeFactors_iff_of_trivialization
    {C : Type*} [Category* C] (J : GrothendieckTopology C)
    (A B : Sheaf J AddCommGrpCat.{0}) (δ : A ⟶ B) (H : C)
    (jn : ∀ T : C, (T ⟶ H) → B.obj.obj (op T))
    (hinj : ∀ T, Function.Injective (jn T))
    (hnat : ∀ {W T : C} (g : W ⟶ T) (z : T ⟶ H), jn W (g ≫ z) = B.obj.map g.op (jn T z))
    (htrans : ∀ (W : C) (φ : A.obj.obj (op W)) (z : W ⟶ H),
      ∃ z', jn W z' = δ.hom.app (op W) φ + jn W z)
    (U : C) (q : sliceQuotientObjects J A B δ U) (b : B.obj.obj (op U))
    (τ : QuotientObject.Trivialization J A B δ U q b) :
    NormalConeFactors J A B δ (yoneda.obj H) jn U q ↔ ∃ z : U ⟶ H, jn U z = b := by
  constructor
  · rintro ⟨lift, hf, -⟩
    let W : Over U := Over.mk (𝟙 U)
    let p := τ.iso.hom.hom.hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))
    refine ⟨lift W p, (hf W p).trans ((τ.toB_eq W 0).trans ?_)⟩
    have h1 : (Over.homMk W.hom (by simp [W]) : W ⟶ Over.mk (𝟙 U)) = 𝟙 W := by
      ext
      rfl
    rw [h1, op_id, CategoryTheory.Functor.map_id, map_zero, zero_add]
    rfl
  · rintro ⟨z, hz⟩
    have h : ∀ (W : Over U) (p : q.torsor.sheaf.obj.obj (op W)),
        ∃ l : W.left ⟶ H, jn W.left l = q.toB W p := by
      intro W p
      let p' := τ.iso.inv.hom.hom.app (op W) p
      let c := Multiplicative.toAdd ((abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).symm p')
      have hp : τ.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd c)) = p := by
        have h2 : abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd c) =
            p' := by
          exact (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).apply_symm_apply p'
        rw [h2]
        exact congrArg (fun f => f.hom.hom.app (op W) p) τ.iso.inv_hom_id
      obtain ⟨l, hl⟩ := htrans W.left c (W.hom ≫ z)
      refine ⟨l, ?_⟩
      rw [← hp, τ.toB_eq W c, hl, hnat, hz]
      rfl
    choose lift hlift using h
    refine ⟨lift, hlift, fun {W W'} g p => hinj _ ?_⟩
    change jn W'.left (lift W' _) = jn W'.left (g.left ≫ lift W p)
    rw [hlift, hnat, hlift]
    exact (q.toB_natural g p).symm

/-- A quotient object trivialized at the section given by a point `t` of `Bs` lies in the cone
substack exactly when `t` factors through the cone. -/
theorem normalConeFactors_iff_of_section {U : Scheme.{0}}
    (A B : Sheaf (Scheme.fppfTopology.over U) AddCommGrpCat.{0}) (δ : A ⟶ B)
    (C Bs : Over U) (iC : C ⟶ Bs)
    (e : ∀ T : Over U, (T ⟶ Bs) → B.obj.obj (op T))
    (he : ∀ T, Function.Injective (e T))
    (j : ∀ T : Over U, (T ⟶ C) → B.obj.obj (op T))
    (hj : ∀ T z, j T z = e T (z ≫ iC))
    (hinj : ∀ T, Function.Injective (j T))
    (hnat : ∀ {W T : Over U} (g : W ⟶ T) (z : T ⟶ C), j W (g ≫ z) = B.obj.map g.op (j T z))
    (htrans : ∀ (W : Over U) (φ : A.obj.obj (op W)) (z : W ⟶ C),
      ∃ z', j W z' = δ.hom.app (op W) φ + j W z)
    (T : Over U) (q : sliceQuotientObjects (Scheme.fppfTopology.over U) A B δ T) (t : T ⟶ Bs)
    (τ : QuotientObject.Trivialization (Scheme.fppfTopology.over U) A B δ T q (e T t)) :
    NormalConeFactors (Scheme.fppfTopology.over U) A B δ (yoneda.obj C) j T q ↔
      ∃ z : T ⟶ C, z ≫ iC = t := by
  refine (normalConeFactors_iff_of_trivialization (Scheme.fppfTopology.over U) A B δ C j hinj
    hnat htrans T q _ τ).trans (exists_congr fun z => ?_)
  rw [hj]
  exact ⟨fun h => he T h, fun h => congrArg _ h⟩

/-- An atlas point of the cone quotient, coming from a point `t` of `Bs`, lies in the cone
substack exactly when `t` factors through the cone. -/
theorem normalConeFactors_atlasPoint_iff {U : Scheme.{0}} (Z : StackOver U)
    (A B : Sheaf (Scheme.fppfTopology.over U) AddCommGrpCat.{0}) (δ : A ⟶ B)
    (C Bs : Over U) (iC : C ⟶ Bs)
    (e : ∀ T : Over U, (T ⟶ Bs) → B.obj.obj (op T))
    (he : ∀ T, Function.Injective (e T))
    (j : ∀ T : Over U, (T ⟶ C) → B.obj.obj (op T))
    (hj : ∀ T z, j T z = e T (z ≫ iC))
    (hinj : ∀ T, Function.Injective (j T))
    (hnat : ∀ {W T : Over U} (g : W ⟶ T) (z : T ⟶ C), j W (g ≫ z) = B.obj.map g.op (j T z))
    (htrans : ∀ (W : Over U) (φ : A.obj.obj (op W)) (z : W ⟶ C),
      ∃ z', j W z' = δ.hom.app (op W) φ + j W z)
    (eG : Z.X.toSchPseudofunctor.CoGrothendieck ≌
      (abelianQuotientStack (Scheme.fppfTopology.over U) A B δ).CoGrothendieck)
    (am : (schemeStack Bs.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
    (hat : ∀ (T : Over U) (t : T ⟶ Bs),
      ∃ (q : sliceQuotientObjects (Scheme.fppfTopology.over U) A B δ T)
        (e' : eG.functor.obj ⟨T.left, (am.app ⟨op T.left⟩).toFunctor.obj ⟨⟨t.left⟩⟩⟩ ≅
          (⟨T, q⟩ : (abelianQuotientStack (Scheme.fppfTopology.over U) A B δ).CoGrothendieck)),
        Nonempty (QuotientObject.Trivialization (Scheme.fppfTopology.over U) A B δ T q (e T t)) ∧
          Functor.IsHomLift (Over.forget U) (𝟙 T.left) e'.hom.base)
    (T : Scheme.{0}) (t : T ⟶ Bs.left) :
    NormalConeFactors (Scheme.fppfTopology.over U) A B δ (yoneda.obj C) j
        (eG.functor.obj ⟨T, (am.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩⟩).base
        (eG.functor.obj ⟨T, (am.app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩⟩).fiber ↔
      ∃ z : T ⟶ C.left, z ≫ iC.left = t := by
  let T₀ : Over U := Over.mk (t ≫ Bs.hom)
  let t₀ : T₀ ⟶ Bs := Over.homMk t rfl
  obtain ⟨q, e', ⟨τ⟩, -⟩ := hat T₀ t₀
  refine Iff.trans ⟨coneFactors_of_hom (Scheme.fppfTopology.over U) A B δ (yoneda.obj C) j e'.inv,
    coneFactors_of_hom (Scheme.fppfTopology.over U) A B δ (yoneda.obj C) j e'.hom⟩
    ((normalConeFactors_iff_of_section A B δ C Bs iC e he j hj hinj hnat htrans T₀ q t₀ τ).trans
      ⟨?_, ?_⟩)
  · rintro ⟨z, hz⟩
    exact ⟨z.left, congrArg CommaMorphism.left hz⟩
  · rintro ⟨w, hw⟩
    refine ⟨Over.homMk w ?_, Over.OverMorphism.ext hw⟩
    change w ≫ C.hom = t ≫ Bs.hom
    rw [← hw]
    exact (congrArg (w ≫ ·) (Over.w iC).symm).trans (Category.assoc _ _ _).symm

end HodgeAtoms.Stack
