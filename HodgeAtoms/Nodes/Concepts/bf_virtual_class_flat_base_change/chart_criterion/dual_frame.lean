module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws

/-!
# Laws of the evaluation of sections of the dual of a sheaf of modules
-/

public section

set_option autoImplicit false

open CategoryTheory Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of a dual frame to a slice object and transport across an
isomorphism preserve both the resolution of the identity and the evaluation
equations. -/
theorem transport_dual_frame_over (R : Sheaf J CommRingCat.{w}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    {M M' : SheafOfModules.{w} (ringCatSheaf R)} (e : M' ≅ M)
    {I : Type*} [Fintype I] :
    let res := SheafOfModules.overFunctor.{w} (ringCatSheaf R) U
    let A := SheafOfModules.{w} (ringCatSheaf (R.over U))
    let O := ringCatSheaf (R.over U)
    let B₀ := Over.mk (𝟙 U)
    ∀ (ι : I → (𝟙_ A ⟶ res.obj M)) (π : I → (res.obj M ⟶ 𝟙_ A))
      (y : I → (SheafOfModules.dual M).val.obj (op U))
      (_ : ∑ i, π i ≫ ι i = 𝟙 _)
      (_ : ∀ i k, evaluateSheafDualSection R M U
          ((ι k).val.app (op B₀) (1 : O.obj.obj (op B₀))) (y i) =
        (π i).val.app (op B₀) ((ι k).val.app (op B₀) (1 : O.obj.obj (op B₀))))
      (B : Over U),
      let ι' := fun i => ι i ≫ res.map e.inv
      let π' := fun i => res.map e.hom ≫ π i
      let y' := fun i => ((pre e.hom).app (𝟙_ _)).val.app (op B.left)
        ((SheafOfModules.dual M).val.map B.hom.op (y i))
      (∑ i, π' i ≫ ι' i = 𝟙 _) ∧
      ∀ i k, evaluateSheafDualSection R M' B.left
          ((ι' k).val.app (op B) (1 : O.obj.obj (op B))) (y' i) =
        (π' i).val.app (op B) ((ι' k).val.app (op B) (1 : O.obj.obj (op B))) := by
  intro res A O B₀ ι π y hsum hy B ι' π' y'
  constructor
  · have h : res.map e.hom ≫ (∑ i, π i ≫ ι i) ≫ res.map e.inv = 𝟙 _ := by
      rw [hsum, Category.id_comp, ← CategoryTheory.Functor.map_comp, e.hom_inv_id,
        CategoryTheory.Functor.map_id]
    simpa only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, π', ι'] using h
  intro i k
  let f : B ⟶ B₀ := Over.homMk B.hom (Category.comp_id _)
  let s : M.val.obj (op U) := (ι k).val.app (op B₀) (1 : O.obj.obj (op B₀))
  let s' : M'.val.obj (op B.left) := (ι' k).val.app (op B) (1 : O.obj.obj (op B))
  have hι : ι' k ≫ res.map e.hom = ι k := by
    dsimp only [ι']
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, e.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have h₁ : e.hom.val.app (op B.left) s' = (ι k).val.app (op B) (1 : O.obj.obj (op B)) :=
    congrArg (fun r : 𝟙_ A ⟶ res.obj M => r.val.app (op B) (1 : O.obj.obj (op B))) hι
  have h₂ : (ι k).val.app (op B) (1 : O.obj.obj (op B)) = M.val.map B.hom.op s := by
    have ho : (𝟙_ A).val.map f.op (1 : O.obj.obj (op B₀)) = (1 : O.obj.obj (op B)) :=
      map_one (O.obj.map f.op).hom
    exact (congrArg ((ι k).val.app (op B)) ho.symm).trans
      (PresheafOfModules.naturality_apply (ι k).val f.op _)
  have hs := h₁.trans h₂
  refine (evaluateSheafDualSection_pre e.hom s' _).trans ?_
  refine (congrArg (fun a => evaluateSheafDualSection R M B.left a
    ((SheafOfModules.dual M).val.map B.hom.op (y i))) hs).trans ?_
  refine (evaluateSheafDualSection_map B.hom s (y i)).trans ?_
  refine (congrArg ((ringCatSheaf R).obj.map B.hom.op) (hy i k)).trans ?_
  exact (PresheafOfModules.naturality_apply (π i).val f.op s).symm.trans
    (congrArg ((π i).val.app (op B)) hs.symm)

end HodgeAtoms.Stack
