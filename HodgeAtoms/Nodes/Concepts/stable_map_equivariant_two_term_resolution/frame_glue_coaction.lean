module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_tensor_functor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Tactic.Choose

public noncomputable section
open CategoryTheory Opposite MonoidalCategory
open scoped TensorProduct

namespace HodgeAtoms

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H]

set_option backward.isDefEq.respectTransparency false in
/-- The coaction on a second tensor factor respects a map of that factor intertwining coactions. -/
theorem frameCoactionTensorMap
    (V : ModuleCat.{0} K) {A B : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (d : A →ₗ[K] H ⊗[K] A) (d' : B →ₗ[K] H ⊗[K] B)
    (f : A →ₗ[K] B) (h : ∀ a, d' (f a) = f.lTensor H (d a)) (x : V ⊗[K] A) :
    (TensorProduct.assoc K V H B).symm (d'.lTensor V (f.lTensor V x)) =
      f.lTensor (V ⊗[K] H) ((TensorProduct.assoc K V H A).symm (d.lTensor V x)) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul v a =>
    rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,h,LinearMap.lTensor_tmul]
    generalize d a = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
    | tmul b c => simp

set_option backward.isDefEq.respectTransparency false in
/-- Applying a coaction in the second tensor factor is natural in the vector space in the first factor. -/
theorem frameCoactionTensorNatural
    {V W : ModuleCat.{0} K} (f : V ⟶ W) {A : Type} [AddCommGroup A] [Module K A]
    (d : A →ₗ[K] H ⊗[K] A) (x : V ⊗[K] A) :
    (TensorProduct.assoc K W H A).symm (d.lTensor W (f.hom.rTensor A x)) =
      ((f.hom.rTensor H).rTensor A)
        ((TensorProduct.assoc K V H A).symm (d.lTensor V x)) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul v a =>
    rw [LinearMap.rTensor_tmul,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul]
    generalize d a = t
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
    | tmul b c => simp

set_option backward.isDefEq.respectTransparency false in
/-- Coactions on the sections of a covering family, compatible with restrictions and scalar operators, induce a sheaf coaction and a natural coaction on its vector space tensors. -/
theorem frameGlueCoaction
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{1}} {I : Type*} (U : I → C) [(inducedFunctor U).IsCoverDense J]
    (A : I → Type) [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    (d : ∀ i, A i →ₗ[K] H ⊗[K] A i)
    (X : SheafOfModules.{1} R) (a : ∀ i, X.val.obj (op (U i)) ≃+ A i)
    (N : ModuleCat.{0} K ⥤ SheafOfModules.{1} R)
    (e : ∀ V i, (N.obj V).val.obj (op (U i)) ≃+ (V ⊗[K] A i))
    (he : ∀ V W (f : V ⟶ W) i x, e W i ((N.map f).val.app (op (U i)) x) =
      f.hom.rTensor (A i) (e V i x))
    (hn : ∀ i j (f : U i ⟶ U j), ∃ g : A j →ₗ[K] A i,
      (∀ x, a i (X.val.map f.op x) = g (a j x)) ∧
      (∀ V x, e V i ((N.obj V).val.map f.op x) = g.lTensor V (e V j x)) ∧
      ∀ x, d i (g x) = g.lTensor H (d j x))
    (hs : ∀ i (c : R.obj.obj (op (U i))), ∃ g : A i →ₗ[K] A i,
      (∀ x, a i (c • x) = g (a i x)) ∧
      (∀ V x, e V i (c • x) = g.lTensor V (e V i x)) ∧
      ∀ x, d i (g x) = g.lTensor H (d i x)) :
    ∃ (ι : X ⟶ N.obj (ModuleCat.of K H)) (δ : N ⟶ tensorRight (ModuleCat.of K H) ⋙ N),
      (∀ i x, e (ModuleCat.of K H) i (ι.val.app (op (U i)) x) = d i (a i x)) ∧
      ∀ V i x, e ((tensorRight (ModuleCat.of K H)).obj V) i ((δ.app V).val.app (op (U i)) x) =
        (TensorProduct.assoc K V H (A i)).symm ((d i).lTensor V (e V i x)) := by
  let T := tensorRight (ModuleCat.of K H)
  obtain ⟨ι,hι⟩ := frameGlueSectionMap U a (e (ModuleCat.of K H))
    (fun i => (d i).toAddMonoidHom) (by
      intro i j f x
      obtain ⟨g,hg,hg',hd⟩ := hn i j f
      rw [hg,hg',AddEquiv.apply_symm_apply]
      exact hd _) (by
      intro i c x
      obtain ⟨g,hg,hg',hd⟩ := hs i c
      rw [hg,hg',AddEquiv.apply_symm_apply]
      exact hd _)
  have h (V : ModuleCat.{0} K) : ∃ m : N.obj V ⟶ N.obj (T.obj V), ∀ i x,
      e (T.obj V) i (m.val.app (op (U i)) x) =
        (TensorProduct.assoc K V H (A i)).symm ((d i).lTensor V (e V i x)) := by
    apply frameGlueSectionMap U (e V) (e (T.obj V)) (fun i =>
      ((TensorProduct.assoc K V H (A i)).symm.toLinearMap ∘ₗ (d i).lTensor V).toAddMonoidHom)
    · intro i j f x
      obtain ⟨g,_,hg,hd⟩ := hn i j f
      rw [hg,hg,AddEquiv.apply_symm_apply]
      exact frameCoactionTensorMap V _ _ g hd _
    · intro i c x
      obtain ⟨g,_,hg,hd⟩ := hs i c
      rw [hg,hg,AddEquiv.apply_symm_apply]
      exact frameCoactionTensorMap V _ _ g hd _
  choose m hm using h
  have nat (V W : ModuleCat.{0} K) (f : V ⟶ W) :
      N.map f ≫ m W = m V ≫ N.map (T.map f) := by
    apply frameDenseSectionExt U
    intro i x
    apply (e (T.obj W) i).injective
    change e _ _ ((m W).val.app _ ((N.map f).val.app _ x)) =
      e _ _ ((N.map (T.map f)).val.app _ ((m V).val.app _ x))
    rw [hm,he,he,hm]
    exact frameCoactionTensorNatural f (d i) _
  exact ⟨ι,⟨m,nat⟩,hι,hm⟩

end HodgeAtoms
