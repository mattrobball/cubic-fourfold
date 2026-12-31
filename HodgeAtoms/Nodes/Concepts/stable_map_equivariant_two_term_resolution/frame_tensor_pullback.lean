module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import StacksFrontier.CategoryTheory.Sites.QuasiCompact.ModuleSections
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_tensor_sections

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedSetsToposInverseImage

public noncomputable section
open CategoryTheory Limits Opposite
open scoped TensorProduct

namespace HodgeAtoms

variable {I K V A : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup A] [Module K A]

set_option backward.isDefEq.respectTransparency false in
/-- An additive property of a group in tensor coordinates can be checked on elements whose coordinates are pure tensors of a basis vector and any vector in the other factor. -/
theorem frameTensorBasisExt
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (b : Module.Basis I K V) (a : M ≃+ A) (e : N ≃+ (V ⊗[K] A))
    (j : I → M → N) (he : ∀ i x, e (j i x) = b i ⊗ₜ[K] a x)
    (P : N → Prop) (hz : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ i x, P (j i x)) : ∀ x, P x := by
  classical
  intro x
  obtain ⟨y,rfl⟩ := e.symm.surjective x
  obtain ⟨f,rfl⟩ := (TensorProduct.equivFinsuppOfBasisLeft (N := A) b).symm.surjective y
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]; exact hz
  | add f g hf hg => rw [map_add,map_add]; exact ha _ _ hf hg
  | single i x =>
    obtain ⟨z,rfl⟩ := a.surjective x
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply,Finsupp.sum_single_index
      (by simp),← he,e.symm_apply_apply]
    exact hs i z

set_option backward.isDefEq.respectTransparency false in
/-- A coproduct-preserving functor to sheaves of modules transports a basis presentation to tensor coordinates on each quasi-compact object, respecting the images of the basis inclusions. -/
theorem frameTensorPullbackSections
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{1}} {D : Type*} [Category* D]
    (L : D ⥤ SheafOfModules.{1} R) {X N : D}
    [HasCoproduct fun _ : I => X] [HasCoproduct fun _ : I => L.obj X]
    [PreservesColimit (Discrete.functor fun _ : I => X) L]
    (l : (∐ fun _ : I => X) ≅ N) (U : C)
    (hU : Stacks.CategoryTheory.GrothendieckTopology.IsQuasiCompactObject J U)
    (b : Module.Basis I K V) (a : (L.obj X).val.obj (op U) ≃+ A) :
    ∃ e : (L.obj N).val.obj (op U) ≃+ (V ⊗[K] A),
      ∀ i x, e ((L.map (Sigma.ι (fun _ : I => X) i ≫ l.hom)).val.app (op U) x) =
        b i ⊗ₜ[K] a x := by
  obtain ⟨e,he⟩ := frameTensorSections (L.obj X) U hU b a
  let u := (L.mapIso l).symm ≪≫ PreservesCoproduct.iso L (fun _ : I => X)
  let f : (L.obj N).val.obj (op U) ≃+ (∐ fun _ : I => L.obj X).val.obj (op U) :=
    { toFun := fun x => u.hom.val.app (op U) x
      invFun := fun x => u.inv.val.app (op U) x
      left_inv := fun x => by
        exact congrArg (fun k : L.obj N ⟶ L.obj N => k.val.app (op U) x) u.hom_inv_id
      right_inv := fun x => by
        exact congrArg (fun k : (∐ fun _ : I => L.obj X) ⟶ (∐ fun _ : I => L.obj X) =>
          k.val.app (op U) x) u.inv_hom_id
      map_add' := fun x y => map_add _ x y }
  refine ⟨f.trans e,fun i x => ?_⟩
  have h : L.map (Sigma.ι (fun _ : I => X) i ≫ l.hom) ≫ u.hom =
      Sigma.ι (fun _ : I => L.obj X) i := by
    change _ ≫ L.map l.inv ≫ (PreservesCoproduct.iso L (fun _ : I => X)).hom = _
    rw [← Category.assoc,← L.map_comp,Category.assoc,l.hom_inv_id,Category.comp_id]
    exact Stacks.map_ι_preservesCoproductIso_hom L _ i
  exact (congrArg (fun k : L.obj X ⟶ (∐ fun _ : I => L.obj X) =>
    e (k.val.app (op U) x)) h).trans (he i x)

end HodgeAtoms
