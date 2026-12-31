module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import StacksFrontier.CategoryTheory.Sites.QuasiCompact.ModuleSections
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_tensor_sections

public noncomputable section
open CategoryTheory Limits Opposite
open scoped TensorProduct

namespace HodgeAtoms

variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{1}} {I : Type} (X : SheafOfModules.{1} R)
    [HasCoproduct fun _ : I => X] (U : C)
    (hU : Stacks.CategoryTheory.GrothendieckTopology.IsQuasiCompactObject J U)

include hU in
set_option backward.isDefEq.respectTransparency false in
/-- An additive property of sections of a coproduct over a quasi-compact object follows from its values on the summands. -/
theorem frameTensorSectionExt
    (P : (∐ fun _ : I => X).val.obj (op U) → Prop)
    (hz : P 0) (ha : ∀ x y, P x → P y → P (x + y))
    (hs : ∀ i x, P ((Sigma.ι (fun _ : I => X) i).val.app (op U) x)) :
    ∀ x, P x := by
  obtain ⟨e,he⟩ := frameCoproductSections (I := I) X U hU
  intro x
  obtain ⟨m,rfl⟩ := e.symm.surjective x
  induction m using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact hz
  | add f g hf hg => rw [map_add]; exact ha _ _ hf hg
  | single i x => rw [← he, AddEquiv.symm_apply_apply]; exact hs i x

variable {K V A : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup A] [Module K A] (b : Module.Basis I K V) (a : X.val.obj (op U) ≃+ A)
    (e : (∐ fun _ : I => X).val.obj (op U) ≃+ (V ⊗[K] A))
    (he : ∀ i x, e ((Sigma.ι (fun _ : I => X) i).val.app (op U) x) = b i ⊗ₜ[K] a x)

include he
include hU in
set_option backward.isDefEq.respectTransparency false in
/-- Chart restriction on sections of a basis-indexed coproduct is tensoring the original restriction with the identity. -/
theorem frameTensorSectionMap
    {B : Type} [AddCommGroup B] [Module K B] {U' : C} (f : U' ⟶ U)
    (a' : X.val.obj (op U') ≃+ B)
    (e' : (∐ fun _ : I => X).val.obj (op U') ≃+ (V ⊗[K] B))
    (he' : ∀ i x, e' ((Sigma.ι (fun _ : I => X) i).val.app (op U') x) = b i ⊗ₜ[K] a' x)
    (g : A →ₗ[K] B) (hg : ∀ x, a' (X.val.map f.op x) = g (a x)) :
    ∀ x, e' ((∐ fun _ : I => X).val.map f.op x) = g.lTensor V (e x) := by
  apply frameTensorSectionExt X U hU
  · simp
  · intro x y hx hy
    simp only [map_add,hx,hy]
  · intro i x
    rw [← PresheafOfModules.naturality_apply, he', hg, he, LinearMap.lTensor_tmul]

include hU in
set_option backward.isDefEq.respectTransparency false in
/-- Scalar action on sections of a basis-indexed coproduct is tensoring the corresponding scalar operator with the identity. -/
theorem frameTensorSectionScalar
    (c : R.obj.obj (op U)) (g : A →ₗ[K] A) (hg : ∀ x, a (c • x) = g (a x)) :
    ∀ x, e (c • x) = g.lTensor V (e x) := by
  apply frameTensorSectionExt X U hU
  · simp
  · intro x y hx hy
    simp only [smul_add,map_add,hx,hy]
  · intro i x
    rw [← map_smul, he, hg, he, LinearMap.lTensor_tmul]

end HodgeAtoms
