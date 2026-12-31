module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Basic

public noncomputable section

open CategoryTheory TrivSqZeroExt

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false

/-- Unique gluing of the values of semilinear maps in split algebras
recovers a unique linear map to the original coefficient module. -/
theorem markedLift_linear_of_values {R : CommRingCat.{u}} (M N : ModuleCat.{u} R)
    {I : Type v} (A : I → CommRingCat.{u}) (f : ∀ i, R ⟶ A i)
    (P : ∀ i, ModuleCat.{u} (A i)) :
    letI {B : CommRingCat.{u}} (Q : ModuleCat.{u} B) : Module (MulOpposite B) Q :=
      Module.compHom Q (RingEquiv.toOpposite B).symm.toRingHom
    letI {B : CommRingCat.{u}} (Q : ModuleCat.{u} B) : IsCentralScalar B Q := ⟨fun _ _ => rfl⟩
    let D {B : CommRingCat.{u}} (Q : ModuleCat.{u} B) := CommRingCat.of (TrivSqZeroExt B Q)
    ∀ (g : ∀ i, D N ⟶ D (P i)),
      (∀ i (r : R), g i (inl r) = inl (f i r)) →
      (∀ i (x : N), (g i (inr x)).fst = 0) →
      ∀ c : ∀ i, M → P i,
      (∀ i x y, c i (x + y) = c i x + c i y) →
      (∀ i (r : R) x, c i (r • x) = f i r • c i x) →
      (∀ x, ∃! z : D N, ∀ i, g i z = inr (c i x)) →
      ∃! ω : M ⟶ N, ∀ i x, g i (inr (ω x)) = inr (c i x) := by
  intro D g hl hr c hadd hsmul hv
  let {B : CommRingCat.{u}} (Q : ModuleCat.{u} B) : Module (MulOpposite B) Q :=
    Module.compHom Q (RingEquiv.toOpposite B).symm.toRingHom
  let {B : CommRingCat.{u}} (Q : ModuleCat.{u} B) : IsCentralScalar B Q := ⟨fun _ _ => rfl⟩
  have ht (x : M) : ∃! y : N, ∀ i, g i (inr y) = inr (c i x) := by
    obtain ⟨z, hz, hu⟩ := hv x
    refine ⟨z.snd, fun i => ?_, fun y hy => ?_⟩
    · have eq := hz i
      change g i (show TrivSqZeroExt R N from z) = _ at eq
      rw [← inl_fst_add_inr_snd_eq (show TrivSqZeroExt R N from z), map_add, hl] at eq
      apply TrivSqZeroExt.ext
      · exact hr i _
      · have he := congrArg (fun a : TrivSqZeroExt (A i) (P i) => a.snd) eq
        exact (zero_add ((g i (inr z.snd)).snd)).symm.trans he
    · exact congrArg (fun a : TrivSqZeroExt R N => a.snd) (hu (inr y) hy)
  choose w hw using fun x => (ht x).exists
  have ha (x y : M) : w (x + y) = w x + w y := by
    refine (ht _).unique (hw _) (fun i => ?_)
    rw [inr_add, map_add, hw, hw, hadd, inr_add]
  have hs (r : R) (x : M) : w (r • x) = r • w x := by
    refine (ht _).unique (hw _) (fun i => ?_)
    rw [← inl_mul_inr, map_mul, hl, hw, inl_mul_inr, hsmul]
  let l : M →ₗ[R] N := { toFun := w, map_add' := ha, map_smul' := hs }
  refine ⟨ModuleCat.ofHom l, fun i x => hw x i, ?_⟩
  intro ω hω
  exact ModuleCat.hom_ext (LinearMap.ext fun x => (ht x).unique (fun i => hω i x) (hw x))

end HodgeAtoms.Stack
