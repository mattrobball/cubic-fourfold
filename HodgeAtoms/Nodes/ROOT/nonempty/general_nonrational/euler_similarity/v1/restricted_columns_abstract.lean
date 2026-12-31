module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.Congruence.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.is_basis_supported
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.equivariance_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.child4

public section

open scoped TensorProduct BigOperators Matrix Classical

namespace HodgeAtoms

/-- Given a finite basis `b` of `V` over a field `K` and a basis `c` of a submodule `U ≤ V`,
the coordinate matrix `B_S` of `c` in `b` mapped to any `K`-algebra `S` admits a left inverse
`L` over `S` such that the projector `B_S * L` fixes any matrix `X` whose columns lie in
`U.baseChange S`. -/
theorem linear_retraction_matrix {K S V I H J : Type} [Field K] [CommRing S] [Algebra K S]
    [AddCommGroup V] [Module K V]
    [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    (b : Module.Basis I K V) (U : Submodule K V) (c : Module.Basis H K U) :
    let B_S : Matrix I H S := Matrix.of fun a j => algebraMap K S (b.repr (c j).val a)
    ∃ L : Matrix H I S,
      L * B_S = 1 ∧
      ∀ X : Matrix I J S,
        (∀ j : J, (∑ a : I, X a j ⊗ₜ[K] b a) ∈ U.baseChange S) →
        (B_S * L) * X = X := by
  intro B_S
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  let proj : V →ₗ[K] U := U.projectionOnto W hUW
  let L_K : Matrix H I K := fun l a => c.repr (proj (b a)) l
  let L : Matrix H I S := L_K.map (algebraMap K S)
  have hLB : L * B_S = 1 := by
    ext l j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hK : ∑ a : I, L_K l a * b.repr (c j).val a = if l = j then 1 else 0 := by
      have hsum : (∑ a : I, b.repr (c j).val a • b a) = (c j).val := b.sum_repr (c j).val
      have hcoord := congrArg (fun y => c.coord l (proj y)) hsum
      rw [map_sum, map_sum, Submodule.projectionOnto_apply_left hUW (c j)] at hcoord
      have hLHS : ∑ a : I, c.coord l (proj (b.repr (c j).val a • b a)) =
          ∑ a : I, L_K l a * b.repr (c j).val a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, map_smul, smul_eq_mul, mul_comm]
        rfl
      rw [hLHS] at hcoord
      rw [hcoord, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hlj : l = j
      · subst hlj; simp
      · have hjl : j ≠ l := fun h => hlj h.symm
        simp [hlj, hjl]
    calc
      ∑ a : I, L l a * B_S a j
          = ∑ a : I, algebraMap K S (L_K l a * b.repr (c j).val a) :=
        Finset.sum_congr rfl fun a _ => (map_mul (algebraMap K S) _ _).symm
      _ = algebraMap K S (∑ a : I, L_K l a * b.repr (c j).val a) := (map_sum _ _ _).symm
      _ = algebraMap K S (if l = j then 1 else 0) := by rw [hK]
      _ = if l = j then 1 else 0 := by split_ifs <;> simp
  refine ⟨L, hLB, fun X hX => ?_⟩
  have hU_exists : ∀ j : J, ∃ y : S ⊗[K] U,
      U.subtype.baseChange S y = ∑ a : I, X a j ⊗ₜ[K] b a := fun j => hX j
  choose y hy using hU_exists
  let U_mat : Matrix H J S := fun l j => (c.baseChange S).repr (y j) l
  have hXeq : X = B_S * U_mat := by
    ext i j
    have hy_exp : ∑ a : I, X a j ⊗ₜ[K] b a = ∑ l : H, U_mat l j ⊗ₜ[K] (c l).val := by
      rw [← hy j, ← (c.baseChange S).sum_repr (y j), map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, Module.Basis.baseChange_apply, LinearMap.baseChange_tmul, Submodule.coe_subtype,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hcoord := congrArg (fun z => (b.baseChange S).coord i z) hy_exp
    rw [map_sum, map_sum] at hcoord
    have hLHS : ∑ a : I, (b.baseChange S).coord i (X a j ⊗ₜ[K] b a) = X i j := by
      rw [Finset.sum_eq_single i]
      · rw [Module.Basis.coord_apply, Module.Basis.baseChange_repr_tmul, Module.Basis.repr_self,
          Finsupp.single_eq_same, one_smul]
      · intro a _ hai
        rw [Module.Basis.coord_apply, Module.Basis.baseChange_repr_tmul, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hai.symm, zero_smul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hRHS : ∑ l : H, (b.baseChange S).coord i (U_mat l j ⊗ₜ[K] (c l).val) =
        (B_S * U_mat) i j := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Module.Basis.coord_apply, Module.Basis.baseChange_repr_tmul, Algebra.smul_def]
      rfl
    rw [← hLHS, ← hRHS]
    exact hcoord
  rw [hXeq, Matrix.mul_assoc B_S L (B_S * U_mat), ← Matrix.mul_assoc L B_S U_mat, hLB,
    Matrix.one_mul]

/-- Abstract restricted-column invariance for the rational Hodge subspace (`weightTwo = false`):
if `σ₀` preserves basis support along `H₀, H₁, H₂` through `Ψ` and `Ψ.symm`, and `p : T →ₗ[ℂ] S`
absorbs `σ₀`, then `P.map p` maps columns from `span (b₀ '' H₀)` into `UW.baseChange S` and
`Q.map p` maps columns from `UW` into `U₀.baseChange S`. -/
theorem restricted_columns_of_isBasisSupported
    {T S V₀ V₁ V₂ I₀ I₁ I₂ : Type}
    [Ring T] [Algebra ℂ T] [CommRing S] [Algebra ℂ S]
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [Fintype I₀] [DecidableEq I₀] [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
    {m : ℕ}
    (b₀ : Module.Basis I₀ ℂ V₀) (b₁ : Module.Basis I₁ ℂ V₁) (b₂ : Module.Basis I₂ ℂ V₂)
    (H₀ : Finset I₀) (H₁ : Finset I₁) (H₂ : Finset I₂)
    (Ψ : V₀ ⊗[ℂ] T ≃ₗ[ℂ] (V₁ ⊗[ℂ] T) × (Fin m → V₂ ⊗[ℂ] T))
    (σ₀ : T →ₐ[ℂ] T) (p : T →ₗ[ℂ] S) (hp_σ : ∀ x, p (σ₀ x) = p x)
    (hfor : ∀ y, IsBasisSupported b₀ H₀ y →
      IsBasisSupported b₁ H₁ (LinearMap.lTensor V₁ σ₀.toLinearMap (Ψ y).1) ∧
        ∀ k, IsBasisSupported b₂ H₂ (LinearMap.lTensor V₂ σ₀.toLinearMap ((Ψ y).2 k)))
    (hinv : ∀ w : (V₁ ⊗[ℂ] T) × (Fin m → V₂ ⊗[ℂ] T),
      IsBasisSupported b₁ H₁ w.1 → (∀ k, IsBasisSupported b₂ H₂ (w.2 k)) →
        IsBasisSupported b₀ H₀ (LinearMap.lTensor V₀ σ₀.toLinearMap (Ψ.symm w))) :
    let W' := V₁ × (Fin m → V₂)
    let bW : Module.Basis (I₁ ⊕ Σ _ : Fin m, I₂) ℂ W' := b₁.prod (Pi.basis fun _ : Fin m => b₂)
    let eCod : ((V₁ ⊗[ℂ] T) × (Fin m → (V₂ ⊗[ℂ] T))) ≃ₗ[ℂ] (T ⊗[ℂ] W') :=
      ((LinearEquiv.prodCongr (TensorProduct.comm ℂ V₁ T)
          (LinearEquiv.piCongrRight fun _ => TensorProduct.comm ℂ V₂ T)).trans
        (LinearEquiv.prodCongr (LinearEquiv.refl ℂ _)
          (TensorProduct.piRight ℂ ℂ T (fun _ : Fin m => V₂)).symm)).trans
        (TensorProduct.prodRight ℂ ℂ T V₁ (Fin m → V₂)).symm
    let ΨC : T ⊗[ℂ] V₀ ≃ₗ[ℂ] T ⊗[ℂ] W' := ((TensorProduct.comm ℂ T V₀).trans Ψ).trans eCod
    let P : Matrix (I₁ ⊕ Σ _ : Fin m, I₂) I₀ T :=
      fun i j => (bW.baseChange T).repr (ΨC (b₀.baseChange T j)) i
    let Q : Matrix I₀ (I₁ ⊕ Σ _ : Fin m, I₂) T :=
      fun i j => (b₀.baseChange T).repr (ΨC.symm (bW.baseChange T j)) i
    let U₀ : Submodule ℂ V₀ := Submodule.span ℂ (b₀ '' (H₀ : Set I₀))
    let U₁ : Submodule ℂ V₁ := Submodule.span ℂ (b₁ '' (H₁ : Set I₁))
    let U₂ : Submodule ℂ V₂ := Submodule.span ℂ (b₂ '' (H₂ : Set I₂))
    let UW : Submodule ℂ W' := U₁.prod (Submodule.pi Set.univ fun _ : Fin m => U₂)
    (∀ v ∈ U₀,
      (∑ a : I₁ ⊕ Σ _ : Fin m, I₂,
        (P.map p *ᵥ fun j => algebraMap ℂ S (b₀.repr v j)) a ⊗ₜ[ℂ] bW a) ∈ UW.baseChange S) ∧
    (∀ w ∈ UW,
      (∑ a : I₀,
        (Q.map p *ᵥ fun j => algebraMap ℂ S (bW.repr w j)) a ⊗ₜ[ℂ] b₀ a) ∈ U₀.baseChange S) := by
  intro W' bW eCod ΨC P Q U₀ U₁ U₂ UW
  have hlid_coord : ∀ {V I : Type} [AddCommGroup V] [Module ℂ V]
      (c : Module.Basis I ℂ V) (x : V ⊗[ℂ] T) (i : I),
      TensorProduct.lid ℂ T (LinearMap.rTensor T (c.coord i) x) =
        (c.baseChange T).repr (TensorProduct.comm ℂ V T x) i := by
    intro V I _ _ c x i
    induction x using TensorProduct.inductionOn with
    | tmul v t =>
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.comm_tmul,
        Module.Basis.baseChange_repr_tmul, Module.Basis.coord_apply]
    | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, hx, hy]
  have hσ_coord : ∀ {V I : Type} [AddCommGroup V] [Module ℂ V]
      (c : Module.Basis I ℂ V) (x : V ⊗[ℂ] T) (i : I),
      (c.baseChange T).repr (TensorProduct.comm ℂ V T (LinearMap.lTensor V σ₀.toLinearMap x)) i =
        σ₀ ((c.baseChange T).repr (TensorProduct.comm ℂ V T x) i) := by
    intro V I _ _ c x i
    induction x using TensorProduct.inductionOn with
    | tmul v t =>
      rw [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
        Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul, AlgHom.toLinearMap_apply,
        map_smul]
    | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, hx, hy]
  have heCod_coord_inl : ∀ (u : (V₁ ⊗[ℂ] T) × (Fin m → V₂ ⊗[ℂ] T)) (i₁ : I₁),
      (bW.baseChange T).repr (eCod u) (Sum.inl i₁) =
        (b₁.baseChange T).repr (TensorProduct.comm ℂ V₁ T u.1) i₁ := by
    intro u i₁
    obtain ⟨y, rfl⟩ := eCod.symm.surjective u
    rw [eCod.apply_symm_apply]
    induction y using TensorProduct.inductionOn with
    | tmul t w =>
      obtain ⟨v₁, f⟩ := w
      change (bW.baseChange T).repr (t ⊗ₜ[ℂ] (v₁, f)) (Sum.inl i₁) =
        (b₁.baseChange T).repr (t ⊗ₜ[ℂ] v₁) i₁
      rw [Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul,
        Module.Basis.prod_repr_inl]
    | add x y hx hy =>
      simp only [map_add, Prod.fst_add, Finsupp.add_apply, hx, hy]
  have heCod_coord_inr : ∀ (u : (V₁ ⊗[ℂ] T) × (Fin m → V₂ ⊗[ℂ] T)) (k : Fin m) (i₂ : I₂),
      (bW.baseChange T).repr (eCod u) (Sum.inr ⟨k, i₂⟩) =
        (b₂.baseChange T).repr (TensorProduct.comm ℂ V₂ T (u.2 k)) i₂ := by
    intro u k i₂
    obtain ⟨y, rfl⟩ := eCod.symm.surjective u
    rw [eCod.apply_symm_apply]
    induction y using TensorProduct.inductionOn with
    | tmul t w =>
      obtain ⟨v₁, f⟩ := w
      change (bW.baseChange T).repr (t ⊗ₜ[ℂ] (v₁, f)) (Sum.inr ⟨k, i₂⟩) =
        (b₂.baseChange T).repr (t ⊗ₜ[ℂ] f k) i₂
      rw [Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul,
        Module.Basis.prod_repr_inr, Pi.basis_repr]
    | add x y hx hy =>
      simp only [map_add, Prod.snd_add, Pi.add_apply, Finsupp.add_apply, hx, hy]
  have hsupp_tmul : ∀ {V I : Type} [AddCommGroup V] [Module ℂ V] [DecidableEq I]
      (c : Module.Basis I ℂ V) (H : Finset I) {j : I} (_hj : j ∈ H),
      IsBasisSupported c H (c j ⊗ₜ[ℂ] (1 : T)) := by
    intro V I _ _ _ c H j hj
    rw [isBasisSupported_iff]
    intro i hi
    rw [LinearMap.rTensor_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (by rintro rfl; exact hi hj), TensorProduct.zero_tmul]
  have hsupp_zero : ∀ {V I : Type} [AddCommGroup V] [Module ℂ V]
      (c : Module.Basis I ℂ V) (H : Finset I),
      IsBasisSupported c H (0 : V ⊗[ℂ] T) := by
    intro V I _ _ c H
    rw [isBasisSupported_iff]
    intro i _
    rw [map_zero]
  have hP_zero_inl : ∀ {j : I₀} (_hj : j ∈ H₀) {i₁ : I₁} (_hi₁ : i₁ ∉ H₁),
      p (P (Sum.inl i₁) j) = 0 := by
    intro j hj i₁ hi₁
    have hf1 := (hfor (b₀ j ⊗ₜ[ℂ] (1 : T)) (hsupp_tmul b₀ H₀ hj)).1
    rw [isBasisSupported_iff] at hf1
    have h0 := congrArg (TensorProduct.lid ℂ T) (hf1 i₁ hi₁)
    rw [map_zero, hlid_coord, hσ_coord] at h0
    have hPeq : P (Sum.inl i₁) j =
        (b₁.baseChange T).repr (TensorProduct.comm ℂ V₁ T (Ψ (b₀ j ⊗ₜ[ℂ] 1)).1) i₁ := by
      change (bW.baseChange T).repr (eCod (Ψ (TensorProduct.comm ℂ T V₀ (b₀.baseChange T j))))
          (Sum.inl i₁) = _
      rw [heCod_coord_inl, Module.Basis.baseChange_apply]
      rfl
    rw [← hp_σ, hPeq, h0, map_zero]
  have hP_zero_inr : ∀ {j : I₀} (_hj : j ∈ H₀) (k : Fin m) {i₂ : I₂} (_hi₂ : i₂ ∉ H₂),
      p (P (Sum.inr ⟨k, i₂⟩) j) = 0 := by
    intro j hj k i₂ hi₂
    have hf2 := (hfor (b₀ j ⊗ₜ[ℂ] (1 : T)) (hsupp_tmul b₀ H₀ hj)).2 k
    rw [isBasisSupported_iff] at hf2
    have h0 := congrArg (TensorProduct.lid ℂ T) (hf2 i₂ hi₂)
    rw [map_zero, hlid_coord, hσ_coord] at h0
    have hPeq : P (Sum.inr ⟨k, i₂⟩) j =
        (b₂.baseChange T).repr (TensorProduct.comm ℂ V₂ T ((Ψ (b₀ j ⊗ₜ[ℂ] 1)).2 k)) i₂ := by
      change (bW.baseChange T).repr (eCod (Ψ (TensorProduct.comm ℂ T V₀ (b₀.baseChange T j))))
          (Sum.inr ⟨k, i₂⟩) = _
      rw [heCod_coord_inr, Module.Basis.baseChange_apply]
      rfl
    rw [← hp_σ, hPeq, h0, map_zero]
  have hQ_zero_inl : ∀ {j₁ : I₁} (_hj₁ : j₁ ∈ H₁) {i : I₀} (_hi : i ∉ H₀),
      p (Q i (Sum.inl j₁)) = 0 := by
    intro j₁ hj₁ i hi
    let w : (V₁ ⊗[ℂ] T) × (Fin m → V₂ ⊗[ℂ] T) := (b₁ j₁ ⊗ₜ[ℂ] (1 : T), 0)
    have hinv0 := hinv w (hsupp_tmul b₁ H₁ hj₁) (fun _ => hsupp_zero b₂ H₂)
    rw [isBasisSupported_iff] at hinv0
    have h0 := congrArg (TensorProduct.lid ℂ T) (hinv0 i hi)
    rw [map_zero, hlid_coord, hσ_coord] at h0
    have hbw : eCod.symm (bW.baseChange T (Sum.inl j₁)) = w := by
      rw [Module.Basis.baseChange_apply]
      have h1 : bW (Sum.inl j₁) = (b₁ j₁, 0) :=
        Prod.ext (Module.Basis.prod_apply_inl_fst _ _ _) (Module.Basis.prod_apply_inl_snd _ _ _)
      rw [h1]
      apply Prod.ext
      · rfl
      · funext l
        change (0 : V₂) ⊗ₜ[ℂ] (1 : T) = 0
        exact TensorProduct.zero_tmul _ _
    have hQeq : Q i (Sum.inl j₁) =
        (b₀.baseChange T).repr (TensorProduct.comm ℂ V₀ T (Ψ.symm w)) i := by
      change (b₀.baseChange T).repr
          (TensorProduct.comm ℂ V₀ T (Ψ.symm (eCod.symm (bW.baseChange T (Sum.inl j₁))))) i = _
      rw [hbw]
    rw [← hp_σ, hQeq, h0, map_zero]
  have hQ_zero_inr : ∀ (k : Fin m) {j₂ : I₂} (_hj₂ : j₂ ∈ H₂) {i : I₀} (_hi : i ∉ H₀),
      p (Q i (Sum.inr ⟨k, j₂⟩)) = 0 := by
    intro k j₂ hj₂ i hi
    let w : (V₁ ⊗[ℂ] T) × (Fin m → V₂ ⊗[ℂ] T) := (0, Pi.single k (b₂ j₂ ⊗ₜ[ℂ] (1 : T)))
    have hw2 : ∀ l : Fin m, IsBasisSupported b₂ H₂ (w.2 l) := by
      intro l
      by_cases hlk : l = k
      · subst hlk
        simpa [w, Pi.single_eq_same] using hsupp_tmul b₂ H₂ hj₂
      · simpa [w, Pi.single_eq_of_ne hlk] using hsupp_zero b₂ H₂
    have hinv0 := hinv w (hsupp_zero b₁ H₁) hw2
    rw [isBasisSupported_iff] at hinv0
    have h0 := congrArg (TensorProduct.lid ℂ T) (hinv0 i hi)
    rw [map_zero, hlid_coord, hσ_coord] at h0
    have hbw : eCod.symm (bW.baseChange T (Sum.inr ⟨k, j₂⟩)) = w := by
      rw [Module.Basis.baseChange_apply]
      have h1 : bW (Sum.inr ⟨k, j₂⟩) = (0, Pi.single k (b₂ j₂)) :=
        Prod.ext (Module.Basis.prod_apply_inr_fst _ _ _)
          ((Module.Basis.prod_apply_inr_snd _ _ _).trans (Pi.basis_apply _ _))
      rw [h1]
      apply Prod.ext
      · change (0 : V₁) ⊗ₜ[ℂ] (1 : T) = 0
        rw [TensorProduct.zero_tmul]
      · funext l
        change (Pi.single (M := fun _ => V₂) k (b₂ j₂) l) ⊗ₜ[ℂ] (1 : T) = w.2 l
        by_cases hlk : l = k
        · subst hlk; simp [w, Pi.single_eq_same]
        · simp [w, Pi.single_eq_of_ne hlk]
    have hQeq : Q i (Sum.inr ⟨k, j₂⟩) =
        (b₀.baseChange T).repr (TensorProduct.comm ℂ V₀ T (Ψ.symm w)) i := by
      change (b₀.baseChange T).repr
          (TensorProduct.comm ℂ V₀ T (Ψ.symm (eCod.symm (bW.baseChange T (Sum.inr ⟨k, j₂⟩))))) i = _
      rw [hbw]
    rw [← hp_σ, hQeq, h0, map_zero]
  have hmem_span_coord : ∀ {V I : Type} [AddCommGroup V] [Module ℂ V] [DecidableEq I]
      (c : Module.Basis I ℂ V) (H : Finset I) {v : V} (_hv : v ∈ Submodule.span ℂ (c '' (H : Set I)))
      {j : I} (_hj : j ∉ H), c.repr v j = 0 := by
    intro V I _ _ _ c H v hv j hj
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨a, ha, rfl⟩
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne (by rintro rfl; exact hj ha)]
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro r x _ hx; simp [hx]
  constructor
  · intro v hv
    refine Submodule.sum_mem _ fun a _ => ?_
    cases a with
    | inl i₁ =>
      by_cases hi₁ : i₁ ∈ H₁
      · have hmemW : bW (Sum.inl i₁) ∈ UW := by
          have h1 : bW (Sum.inl i₁) = (b₁ i₁, 0) :=
            Prod.ext (Module.Basis.prod_apply_inl_fst _ _ _) (Module.Basis.prod_apply_inl_snd _ _ _)
          rw [h1]
          exact ⟨Submodule.subset_span ⟨i₁, hi₁, rfl⟩, Submodule.zero_mem _⟩
        exact Submodule.tmul_mem_baseChange_of_mem _ hmemW
      · have hcoeff : (P.map p *ᵥ fun j => algebraMap ℂ S (b₀.repr v j)) (Sum.inl i₁) = 0 := by
          rw [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : j ∈ H₀
          · simp [hP_zero_inl hj hi₁]
          · simp [hmem_span_coord b₀ H₀ hv hj]
        rw [hcoeff, TensorProduct.zero_tmul]
        exact Submodule.zero_mem _
    | inr ki₂ =>
      obtain ⟨k, i₂⟩ := ki₂
      by_cases hi₂ : i₂ ∈ H₂
      · have hmemW : bW (Sum.inr ⟨k, i₂⟩) ∈ UW := by
          have h1 : bW (Sum.inr ⟨k, i₂⟩) = (0, Pi.single k (b₂ i₂)) :=
            Prod.ext (Module.Basis.prod_apply_inr_fst _ _ _)
              ((Module.Basis.prod_apply_inr_snd _ _ _).trans (Pi.basis_apply _ _))
          rw [h1]
          refine ⟨Submodule.zero_mem _, fun l _ => ?_⟩
          dsimp only
          by_cases hlk : l = k
          · subst hlk
            rw [Pi.single_eq_same]
            exact Submodule.subset_span ⟨i₂, hi₂, rfl⟩
          · rw [Pi.single_eq_of_ne hlk]
            exact Submodule.zero_mem _
        exact Submodule.tmul_mem_baseChange_of_mem _ hmemW
      · have hcoeff : (P.map p *ᵥ fun j => algebraMap ℂ S (b₀.repr v j)) (Sum.inr ⟨k, i₂⟩) = 0 := by
          rw [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : j ∈ H₀
          · simp [hP_zero_inr hj k hi₂]
          · simp [hmem_span_coord b₀ H₀ hv hj]
        rw [hcoeff, TensorProduct.zero_tmul]
        exact Submodule.zero_mem _
  · intro w hw
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ H₀
    · exact Submodule.tmul_mem_baseChange_of_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    · have hcoeff : (Q.map p *ᵥ fun j => algebraMap ℂ S (bW.repr w j)) i = 0 := by
        rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
        have h1 : ∑ j₁ : I₁, Q.map p i (Sum.inl j₁) * algebraMap ℂ S (bW.repr w (Sum.inl j₁)) = 0 := by
          refine Finset.sum_eq_zero fun j₁ _ => ?_
          by_cases hj₁ : j₁ ∈ H₁
          · simp [hQ_zero_inl hj₁ hi]
          · rw [Module.Basis.prod_repr_inl, hmem_span_coord b₁ H₁ hw.1 hj₁, map_zero, mul_zero]
        have h2 : ∑ j₂ : Σ _ : Fin m, I₂,
            Q.map p i (Sum.inr j₂) * algebraMap ℂ S (bW.repr w (Sum.inr j₂)) = 0 := by
          refine Finset.sum_eq_zero fun ⟨k, j₂⟩ _ => ?_
          by_cases hj₂ : j₂ ∈ H₂
          · simp [hQ_zero_inr k hj₂ hi]
          · rw [Module.Basis.prod_repr_inr, Pi.basis_repr,
              hmem_span_coord b₂ H₂ (hw.2 k (Set.mem_univ k)) hj₂, map_zero, mul_zero]
        rw [h1, h2, add_zero]
      rw [hcoeff, TensorProduct.zero_tmul]
      exact Submodule.zero_mem _

/-- Abstract restricted-column invariance for the weight-two Hodge subspace (`weightTwo = true`):
if `z` is central in `T`, `p : T →ₗ[ℂ] S` kills `z * _` and absorbs `σ₀`, and the `z = 0`
`σ₀`-specialization of `Ψ` maps `VXt.baseChange ΛA` bijectively onto `VW.baseChange ΛA`, then
`P.map p` maps columns from `VXt` into `VW.baseChange S` and `Q.map p` maps columns from `VW`
into `VXt.baseChange S`. -/
theorem restricted_columns_of_weightTwo
    {T S V₀ V₁ V₂ : Type}
    [Ring T] [Algebra ℂ T] [CommRing S] [Algebra ℂ S]
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {m LX LXt LZ : ℕ}
    (b₀ : Module.Basis (Fin LXt) ℂ V₀)
    (b₁ : Module.Basis (Fin LX) ℂ V₁)
    (b₂ : Module.Basis (Fin LZ) ℂ V₂)
    (z : T) (hz_central : ∀ x : T, x * z = z * x)
    (σ₀ : T →ₐ[ℂ] T) (hz : σ₀ z = z)
    (p : T →ₗ[ℂ] S) (hp_z : ∀ x : T, p (z * x) = 0) (hp_σ : ∀ x : T, p (σ₀ x) = p x)
    (Ψ : V₀ ⊗[ℂ] T ≃ₗ[ℂ] (V₁ ⊗[ℂ] T) × (Fin m → V₂ ⊗[ℂ] T))
    (hΨ : ∀ (f : T) (y : V₀ ⊗[ℂ] T),
      Ψ (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) y) =
        (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) (Ψ y).1,
          fun j => LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) ((Ψ y).2 j)))
    (VXt : Submodule ℂ V₀) (VW : Submodule ℂ (V₁ × (Fin m → V₂)))
    (hBij : IsWeightTwoSpecializationBijective z σ₀ hz b₀ b₁ b₂ Ψ VXt VW) :
    let W' := V₁ × (Fin m → V₂)
    let bW : Module.Basis (Fin LX ⊕ Σ _ : Fin m, Fin LZ) ℂ W' :=
      b₁.prod (Pi.basis fun _ : Fin m => b₂)
    let eCod : ((V₁ ⊗[ℂ] T) × (Fin m → (V₂ ⊗[ℂ] T))) ≃ₗ[ℂ] (T ⊗[ℂ] W') :=
      ((LinearEquiv.prodCongr (TensorProduct.comm ℂ V₁ T)
          (LinearEquiv.piCongrRight fun _ => TensorProduct.comm ℂ V₂ T)).trans
        (LinearEquiv.prodCongr (LinearEquiv.refl ℂ _)
          (TensorProduct.piRight ℂ ℂ T (fun _ : Fin m => V₂)).symm)).trans
        (TensorProduct.prodRight ℂ ℂ T V₁ (Fin m → V₂)).symm
    let ΨC : T ⊗[ℂ] V₀ ≃ₗ[ℂ] T ⊗[ℂ] W' := ((TensorProduct.comm ℂ T V₀).trans Ψ).trans eCod
    let P : Matrix (Fin LX ⊕ Σ _ : Fin m, Fin LZ) (Fin LXt) T :=
      fun i j => (bW.baseChange T).repr (ΨC (b₀.baseChange T j)) i
    let Q : Matrix (Fin LXt) (Fin LX ⊕ Σ _ : Fin m, Fin LZ) T :=
      fun i j => (b₀.baseChange T).repr (ΨC.symm (bW.baseChange T j)) i
    (∀ v ∈ VXt,
      (∑ a : Fin LX ⊕ Σ _ : Fin m, Fin LZ,
        (P.map p *ᵥ fun j => algebraMap ℂ S (b₀.repr v j)) a ⊗ₜ[ℂ] bW a) ∈ VW.baseChange S) ∧
    (∀ w ∈ VW,
      (∑ a : Fin LXt,
        (Q.map p *ᵥ fun j => algebraMap ℂ S (bW.repr w j)) a ⊗ₜ[ℂ] b₀ a) ∈ VXt.baseChange S) := by
  intro W' bW eCod ΨC P Q
  let rel : T → T → Prop := fun x y => x = z ∧ y = 0
  let Λ := RingQuot rel
  let ev₀ : T →ₐ[ℂ] Λ := RingQuot.mkAlgHom ℂ rel
  let descend (s : T →ₐ[ℂ] T) (hs : s z = z) : Λ →ₐ[ℂ] Λ :=
    RingQuot.liftAlgHom ℂ ⟨ev₀.comp s, by
      rintro x y ⟨hx, hy⟩
      change ev₀ (s x) = ev₀ (s y)
      rw [hx, hy, hs, map_zero]
      exact RingQuot.mkAlgHom_rel ℂ (show rel z 0 from ⟨rfl, rfl⟩)⟩
  let restrictBulk : Λ →ₐ[ℂ] Λ := descend σ₀ hz
  let ΛA := restrictBulk.range
  let c : RingCon T :=
    { r := fun x y => ∃ d : T, x - y = z * d
      iseqv :=
        ⟨fun x => ⟨0, by simp⟩,
         fun ⟨d, hd⟩ => ⟨-d, by rw [mul_neg, ← hd, neg_sub]⟩,
         fun ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ => ⟨d₁ + d₂, by rw [mul_add, ← hd₁, ← hd₂]; abel⟩⟩
      add' := fun ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ => ⟨d₁ + d₂, by rw [mul_add, ← hd₁, ← hd₂]; abel⟩
      mul' := fun {a₁ b₁ a₂ b₂} ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ =>
        ⟨d₁ * a₂ + b₁ * d₂, by
          calc
            a₁ * a₂ - b₁ * b₂ = (a₁ - b₁) * a₂ + b₁ * (a₂ - b₂) := by
              rw [sub_mul, mul_sub]; abel
            _ = (z * d₁) * a₂ + b₁ * (z * d₂) := by rw [hd₁, hd₂]
            _ = z * (d₁ * a₂) + (b₁ * z) * d₂ := by rw [mul_assoc, mul_assoc]
            _ = z * (d₁ * a₂) + (z * b₁) * d₂ := by rw [hz_central b₁]
            _ = z * (d₁ * a₂ + b₁ * d₂) := by rw [mul_assoc, ← mul_add]⟩ }
  let qHom : Λ →+* c.Quotient := RingQuot.lift ⟨c.mk', by
    rintro x y ⟨rfl, rfl⟩
    exact (RingCon.eq c).mpr ⟨1, by simp⟩⟩
  let pQuot : c.Quotient → S := Quotient.lift p fun x y ⟨d, hd⟩ => by
    apply sub_eq_zero.mp
    rw [← map_sub, hd, hp_z]
  have hp_ev₀ : ∀ x : T, pQuot (qHom (ev₀ x)) = p x := by
    intro x
    have h1 : qHom (ev₀ x) = c.mk' x := by
      change RingQuot.lift _ (RingQuot.mkAlgHom ℂ rel x) = c.mk' x
      rw [show RingQuot.mkAlgHom ℂ rel x = RingQuot.mkRingHom rel x from
        congrArg (fun f : T →+* Λ => f x) (RingQuot.mkAlgHom_coe ℂ rel)]
      exact RingQuot.lift_mkRingHom_apply _ _ x
    rw [h1]
    rfl
  let p_Λ : Λ →ₗ[ℂ] S :=
    { toFun := fun u => pQuot (qHom u)
      map_add' := fun u v => by
        obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ rel u
        obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ rel v
        rw [← map_add, hp_ev₀, hp_ev₀, hp_ev₀, map_add]
      map_smul' := fun r u => by
        obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ rel u
        rw [← map_smul, hp_ev₀, hp_ev₀, map_smul]
        rfl }
  have hp_Λ_ev₀ : ∀ x : T, p_Λ (ev₀ x) = p x := hp_ev₀
  have hp_Λ_restrict : ∀ x : T, p_Λ (restrictBulk (ev₀ x)) = p x := by
    intro x
    have hdesc : restrictBulk (ev₀ x) = ev₀ (σ₀ x) :=
      RingQuot.liftAlgHom_mkAlgHom_apply ℂ (ev₀.comp σ₀) _ x
    rw [hdesc, hp_Λ_ev₀, hp_σ]
  let Ψ₀ : Λ ⊗[ℂ] V₀ →ₗ[Λ] Λ ⊗[ℂ] W' :=
    (Finsupp.linearCombination Λ fun j => ∑ a, ev₀ (P a j) • bW.baseChange Λ a).comp
      (b₀.baseChange Λ).repr.toLinearMap
  have hΨ₀_apply : ∀ j, Ψ₀ (b₀.baseChange Λ j) = ∑ a, ev₀ (P a j) • bW.baseChange Λ a := by
    intro j
    change Finsupp.linearCombination Λ (fun j => ∑ a, ev₀ (P a j) • bW.baseChange Λ a)
      ((b₀.baseChange Λ).repr (b₀.baseChange Λ j)) = _
    rw [Module.Basis.repr_self, Finsupp.linearCombination_single, one_smul]
  have hΨ₀ : ∀ i j, (bW.baseChange Λ).repr (Ψ₀ (b₀.baseChange Λ j)) i = ev₀ (P i j) := by
    intro i j
    rw [hΨ₀_apply j]
    change (bW.baseChange Λ).coord i (∑ a, ev₀ (P a j) • bW.baseChange Λ a) = ev₀ (P i j)
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro k _ hki
      rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hki.symm, smul_eq_mul, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  let P_ΛA : ΛA ⊗[ℂ] V₀ →ₗ[ΛA] ΛA ⊗[ℂ] W' :=
    (Finsupp.linearCombination ΛA fun j =>
        ∑ a, restrictBulk.rangeRestrict (ev₀ (P a j)) • bW.baseChange ΛA a).comp
      (b₀.baseChange ΛA).repr.toLinearMap
  have hP_ΛA_apply : ∀ j, P_ΛA (b₀.baseChange ΛA j) =
      ∑ a, restrictBulk.rangeRestrict (ev₀ (P a j)) • bW.baseChange ΛA a := by
    intro j
    change Finsupp.linearCombination ΛA
      (fun j => ∑ a, restrictBulk.rangeRestrict (ev₀ (P a j)) • bW.baseChange ΛA a)
      ((b₀.baseChange ΛA).repr (b₀.baseChange ΛA j)) = _
    rw [Module.Basis.repr_self, Finsupp.linearCombination_single, one_smul]
  have hP_ΛA : ∀ i j,
      (bW.baseChange ΛA).repr (P_ΛA (b₀.baseChange ΛA j)) i =
        restrictBulk.rangeRestrict ((bW.baseChange Λ).repr (Ψ₀ (b₀.baseChange Λ j)) i) := by
    intro i j
    rw [hΨ₀ i j, hP_ΛA_apply j]
    change (bW.baseChange ΛA).coord i
      (∑ a, restrictBulk.rangeRestrict (ev₀ (P a j)) • bW.baseChange ΛA a) = _
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro k _ hki
      rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hki.symm, smul_eq_mul, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hBij' := (isWeightTwoSpecializationBijective_iff z σ₀ hz b₀ b₁ b₂ Ψ VXt VW).mp hBij
    Ψ₀ hΨ₀ P_ΛA hP_ΛA
  obtain ⟨ΨA, hΨA, -⟩ := hodgeWeightRestriction_equivarianceBridge b₀ b₁ b₂ Ψ hΨ
  have hΨA_symm : ∀ y : T ⊗[ℂ] W', ΨA.symm y = ΨC.symm y := by
    intro y
    apply ΨC.injective
    rw [ΨC.apply_symm_apply, ← hΨA, ΨA.apply_symm_apply]
  obtain ⟨eP, heP_eq, heP_symm⟩ := hodgeWeightRestrictionChild4 b₀ bW
    ev₀.toRingHom restrictBulk.rangeRestrict.toRingHom ΨA P_ΛA
    (fun i j => (hP_ΛA i j).trans (by rw [hΨ₀ i j, hΨA]; rfl))
  have heP_apply : ∀ y, eP y = P_ΛA y := fun y => congrArg (fun f : _ →ₗ[ΛA] _ => f y) heP_eq
  let p_ΛA : ΛA →ₗ[ℂ] S := p_Λ.comp ΛA.val.toLinearMap
  have hrTensor_baseChange : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (M : Submodule ℂ V)
      (x : ΛA ⊗[ℂ] V), x ∈ M.baseChange ΛA →
        LinearMap.rTensor V p_ΛA x ∈ M.baseChange S := by
    intro V _ _ M x ⟨y, hy⟩
    rw [← hy]
    clear hy x
    refine ⟨LinearMap.rTensor M p_ΛA y, ?_⟩
    induction y using TensorProduct.inductionOn with
    | tmul c u => rfl
    | add y₁ y₂ hy₁ hy₂ =>
      change M.subtype.baseChange S (LinearMap.rTensor M p_ΛA (y₁ + y₂)) =
        LinearMap.rTensor V p_ΛA (M.subtype.baseChange ΛA (y₁ + y₂))
      rw [map_add, map_add, map_add, map_add, hy₁, hy₂]
  constructor
  · intro v hv
    have hv_mem : (1 : ΛA) ⊗ₜ[ℂ] v ∈ VXt.baseChange ΛA := Submodule.tmul_mem_baseChange_of_mem 1 hv
    have hPv_mem : P_ΛA ((1 : ΛA) ⊗ₜ[ℂ] v) ∈ VW.baseChange ΛA := hBij'.1 hv_mem
    have hpush := hrTensor_baseChange VW _ hPv_mem
    have hcalc : LinearMap.rTensor W' p_ΛA (P_ΛA ((1 : ΛA) ⊗ₜ[ℂ] v)) =
        ∑ a : Fin LX ⊕ Σ _ : Fin m, Fin LZ,
          (P.map p *ᵥ fun j => algebraMap ℂ S (b₀.repr v j)) a ⊗ₜ[ℂ] bW a := by
      have hv_exp : (1 : ΛA) ⊗ₜ[ℂ] v =
          ∑ j : Fin LXt, algebraMap ℂ ΛA (b₀.repr v j) • b₀.baseChange ΛA j := by
        conv_lhs => rw [← b₀.sum_repr v]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Module.Basis.baseChange_apply, TensorProduct.tmul_smul, algebraMap_smul]
      rw [hv_exp, map_sum, map_sum]
      have hterm : ∀ j : Fin LXt,
          LinearMap.rTensor W' p_ΛA (P_ΛA (algebraMap ℂ ΛA (b₀.repr v j) • b₀.baseChange ΛA j)) =
            ∑ a : Fin LX ⊕ Σ _ : Fin m, Fin LZ,
              (p (P a j) * algebraMap ℂ S (b₀.repr v j)) ⊗ₜ[ℂ] bW a := by
        intro j
        rw [map_smul, algebraMap_smul, map_smul, hP_ΛA_apply j, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
          LinearMap.rTensor_tmul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
        congr 1
        congr 1
        exact hp_Λ_restrict (P a j)
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mulVec, dotProduct, TensorProduct.sum_tmul]
      rfl
    rwa [hcalc] at hpush
  · intro w hw
    have hw_mem : (1 : ΛA) ⊗ₜ[ℂ] w ∈ VW.baseChange ΛA := Submodule.tmul_mem_baseChange_of_mem 1 hw
    obtain ⟨u, hu_mem, hu_eq⟩ := hBij'.2.2 hw_mem
    have hsymm_eq : eP.symm ((1 : ΛA) ⊗ₜ[ℂ] w) = u := by
      apply eP.injective
      rw [eP.apply_symm_apply, heP_apply, hu_eq]
    have hQw_mem : eP.symm ((1 : ΛA) ⊗ₜ[ℂ] w) ∈ VXt.baseChange ΛA := hsymm_eq ▸ hu_mem
    have hpush := hrTensor_baseChange VXt _ hQw_mem
    have hcalc : LinearMap.rTensor V₀ p_ΛA (eP.symm ((1 : ΛA) ⊗ₜ[ℂ] w)) =
        ∑ a : Fin LXt,
          (Q.map p *ᵥ fun j => algebraMap ℂ S (bW.repr w j)) a ⊗ₜ[ℂ] b₀ a := by
      have hw_exp : (1 : ΛA) ⊗ₜ[ℂ] w =
          ∑ j : Fin LX ⊕ Σ _ : Fin m, Fin LZ,
            algebraMap ℂ ΛA (bW.repr w j) • bW.baseChange ΛA j := by
        conv_lhs => rw [← bW.sum_repr w]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Module.Basis.baseChange_apply, TensorProduct.tmul_smul, algebraMap_smul]
      rw [hw_exp]
      change LinearMap.rTensor V₀ p_ΛA (eP.symm.toLinearMap _) = _
      rw [map_sum, map_sum]
      have hterm : ∀ j : Fin LX ⊕ Σ _ : Fin m, Fin LZ,
          LinearMap.rTensor V₀ p_ΛA
              (eP.symm.toLinearMap (algebraMap ℂ ΛA (bW.repr w j) • bW.baseChange ΛA j)) =
            ∑ a : Fin LXt, (p (Q a j) * algebraMap ℂ S (bW.repr w j)) ⊗ₜ[ℂ] b₀ a := by
        intro j
        rw [map_smul, algebraMap_smul, map_smul]
        change (bW.repr w j) • LinearMap.rTensor V₀ p_ΛA (eP.symm (bW.baseChange ΛA j)) = _
        conv_lhs => rw [← (b₀.baseChange ΛA).sum_repr (eP.symm (bW.baseChange ΛA j))]
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hcoeff_a : (b₀.baseChange ΛA).repr (eP.symm (bW.baseChange ΛA j)) a =
            restrictBulk.rangeRestrict (ev₀ (Q a j)) := by
          rw [heP_symm j a, hΨA_symm]
          rfl
        rw [hcoeff_a, Module.Basis.baseChange_apply, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one, LinearMap.rTensor_tmul, TensorProduct.smul_tmul',
          Algebra.smul_def, mul_comm]
        congr 1
        congr 1
        exact hp_Λ_restrict (Q a j)
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mulVec, dotProduct, TensorProduct.sum_tmul]
      rfl
    rwa [hcalc] at hpush

/-- Assembling column-inclusion hypotheses `hfor` and `hinv` into left-inverse retraction
matrices `L_mat` and `R_mat` fixing `P' * B'` and `Q' * C'`, over plain vector-space
variables. -/
theorem restrictedColumns_retraction_assembly
    {S V₀ V₁ V₂ JH0 JH1 JH2 : Type} [CommRing S] [Algebra ℂ S]
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    [Fintype JH0] [DecidableEq JH0] [Fintype JH1] [DecidableEq JH1] [Fintype JH2] [DecidableEq JH2]
    {m L0 L1 L2 : ℕ}
    (b₀ : Module.Basis (Fin (L0 + 1)) ℂ V₀)
    (b₁ : Module.Basis (Fin (L1 + 1)) ℂ V₁)
    (b₂ : Module.Basis (Fin (L2 + 1)) ℂ V₂)
    (U₀ : Submodule ℂ V₀) (U₁ : Submodule ℂ V₁) (U₂ : Submodule ℂ V₂)
    (c₀ : Module.Basis JH0 ℂ U₀) (c₁ : Module.Basis JH1 ℂ U₁) (c₂ : Module.Basis JH2 ℂ U₂)
    (P' : Matrix (Fin (L1 + 1) ⊕ Σ _ : Fin m, Fin (L2 + 1)) (Fin (L0 + 1)) S)
    (Q' : Matrix (Fin (L0 + 1)) (Fin (L1 + 1) ⊕ Σ _ : Fin m, Fin (L2 + 1)) S)
    (hfor : ∀ v ∈ U₀,
      let bW' := b₁.prod (Pi.basis fun _ : Fin m => b₂)
      let UW' := U₁.prod (Submodule.pi Set.univ fun _ : Fin m => U₂)
      (∑ a : Fin (L1 + 1) ⊕ Σ _ : Fin m, Fin (L2 + 1),
        (P' *ᵥ fun j => algebraMap ℂ S (b₀.repr v j)) a ⊗ₜ[ℂ] bW' a) ∈ UW'.baseChange S)
    (hinv : ∀ w ∈ U₁.prod (Submodule.pi Set.univ fun _ : Fin m => U₂),
      let bW' := b₁.prod (Pi.basis fun _ : Fin m => b₂)
      (∑ a : Fin (L0 + 1),
        (Q' *ᵥ fun j => algebraMap ℂ S (bW'.repr w j)) a ⊗ₜ[ℂ] b₀ a) ∈ U₀.baseChange S) :
    let bW' := b₁.prod (Pi.basis fun _ : Fin m => b₂)
    let vW' : (JH1 ⊕ (JH2 × Fin m)) → V₁ × (Fin m → V₂) :=
      Sum.elim (fun i => ((c₁ i).val, 0)) (fun ij => (0, Pi.single ij.2 (c₂ ij.1).val))
    let B' : Matrix (Fin (L0 + 1)) JH0 S :=
      Matrix.of fun a j => algebraMap ℂ S (b₀.repr (c₀ j).val a)
    let C' : Matrix (Fin (L1 + 1) ⊕ Σ _ : Fin m, Fin (L2 + 1)) (JH1 ⊕ (JH2 × Fin m)) S :=
      Matrix.of fun a k => algebraMap ℂ S (bW'.repr (vW' k) a)
    ∃ (L_mat : Matrix JH0 (Fin (L0 + 1)) S)
      (R_mat : Matrix (JH1 ⊕ (JH2 × Fin m)) (Fin (L1 + 1) ⊕ Σ _ : Fin m, Fin (L2 + 1)) S),
      L_mat * B' = 1 ∧ R_mat * C' = 1 ∧
      (C' * R_mat) * (P' * B') = P' * B' ∧
      (B' * L_mat) * (Q' * C') = Q' * C' := by
  intro bW' vW' B' C'
  let UW' : Submodule ℂ (V₁ × (Fin m → V₂)) :=
    U₁.prod (Submodule.pi Set.univ fun _ : Fin m => U₂)
  let ePi : (Fin m → U₂) ≃ₗ[ℂ] Submodule.pi Set.univ (fun _ : Fin m => U₂) :=
    { toFun := fun f => ⟨fun k => (f k).val, fun k _ => (f k).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f k => ⟨f.1 k, f.2 k (Set.mem_univ k)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eProd : (U₁ × (Fin m → U₂)) ≃ₗ[ℂ] UW' :=
    { toFun := fun x => ⟨(x.1.val, (ePi x.2).val), ⟨x.1.2, (ePi x.2).2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => (⟨y.1.1, y.2.1⟩, ePi.symm ⟨y.1.2, y.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eIdx : (JH1 ⊕ Σ _ : Fin m, JH2) ≃ (JH1 ⊕ (JH2 × Fin m)) :=
    Equiv.sumCongr (Equiv.refl JH1)
      ((Equiv.sigmaEquivProd (Fin m) JH2).trans (Equiv.prodComm (Fin m) JH2))
  let bPi2 : Module.Basis (Σ _ : Fin m, JH2) ℂ (Fin m → U₂) := Pi.basis fun _ : Fin m => c₂
  let cW : Module.Basis (JH1 ⊕ (JH2 × Fin m)) ℂ UW' :=
    ((c₁.prod bPi2).map eProd).reindex eIdx
  have hcW_val : ∀ k, (cW k).val = vW' k := by
    intro k
    cases k with
    | inl i =>
      have hcw : cW (Sum.inl i) = eProd ((c₁.prod bPi2) (Sum.inl i)) := by
        rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
        rfl
      rw [hcw]
      apply Prod.ext
      · exact congrArg Subtype.val (Module.Basis.prod_apply_inl_fst c₁ bPi2 i)
      · funext l
        have h0 : ((c₁.prod bPi2) (Sum.inl i)).2 l = (0 : U₂) :=
          congrFun (Module.Basis.prod_apply_inl_snd c₁ bPi2 i) l
        exact congrArg Subtype.val h0
    | inr jk =>
      obtain ⟨j, k⟩ := jk
      have hcw : cW (Sum.inr (j, k)) = eProd ((c₁.prod bPi2) (Sum.inr ⟨k, j⟩)) := by
        rw [Module.Basis.reindex_apply, Module.Basis.map_apply]
        rfl
      rw [hcw]
      apply Prod.ext
      · exact congrArg Subtype.val (Module.Basis.prod_apply_inr_fst c₁ bPi2 ⟨k, j⟩)
      · funext l
        have h2 : ((c₁.prod bPi2) (Sum.inr ⟨k, j⟩)).2 l = Pi.single (M := fun _ => U₂) k (c₂ j) l :=
          congrFun ((Module.Basis.prod_apply_inr_snd c₁ bPi2 ⟨k, j⟩).trans
            (Pi.basis_apply (fun _ : Fin m => c₂) ⟨k, j⟩)) l
        change (((c₁.prod bPi2) (Sum.inr ⟨k, j⟩)).2 l).val = Pi.single (M := fun _ => V₂) k (c₂ j).val l
        rw [h2]
        by_cases hlk : l = k
        · subst hlk
          rw [Pi.single_eq_same, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hlk, Pi.single_eq_of_ne hlk]
          rfl
  have hC'_eq : (Matrix.of fun a k => algebraMap ℂ S (bW'.repr (cW k).val a)) = C' := by
    ext a k
    simp only [Matrix.of_apply, hcW_val k, C']
  obtain ⟨L_mat, hLB, hLfix⟩ :=
    linear_retraction_matrix (S := S) (J := JH1 ⊕ (JH2 × Fin m)) b₀ U₀ c₀
  obtain ⟨R_mat, hRC, hRfix⟩ :=
    linear_retraction_matrix (S := S) (J := JH0) bW' UW' cW
  rw [hC'_eq] at hRC hRfix
  refine ⟨L_mat, R_mat, hLB, hRC, ?_, ?_⟩
  · refine hRfix (P' * B') fun j => ?_
    have hcol : ∀ a, (P' * B') a j = (P' *ᵥ fun i => algebraMap ℂ S (b₀.repr (c₀ j).val i)) a :=
      fun _ => rfl
    simp_rw [hcol]
    exact hfor (c₀ j).val (c₀ j).2
  · refine hLfix (Q' * C') fun k => ?_
    have hcol : ∀ a, (Q' * C') a k = (Q' *ᵥ fun i => algebraMap ℂ S (bW'.repr (vW' k) i)) a :=
      fun _ => rfl
    simp_rw [hcol]
    exact hinv (vW' k) (hcW_val k ▸ (cW k).2)

/-- Identifying the image of a submodule with a finite basis `φU` under a linear equivalence
`toV` with the span of the subset `eV '' H_set` when `idx_e` matches `φU` with `eV`. -/
theorem submodule_map_eq_span_of_basis_match
    {V V_ulift : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V_ulift] [Module ℂ V_ulift] {L_n s_n : ℕ}
    (toV : V_ulift ≃ₗ[ℂ] V) (U_ulift : Submodule ℂ V_ulift)
    (φU : Module.Basis (Fin (s_n + 1)) ℂ U_ulift)
    (eV : Module.Basis (Fin (L_n + 1)) ℂ V)
    (H_set : Finset (Fin (L_n + 1))) (idx_e : Fin (s_n + 1) ≃ H_set)
    (hmatch : ∀ i, eV (idx_e i).1 = toV (φU i).val) :
    U_ulift.map toV.toLinearMap = Submodule.span ℂ (eV '' (H_set : Set (Fin (L_n + 1)))) := by
  apply le_antisymm
  · rintro _ ⟨u, hu, rfl⟩
    have hrepr : u = ∑ i : Fin (s_n + 1), φU.repr ⟨u, hu⟩ i • (φU i).val := by
      have h1 := congrArg Subtype.val (φU.sum_repr ⟨u, hu⟩).symm
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h1
    rw [hrepr, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    change toV (φU i).val ∈ _
    rw [← hmatch i]
    exact Submodule.subset_span ⟨(idx_e i).1, (idx_e i).2, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    let i := idx_e.symm ⟨a, ha⟩
    have hi : (idx_e i).1 = a := congrArg Subtype.val (idx_e.apply_symm_apply ⟨a, ha⟩)
    rw [← hi, hmatch i]
    exact ⟨(φU i).val, (φU i).2, rfl⟩

end HodgeAtoms
