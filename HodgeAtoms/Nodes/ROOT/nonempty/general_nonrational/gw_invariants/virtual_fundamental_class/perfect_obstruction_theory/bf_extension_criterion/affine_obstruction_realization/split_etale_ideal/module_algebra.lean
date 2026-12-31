module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.IsTensorProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.split_etale_tensor_ker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.tensor_transport

public section

open scoped TensorProduct
open TrivSqZeroExt (inl inr)

namespace HodgeAtoms.Stack

universe u v

/-- The module of a square-zero kernel is `J`: if `φ` cuts out the first coordinate of the
split extension `R ⊕ J` and `m` maps a module `M` injectively onto the kernel of `φ`,
semilinearly in `φ`, then `M` is `J`, with scalars transported along `w`. Step of
`split_square_zero_etale_ideal`. -/
theorem splitEtale_terminal_equiv
    {R : Type u} {S' : Type v} [CommRing R] [CommRing S']
    {J : Type u} [AddCommGroup J] [Module R J] [Module Rᵐᵒᵖ J] [IsCentralScalar R J]
    {A : Type v} [CommRing A] {M : Type v} [AddCommGroup M] [Module S' M]
    (γ : TrivSqZeroExt R J ≃+* A) (φ : A →+* S') (w : R ≃+* S')
    (hφ : ∀ x, φ (γ x) = w x.fst) (m : M →+ A) (hm : Function.Injective m)
    (hrange : ∀ a, φ a = 0 ↔ a ∈ Set.range m) (hsmul : ∀ a n, m (φ a • n) = a * m n) :
    ∃ z : J ≃+ M, (∀ j, m (z j) = γ (inr j)) ∧ ∀ (r : R) (j : J), z (r • j) = w r • z j := by
  have h0 : ∀ j : J, ∃ n, m n = γ (inr j) := fun j =>
    (hrange _).1 (by rw [hφ, TrivSqZeroExt.fst_inr, map_zero])
  choose z hz using h0
  have hadd : ∀ j j', z (j + j') = z j + z j' := fun j j' =>
    hm (by rw [map_add m, hz, hz, hz, TrivSqZeroExt.inr_add, map_add γ])
  have hinj : Function.Injective z := fun j j' h => by
    have h' : γ (inr j) = γ (inr j') := by rw [← hz, ← hz, h]
    exact TrivSqZeroExt.inr_injective (γ.injective h')
  have hsurj : Function.Surjective z := fun y => by
    have hy : φ (m y) = 0 := (hrange _).2 ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := γ.surjective (m y)
    have hfst : x.fst = 0 := by
      apply w.injective
      rw [← hφ, hx, hy, map_zero]
    refine ⟨x.snd, hm ?_⟩
    rw [hz, ← hx]
    congr 1
    exact TrivSqZeroExt.ext (by rw [TrivSqZeroExt.fst_inr, hfst]) (by rw [TrivSqZeroExt.snd_inr])
  refine ⟨{ Equiv.ofBijective z ⟨hinj, hsurj⟩ with map_add' := hadd }, hz, fun r j => hm ?_⟩
  show m (z (r • j)) = m (w r • z j)
  have hw : w r = φ (γ (inl r)) := by rw [hφ, TrivSqZeroExt.fst_inl]
  rw [hw, hsmul, hz, hz, ← map_mul γ, TrivSqZeroExt.inl_mul_inr]

/-- Base change of the square-zero kernel. Over a ring `B'` of chart sections, identified with
`B`, let `γ` identify `B ⊗[R] (R ⊕ J)` with the thickened chart ring `A`, and let `m` map `N`
injectively onto the kernel of `φ : A → B'`. Then a map `f : M → N`, with `M` identified with
`J` by `z`, is a base change along `S' → B'`. Step of `split_square_zero_etale_ideal`. -/
theorem splitEtale_isBaseChange
    {R B : Type u} {S' B' : Type v} [CommRing R] [CommRing B] [CommRing S'] [CommRing B']
    [Algebra R B] [Algebra S' B']
    {J : Type u} [AddCommGroup J] [Module R J] [Module Rᵐᵒᵖ J] [IsCentralScalar R J]
    {M N : Type v} [AddCommGroup M] [Module S' M] [AddCommGroup N] [Module S' N] [Module B' N]
    [IsScalarTower S' B' N] (f : M →ₗ[S'] N)
    (w : R ≃+* S') (wv : B ≃+* B') (hw : ∀ r, algebraMap S' B' (w r) = wv (algebraMap R B r))
    (z : J ≃+ M) (zs : ∀ (r : R) (j : J), z (r • j) = w r • z j)
    {A : Type v} [CommRing A] (γ : B ⊗[R] TrivSqZeroExt R J ≃+* A) (φ : A →+* B')
    (m : N →+ A) (hm : Function.Injective m)
    (hrange : ∀ a, φ a = 0 ↔ a ∈ Set.range m) (hsmul : ∀ a n, m (φ a • n) = a * m n)
    (hφ : ∀ (b : B) (x : TrivSqZeroExt R J), φ (γ (b ⊗ₜ x)) = wv (b * algebraMap R B x.fst))
    (hf : ∀ j, m (f (z j)) = γ (1 ⊗ₜ inr j)) :
    IsBaseChange B' f := by
  -- `B ⊗ J` is identified with `B' ⊗ M`
  have hw' : ∀ r : R, wv (algebraMap R B r) = algebraMap S' B' (w r) := fun r => (hw r).symm
  have hzs : ∀ (r : R) (j : J), z.toAddMonoidHom (r • j) = w r • z.toAddMonoidHom j := zs
  obtain ⟨d, hd⟩ := splitEtale_tensor_transport w wv.toAddEquiv.toAddMonoidHom z.toAddMonoidHom
    hw' hzs (map_mul wv) (map_one wv)
  have hdbij : Function.Bijective d :=
    splitEtale_tensor_transport_bijective w wv.toAddEquiv.toAddMonoidHom
      wv.symm.toAddEquiv.toAddMonoidHom z.toAddMonoidHom z.symm.toAddMonoidHom
      wv.apply_symm_apply wv.symm_apply_apply z.apply_symm_apply z.symm_apply_apply hw'
      (fun r => by
        show wv.symm (algebraMap S' B' (w r)) = algebraMap R B r
        rw [← hw', wv.symm_apply_apply])
      hzs
      (fun r m => z.injective (by
        show z (z.symm (w r • m)) = z (r • z.symm m)
        rw [zs, z.apply_symm_apply, z.apply_symm_apply]))
      (map_mul wv) (map_one wv) (map_mul wv.symm) (map_one wv.symm) d hd
  -- the split extension, as a tensor product
  let ε : TrivSqZeroExt R J ≃ₗ[R] R × J :=
    { toFun := fun x => (x.fst, x.snd)
      invFun := fun p => TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
      left_inv := fun x => TrivSqZeroExt.inl_fst_add_inr_snd_eq x
      right_inv := fun p => by simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hε : ∀ r : R, algebraMap R (TrivSqZeroExt R J) r = ε.symm (r, 0) := by
    exact fun r => ε.eq_symm_apply.2 rfl
  obtain ⟨Φ, π, hΦ, hπ, hΦinj, hker⟩ := splitEtale_tensor_ker (B := B) ε hε
  have hΦtmul : ∀ (b : B) (j : J), Φ (b ⊗ₜ j) = b ⊗ₜ inr j := by
    intro b j
    rw [hΦ]
    congr 1
    exact ε.symm_apply_eq.2 rfl
  have hφπ : ∀ x, φ (γ x) = wv (π x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b x =>
      rw [hφ, hπ]
      rfl
    | add x y hx hy => rw [map_add γ, map_add φ, map_add π, map_add wv, hx, hy]
  -- the comparison map
  let g : B' ⊗[S'] M →ₗ[B'] N := LinearMap.liftBaseChange B' f
  have key : ∀ t, m (g (d t)) = γ (Φ t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul b j =>
      rw [hd, hΦtmul]
      change m (g (wv b ⊗ₜ z j)) = _
      rw [LinearMap.liftBaseChange_tmul]
      have hb : wv b = φ (γ (b ⊗ₜ 1)) := by
        rw [hφ, TrivSqZeroExt.fst_one, map_one, mul_one]
      rw [hb, hsmul, hf, ← map_mul γ, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add d, map_add g, map_add m, hx, hy, map_add Φ, map_add γ]
  have hginj : Function.Injective g := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := hdbij.2 x
    obtain ⟨b, rfl⟩ := hdbij.2 y
    have h : Φ a = Φ b := γ.injective (by rw [← key, ← key, hxy])
    rw [hΦinj h]
  have hgsurj : Function.Surjective g := by
    intro n
    obtain ⟨x, hx⟩ := γ.surjective (m n)
    have hπx : π x = 0 := by
      apply wv.injective
      rw [← hφπ, hx, map_zero]
      exact (hrange _).2 ⟨n, rfl⟩
    obtain ⟨t, ht⟩ := (hker x).1 hπx
    refine ⟨d t, hm ?_⟩
    rw [key, ht, hx]
  exact IsBaseChange.of_equiv (LinearEquiv.ofBijective g ⟨hginj, hgsurj⟩) fun x => by
    show g (1 ⊗ₜ x) = f x
    rw [LinearMap.liftBaseChange_tmul, one_smul]

end HodgeAtoms.Stack
