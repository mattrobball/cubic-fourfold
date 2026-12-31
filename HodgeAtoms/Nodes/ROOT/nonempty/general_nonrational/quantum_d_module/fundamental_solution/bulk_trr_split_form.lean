module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Multilinear.Curry
public import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Multilinear.TensorProduct
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Algebra.Bilinear

public section
namespace HodgeAtoms

/-- The product of the two correlators in one ordered splitting is multilinear
in the original markings, with the two gluing insertions held fixed. -/
theorem exists_bulkTRR_split_form {K H : Type*} [CommRing K] [AddCommGroup H] [Module K H]
    {s : ℕ} (I : Finset (Fin s))
    (F : MultilinearMap (RingHom.id K) (fun _ : Fin (I.card + 2) => H) K)
    (G : MultilinearMap (RingHom.id K) (fun _ : Fin (Iᶜ.card + 3) => H) K)
    (u v : H) :
    ∃ M : MultilinearMap (RingHom.id K) (fun _ : Fin (s + 3) => H) K,
      ∀ (a b c : H) (γ : Fin s → H),
        M (Fin.cons a (Fin.cons b (Fin.cons c γ))) =
          F (Fin.snoc (α := fun _ => H) (Fin.cons a (γ ∘ I.orderEmbOfFin rfl)) u) *
          G (Fin.cons v (Fin.cons b (Fin.cons c (γ ∘ Iᶜ.orderEmbOfFin rfl)))) := by
  classical
  let l : Fin (I.card + 1) → Fin (s + 3) :=
    Fin.cons 0 fun j => (I.orderEmbOfFin rfl j).succ.succ.succ
  let r : Fin (Iᶜ.card + 2) → Fin (s + 3) :=
    Fin.cons (0 : Fin (s + 2)).succ (Fin.cons (0 : Fin (s + 1)).succ.succ
      fun j => (Iᶜ.orderEmbOfFin rfl j).succ.succ.succ)
  let f := Sum.elim l r
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_surjective_and_card f).mpr
    constructor
    · intro j
      refine Fin.cases ⟨Sum.inl 0, rfl⟩ (fun k => ?_) j
      refine Fin.cases ⟨Sum.inr 0, rfl⟩ (fun k => ?_) k
      refine Fin.cases ⟨Sum.inr (Fin.succ 0), rfl⟩ (fun k => ?_) k
      by_cases h : k ∈ I
      · have hk : k ∈ Set.range (I.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact h
        obtain ⟨p, rfl⟩ := hk
        exact ⟨Sum.inl p.succ, by simp [f, l]⟩
      · have hk : k ∈ Set.range (Iᶜ.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact Finset.mem_compl.mpr h
        obtain ⟨p, rfl⟩ := hk
        exact ⟨Sum.inr p.succ.succ, by simp [f, r]⟩
    · have h := Finset.card_add_card_compl I
      simp only [Fintype.card_sum, Fintype.card_fin] at h ⊢
      omega
  let ev : (H →ₗ[K] K) →ₗ[K] K :=
    { toFun := fun w => w u
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let A := ev.compMultilinearMap F.curryRight
  let B := G.curryLeft v
  let mul := TensorProduct.lift (LinearMap.mul K K)
  let e := Equiv.ofBijective f hf
  refine ⟨MultilinearMap.domDomCongr e (mul.compMultilinearMap (A.domCoprod B)), ?_⟩
  intro a b c γ
  let w : Fin (s + 3) → H := Fin.cons a (Fin.cons b (Fin.cons c γ))
  have hl : (fun j => w (e (Sum.inl j))) = Fin.cons a (γ ∘ I.orderEmbOfFin rfl) := by
    funext j
    refine Fin.cases rfl (fun p => ?_) j
    change w (l p.succ) = _
    simp [l, w]
  have hr : (fun j => w (e (Sum.inr j))) =
      Fin.cons b (Fin.cons c (γ ∘ Iᶜ.orderEmbOfFin rfl)) := by
    funext j
    refine Fin.cases rfl (fun p => ?_) j
    refine Fin.cases rfl (fun q => ?_) p
    change w (r q.succ.succ) = _
    simp [r, w]
  unfold mul
  rw [MultilinearMap.domDomCongr_apply, LinearMap.compMultilinearMap_apply,
    MultilinearMap.domCoprod_apply, TensorProduct.lift.tmul]
  change A (fun j => w (e (Sum.inl j))) * B (fun j => w (e (Sum.inr j))) = _
  rw [hl, hr]
  rfl

end HodgeAtoms
