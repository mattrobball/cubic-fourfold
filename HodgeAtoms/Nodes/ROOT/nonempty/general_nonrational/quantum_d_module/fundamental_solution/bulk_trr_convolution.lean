module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section
namespace HodgeAtoms

/-- Summing convolution over finite fibres of an additive degree map. -/
theorem sum_fiber_finsum_convolution
    {G D R : Type*} [AddCommGroup G] [AddCommMonoid D] [Finset.HasAntidiagonal D]
    [AddCommMonoid R] (P : AddSubmonoid G) (q : P →+ D)
    (F : D → Finset P) (hF : ∀ d x, x ∈ F d ↔ q x = d)
    (d : D) (f : G → G → R) (hf : ∀ x y, f x y ≠ 0 → x ∈ P ∧ y ∈ P) :
    (∑ b ∈ F d, ∑ᶠ x, f x (b.val - x)) =
      ∑ a ∈ Finset.antidiagonal d, ∑ x ∈ F a.1, ∑ y ∈ F a.2, f x.val y.val := by
  classical
  let S : Finset (Σ _ : D × D, P × P) :=
    (Finset.antidiagonal d).sigma fun a => F a.1 ×ˢ F a.2
  let total : (Σ _ : D × D, P × P) → P := fun z => z.2.1 + z.2.2
  let left : (Σ _ : D × D, P × P) → G := fun z => z.2.1.val
  have mem : ∀ z, z ∈ S ↔ z.1.1 + z.1.2 = d ∧ q z.2.1 = z.1.1 ∧ q z.2.2 = z.1.2 := by
    intro z
    simp only [S, Finset.mem_sigma, Finset.mem_product,
      Finset.HasAntidiagonal.mem_antidiagonal, hF]
  have ht : ∀ z ∈ S, total z ∈ F d := by
    intro z hz
    obtain ⟨h, h₁, h₂⟩ := (mem z).mp hz
    rw [hF, show total z = z.2.1 + z.2.2 from rfl, map_add, h₁, h₂, h]
  refine Eq.trans ?_ ((Finset.sum_fiberwise_of_maps_to ht
    (fun z => f z.2.1.val z.2.2.val)).trans ?_)
  · refine Finset.sum_congr rfl fun b hb => ?_
    let U := S.filter fun z => total z = b
    have hu : ∀ z ∈ U, z.2.1.val + z.2.2.val = b.val :=
      fun z hz => congrArg Subtype.val (Finset.mem_filter.mp hz).2
    have hinj : Set.InjOn left ↑U := by
      rintro ⟨⟨a,c⟩,x,y⟩ hz ⟨⟨a',c'⟩,x',y'⟩ hw h
      have hx : x = x' := Subtype.ext h
      subst x'
      have hy : y = y' := Subtype.ext (add_left_cancel ((hu _ hz).trans (hu _ hw).symm))
      subst y'
      obtain ⟨_, ha, hc⟩ := (mem _).mp (Finset.mem_filter.mp hz).1
      obtain ⟨_, ha', hc'⟩ := (mem _).mp (Finset.mem_filter.mp hw).1
      have ea : a = a' := ha.symm.trans ha'
      have ec : c = c' := hc.symm.trans hc'
      subst a' c'
      rfl
    have hs : Function.support (fun x => f x (b.val - x)) ⊆ ↑(U.image left) := by
      intro x hx
      obtain ⟨hx₁,hx₂⟩ := hf x (b.val - x) hx
      let u : P := ⟨x,hx₁⟩
      let v : P := ⟨b.val - x,hx₂⟩
      have huv : u + v = b := Subtype.ext (add_sub_cancel _ _)
      refine Finset.mem_image.mpr ⟨⟨(q u,q v),u,v⟩,
        Finset.mem_filter.mpr ⟨(mem _).mpr ⟨?_,rfl,rfl⟩,huv⟩,rfl⟩
      exact (map_add q u v).symm.trans ((congrArg q huv).trans ((hF d b).mp hb))
    rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun z hz => ?_
    exact congrArg (f (left z)) (sub_eq_of_eq_add' (hu z hz).symm)
  · unfold S
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun a _ =>
      Finset.sum_product (F a.1) (F a.2) (fun z => f z.1.val z.2.val)

end HodgeAtoms
