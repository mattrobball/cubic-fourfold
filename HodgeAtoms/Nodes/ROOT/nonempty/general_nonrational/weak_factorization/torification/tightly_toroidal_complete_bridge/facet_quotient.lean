module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.facet_ideal_inter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_domain.torsion_free_monoid_algebra_domain
import TauCeti.Algebra.MonoidAlgebra.IntegrallyClosed
import TauCeti.Algebra.Group.Submonoid.NSMulSaturation
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.Support

public section

namespace HodgeAtoms

variable {K : Type*} [Field K] {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
  {l : J → (Fin n → ℤ) →+ ℤ} {S : AddSubmonoid (Fin n → ℤ)}

/-- The quotient of `K[S]` by the facet monomial ideal for `j` is ring-isomorphic
to the monoid algebra of the face `F = S ⊓ faceSubmonoid j`: the monomials that
survive are exactly those on the face `l j x = 0`. -/
noncomputable def monomialIdealFacetQuotientRingEquiv
    (hS : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x) (j : J) :
    (AddMonoidAlgebra K S ⧸ monomialIdeal (K := K) (l := l) (S := S) (Pi.single j 1)) ≃+*
      AddMonoidAlgebra K ↥(S ⊓ faceSubmonoid (l := l) j) := by
  classical
  set g : AddMonoidAlgebra K S →ₐ[K]
      AddMonoidAlgebra K ↥(S ⊓ faceSubmonoid (l := l) j) :=
    AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId K _)
      { toFun := fun x =>
          if h : l j (Multiplicative.toAdd x).1 = 0 then
            AddMonoidAlgebra.single
              ⟨(Multiplicative.toAdd x).1,
                AddSubmonoid.mem_inf.mpr
                  ⟨(Multiplicative.toAdd x).2, (mem_faceSubmonoid (l := l)).mpr h⟩⟩ 1
          else 0
        map_one' := by
          simp only [toAdd_one, AddSubmonoid.coe_zero, map_zero]
          rw [dite_eq_left trivial]
          have h0 : (⟨(0 : Fin n → ℤ), AddSubmonoid.mem_inf.mpr
                ⟨zero_mem S, (mem_faceSubmonoid (l := l)).mpr (map_zero (l j))⟩⟩ :
              ↥(S ⊓ faceSubmonoid (l := l) j)) = 0 := Subtype.ext rfl
          rw [h0]
          exact single_zero_one_eq_one
        map_mul' := by
          intro x y
          simp only [toAdd_mul, AddSubmonoid.coe_add, map_add]
          by_cases hx : l j (Multiplicative.toAdd x).1 = 0 <;>
            by_cases hy : l j (Multiplicative.toAdd y).1 = 0
          · rw [dite_eq_left (by simp only [hx, hy, add_zero]), dite_eq_left hx,
              dite_eq_left hy, AddMonoidAlgebra.single_mul_single]
            have hsub : (⟨(Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1,
                  AddSubmonoid.mem_inf.mpr
                    ⟨add_mem (Multiplicative.toAdd x).2 (Multiplicative.toAdd y).2,
                      (mem_faceSubmonoid (l := l)).mpr
                        (by simp only [map_add, hx, hy, add_zero])⟩⟩ :
                ↥(S ⊓ faceSubmonoid (l := l) j)) =
                ⟨(Multiplicative.toAdd x).1,
                  AddSubmonoid.mem_inf.mpr
                    ⟨(Multiplicative.toAdd x).2, (mem_faceSubmonoid (l := l)).mpr hx⟩⟩ +
                ⟨(Multiplicative.toAdd y).1,
                  AddSubmonoid.mem_inf.mpr
                    ⟨(Multiplicative.toAdd y).2, (mem_faceSubmonoid (l := l)).mpr hy⟩⟩ :=
              Subtype.ext rfl
            rw [hsub, mul_one]
          · have hy0 : 0 ≤ l j (Multiplicative.toAdd y).1 :=
              (hS _).mp (Multiplicative.toAdd y).2 j
            have hxy : l j (Multiplicative.toAdd x).1 +
                l j (Multiplicative.toAdd y).1 ≠ 0 := by omega
            rw [dite_eq_right hxy, dite_eq_left hx, dite_eq_right hy, mul_zero]
          · have hx0 : 0 ≤ l j (Multiplicative.toAdd x).1 :=
              (hS _).mp (Multiplicative.toAdd x).2 j
            have hxy : l j (Multiplicative.toAdd x).1 +
                l j (Multiplicative.toAdd y).1 ≠ 0 := by omega
            rw [dite_eq_right hxy, dite_eq_right hx, dite_eq_left hy, zero_mul]
          · have hx0 : 0 ≤ l j (Multiplicative.toAdd x).1 :=
              (hS _).mp (Multiplicative.toAdd x).2 j
            have hy0 : 0 ≤ l j (Multiplicative.toAdd y).1 :=
              (hS _).mp (Multiplicative.toAdd y).2 j
            have hxy : l j (Multiplicative.toAdd x).1 +
                l j (Multiplicative.toAdd y).1 ≠ 0 := by omega
            rw [dite_eq_right hxy, dite_eq_right hx, dite_eq_right hy, mul_zero] }
      (fun x y => by rw [Algebra.ofId_apply]; exact Algebra.commutes x _) with hgdef
  have hg_single_zero : ∀ (x : S) (hx : l j x.1 = 0) (c : K),
      g (AddMonoidAlgebra.single x c) =
        AddMonoidAlgebra.single
          ⟨x.1, AddSubmonoid.mem_inf.mpr ⟨x.2, (mem_faceSubmonoid (l := l)).mpr hx⟩⟩ c := by
    intro x hx c
    simp only [hgdef, AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single]
    change algebraMap K _ c *
        (if h : l j x.1 = 0 then
          AddMonoidAlgebra.single
            (⟨x.1, AddSubmonoid.mem_inf.mpr ⟨x.2, (mem_faceSubmonoid (l := l)).mpr h⟩⟩ :
              ↥(S ⊓ faceSubmonoid (l := l) j)) 1
          else 0) =
        AddMonoidAlgebra.single
          (⟨x.1, AddSubmonoid.mem_inf.mpr ⟨x.2, (mem_faceSubmonoid (l := l)).mpr hx⟩⟩ :
            ↥(S ⊓ faceSubmonoid (l := l) j)) c
    rw [dite_eq_left hx, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hg_single_ne_zero : ∀ (x : S), l j x.1 ≠ 0 → ∀ c : K,
      g (AddMonoidAlgebra.single x c) = 0 := by
    intro x hx c
    simp only [hgdef, AddMonoidAlgebra.coe_liftNCAlgHom, AddMonoidAlgebra.liftNC_single]
    change algebraMap K _ c *
        (if h : l j x.1 = 0 then
          AddMonoidAlgebra.single
            (⟨x.1, AddSubmonoid.mem_inf.mpr ⟨x.2, (mem_faceSubmonoid (l := l)).mpr h⟩⟩ :
              ↥(S ⊓ faceSubmonoid (l := l) j)) 1
          else 0) = 0
    rw [dite_eq_right hx, mul_zero]
  have hg_eq_zero_iff : ∀ {r : AddMonoidAlgebra K S},
      g r = 0 ↔ ∀ x ∈ r.coeff.support, l j x.1 ≠ 0 := by
    intro r
    have hsum : g r =
        r.coeff.sum (fun x c => g (AddMonoidAlgebra.single x c)) := by
      conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single r]
      simp only [Finsupp.sum, map_sum]
    have hcoeff_sum : ∀ (s : Finset S)
        (f : S → AddMonoidAlgebra K ↥(S ⊓ faceSubmonoid (l := l) j))
        (z : ↥(S ⊓ faceSubmonoid (l := l) j)),
        (∑ y ∈ s, f y).coeff z = ∑ y ∈ s, (f y).coeff z := by
      intro s f z
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, ih]
    constructor
    · intro h0 x hx hx0
      have hcoeff : (g r).coeff
          ⟨x.1, AddSubmonoid.mem_inf.mpr ⟨x.2, (mem_faceSubmonoid (l := l)).mpr hx0⟩⟩ =
          r.coeff x := by
        rw [hsum]
        simp only [Finsupp.sum]
        rw [hcoeff_sum]
        have hfx : (g (AddMonoidAlgebra.single x (r.coeff x))).coeff
            ⟨x.1, AddSubmonoid.mem_inf.mpr ⟨x.2, (mem_faceSubmonoid (l := l)).mpr hx0⟩⟩ =
            r.coeff x := by
          rw [hg_single_zero x hx0, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply, ite_eq_left rfl]
        refine (Finset.sum_eq_single_of_mem x hx ?_).trans hfx
        · intro y _ hyx
          by_cases hy0 : l j y.1 = 0
          · rw [hg_single_zero y hy0]
            have hne : (⟨y.1, AddSubmonoid.mem_inf.mpr
                  ⟨y.2, (mem_faceSubmonoid (l := l)).mpr hy0⟩⟩ :
                  ↥(S ⊓ faceSubmonoid (l := l) j)) ≠
                ⟨x.1, AddSubmonoid.mem_inf.mpr
                  ⟨x.2, (mem_faceSubmonoid (l := l)).mpr hx0⟩⟩ :=
              fun h => hyx (Subtype.ext (by simpa using congrArg Subtype.val h))
            rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hne]
          · rw [hg_single_ne_zero y hy0]
            simp
      rw [h0] at hcoeff
      simp at hcoeff
      exact (Finsupp.mem_support_iff).mp hx hcoeff.symm
    · intro hne
      rw [hsum]
      simp only [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro y hy
      exact hg_single_ne_zero y (hne y hy) _
  have hker : RingHom.ker g.toRingHom =
      monomialIdeal (K := K) (l := l) (S := S) (Pi.single j 1) := by
    ext r
    rw [RingHom.mem_ker]
    show g r = 0 ↔ r ∈ monomialIdeal (K := K) (l := l) (S := S) (Pi.single j 1)
    rw [hg_eq_zero_iff, mem_monomialIdeal_iff (l := l) hS]
    constructor
    · intro hr x hx k
      have hx0 : 0 ≤ l k x.1 := (hS x.1).mp x.2 k
      by_cases hkj : k = j
      · subst hkj
        simp only [Pi.single_eq_same, Nat.cast_one]
        have hne := hr x hx
        omega
      · simp only [Pi.single_apply, ite_eq_right hkj, Nat.cast_zero]
        exact hx0
    · intro hr x hx
      have h1 := hr x hx j
      simp only [Pi.single_eq_same, Nat.cast_one] at h1
      omega
  have hg_surj : Function.Surjective g := by
    intro y
    refine ⟨y.coeff.sum (fun x c =>
      AddMonoidAlgebra.single
        ⟨x.1, (AddSubmonoid.mem_inf.mp x.2).1⟩ c), ?_⟩
    have hsum : g (y.coeff.sum (fun x c =>
          AddMonoidAlgebra.single ⟨x.1, (AddSubmonoid.mem_inf.mp x.2).1⟩ c)) =
        y.coeff.sum (fun x c => AddMonoidAlgebra.single x c) := by
      simp only [Finsupp.sum, map_sum]
      apply Finset.sum_congr rfl
      intro x _
      have hx0 : l j x.1 = 0 :=
        (mem_faceSubmonoid (l := l)).mp (AddSubmonoid.mem_inf.mp x.2).2
      exact hg_single_zero ⟨x.1, (AddSubmonoid.mem_inf.mp x.2).1⟩ hx0 _
    rw [hsum]
    exact AddMonoidAlgebra.sum_coeff_single y
  rw [← hker]
  exact g.toRingHom.quotientKerEquivOfSurjective hg_surj

omit [Fintype J] in
/-- The facet monomial ideal for `j` in `K[S]` is prime. -/
theorem monomialIdeal_facet_isPrime (hS : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x) (j : J) :
    (monomialIdeal (K := K) (l := l) (S := S) (Pi.single j 1)).IsPrime := by
  haveI : IsDomain (AddMonoidAlgebra K ↥(S ⊓ faceSubmonoid (l := l) j)) :=
    torsionFreeAddMonoidAlgebraIsDomain _ _
  rw [← Ideal.Quotient.isDomain_iff_prime]
  exact (monomialIdealFacetQuotientRingEquiv hS j).toMulEquiv.isDomain _

omit [Fintype J] in
/-- The quotient of `K[S]` by the facet monomial ideal for `j` is an integrally
closed domain. -/
theorem isIntegrallyClosed_quotient_monomialIdeal_facet
    (hS : ∀ x, x ∈ S ↔ ∀ j, 0 ≤ l j x) (j : J) :
    IsIntegrallyClosed
      (AddMonoidAlgebra K S ⧸ monomialIdeal (K := K) (l := l) (S := S) (Pi.single j 1)) := by
  haveI : IsDomain (AddMonoidAlgebra K ↥(S ⊓ faceSubmonoid (l := l) j)) :=
    torsionFreeAddMonoidAlgebraIsDomain _ _
  have hsatS : S.NSMulSaturated := by
    rw [AddSubmonoid.nsmulSaturated_iff_nsmul]
    intro n x hn
    by_cases hn0 : n = 0
    · exact Or.inl hn0
    · refine Or.inr ((hS x).mpr fun k => ?_)
      have hk := (hS (n • x)).mp hn k
      rw [map_nsmul, nsmul_eq_mul] at hk
      by_contra hneg
      push Not at hneg
      have hlt : (n : ℤ) * l k x < 0 :=
        mul_neg_of_pos_of_neg (by exact_mod_cast Nat.pos_of_ne_zero hn0) hneg
      omega
  have hsatface : (faceSubmonoid (l := l) j).NSMulSaturated := by
    rw [AddSubmonoid.nsmulSaturated_iff_nsmul]
    intro n x hn
    by_cases hn0 : n = 0
    · exact Or.inl hn0
    · refine Or.inr ((mem_faceSubmonoid (l := l)).mpr ?_)
      have hx := (mem_faceSubmonoid (l := l)).mp hn
      rw [map_nsmul, nsmul_eq_mul] at hx
      rcases mul_eq_zero.mp hx with h | h
      · exact absurd (Nat.cast_eq_zero.mp h) hn0
      · exact h
  have hIC : IsIntegrallyClosed (AddMonoidAlgebra K ↥(S ⊓ faceSubmonoid (l := l) j)) :=
    (hsatS.inf hsatface).isIntegrallyClosed_addMonoidAlgebra
  haveI : IsDomain
      (AddMonoidAlgebra K S ⧸ monomialIdeal (K := K) (l := l) (S := S) (Pi.single j 1)) :=
    (monomialIdealFacetQuotientRingEquiv hS j).toMulEquiv.isDomain _
  exact IsIntegrallyClosed.of_equiv (monomialIdealFacetQuotientRingEquiv hS j).symm

end HodgeAtoms
