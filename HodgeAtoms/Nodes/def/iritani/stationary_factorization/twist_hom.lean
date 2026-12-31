module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.twist_series
public import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical

namespace HodgeAtoms

/-- A change of exponents between two signed convolution rings: a complex matrix from the exponents
of the first to those of the second, with finitely many nonzero entries in each admissible column,
which is multiplicative for the two signed convolutions. -/
structure TwistKernel {G G' : Type*} [AddCommMonoid G] [AddCommMonoid G']
    (T : TwistData G) (T' : TwistData G') where
  /-- the matrix -/
  ker : G → G' → ℂ
  /-- the exponents which contribute to a given exponent -/
  src : G' → Finset G
  mem_src : ∀ p q, p ∈ T.K → T.good p → q ∈ T'.K → T'.good q → ker p q ≠ 0 → p ∈ src q
  ker_zero : ∀ q, q ∈ T'.K → T'.good q → ker 0 q = if q = 0 then 1 else 0
  ker_add : ∀ p₁ p₂ q, p₁ ∈ T.K → p₂ ∈ T.K → T.good p₁ → T.good p₂ → q ∈ T'.K → T'.good q →
    ∑ r ∈ T'.anti q, T'.sgn r.1 r.2 * ker p₁ r.1 * ker p₂ r.2 =
      if T.good (p₁ + p₂) then T.sgn p₁ p₂ * ker (p₁ + p₂) q else 0

namespace TwistKernel

variable {G G' : Type*} [AddCommMonoid G] [AddCommMonoid G']
    {T : TwistData G} {T' : TwistData G'} (Φ : TwistKernel T T')

/-- The image of a series under a change of exponents. -/
def push (f : TwistSeries T) : TwistSeries T' where
  coeff q := if q ∈ T'.K ∧ T'.good q then ∑ p ∈ Φ.src q, Φ.ker p q * f.coeff p else 0
  coeff_eq_zero _ h := ite_eq_right h

theorem push_coeff (f : TwistSeries T) {q : G'} (hq : q ∈ T'.K ∧ T'.good q) :
    (Φ.push f).coeff q = ∑ p ∈ Φ.src q, Φ.ker p q * f.coeff p :=
  ite_eq_left hq

/-- The coefficient of the image may be summed over any larger finite set. -/
theorem push_coeff_eq_sum (f : TwistSeries T) {q : G'} (hq : q ∈ T'.K ∧ T'.good q)
    (s : Finset G) (hs : Φ.src q ⊆ s) :
    (Φ.push f).coeff q = ∑ p ∈ s, Φ.ker p q * f.coeff p := by
  rw [Φ.push_coeff f hq]
  refine Finset.sum_subset hs fun p _ hp => ?_
  by_cases hf : p ∈ T.K ∧ T.good p
  · by_cases hk : Φ.ker p q = 0
    · rw [hk, zero_mul]
    · exact absurd (Φ.mem_src p q hf.1 hf.2 hq.1 hq.2 hk) hp
  · rw [f.coeff_eq_zero p hf, mul_zero]

theorem push_mul (f g : TwistSeries T) : Φ.push (f * g) = Φ.push f * Φ.push g := by
  refine TwistSeries.ext_of_mem fun q hK hg => ?_
  let U₁ : Finset G := (T'.anti q).biUnion fun r => Φ.src r.1
  let U₂ : Finset G := (T'.anti q).biUnion fun r => Φ.src r.2
  let h : G × G → ℂ := fun p => f.coeff p.1 * g.coeff p.2 *
    if T.good (p.1 + p.2) then T.sgn p.1 p.2 * Φ.ker (p.1 + p.2) q else 0
  have hgood : ∀ r ∈ T'.anti q, (r.1 ∈ T'.K ∧ T'.good r.1) ∧ (r.2 ∈ T'.K ∧ T'.good r.2) := by
    intro r hr
    obtain ⟨h1, h2, h3⟩ := (T'.mem_anti _ _).mp hr
    exact ⟨⟨h1, T'.good_left _ _ (h3.symm ▸ hg)⟩, ⟨h2, TwistSeries.good_right (h3.symm ▸ hg)⟩⟩
  -- the value of `h` as a sum over the decompositions of `q`
  have hh : ∀ p : G × G, h p = ∑ r ∈ T'.anti q,
      T'.sgn r.1 r.2 * (Φ.ker p.1 r.1 * f.coeff p.1) * (Φ.ker p.2 r.2 * g.coeff p.2) := by
    intro p
    by_cases h1 : p.1 ∈ T.K ∧ T.good p.1
    swap
    · rw [Finset.sum_eq_zero fun r _ => by rw [f.coeff_eq_zero _ h1]; ring]
      show f.coeff p.1 * _ * _ = 0
      rw [f.coeff_eq_zero _ h1, zero_mul, zero_mul]
    by_cases h2 : p.2 ∈ T.K ∧ T.good p.2
    swap
    · rw [Finset.sum_eq_zero fun r _ => by rw [g.coeff_eq_zero _ h2]; ring]
      show _ * g.coeff p.2 * _ = 0
      rw [g.coeff_eq_zero _ h2, mul_zero, zero_mul]
    show f.coeff p.1 * g.coeff p.2 * _ = _
    rw [← Φ.ker_add p.1 p.2 q h1.1 h2.1 h1.2 h2.2 hK hg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hU : ∀ p : G × G, h p ≠ 0 → p ∈ U₁ ×ˢ U₂ := by
    intro p hp
    rw [hh p] at hp
    obtain ⟨r, hr, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    have hf : f.coeff p.1 ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    have hg' : g.coeff p.2 ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    have hk1 : Φ.ker p.1 r.1 ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    have hk2 : Φ.ker p.2 r.2 ≠ 0 := fun h0 => hne (by rw [h0]; ring)
    have hf' : p.1 ∈ T.K ∧ T.good p.1 := by
      by_contra h0
      exact hf (f.coeff_eq_zero _ h0)
    have hg'' : p.2 ∈ T.K ∧ T.good p.2 := by
      by_contra h0
      exact hg' (g.coeff_eq_zero _ h0)
    obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ := hgood r hr
    exact Finset.mem_product.mpr
      ⟨Finset.mem_biUnion.mpr ⟨r, hr, Φ.mem_src _ _ hf'.1 hf'.2 a1 a2 hk1⟩,
        Finset.mem_biUnion.mpr ⟨r, hr, Φ.mem_src _ _ hg''.1 hg''.2 a3 a4 hk2⟩⟩
  -- the right side
  have hR : (Φ.push f * Φ.push g).coeff q = ∑ p ∈ U₁ ×ˢ U₂, h p := by
    rw [TwistSeries.coeff_mul _ _ ⟨hK, hg⟩]
    have h1 : ∀ r ∈ T'.anti q, T'.sgn r.1 r.2 * (Φ.push f).coeff r.1 * (Φ.push g).coeff r.2 =
        ∑ p ∈ U₁ ×ˢ U₂, T'.sgn r.1 r.2 * (Φ.ker p.1 r.1 * f.coeff p.1) *
          (Φ.ker p.2 r.2 * g.coeff p.2) := by
      intro r hr
      rw [Φ.push_coeff_eq_sum f (hgood r hr).1 U₁
          (Finset.subset_biUnion_of_mem (fun r : G' × G' => Φ.src r.1) hr),
        Φ.push_coeff_eq_sum g (hgood r hr).2 U₂
          (Finset.subset_biUnion_of_mem (fun r : G' × G' => Φ.src r.2) hr),
        mul_assoc, Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => (hh p).symm
  -- the left side
  let V : Finset (Σ _ : G, G × G) := (Φ.src q).sigma fun p => T.anti p
  have hL : (Φ.push (f * g)).coeff q = ∑ x ∈ V, Φ.ker x.1 q *
      (if T.good x.1 then T.sgn x.2.1 x.2.2 * f.coeff x.2.1 * g.coeff x.2.2 else 0) := by
    rw [Φ.push_coeff _ ⟨hK, hg⟩, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only
    rw [← Finset.mul_sum]
    congr 1
    by_cases hp : p ∈ T.K ∧ T.good p
    · rw [TwistSeries.coeff_mul _ _ hp]
      exact Finset.sum_congr rfl fun r _ => (ite_eq_left hp.2).symm
    · rw [TwistSeries.coeff_eq_zero _ p hp]
      symm
      refine Finset.sum_eq_zero fun r hr => ?_
      by_cases hp2 : T.good p
      · obtain ⟨h1, h2, h3⟩ := (T.mem_anti _ _).mp hr
        exact absurd ⟨h3 ▸ T.K.add_mem h1 h2, hp2⟩ hp
      · exact ite_eq_right hp2
  have hV : ∀ x ∈ V, x.1 = x.2.1 + x.2.2 := fun x hx =>
    ((T.mem_anti _ _).mp (Finset.mem_sigma.mp hx).2).2.2.symm
  have hinj : Set.InjOn (fun x : Σ _ : G, G × G => x.2) V := by
    rintro ⟨a, b⟩ hx ⟨a', b'⟩ hy hxy
    have h1 := hV _ hx
    have h2 := hV _ hy
    dsimp only at h1 h2 hxy
    subst hxy
    rw [h1, h2]
  have hL' : (Φ.push (f * g)).coeff q = ∑ p ∈ V.image fun x => x.2, h p := by
    rw [hL, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun x hx => ?_
    show _ = f.coeff x.2.1 * g.coeff x.2.2 * _
    rw [← hV x hx]
    split_ifs <;> ring
  rw [hL', hR]
  refine Finset.sum_congr_of_eq_on_inter ?_ ?_ fun _ _ _ => rfl
  · intro p _ hp
    by_contra h0
    exact hp (hU p h0)
  · intro p _ hp
    by_contra h0
    refine hp (Finset.mem_image.mpr ⟨⟨p.1 + p.2, p⟩, ?_, rfl⟩)
    have hf : f.coeff p.1 ≠ 0 := fun h1 => h0 (by
      show f.coeff p.1 * _ * _ = 0
      rw [h1, zero_mul, zero_mul])
    have hg' : g.coeff p.2 ≠ 0 := fun h1 => h0 (by
      show _ * g.coeff p.2 * _ = 0
      rw [h1, mul_zero, zero_mul])
    have hf' : p.1 ∈ T.K ∧ T.good p.1 := by
      by_contra h1
      exact hf (f.coeff_eq_zero _ h1)
    have hg'' : p.2 ∈ T.K ∧ T.good p.2 := by
      by_contra h1
      exact hg' (g.coeff_eq_zero _ h1)
    have hgd : T.good (p.1 + p.2) := by
      by_contra h1
      exact h0 (by
        show _ * (if T.good (p.1 + p.2) then _ else (0 : ℂ)) = 0
        rw [ite_eq_right h1, mul_zero])
    have hk : Φ.ker (p.1 + p.2) q ≠ 0 := fun h1 => h0 (by
      show _ * (if T.good (p.1 + p.2) then _ * Φ.ker (p.1 + p.2) q else (0 : ℂ)) = 0
      rw [h1, mul_zero, ite_self, mul_zero])
    exact Finset.mem_sigma.mpr ⟨Φ.mem_src _ _ (T.K.add_mem hf'.1 hg''.1) hgd hK hg hk,
      (T.mem_anti _ _).mpr ⟨hf'.1, hg''.1, rfl⟩⟩

theorem push_one : Φ.push 1 = 1 := by
  refine TwistSeries.ext_of_mem fun q hK hg => ?_
  rw [Φ.push_coeff_eq_sum 1 ⟨hK, hg⟩ (insert 0 (Φ.src q)) (Finset.subset_insert _ _),
    TwistSeries.coeff_one, Finset.sum_eq_single 0]
  · rw [TwistSeries.coeff_one, ite_eq_left rfl, mul_one, Φ.ker_zero q hK hg]
  · intro p _ hp
    rw [TwistSeries.coeff_one, ite_eq_right hp, mul_zero]
  · exact fun h => absurd (Finset.mem_insert_self _ _) h

/-- A change of exponents as a homomorphism of algebras. -/
def hom : TwistSeries T →ₐ[ℂ] TwistSeries T' :=
  AlgHom.ofLinearMap
    { toFun := Φ.push
      map_add' := fun f g => TwistSeries.ext_of_mem fun q hK hg => by
        rw [TwistSeries.coeff_add, Φ.push_coeff _ ⟨hK, hg⟩, Φ.push_coeff _ ⟨hK, hg⟩,
          Φ.push_coeff _ ⟨hK, hg⟩, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by rw [TwistSeries.coeff_add, mul_add]
      map_smul' := fun c f => TwistSeries.ext_of_mem fun q hK hg => by
        rw [RingHom.id_apply, TwistSeries.coeff_smul, Φ.push_coeff _ ⟨hK, hg⟩,
          Φ.push_coeff _ ⟨hK, hg⟩, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by rw [TwistSeries.coeff_smul]; ring }
    Φ.push_one Φ.push_mul

/-- The coefficients of the image of a series. -/
theorem hom_coeff (f : TwistSeries T) {q : G'} (hq : q ∈ T'.K ∧ T'.good q) :
    (Φ.hom f).coeff q = ∑ p ∈ Φ.src q, Φ.ker p q * f.coeff p :=
  Φ.push_coeff f hq

end TwistKernel

end HodgeAtoms
