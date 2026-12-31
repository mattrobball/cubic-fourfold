module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Hironaka.Scheme.ProjectiveBundle.Affine.Defs
import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
import Hironaka.Algebra.SymmetricAlgebra.Away
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.alg_closed_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_hom.away_point

public section

open AlgebraicGeometry CategoryTheory Polynomial HomogeneousLocalization

namespace HodgeAtoms

/-- The homogeneous ideal of a closed chart point over `ker ev` is the kernel of the
homogeneous map from the symmetric algebra to the polynomial ring determined by a
function `ℓ`, linear along `ev`, which detects the point. -/
theorem chartPoint_ideal_eq_ker {A M k : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Field k] [IsAlgClosed k] (ev : A →+* k)
    (hsurj : Function.Surjective ev) (q : affineProjectiveBundle A M)
    (hqclosed : IsClosed ({q} : Set (affineProjectiveBundle A M)))
    (hq : ((affineProjectiveBundle.π A M) q).asIdeal = RingHom.ker ev)
    (ℓ : M →+ k)
    (hℓdet : ∀ w : M, ℓ w ≠ 0 ↔ SymmetricAlgebra.ι A M w ∉ q.asHomogeneousIdeal.toIdeal)
    (hℓA : ∀ (a : A) (w : M), ℓ (a • w) = ev a * ℓ w)
    (Φ : SymmetricAlgebra A M →+* k[X])
    (hΦa : ∀ a, Φ (algebraMap A (SymmetricAlgebra A M) a) = C (ev a))
    (hΦι : ∀ w, Φ (SymmetricAlgebra.ι A M w) = C (ℓ w) * X) :
    q.asHomogeneousIdeal.toIdeal = RingHom.ker Φ := by
  set 𝒜 := _root_.SymmetricAlgebra.grading A M with h𝒜
  obtain ⟨v, hv⟩ : ∃ w : M, ℓ w ≠ 0 := by
    by_contra hcon
    have hmem : ∀ w : M, SymmetricAlgebra.ι A M w ∈ q.asHomogeneousIdeal.toIdeal := fun w => by
      by_contra h
      exact hcon ⟨w, (hℓdet w).mpr h⟩
    have hspan : Ideal.span (Set.range (SymmetricAlgebra.ι A M)) ≤
        q.asHomogeneousIdeal.toIdeal := by
      rw [Ideal.span_le]
      rintro x ⟨y, rfl⟩
      exact hmem y
    have hle : HomogeneousIdeal.irrelevant 𝒜 ≤ q.asHomogeneousIdeal :=
      toIdeal_le_toIdeal_iff.mp
        ((SymmetricAlgebra.irrelevant_le_span_ι (R := A) (M := M)).trans hspan)
    exact (show ProjectiveSpectrum 𝒜 from q).not_irrelevant_le hle
  have ht : SymmetricAlgebra.ι A M v ∈ 𝒜 1 := SymmetricAlgebra.ι_mem_grading_one v
  have hqmem : q ∈ (Proj.awayι 𝒜 (SymmetricAlgebra.ι A M v) ht Nat.one_pos).opensRange := by
    rw [Proj.opensRange_awayι]
    exact (Proj.mem_basicOpen 𝒜 _ q).mpr ((hℓdet v).mp hv)
  obtain ⟨y, hy⟩ := hqmem
  have hyclosed : IsClosed ({y} : Set (Spec (CommRingCat.of
      (Away 𝒜 (SymmetricAlgebra.ι A M v))))) := by
    have hset : ({y} : Set (Spec (CommRingCat.of (Away 𝒜 (SymmetricAlgebra.ι A M v))))) =
        Proj.awayι 𝒜 (SymmetricAlgebra.ι A M v) ht Nat.one_pos ⁻¹' {q} := by
      ext z
      rw [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_singleton_iff, ← hy]
      exact ((Proj.awayι 𝒜 (SymmetricAlgebra.ι A M v) ht
        Nat.one_pos).isOpenEmbedding.injective.eq_iff).symm
    rw [hset]
    exact hqclosed.preimage (Proj.awayι 𝒜 (SymmetricAlgebra.ι A M v) ht Nat.one_pos).continuous
  have hymax : y.asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).mp hyclosed
  -- The structure map of the chart over `A`.
  set g : A →+* Away 𝒜 (SymmetricAlgebra.ι A M v) :=
    (fromZeroRingHom 𝒜 (Submonoid.powers (SymmetricAlgebra.ι A M v))).comp
      (SymmetricAlgebra.gradingZeroEquiv A M).toRingHom with hg
  have hπ : Proj.awayι 𝒜 (SymmetricAlgebra.ι A M v) ht Nat.one_pos ≫
      affineProjectiveBundle.π A M = Spec.map (CommRingCat.ofHom g) := by
    unfold affineProjectiveBundle.π
    rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
    rfl
  have hgft : g.FiniteType := by
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom g)) := by
      rw [← hπ]
      have := affineProjectiveBundle.isProper_π (R := A) (M := M)
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  have hcomap : y.asIdeal.comap g = RingHom.ker ev := by
    have h : (Spec.map (CommRingCat.ofHom g)) y = (affineProjectiveBundle.π A M) q := by
      rw [← hπ, Scheme.Hom.comp_apply, hy]
    rw [← hq]
    exact congrArg PrimeSpectrum.asIdeal h
  obtain ⟨ψ, hψker, hψg⟩ := exists_ringHom_ker_eq_of_isMaximal g hgft ev hsurj y.asIdeal
    (hm := hymax) hcomap.ge
  have hdeg : ∀ w : M, SymmetricAlgebra.ι A M w ∈ 𝒜 (1 • 1) := fun w =>
    SymmetricAlgebra.ι_mem_grading_one w
  have hψa : ∀ (a : A) (h : algebraMap A (SymmetricAlgebra A M) a ∈ 𝒜 (0 • 1)),
      ψ (Away.mk 𝒜 ht 0 _ h) = ev a := fun a h => by
    have e : Away.mk 𝒜 ht 0 _ h = g a := by
      apply val_injective
      rw [Away.val_mk]
      change _ = Localization.mk (algebraMap A (SymmetricAlgebra A M) a) 1
      congr 1
      exact Subtype.ext (pow_zero _)
    rw [e, hψg]
  -- The values of `ψ` on the fractions `ι w / ι v`.
  set ℓ' : M → k := fun w => ψ (Away.mk 𝒜 ht 1 _ (hdeg w)) with hℓ'
  have hℓ'A : ∀ (a : A) (w : M), ℓ' (a • w) = ev a * ℓ' w := fun a w => by
    have e : Away.mk 𝒜 ht 1 _ (hdeg (a • w)) = g a * Away.mk 𝒜 ht 1 _ (hdeg w) := by
      apply val_injective
      rw [val_mul, Away.val_mk, Away.val_mk]
      change _ = Localization.mk (algebraMap A (SymmetricAlgebra A M) a) 1 * _
      rw [Localization.mk_mul, one_mul, map_smul, Algebra.smul_def]
    simp only [hℓ']
    rw [e, map_mul, hψg]
  have hℓ'v : ℓ' v = 1 := by
    simp only [hℓ']
    rw [Away.mk_self, map_one]
  let ℓ'hom : M →+ k := AddMonoidHom.mk' ℓ' fun w₁ w₂ => by
    have e : Away.mk 𝒜 ht 1 _ (hdeg (w₁ + w₂)) =
        Away.mk 𝒜 ht 1 _ (hdeg w₁) + Away.mk 𝒜 ht 1 _ (hdeg w₂) := by
      apply val_injective
      rw [val_add, Away.val_mk, Away.val_mk, Away.val_mk, Localization.add_mk_self, map_add]
    simp only [hℓ']
    rw [e, map_add]
  let gW : M →+ k[X] :=
    (AddMonoidHom.mulRight X).comp ((Polynomial.C : k →+* k[X]).toAddMonoidHom.comp ℓ'hom)
  have hgW : ∀ (a : A) (w : M), gW (a • w) = (C.comp ev) a * gW w :=
    weightMap_semilinear ev ℓ'hom hℓ'A
  let Ψ : SymmetricAlgebra A M →+* k[X] := SymmetricAlgebra.liftₛₗ (C.comp ev) gW hgW
  have hΨa : ∀ a, Ψ (algebraMap A (SymmetricAlgebra A M) a) = C (ev a) :=
    SymmetricAlgebra.liftₛₗ_algebraMap (C.comp ev) gW hgW
  have hΨι : ∀ w, Ψ (SymmetricAlgebra.ι A M w) = C (ℓ' w) * X := fun w => by
    rw [SymmetricAlgebra.liftₛₗ_ι]
    rfl
  have hqΨ : q.asHomogeneousIdeal.toIdeal = RingHom.ker Ψ := by
    rw [← hy]
    exact asHomogeneousIdeal_awayι_eq_ker ev ℓ' v ht y ψ hψker.symm hψa (fun w _ => rfl) Ψ
      hΨa hΨι
  have hℓ'eq : ∀ w : M, ℓ' w = (ℓ v)⁻¹ * ℓ w := fun w => by
    obtain ⟨a, ha⟩ := hsurj (ℓ w * (ℓ v)⁻¹)
    have h0 : ℓ (w - a • v) = 0 := by
      rw [map_sub, hℓA, ha, inv_mul_cancel_right₀ hv, sub_self]
    have hmem : SymmetricAlgebra.ι A M (w - a • v) ∈ q.asHomogeneousIdeal.toIdeal := by
      by_contra h
      exact (hℓdet _).mpr h h0
    rw [hqΨ, RingHom.mem_ker, hΨι] at hmem
    have h1 : ℓ' (w - a • v) = 0 := by
      have h := congrArg (fun p => p.coeff 1) hmem
      rw [coeff_C_mul_X, ite_eq_left rfl, coeff_zero] at h
      exact h
    have h2 : ℓ' (w - a • v) = ℓ' w - ℓ' (a • v) := map_sub ℓ'hom w (a • v)
    rw [h2, hℓ'A, hℓ'v, mul_one, sub_eq_zero] at h1
    rw [h1, ha, mul_comm]
  rw [hqΨ]
  refine ker_symmetricAlgebra_weight_hom_eq ev ℓ (ℓ v)⁻¹ (inv_ne_zero hv) Φ Ψ hΦa hΦι hΨa
    fun w => ?_
  rw [hΨι]
  rw [hℓ'eq]

end HodgeAtoms
