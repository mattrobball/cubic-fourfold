module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.native_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.native_filtration.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.product_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.cone_bulk_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.degreewise_component_linear
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
public import TauCeti.Algebra.Category.ModuleCat.Tower.Filtration
public import HodgeAtoms.Nodes.change.e7a1281afbb0d1e7e51d724a

public section

open scoped TensorProduct DirectSum BigOperators

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

/-- A natural-valued additive energy with finite sublevel sets supplies a finite
antidiagonal on any additive commutative monoid. -/
@[instance_reducible] noncomputable def hasAntidiagonalOfEnergy {M : Type*} [AddCommMonoid M]
    (energy : M →+ ℕ) (hfin : ∀ b : ℕ, {m : M | energy m < b}.Finite) :
    Finset.HasAntidiagonal M := by
  classical
  let bound (d : M) : Finset M := (hfin (energy d + 1)).toFinset
  refine
    { antidiagonal := fun d =>
        ((bound d) ×ˢ (bound d)).filter (fun ab => ab.1 + ab.2 = d)
      mem_antidiagonal := ?_ }
  intro d ab
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    have hmem1 : energy ab.1 < energy d + 1 := by
      have hsum := congrArg energy h
      rw [map_add] at hsum
      omega
    have hmem2 : energy ab.2 < energy d + 1 := by
      have hsum := congrArg energy h
      rw [map_add] at hsum
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, h⟩
    · simp only [bound]
      exact (Set.Finite.mem_toFinset (hfin (energy d + 1))).mpr hmem1
    · simp only [bound]
      exact (Set.Finite.mem_toFinset (hfin (energy d + 1))).mpr hmem2

/-- The positive cone-bulk ideal set at level zero is the whole completion. -/
theorem coneBulkPositiveSet_zero
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (energy : M →+ ℕ) :
    coneBulkPositiveSet data energy 0 =
      (Set.univ : Set (degreewiseBulkCoordinateCompletion data.quotData)) := by
  ext x
  simp only [Set.mem_univ, iff_true]
  rw [mem_coneBulkPositiveSet_iff]
  intro c mb hlt
  omega

/-- The positive cone-bulk ideal sets decrease with the level. -/
theorem coneBulkPositiveSet_antitone
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (energy : M →+ ℕ) :
    Antitone (fun p => coneBulkPositiveSet data energy p) := by
  intro p q hpq x hx
  rw [mem_coneBulkPositiveSet_iff] at hx ⊢
  intro c mb hlt
  exact hx c mb (lt_of_lt_of_le hlt hpq)

/-- The positive cone-bulk ideal sets multiply additively: the product of an element of
level i and an element of level j lies in level i+j. -/
theorem coneBulkPositiveSet_mul
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (energy : M →+ ℕ) (i j : ℕ)
    {x y : degreewiseBulkCoordinateCompletion data.quotData}
    (hx : x ∈ coneBulkPositiveSet data energy i)
    (hy : y ∈ coneBulkPositiveSet data energy j) :
    x * y ∈ coneBulkPositiveSet data energy (i + j) := by
  classical
  rw [mem_coneBulkPositiveSet_iff] at hx hy ⊢
  intro c mb hlt
  rw [coneBulkCoefficient_mul data x y c mb]
  refine Finset.sum_eq_zero fun e he =>
    Finset.sum_eq_zero fun p hp =>
      Finset.sum_eq_zero fun s hs => ?_
  have hc := Finset.HasAntidiagonal.mem_antidiagonal.mp he
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hs' : s ⊆ mb.2 := Finset.mem_powerset.mp hs
  have hc' : e.1 + e.2 = c := hc
  have hp'' : p.1 + p.2 = mb.1 := hp'
  have henergy : energy c = energy e.1 + energy e.2 := by
    rw [← hc', map_add]
  have hev : (p.1 + p.2).sum (fun a m => a.1.1 * m) =
      p.1.sum (fun a m => a.1.1 * m) + p.2.sum (fun a m => a.1.1 * m) := by
    rw [Finsupp.sum_add_index' (f := p.1) (g := p.2)
      (h := fun a m => a.1.1 * m)]
    · intro a
      simp
    · intro a b₁ b₂
      rw [mul_add]
  have hodd := Finset.sum_sdiff (s₁ := s) (s₂ := mb.2)
    (f := fun a : OddIdx[d] => a.1.1) hs'
  have hbulk : coneBulkOrder (p.1, s) + coneBulkOrder (p.2, mb.2 \ s) =
      coneBulkOrder mb := by
    rw [coneBulkOrder_def, coneBulkOrder_def, coneBulkOrder_def]
    rw [← hp'', hev, ← hodd]
    ac_rfl
  have hsumord :
      (energy e.1 + coneBulkOrder (p.1, s)) +
        (energy e.2 + coneBulkOrder (p.2, mb.2 \ s)) =
      energy c + coneBulkOrder mb := by
    calc
      (energy e.1 + coneBulkOrder (p.1, s)) +
          (energy e.2 + coneBulkOrder (p.2, mb.2 \ s))
          = (energy e.1 + energy e.2) +
              (coneBulkOrder (p.1, s) +
                coneBulkOrder (p.2, mb.2 \ s)) := by ac_rfl
      _ = (energy e.1 + energy e.2) + coneBulkOrder mb := by rw [hbulk]
      _ = energy c + coneBulkOrder mb := by rw [← henergy]
  have hlt' :
      (energy e.1 + coneBulkOrder (p.1, s)) +
        (energy e.2 + coneBulkOrder (p.2, mb.2 \ s)) < i + j := by
    rwa [hsumord]
  have hzero :
      coneBulkCoefficient data e.1 (p.1, s) x *
        coneBulkCoefficient data e.2 (p.2, mb.2 \ s) y = 0 := by
    by_cases h1 : energy e.1 + coneBulkOrder (p.1, s) < i
    · rw [hx e.1 (p.1, s) h1, zero_mul]
    · have h2 : energy e.2 + coneBulkOrder (p.2, mb.2 \ s) < j := by omega
      rw [hy e.2 (p.2, mb.2 \ s) h2, mul_zero]
  rw [hzero, smul_zero]

/-- The positive cone-bulk ideal set is closed under multiplication by arbitrary
elements on both sides. -/
theorem coneBulkPositiveSet_mul_mem_iff
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (energy : M →+ ℕ) (p : ℕ)
    (x : degreewiseBulkCoordinateCompletion data.quotData)
    (hx : x ∈ coneBulkPositiveSet data energy p)
    (a : degreewiseBulkCoordinateCompletion data.quotData) :
    a * x ∈ coneBulkPositiveSet data energy p ∧
      x * a ∈ coneBulkPositiveSet data energy p := by
  have ha0 : a ∈ coneBulkPositiveSet data energy 0 := by
    rw [coneBulkPositiveSet_zero]; trivial
  constructor
  · have h := coneBulkPositiveSet_mul data energy 0 p ha0 hx
    simpa using h
  · have h := coneBulkPositiveSet_mul data energy p 0 hx ha0
    simpa using h

/-- An ideal whose membership is given by vanishing of all cone-bulk coefficients
of order below p is homogeneous for any grading characterized by the coefficient
total-degree criterion. -/
theorem isHomogeneous_of_coeff_criterion
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (energy : M →+ ℕ)
    (coeff₀ : ℕ → ℤ → S →ₗ[ℂ] ℂ) (du : ℤ)
    (degB : BulkIndex[d] → ℤ) (parB : BulkIndex[d] → ZMod 2)
    (coeff_sep : ∀ s : S, (∀ j k, coeff₀ j k s = 0) → s = 0)
    (grading : (ℤ × ZMod 2) →
      Submodule ℤ (degreewiseBulkCoordinateCompletion data.quotData))
    [GradedRing grading]
    (grading_iff : ∀ w x, x ∈ grading w ↔
      ∀ c mb j k, coeff₀ j k (coneBulkCoefficient data c mb x) ≠ 0 →
        degM c + degB mb + 2 * (j : ℤ) + k * du = w.1 ∧ parB mb = w.2)
    (p : ℕ) (I : Ideal (degreewiseBulkCoordinateCompletion data.quotData))
    (hI : ∀ x, x ∈ I ↔ x ∈ coneBulkPositiveSet data energy p) :
    I.IsHomogeneous grading := by
  classical
  intro w x hx
  let A := degreewiseBulkCoordinateCompletion data.quotData
  let q := data.quotData
  let dx := DirectSum.decompose grading x
  have hxI : x ∈ I := hx
  have hxset : x ∈ coneBulkPositiveSet data energy p := (hI x).mp hxI
  have hxsum : x = ∑ d ∈ dx.support, (dx d : A) := by
    have h := DirectSum.sum_support_of dx
    have h2 := congrArg
      (fun z : ⨁ d : ℤ × ZMod 2, ↥(grading d) =>
        (DirectSum.decompose grading).symm z) h
    rw [DirectSum.decompose_symm_sum] at h2
    simp only [DirectSum.decompose_symm_of] at h2
    have hsymm : (DirectSum.decompose grading).symm dx = x := by
      simp [dx]
    rw [hsymm] at h2
    exact h2.symm
  change (dx w : A) ∈ I
  rw [hI, mem_coneBulkPositiveSet_iff]
  intro c mb hlt
  have hx0 : coneBulkCoefficient data c mb x = 0 :=
    (mem_coneBulkPositiveSet_iff data energy p x).mp hxset c mb hlt
  have hxcoeff : coneBulkCoefficient data c mb x =
      ∑ d ∈ dx.support, coneBulkCoefficient data c mb (dx d : A) := by
    rw [hxsum, map_sum]
  apply coeff_sep
  intro j k
  let d0 : ℤ × ZMod 2 :=
    (degM c + degB mb + 2 * (j : ℤ) + k * du, parB mb)
  have hterm_zero : ∀ d : ℤ × ZMod 2, d ≠ d0 →
      coeff₀ j k (coneBulkCoefficient data c mb (dx d : A)) = 0 := by
    intro d hd
    by_contra hne
    have hmem : (dx d : A) ∈ grading d := (dx d).property
    have hdeg := (grading_iff d (dx d : A)).mp hmem c mb j k hne
    exact hd (Prod.ext hdeg.1.symm hdeg.2.symm)
  have hsumzero :
      ∑ d ∈ dx.support,
          coeff₀ j k (coneBulkCoefficient data c mb (dx d : A)) = 0 := by
    rw [← map_sum, ← hxcoeff, hx0, map_zero]
  by_cases hw : w = d0
  · by_cases hmem : w ∈ dx.support
    · have hsingle :
          ∑ d ∈ dx.support,
              coeff₀ j k (coneBulkCoefficient data c mb (dx d : A)) =
            coeff₀ j k (coneBulkCoefficient data c mb (dx w : A)) := by
        refine Finset.sum_eq_single_of_mem w hmem ?_
        intro d hd hdw
        exact hterm_zero d (by rw [← hw]; exact hdw)
      rw [← hsingle, hsumzero]
    · have hdxw : (dx w : A) = 0 := by
        have hzero := DFinsupp.notMem_support_iff.mp hmem
        exact congrArg (fun t : ↥(grading w) => (t : A)) hzero
      rw [hdxw, map_zero, map_zero]
  · exact hterm_zero w hw

/-- If an element is homogeneous for a grading characterized by the coefficient
degree criterion, then only its outer component in the first degree coordinate can
be nonzero. -/
theorem component_eq_zero_of_mem_grading_coeff
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (coeff₀ : ℕ → ℤ → S →ₗ[ℂ] ℂ) (du : ℤ)
    (degB : BulkIndex[d] → ℤ) (parB : BulkIndex[d] → ZMod 2)
    (hdegB : ∀ mb : BulkIndex[d],
      degB mb = (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)
    (coeff_sep : ∀ s : S, (∀ j k, coeff₀ j k s = 0) → s = 0)
    (coeff_degree : ∀ {w : ℤ} {s : S}, s ∈ GS w → ∀ j k,
      coeff₀ j k s ≠ 0 → 2 * (j : ℤ) + k * du = w)
    (grading : (ℤ × ZMod 2) →
      Submodule ℤ (degreewiseBulkCoordinateCompletion data.quotData))
    [GradedRing grading]
    (grading_iff : ∀ w x, x ∈ grading w ↔
      ∀ c mb j k, coeff₀ j k (coneBulkCoefficient data c mb x) ≠ 0 →
        degM c + degB mb + 2 * (j : ℤ) + k * du = w.1 ∧ parB mb = w.2)
    {w : ℤ × ZMod 2} {x : degreewiseBulkCoordinateCompletion data.quotData}
    (hx : x ∈ grading w) {u : ℤ} (hu : u ≠ w.1) :
    degreewiseCompletionComponent data.quotData x u = 0 := by
  classical
  let A := degreewiseBulkCoordinateCompletion data.quotData
  let q := data.quotData
  let Sx := (show ⨁ j : ℤ, ↥((q.quotientTower j).lim) from x).support
  let y : A := degreewiseCompletionOf q u (degreewiseCompletionComponent q x u)
  have hxsum : x = ∑ i ∈ Sx, degreewiseCompletionOf q i
      (degreewiseCompletionComponent q x i) := by
    exact (DirectSum.sum_support_of
      (show ⨁ j : ℤ, ↥((q.quotientTower j).lim) from x)).symm
  have hcomp_i : ∀ i : ℤ, ∀ v : ℤ, v ≠ i →
      degreewiseCompletionComponent q (degreewiseCompletionOf q i
        (degreewiseCompletionComponent q x i)) v = 0 := by
    intro i v hv
    rw [degreewiseCompletionComponent_eq_apply]
    show (show ⨁ j : ℤ, ↥((q.quotientTower j).lim) from
      degreewiseCompletionOf q i (degreewiseCompletionComponent q x i)) v = 0
    rw [degreewiseCompletionOf_apply]
    exact DirectSum.of_eq_of_ne (β := fun j : ℤ => ↥((q.quotientTower j).lim)) i v _ hv
  have hcoeff_i_mem : ∀ i c mb,
      coneBulkCoefficient data c mb (degreewiseCompletionOf q i
        (degreewiseCompletionComponent q x i)) ∈
        GS (i - degM c - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) := by
    intro i c mb
    exact coneBulkCoefficient_mem_of_degree data i _ (hcomp_i i) c mb
  have hy_zero : y = 0 := by
    apply coneBulkCoefficient_separation data
    intro c mb
    apply coeff_sep
    intro j k
    by_contra hne
    have hdeg_u := coeff_degree (hcoeff_i_mem u c mb) j k hne
    have hdeg_u' : 2 * (j : ℤ) + k * du = u - degM c - degB mb := by
      rw [← hdegB mb] at hdeg_u
      exact hdeg_u
    have hxcoeff : coneBulkCoefficient data c mb x =
        ∑ i ∈ Sx, coneBulkCoefficient data c mb
          (degreewiseCompletionOf q i (degreewiseCompletionComponent q x i)) := by
      calc
        coneBulkCoefficient data c mb x
            = coneBulkCoefficient data c mb
                (∑ i ∈ Sx, degreewiseCompletionOf q i
                  (degreewiseCompletionComponent q x i)) := by
          conv_lhs => rw [hxsum]
        _ = ∑ i ∈ Sx, coneBulkCoefficient data c mb
              (degreewiseCompletionOf q i
                (degreewiseCompletionComponent q x i)) := by rw [map_sum]
    have hterm_i : ∀ i ∈ Sx, i ≠ u →
        coeff₀ j k (coneBulkCoefficient data c mb (degreewiseCompletionOf q i
          (degreewiseCompletionComponent q x i))) = 0 := by
      intro i hi hiu
      by_contra hne_i
      have hdeg_i := coeff_degree (hcoeff_i_mem i c mb) j k hne_i
      have hdeg_i' : 2 * (j : ℤ) + k * du = i - degM c - degB mb := by
        rw [← hdegB mb] at hdeg_i
        exact hdeg_i
      have : i = u := by omega
      exact hiu this
    have hsum_eq : ∑ i ∈ Sx,
          coeff₀ j k (coneBulkCoefficient data c mb (degreewiseCompletionOf q i
            (degreewiseCompletionComponent q x i))) =
        coeff₀ j k (coneBulkCoefficient data c mb y) := by
      by_cases humem : u ∈ Sx
      · have hsingle := Finset.sum_eq_single_of_mem u humem
          (fun i hi hiu => hterm_i i hi hiu)
        exact hsingle
      · have htu : degreewiseCompletionComponent q x u = 0 :=
          DFinsupp.notMem_support_iff.mp humem
        have hyu : coneBulkCoefficient data c mb y = 0 := by
          change coneBulkCoefficient data c mb
            (degreewiseCompletionOf q u (degreewiseCompletionComponent q x u)) = 0
          rw [htu]
          simp
        have hsum0 : ∑ i ∈ Sx,
            coeff₀ j k (coneBulkCoefficient data c mb (degreewiseCompletionOf q i
              (degreewiseCompletionComponent q x i))) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          exact hterm_i i hi (fun h => humem (h ▸ hi))
        rw [hsum0, hyu, map_zero]
    have hxcoeff_jk : coeff₀ j k (coneBulkCoefficient data c mb x) =
        coeff₀ j k (coneBulkCoefficient data c mb y) := by
      calc
        coeff₀ j k (coneBulkCoefficient data c mb x)
            = coeff₀ j k (∑ i ∈ Sx, coneBulkCoefficient data c mb
                (degreewiseCompletionOf q i (degreewiseCompletionComponent q x i))) := by
              rw [hxcoeff]
        _ = ∑ i ∈ Sx, coeff₀ j k (coneBulkCoefficient data c mb
              (degreewiseCompletionOf q i (degreewiseCompletionComponent q x i))) := by
              rw [map_sum]
        _ = coeff₀ j k (coneBulkCoefficient data c mb y) := hsum_eq
    have hx_nonzero : coeff₀ j k (coneBulkCoefficient data c mb x) ≠ 0 := by
      rw [hxcoeff_jk]
      exact hne
    have hdeg_x := (grading_iff w x).mp hx c mb j k hx_nonzero
    have : u = w.1 := by omega
    exact hu this
  have hycomp : degreewiseCompletionComponent q y u =
      degreewiseCompletionComponent q x u := by
    rw [degreewiseCompletionComponent_eq_apply,
      degreewiseCompletionComponent_eq_apply]
    show (show ⨁ j : ℤ, ↥((q.quotientTower j).lim) from
      degreewiseCompletionOf q u (degreewiseCompletionComponent q x u)) u =
        (show ⨁ j : ℤ, ↥((q.quotientTower j).lim) from x) u
    rw [degreewiseCompletionOf_apply, DirectSum.of_eq_same]
    rfl
  rw [← hycomp, hy_zero]
  rw [degreewiseCompletionComponent_eq_apply]
  rfl

/-- The filtration given by the positive cone-bulk ideal sets is complete and
separated on every homogeneous piece of a grading characterized by the coefficient
degree criterion. -/
theorem isCompleteFiltration_of_coeff_criterion
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (energy : M →+ ℕ) (hwt : wt = (Nat.castAddMonoidHom ℝ).comp energy)
    (coeff₀ : ℕ → ℤ → S →ₗ[ℂ] ℂ) (du : ℤ)
    (degB : BulkIndex[d] → ℤ) (parB : BulkIndex[d] → ZMod 2)
    (hdegB : ∀ mb : BulkIndex[d],
      degB mb = (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)
    (coeff_sep : ∀ s : S, (∀ j k, coeff₀ j k s = 0) → s = 0)
    (coeff_degree : ∀ {w : ℤ} {s : S}, s ∈ GS w → ∀ j k,
      coeff₀ j k s ≠ 0 → 2 * (j : ℤ) + k * du = w)
    (grading : (ℤ × ZMod 2) →
      Submodule ℤ (degreewiseBulkCoordinateCompletion data.quotData))
    [GradedRing grading]
    (grading_iff : ∀ w x, x ∈ grading w ↔
      ∀ c mb j k, coeff₀ j k (coneBulkCoefficient data c mb x) ≠ 0 →
        degM c + degB mb + 2 * (j : ℤ) + k * du = w.1 ∧ parB mb = w.2)
    (w : ℤ × ZMod 2) (I : ℕ → Ideal (degreewiseBulkCoordinateCompletion data.quotData))
    (hI : ∀ n x, x ∈ I n ↔ x ∈ coneBulkPositiveSet data energy n) :
    TauCeti.IsCompleteFiltration (fun n =>
      (((I n : Submodule (degreewiseBulkCoordinateCompletion data.quotData)
          (degreewiseBulkCoordinateCompletion data.quotData)).restrictScalars ℤ).comap
        (grading w).subtype)) := by
  classical
  let A := degreewiseBulkCoordinateCompletion data.quotData
  let q := data.quotData
  have hpos_add : ∀ (r : ℕ) {x y : A},
      x ∈ coneBulkPositiveSet data energy r →
      y ∈ coneBulkPositiveSet data energy r →
      x + y ∈ coneBulkPositiveSet data energy r := by
    intro r x y hx hy
    rw [mem_coneBulkPositiveSet_iff] at hx hy ⊢
    intro c mb hlt
    rw [map_add, hx c mb hlt, hy c mb hlt, add_zero]
  have hpos_sum : ∀ (r : ℕ) (s : Finset ℕ) (f : ℕ → A),
      (∀ j ∈ s, f j ∈ coneBulkPositiveSet data energy r) →
      ∑ j ∈ s, f j ∈ coneBulkPositiveSet data energy r := by
    intro r s f hf
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty]
      rw [mem_coneBulkPositiveSet_iff]
      intro c mb hlt
      rw [map_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hpos_add r (hf a (Finset.mem_insert_self a s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  have hcomp_sub : ∀ (x y : A) (u : ℤ),
      degreewiseCompletionComponent q (x - y) u =
        degreewiseCompletionComponent q x u - degreewiseCompletionComponent q y u := by
    intro x y u
    have h := degreewiseCompletionComponent_add q (x - y) y u
    rw [sub_add_cancel] at h
    rw [h]
    abel
  have hnat_add : ∀ (k : ℕ) {x y : A},
      x ∈ coneBulkNativeLevel data k → y ∈ coneBulkNativeLevel data k →
      x + y ∈ coneBulkNativeLevel data k := by
    intro k x y hx hy
    rw [mem_coneBulkNativeLevel_iff] at hx hy ⊢
    intro u
    rw [degreewiseCompletionComponent_add q x y u, map_add, hx u, hy u, add_zero]
  have hnat_zero : ∀ k : ℕ, (0 : A) ∈ coneBulkNativeLevel data k := by
    intro k
    rw [mem_coneBulkNativeLevel_iff]
    intro u
    rw [degreewiseCompletionComponent_eq_component]
    exact map_zero _
  have hnat_sum : ∀ (k : ℕ) (s : Finset ℕ) (f : ℕ → A),
      (∀ j ∈ s, f j ∈ coneBulkNativeLevel data k) →
      ∑ j ∈ s, f j ∈ coneBulkNativeLevel data k := by
    intro k s f hf
    induction s using Finset.induction with
    | empty => simpa using hnat_zero k
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hnat_add k (hf a (Finset.mem_insert_self a s))
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
  have hnat_anti : ∀ {a b : ℕ}, a ≤ b → ∀ {x : A},
      x ∈ coneBulkNativeLevel data b → x ∈ coneBulkNativeLevel data a := by
    intro a b hab x hx
    rw [mem_coneBulkNativeLevel_iff] at hx ⊢
    intro u
    exact ((q.quotientTower u).ker_limπ_antitone hab) (by simpa using hx u)
  refine
    { antitone := ?_
      eq_zero_of_forall_mem := ?_
      exists_limit := ?_ }
  · intro m n hmn x hx
    change (x : A) ∈ I n at hx
    change (x : A) ∈ I m
    exact (hI m (x : A)).mpr
      ((coneBulkPositiveSet_antitone data energy hmn) ((hI n (x : A)).mp hx))
  · intro x hx
    apply Subtype.ext
    change (x : A) = 0
    apply coneBulkCoefficient_separation data
    intro c mb
    have hxI : (x : A) ∈ I (energy c + coneBulkOrder mb + 1) := hx _
    have hxset := (hI _ (x : A)).mp hxI
    exact (mem_coneBulkPositiveSet_iff data energy _ (x : A)).mp hxset c mb
      (Nat.lt_succ_self _)
  · intro seq hseq
    -- A cofinal subsequence adapted to the native levels.
    choose p hp using fun k : ℕ =>
      coneBulkPositiveSet_subset_nativeLevel data energy hwt k
    choose n0 hn0 using fun n : ℕ =>
      coneBulkNativeLevel_subset_positiveSet data energy hwt n
    let N : ℕ → ℕ := fun k => Nat.rec (motive := fun _ => ℕ) 0
      (fun j acc => max (acc + 1) (p j)) k
    have hN_succ : ∀ k, N (k + 1) = max (N k + 1) (p k) := by
      intro k
      rfl
    have hN_ge_id : ∀ k, k ≤ N k := by
      intro k
      induction k with
      | zero => simp [N]
      | succ k ih =>
        rw [hN_succ k]
        omega
    have hN_p : ∀ k, p k ≤ N (k + 1) := by
      intro k
      rw [hN_succ k]
      exact le_max_right _ _
    have hN_mono : Monotone N := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ b hb ih =>
        rw [hN_succ b]
        exact le_trans ih (le_trans (Nat.le_succ (N b)) (le_max_left _ _))
    let T : TauCeti.ModuleTower ℂ := q.quotientTower w.1
    let z : ℕ → T.lim := fun k =>
      degreewiseCompletionComponent q (seq (N k) : A) w.1
    have hcomp_Lfull : ∀ (L : T.lim) (u : ℤ), u ≠ w.1 →
        degreewiseCompletionComponent q
          (degreewiseCompletionOf q w.1 L : A) u = 0 := by
      intro L u hu
      rw [degreewiseCompletionComponent_eq_apply]
      show (show ⨁ j : ℤ, ↥((q.quotientTower j).lim) from
        degreewiseCompletionOf q w.1 L) u = 0
      rw [degreewiseCompletionOf_apply]
      exact DirectSum.of_eq_of_ne (β := fun j : ℤ => ↥((q.quotientTower j).lim))
        w.1 u _ hu
    have hcomp_seq : ∀ (k : ℕ) (u : ℤ), u ≠ w.1 →
        degreewiseCompletionComponent q ((seq k : A)) u = 0 := by
      intro k u hu
      exact component_eq_zero_of_mem_grading_coeff data coeff₀ du degB parB hdegB
        coeff_sep coeff_degree grading grading_iff (seq k).property hu
    have hseq_tower : ∀ m : ℕ,
        z (m + 1) - z m ∈ TauCeti.ModuleTower.limFiltration T m := by
      intro m
      cases m with
      | zero =>
        rw [TauCeti.ModuleTower.limFiltration_zero]
        exact Submodule.mem_top
      | succ k =>
        rw [TauCeti.ModuleTower.limFiltration_succ T k]
        rw [LinearMap.mem_ker]
        have hle : N (k + 1) ≤ N (k + 2) := by
          have := hN_mono (Nat.le_succ (k + 1))
          simpa [Nat.succ_eq_add_one, add_assoc] using this
        have htel : (seq (N (k + 2)) : A) - (seq (N (k + 1)) : A) =
            ∑ j ∈ Finset.Ico (N (k + 1)) (N (k + 2)),
              ((seq (j + 1) : A) - (seq j : A)) := by
          exact (Finset.sum_Ico_sub (fun j : ℕ => (seq j : A)) hle).symm
        have hdiff_j : ∀ j ∈ Finset.Ico (N (k + 1)) (N (k + 2)),
            ((seq (j + 1) : A) - (seq j : A)) ∈ coneBulkNativeLevel data k := by
          intro j hj
          have hjet : (seq (j + 1) : A) - (seq j : A) ∈
              coneBulkPositiveSet data energy j := by
            apply (hI j _).mp
            simpa using hseq j
          have hjge : p k ≤ j := by
            have h1 : N (k + 1) ≤ j := (Finset.mem_Ico.mp hj).1
            exact le_trans (hN_p k) h1
          exact hp k _ ((coneBulkPositiveSet_antitone data energy hjge) hjet)
        have hmemdiff : ((seq (N (k + 2)) : A) - (seq (N (k + 1)) : A)) ∈
            coneBulkNativeLevel data k := by
          rw [htel]
          exact hnat_sum k _ _ hdiff_j
        have hlim := (mem_coneBulkNativeLevel_iff data k _).mp hmemdiff w.1
        have hzsub : z (k + 2) - z (k + 1) =
            degreewiseCompletionComponent q
              ((seq (N (k + 2)) : A) - (seq (N (k + 1)) : A)) w.1 := by
          change degreewiseCompletionComponent q (seq (N (k + 2)) : A) w.1 -
              degreewiseCompletionComponent q (seq (N (k + 1)) : A) w.1 = _
          rw [hcomp_sub]
        rw [hzsub]
        exact hlim
    obtain ⟨L, hL⟩ := (TauCeti.ModuleTower.isCompleteFiltration_lim T).exists_limit z hseq_tower
    let Lfull : A := (degreewiseCompletionOf q w.1 L : A)
    have hLcomp : degreewiseCompletionComponent q Lfull w.1 = L := by
      change degreewiseCompletionComponent q
        (degreewiseCompletionOf q w.1 L : A) w.1 = L
      rw [degreewiseCompletionComponent_eq_apply]
      show (show ⨁ j : ℤ, ↥((q.quotientTower j).lim) from
        degreewiseCompletionOf q w.1 L) w.1 = L
      rw [degreewiseCompletionOf_apply, DirectSum.of_eq_same]
    have hL_diff_native : ∀ k : ℕ, 1 ≤ k →
        Lfull - (seq (N k) : A) ∈ coneBulkNativeLevel data (k - 1) := by
      intro k hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [show k' + 1 - 1 = k' from Nat.add_sub_cancel k' 1]
      rw [mem_coneBulkNativeLevel_iff]
      intro u
      by_cases hu : u = w.1
      · subst hu
        have hmem := hL (k' + 1)
        rw [TauCeti.ModuleTower.limFiltration_succ T k'] at hmem
        rw [LinearMap.mem_ker] at hmem
        rw [hcomp_sub, hLcomp]
        change T.limπ k' (L - z (k' + 1)) = 0
        exact hmem
      · rw [hcomp_sub, hcomp_Lfull L u hu, hcomp_seq (N (k' + 1)) u hu, sub_zero, map_zero]
    have hLfull_mem : Lfull ∈ grading w := by
      rw [grading_iff]
      intro c mb j k hne
      have hmemS := coneBulkCoefficient_mem_of_degree data w.1 Lfull
        (hcomp_Lfull L) c mb
      have hdeg := coeff_degree hmemS j k hne
      have hdeg' : 2 * (j : ℤ) + k * du =
          w.1 - degM c - degB mb := by
        rw [← hdegB mb] at hdeg
        exact hdeg
      have hdegree : degM c + degB mb + 2 * (j : ℤ) + k * du = w.1 := by
        omega
      refine ⟨hdegree, ?_⟩
      -- Compare with a sufficiently deep subsequence term.
      let Lc := coneBulkCoefficientLevel wt c mb
      let kk : ℕ := max (Lc + 2) 2
      have hkk1 : 1 ≤ kk := by omega
      have hLc_le : Lc ≤ kk - 1 := by omega
      let Lfull_minus : A := Lfull - (seq (N kk) : A)
      have hdiff_nat : Lfull_minus ∈ coneBulkNativeLevel data (kk - 1) :=
        hL_diff_native kk hkk1
      have hcoeff_diff : coneBulkCoefficient data c mb Lfull_minus = 0 := by
        rw [coneBulkCoefficient_eq_levelLift]
        apply degreewiseCompletionLevelLift_eq_zero_of_forall_limπ
        intro u
        have hcompzero := (mem_coneBulkNativeLevel_iff data (kk - 1)
          Lfull_minus).mp hdiff_nat u
        exact ((q.quotientTower u).ker_limπ_antitone hLc_le)
          (by simpa using hcompzero)
      have hcoeff_eq : coneBulkCoefficient data c mb Lfull =
          coneBulkCoefficient data c mb ((seq (N kk) : ↥(grading w)) : A) := by
        have hsub : coneBulkCoefficient data c mb Lfull -
            coneBulkCoefficient data c mb ((seq (N kk) : ↥(grading w)) : A) = 0 := by
          simpa [Lfull_minus] using hcoeff_diff
        exact sub_eq_zero.mp hsub
      have hne_seq : coeff₀ j k
          (coneBulkCoefficient data c mb ((seq (N kk) : ↥(grading w)) : A)) ≠ 0 := by
        rw [← hcoeff_eq]
        exact hne
      exact ((grading_iff w _).mp (seq (N kk)).property c mb j k hne_seq).2
    have hconv : ∀ n : ℕ, (⟨Lfull, hLfull_mem⟩ : ↥(grading w)) - seq n ∈
        (((I n : Submodule A A).restrictScalars ℤ).comap (grading w).subtype) := by
      intro n
      change Lfull - (seq n : A) ∈ I n
      rw [hI n]
      let kk : ℕ := max (n + 1) (n0 n + 1)
      have hkk1 : 1 ≤ kk := by omega
      have hn_le_N : n ≤ N kk := le_trans (by omega) (hN_ge_id kk)
      have hn0_le : n0 n ≤ kk - 1 := by omega
      have hdecomp : Lfull - (seq n : A) =
          (Lfull - (seq (N kk) : A)) + ((seq (N kk) : A) - (seq n : A)) := by
        abel
      rw [hdecomp]
      apply hpos_add n
      · have hnat := hL_diff_native kk hkk1
        have hnat' : Lfull - (seq (N kk) : A) ∈ coneBulkNativeLevel data (n0 n) :=
          hnat_anti hn0_le hnat
        exact hn0 n _ hnat'
      · have htel : (seq (N kk) : A) - (seq n : A) =
            ∑ j ∈ Finset.Ico n (N kk), ((seq (j + 1) : A) - (seq j : A)) := by
          exact (Finset.sum_Ico_sub (fun j : ℕ => (seq j : A)) hn_le_N).symm
        rw [htel]
        apply hpos_sum n
        intro j hj
        have hjge : n ≤ j := (Finset.mem_Ico.mp hj).1
        have hsetj : (seq (j + 1) : A) - (seq j : A) ∈
            coneBulkPositiveSet data energy j := by
          apply (hI j _).mp
          simpa using hseq j
        exact (coneBulkPositiveSet_antitone data energy hjge) hsetj
    exact ⟨⟨Lfull, hLfull_mem⟩, hconv⟩

/-- The positive bulk order vanishes only at the constant bulk monomial. -/
theorem coneBulkOrder_eq_zero_iff {d : {a : ℕ // 0 < a} → ℕ}
    (mb : BulkIndex[d]) :
    coneBulkOrder mb = 0 ↔ mb = (0, ∅) := by
  constructor
  · intro h
    rw [coneBulkOrder_def] at h
    have hsum : mb.1.sum (fun a m => a.1.1 * m) = 0 := by omega
    have hodd : ∑ a ∈ mb.2, a.1.1 = 0 := by omega
    have h1 : mb.1 = 0 := by
      ext a
      by_cases ha : a ∈ mb.1.support
      · have hterm : a.1.1 * mb.1 a = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (s := mb.1.support)
            (f := fun x : EvenIdx[d] => x.1.1 * mb.1 x)
            (fun _ _ => Nat.zero_le _)).mp hsum a ha
        rcases Nat.mul_eq_zero.mp hterm with h' | h'
        · exact absurd h' (Nat.ne_of_gt a.1.2)
        · exact h'
      · by_contra hne
        exact ha (Finsupp.mem_support_iff.mpr hne)
    have h2 : mb.2 = ∅ := by
      by_contra hne
      obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h' : a.1.1 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hodd a ha
      exact Nat.ne_of_gt a.1.2 h'
    exact Prod.ext h1 h2
  · rintro rfl
    simp [coneBulkOrder_def]

/-- Under positivity of the natural-valued energy, the kernel of the constant
coefficient homomorphism is the level-one positive cone-bulk ideal. -/
theorem ker_eq_positiveSet_one
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (energy : M →+ ℕ) (hpos : ∀ c : M, c ≠ 0 → 0 < energy c)
    (π : RingHom (degreewiseBulkCoordinateCompletion data.quotData) S)
    (hπ : ∀ x, π x = coneBulkCoefficient data 0 (0, ∅) x)
    (I : Ideal (degreewiseBulkCoordinateCompletion data.quotData))
    (hI : ∀ x, x ∈ I ↔ x ∈ coneBulkPositiveSet data energy 1) :
    RingHom.ker π = I := by
  ext x
  rw [RingHom.mem_ker, hI]
  rw [mem_coneBulkPositiveSet_iff]
  constructor
  · intro hx c mb hlt
    have hc0 : energy c = 0 := by omega
    have hmb0 : coneBulkOrder mb = 0 := by omega
    have hc : c = 0 := by
      by_contra hc
      have := hpos c hc
      omega
    have hmb : mb = (0, ∅) := (coneBulkOrder_eq_zero_iff mb).mp hmb0
    subst hc
    subst hmb
    rw [hπ x] at hx
    exact hx
  · intro hx
    rw [hπ x]
    exact hx 0 (0, ∅) (by simp [coneBulkOrder_def])

/-- The level filtration by positive cone-bulk ideals is two-sided whenever the
natural-valued energy is positive on nonzero classes. -/
theorem isTwoSided_positiveSet
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (energy : M →+ ℕ) (I : ℕ → Ideal (degreewiseBulkCoordinateCompletion data.quotData))
    (hI : ∀ n x, x ∈ I n ↔ x ∈ coneBulkPositiveSet data energy n) :
    ∀ n, (I n).IsTwoSided := by
  intro n
  refine ⟨fun {a} b ha => ?_⟩
  rw [hI n]
  exact (coneBulkPositiveSet_mul_mem_iff data energy n a
    ((hI n a).mp ha) b).2

/-- The positive cone-bulk filtration is complete, separated, multiplicative and
homogeneous for any grading characterized by the coefficient degree criterion. -/
theorem completeSeparatedFilteredGradedRing_of_coeff_criterion
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (energy : M →+ ℕ) (hwt : wt = (Nat.castAddMonoidHom ℝ).comp energy)
    (coeff₀ : ℕ → ℤ → S →ₗ[ℂ] ℂ) (du : ℤ)
    (degB : BulkIndex[d] → ℤ) (parB : BulkIndex[d] → ZMod 2)
    (hdegB : ∀ mb : BulkIndex[d],
      degB mb = (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)
    (coeff_sep : ∀ s : S, (∀ j k, coeff₀ j k s = 0) → s = 0)
    (coeff_degree : ∀ {w : ℤ} {s : S}, s ∈ GS w → ∀ j k,
      coeff₀ j k s ≠ 0 → 2 * (j : ℤ) + k * du = w)
    (grading : (ℤ × ZMod 2) →
      Submodule ℤ (degreewiseBulkCoordinateCompletion data.quotData))
    [GradedRing grading]
    (grading_iff : ∀ w x, x ∈ grading w ↔
      ∀ c mb j k, coeff₀ j k (coneBulkCoefficient data c mb x) ≠ 0 →
        degM c + degB mb + 2 * (j : ℤ) + k * du = w.1 ∧ parB mb = w.2)
    (I : ℕ → Ideal (degreewiseBulkCoordinateCompletion data.quotData))
    (hI : ∀ n x, x ∈ I n ↔ x ∈ coneBulkPositiveSet data energy n) :
    HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredGradedRing.completeSeparatedFilteredGradedRing
      (degreewiseBulkCoordinateCompletion data.quotData) grading I := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm le_top
    intro x hx
    rw [hI 0]
    rw [coneBulkPositiveSet_zero]
    trivial
  · intro m n hmn x hx
    rw [hI m]
    exact (coneBulkPositiveSet_antitone data energy hmn) ((hI n x).mp hx)
  · intro i j
    refine Ideal.mul_le.mpr fun x hx y hy => ?_
    rw [hI (i + j)]
    exact coneBulkPositiveSet_mul data energy i j ((hI i x).mp hx) ((hI j y).mp hy)
  · intro n
    exact isHomogeneous_of_coeff_criterion data energy coeff₀ du degB parB
      coeff_sep grading grading_iff n (I n) (hI n)
  · intro w
    exact isCompleteFiltration_of_coeff_criterion data energy hwt coeff₀ du degB parB
      hdegB coeff_sep coeff_degree grading grading_iff w I hI

end HodgeAtoms
