module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.laurent_plus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import TauCeti.LinearAlgebra.Graded.LinearMap
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.scales
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.scaled_entries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.leading_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.phi_block

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredGradedRing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

set_option autoImplicit false

/-- Let `Φ` be the degree preserving matrix of the base and center columns over the completed
coefficient ring, and suppose that its reduction at the zero curve class and the zero bulk monomial
has the leading values of the initial Fourier columns below the first remainder terms. Then `Φ` is
invertible, and after rescaling by the source and target scales the reduced matrix lies over the
subring without negative powers, agrees with the leading matrix `L` up to the stated orders, and
both inverses are the sums of the two geometric series in the error matrices. -/
theorem column_block (r : ℕ) (hr : 2 ≤ r) {A : Type} [Ring A] [Algebra ℂ A] {N B : Type}
    [AddCommMonoid N] [DecidableEq N] [DecidableEq B]
    (coeff : N → B → A →ₗ[ℂ] (blowupLaurent ℂ (r : ℤ)).carrier)
    (curveDegree : N →+ ℤ) (bulkDegree : B → ℤ) (bulkParity : B → ZMod 2) (E₀ : B)
    (hB0 : bulkDegree E₀ = 0) (hP0 : bulkParity E₀ = 0)
    (grading : ℤ × ZMod 2 → Submodule ℤ A) [GradedRing grading]
    (hgrading : ∀ w x, x ∈ grading w ↔ ∀ β ν z k,
      (blowupLaurent ℂ (r : ℤ)).presentation.coefficient z k (coeff β ν x) ≠ 0 →
        curveDegree β + bulkDegree ν + 2 * (z : ℤ) + k * (if Even (r : ℤ) then -2 else -1) = w.1 ∧
          bulkParity ν = w.2)
    (σ : (blowupLaurent ℂ (r : ℤ)).carrier →+* A) (π : A →+* (blowupLaurent ℂ (r : ℤ)).carrier)
    (hσ : ∀ β ν x, coeff β ν (σ x) = if β = 0 ∧ ν = E₀ then x else 0)
    (hπ : ∀ x, π x = coeff 0 E₀ x)
    (Rplus : Subring (blowupLaurent ℂ (r : ℤ)).carrier)
    (hRplus : ∀ x, x ∈ Rplus ↔ x ∈ laurentOrderFiltration (blowupLaurent ℂ (r : ℤ)) 0)
    (scalarplus : ℂ →+* Rplus)
    (hscalarplus : Rplus.subtype.comp scalarplus = algebraMap ℂ (blowupLaurent ℂ (r : ℤ)).carrier)
    (Jplus : ℕ → Ideal Rplus) (Ipos : ℕ → Ideal A)
    (hJplus : ∀ (p : ℕ) (x : Rplus), x ∈ Jplus p ↔ ∀ (z : ℕ) (k : ℤ), k < (p : ℤ) →
      (blowupLaurent ℂ (r : ℤ)).presentation.coefficient z k x.val = 0)
    (hcompl : completeSeparatedFilteredGradedRing A grading Ipos)
    (htwo : ∀ p, (Ipos p).IsTwoSided) (hker : RingHom.ker π = Ipos 1)
    {IX IZ : Type} [Fintype IX] [Fintype IZ] [DecidableEq IX] [DecidableEq IZ]
    [Fintype (IX ⊕ (Fin (r - 1) × IZ))] [DecidableEq (IX ⊕ (Fin (r - 1) × IZ))]
    (dX : IX → ℕ) (dZ : IZ → ℕ) (columnDegree : IX ⊕ (Fin (r - 1) × IZ) → ℕ)
    (basisDegree : IX ⊕ (Fin (r - 1) × IZ) → ℤ) (basisParity : IX ⊕ (Fin (r - 1) × IZ) → ZMod 2)
    (shift : IX ⊕ (Fin (r - 1) × IZ) → ℤ)
    (hcX : ∀ i, columnDegree (.inl i) = dX i)
    (hcZ : ∀ l i, columnDegree (.inr (l, i)) = 2 * l.val + dZ i + 2)
    (hbX : ∀ i, basisDegree (.inl i) = dX i) (hbZ : ∀ l i, basisDegree (.inr (l, i)) = dZ i)
    (hpar : ∀ i, basisParity i = (basisDegree i : ZMod 2))
    (hshX : ∀ i, shift (.inl i) = 0) (hshZ : ∀ m, shift (.inr m) = r)
    (stride : ℤ) (hstride : stride = if Even (r : ℤ) then 1 else 2)
    (S T : IX ⊕ (Fin (r - 1) × IZ) → (blowupLaurent ℂ (r : ℤ)).carrier)
    (hSX : ∀ x, S (.inl x) = 1)
    (hSZ : ∀ l m, S (.inr (l, m)) = blowupMonomial (r : ℤ) ((-1) ^ l.val *
      Complex.exp (Real.pi * Complex.I * r * (l.val + 1) / ((r : ℂ) - 1)))
        (stride * ((l.val : ℤ) + 1)))
    (hTX : ∀ x, T (.inl x) = 1)
    (hTZ : ∀ j w, T (.inr (j, w)) = blowupMonomial (r : ℤ) ((qAmplitude r : ℂ) * qPhase r j.val)
      (centerAmplitudePower r hr))
    (bplus : Module.Basis (IX ⊕ (Fin (r - 1) × IZ)) Rplus (IX ⊕ (Fin (r - 1) × IZ) → Rplus))
    (hbplus : bplus = Pi.basisFun Rplus _)
    (b₀ : Module.Basis (IX ⊕ (Fin (r - 1) × IZ)) (blowupLaurent ℂ (r : ℤ)).carrier
      (IX ⊕ (Fin (r - 1) × IZ) → (blowupLaurent ℂ (r : ℤ)).carrier))
    (hb₀ : b₀ = Pi.basisFun (blowupLaurent ℂ (r : ℤ)).carrier _)
    (b𝓡 : Module.Basis (IX ⊕ (Fin (r - 1) × IZ)) A (IX ⊕ (Fin (r - 1) × IZ) → A)) (hb𝓡 : b𝓡 = Pi.basisFun A _)
    (D : IZ → IX → ℂ) (hD : ∀ w x, D w x ≠ 0 → dZ w = dX x)
    (L : Module.End Rplus (IX ⊕ (Fin (r - 1) × IZ) → Rplus))
    (hLXX : ∀ x y, L (bplus (.inl y)) (.inl x) = if x = y then 1 else 0)
    (hLXZ : ∀ x m, L (bplus (.inr m)) (.inl x) = 0)
    (hLZX : ∀ j z x, L (bplus (.inl x)) (.inr (j, z)) = scalarplus (D z x))
    (hLZZ : ∀ j z l m, L (bplus (.inr (l, m))) (.inr (j, z)) = if z = m then
      scalarplus ((Complex.exp (2 * Real.pi * Complex.I / ((r : ℂ) - 1)) ^
        (j.val * (l.val + 1)))⁻¹) else 0)
    (grS grT : ℤ × ZMod 2 → AddSubgroup (IX ⊕ (Fin (r - 1) × IZ) → A))
    (hgrS : ∀ w f, f ∈ grS w ↔ ∀ i, f i ∈ grading (w.1 - columnDegree i, w.2 - basisParity i))
    (hgrT : ∀ w f, f ∈ grT w ↔
      ∀ i, f i ∈ grading (w.1 - (basisDegree i + shift i), w.2 - basisParity i))
    (Φ : Module.End A (IX ⊕ (Fin (r - 1) × IZ) → A)) (hΦ : LinearMap.IsHomogeneous Φ grS grT 0)
    (hXX : ∀ x y z k, k < stride * ((r : ℤ) - 1) →
      (blowupLaurent ℂ (r : ℤ)).presentation.coefficient z k
        (π (Φ (b𝓡 (.inl y)) (.inl x))) =
        if z = 0 ∧ k = 0 then (if x = y then 1 else 0) else 0)
    (hXZ : ∀ x l w z k, k < stride * ((r : ℤ) - 1) →
      (blowupLaurent ℂ (r : ℤ)).presentation.coefficient z k
        (π (Φ (b𝓡 (.inr (l, w))) (.inl x))) = 0)
    (hZX : ∀ j w x z k, k < centerAmplitudePower r hr + stride →
      (blowupLaurent ℂ (r : ℤ)).presentation.coefficient z k
        (π (Φ (b𝓡 (.inl x)) (.inr (j, w)))) =
        if z = 0 ∧ k = centerAmplitudePower r hr then
          (qAmplitude r : ℂ) * qPhase r j.val * D w x else 0)
    (hZZ : ∀ j w l v z k,
      k < centerAmplitudePower r hr - stride * ((l.val : ℤ) + 1) + stride →
      (blowupLaurent ℂ (r : ℤ)).presentation.coefficient z k
        (π (Φ (b𝓡 (.inr (l, v))) (.inr (j, w)))) =
        if z = 0 ∧ k = centerAmplitudePower r hr - stride * ((l.val : ℤ) + 1) then
          (qAmplitude r : ℂ) * qPhase r j.val * ((-1 : ℂ) ^ l.val *
            lambdaPhase r j.val ^ (l.val + 1)) * (if w = v then 1 else 0) else 0)
    (bd : IX ⊕ (Fin (r - 1) × IZ) → IX ⊕ (Fin (r - 1) × IZ) → ℤ)
    (hbXX : ∀ x y, bd (.inl x) (.inl y) = stride * ((r : ℤ) - 1))
    (hbXZ : ∀ x l w, bd (.inl x) (.inr (l, w)) = stride * ((r : ℤ) + l.val))
    (hbZ' : ∀ m j, bd (.inr m) j = stride) :
    let extendplus (f : Module.End Rplus (IX ⊕ (Fin (r - 1) × IZ) → Rplus)) :
        Module.End (blowupLaurent ℂ (r : ℤ)).carrier (IX ⊕ (Fin (r - 1) × IZ) → (blowupLaurent ℂ (r : ℤ)).carrier) :=
      b₀.constr (blowupLaurent ℂ (r : ℤ)).carrier (fun j i => (f (bplus j) i).val)
    let extend (f : Module.End (blowupLaurent ℂ (r : ℤ)).carrier (IX ⊕ (Fin (r - 1) × IZ) → (blowupLaurent ℂ (r : ℤ)).carrier)) :
        Module.End A (IX ⊕ (Fin (r - 1) × IZ) → A) := b𝓡.constr ℕ (fun j i => σ (f (b₀ j) i))
    let reduce (f : Module.End A (IX ⊕ (Fin (r - 1) × IZ) → A)) :
        Module.End (blowupLaurent ℂ (r : ℤ)).carrier (IX ⊕ (Fin (r - 1) × IZ) → (blowupLaurent ℂ (r : ℤ)).carrier) :=
      b₀.constr (blowupLaurent ℂ (r : ℤ)).carrier (fun j i => π (f (b𝓡 j) i))
    let Sdiag : Module.End A (IX ⊕ (Fin (r - 1) × IZ) → A) := b𝓡.constr ℕ (fun j => σ (S j) • b𝓡 j)
    let Tdiag : Module.End A (IX ⊕ (Fin (r - 1) × IZ) → A) := b𝓡.constr ℕ (fun j => σ (T j) • b𝓡 j)
    let M := Ring.inverse Tdiag * Φ * Sdiag
    IsUnit Φ ∧ (∀ i j, reduce M (b₀ j) i ∈ Rplus) ∧
      ∀ M₀ : Module.End Rplus (IX ⊕ (Fin (r - 1) × IZ) → Rplus),
        (∀ i j, (M₀ (bplus j) i).val = reduce M (b₀ j) i) →
        let Eexc := M₀ - L
        let Cplus := Ring.inverse M₀
        let C₀ := extendplus Cplus
        let Δ := M - extend (extendplus M₀)
        let termplus (k : ℕ) := (-(Ring.inverse L * Eexc)) ^ k * Ring.inverse L
        let term (k : ℕ) := (-(extend C₀ * Δ)) ^ k * extend C₀
        IsUnit Sdiag ∧ IsUnit Tdiag ∧ IsUnit L ∧ IsUnit M₀ ∧ IsUnit M ∧
        (∀ i j, Eexc (bplus j) i ∈ Jplus 1) ∧
        (∀ i j z k, k < bd i j →
          (blowupLaurent ℂ (r : ℤ)).presentation.coefficient z k (Eexc (bplus j) i).val = 0) ∧
        (∀ n i j, (Cplus - ∑ k ∈ Finset.range n, termplus k) (bplus j) i ∈ Jplus n) ∧
        (∀ i j, Δ (b𝓡 j) i ∈ Ipos 1) ∧
        (∀ n i j, (Ring.inverse M - ∑ k ∈ Finset.range n, term k) (b𝓡 j) i ∈ Ipos n) ∧
        Ring.inverse Φ = Sdiag * Ring.inverse M * Ring.inverse Tdiag := by
  subst hbplus hb₀ hb𝓡
  have hst1 : 1 ≤ stride := by rw [hstride]; split_ifs <;> norm_num
  have hr2 : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have hτ : ∀ v, (scalarplus v).val = algebraMap ℂ (blowupLaurent ℂ (r : ℤ)).carrier v := fun v =>
    RingHom.congr_fun hscalarplus v
  have hLu : IsUnit L := leading_end_isUnit r hr scalarplus D L hLXX hLXZ hLZX hLZZ
  obtain ⟨c1, c2, c3, c4⟩ := scaled_entries (r : ℤ) (centerAmplitudePower r hr) stride
    (fun j : Fin (r - 1) => (qAmplitude r : ℂ) * qPhase r j.val)
    (fun l : Fin (r - 1) => (-1) ^ l.val *
      Complex.exp (Real.pi * Complex.I * r * (l.val + 1) / ((r : ℂ) - 1)))
    (fun j => iritaniTargetCoefficient_ne_zero hr j.val)
    (fun j l => (-1 : ℂ) ^ l.val * lambdaPhase r j.val ^ (l.val + 1))
    (fun j l => (Complex.exp (2 * Real.pi * Complex.I / ((r : ℂ) - 1)) ^
        (j.val * (l.val + 1)))⁻¹)
    (fun j l => lambdaPhase_mul_scale r hr j.val l.val) D S T hSX hSZ hTX hTZ
    (fun i j => π (Φ (Pi.basisFun A _ j) i)) (fun i j => (L (Pi.basisFun Rplus _ j) i).val)
    hXX hXZ hZX hZZ
    (fun x y => by
      beta_reduce
      rw [hLXX]
      by_cases hxy : x = y
      · rw [ite_eq_left hxy, ite_eq_left hxy]
        rfl
      · rw [ite_eq_right hxy, ite_eq_right hxy]
        rfl)
    (fun x m => by beta_reduce; rw [hLXZ]; rfl)
    (fun j w x => by beta_reduce; rw [hLZX, hτ])
    (fun j w l v => by
      beta_reduce
      rw [hLZZ]
      by_cases hwv : w = v
      · rw [ite_eq_left hwv, ite_eq_left hwv]
        exact hτ _
      · rw [ite_eq_right hwv, ite_eq_right hwv]
        rfl)
  have hSu : ∀ i, IsUnit (S i) := by
    rintro (x | ⟨l, m⟩)
    · rw [hSX]
      exact isUnit_one
    · rw [hSZ]
      exact blowupMonomial_isUnit_of_ne_zero _ (iritaniSourceCoefficient_ne_zero r l) _
  have hTu : ∀ i, IsUnit (T i) := by
    rintro (x | ⟨l, m⟩)
    · rw [hTX]
      exact isUnit_one
    · rw [hTZ]
      exact blowupMonomial_isUnit_of_ne_zero _ (iritaniTargetCoefficient_ne_zero hr l.val) _
  have hone : ∀ n : ℤ, n = 0 → (1 : (blowupLaurent ℂ (r : ℤ)).carrier) ∈
      (blowupLaurent ℂ (r : ℤ)).grading n := by
    rintro n rfl
    exact one_mem_blowupLaurent_grading (r : ℤ)
  refine phi_block (r : ℤ) coeff curveDegree bulkDegree bulkParity E₀ hB0 hP0 grading hgrading σ π
    hσ hπ Rplus hRplus Jplus Ipos hJplus hcompl htwo hker
    (fun i => (basisDegree i, basisParity i)) (fun i => ((columnDegree i : ℤ), basisParity i))
    (fun i => (basisDegree i + shift i, basisParity i)) S T hSu hTu ?_ (fun i => sub_self _) ?_
    (fun i => sub_self _) grS grT hgrS hgrT Φ hΦ L hLu ?_ bd ?_ ?_
  · rintro (x | ⟨l, m⟩)
    · rw [hSX]
      refine hone _ ?_
      change basisDegree (.inl x) - (columnDegree (.inl x) : ℤ) = 0
      rw [hcX, hbX, sub_self]
    · rw [hSZ]
      have h := blowupMonomial_mem_grading (r : ℤ) ((-1) ^ l.val *
        Complex.exp (Real.pi * Complex.I * r * (l.val + 1) / ((r : ℂ) - 1)))
          (stride * ((l.val : ℤ) + 1))
      have he : stride * ((l.val : ℤ) + 1) * (if Even (r : ℤ) then (-2 : ℤ) else -1) =
          basisDegree (.inr (l, m)) - (columnDegree (.inr (l, m)) : ℤ) := by
        rw [hstride, sourceScaleDegree, hcZ, hbZ]
        push_cast
        ring
      rw [he] at h
      exact h
  · rintro (x | ⟨l, m⟩)
    · rw [hTX, Ring.inverse_one]
      refine hone _ ?_
      change basisDegree (.inl x) + shift (.inl x) - basisDegree (.inl x) = 0
      rw [hshX, add_zero, sub_self]
    · rw [hTZ]
      have h := ring_inverse_blowupMonomial_mem_grading (r : ℤ)
        (iritaniTargetCoefficient_ne_zero hr l.val) (centerAmplitudePower r hr)
      have he : -(centerAmplitudePower r hr * (if Even (r : ℤ) then (-2 : ℤ) else -1)) =
          basisDegree (.inr (l, m)) + shift (.inr (l, m)) - basisDegree (.inr (l, m)) := by
        rw [centerAmplitudePower_mul_du hr, hshZ]
        ring
      rw [he] at h
      exact h
  · have hsc : ∀ (v : ℂ) z k, (blowupLaurent ℂ (r : ℤ)).presentation.coefficient z k
        (algebraMap ℂ (blowupLaurent ℂ (r : ℤ)).carrier v) ≠ 0 → z = 0 ∧ k = 0 ∧ v ≠ 0 := by
      intro v z k hne
      rw [blowupCoefficient_algebraMap] at hne
      by_cases h0 : z = 0 ∧ k = 0
      · rw [ite_eq_left h0] at hne
        exact ⟨h0.1, h0.2, hne⟩
      · rw [ite_eq_right h0] at hne
        exact absurd rfl hne
    have hzero : ∀ z k, ¬ (blowupLaurent ℂ (r : ℤ)).presentation.coefficient z k
        (0 : Rplus).val ≠ 0 := fun z k h => h (map_zero _)
    have hdeg : ∀ (i j : IX ⊕ (Fin (r - 1) × IZ)) (z : ℕ) (k : ℤ), z = 0 → k = 0 →
        basisDegree i = basisDegree j →
        2 * (z : ℤ) + k * (if Even (r : ℤ) then -2 else -1) = basisDegree j - basisDegree i ∧
          basisParity j - basisParity i = 0 := by
      rintro i j z k rfl rfl hij
      rw [hpar, hpar, hij]
      simp
    rintro (x | ⟨j, w⟩) (y | ⟨l, v⟩) z k hne
    · rw [hLXX] at hne
      by_cases hxy : x = y
      · rw [ite_eq_left hxy] at hne
        have h1 : ((1 : Rplus).val) = algebraMap ℂ (blowupLaurent ℂ (r : ℤ)).carrier 1 :=
          (map_one _).symm
        rw [h1] at hne
        obtain ⟨hz, hk, -⟩ := hsc _ _ _ hne
        exact hdeg _ _ z k hz hk (by rw [hxy])
      · rw [ite_eq_right hxy] at hne
        exact absurd hne (hzero z k)
    · rw [hLXZ] at hne
      exact absurd hne (hzero z k)
    · rw [hLZX, hτ] at hne
      obtain ⟨hz, hk, hv⟩ := hsc _ _ _ hne
      exact hdeg _ _ z k hz hk (by rw [hbX, hbZ, hD w y hv])
    · rw [hLZZ] at hne
      by_cases hwv : w = v
      · rw [ite_eq_left hwv, hτ] at hne
        obtain ⟨hz, hk, -⟩ := hsc _ _ _ hne
        exact hdeg _ _ z k hz hk (by rw [hbZ, hbZ, hwv])
      · rw [ite_eq_right hwv] at hne
        exact absurd hne (hzero z k)
  · rintro (x | m) (y | ⟨l, v⟩)
    · rw [hbXX]
      nlinarith
    · rw [hbXZ]
      have : (0 : ℤ) ≤ l.val := Int.natCast_nonneg _
      nlinarith
    · rw [hbZ']
      exact hst1
    · rw [hbZ']
      exact hst1
  · rintro (x | ⟨j, w⟩) (y | ⟨l, v⟩) z k hk
    · rw [hbXX] at hk
      exact c1 x y z k hk
    · rw [hbXZ] at hk
      exact c2 x l v z k hk
    · rw [hbZ'] at hk
      exact c3 j w y z k hk
    · rw [hbZ'] at hk
      exact c4 j w l v z k hk

end HodgeAtoms
