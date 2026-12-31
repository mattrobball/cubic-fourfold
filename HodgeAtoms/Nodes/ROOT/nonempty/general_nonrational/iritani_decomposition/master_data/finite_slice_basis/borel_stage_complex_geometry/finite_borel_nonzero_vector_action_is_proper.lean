module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Constructions
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Hausdorff

public section

open Complex Function Set Topology
open scoped ComplexConjugate

namespace HodgeAtoms

/-- The scalar action of nonzero complex numbers on nonzero vectors in a finite-dimensional
complex vector space is proper. -/
@[blueprint "finite_borel_nonzero_vector_action_is_proper"]
theorem finiteBorelNonzeroVectorActionIsProper (s : ℕ) :
    ProperSMul ℂˣ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) := by
  rw [properSMul_iff]
  let V := Fin (s + 1) → ℂ
  let X := Units.nonZeroSubMul ℂ V
  let φ : ℂˣ × X → X × X := fun gx ↦ (gx.1 • gx.2, gx.2)
  change IsProperMap φ
  -- Pairs of nonzero vectors lying on a common complex line.
  let parallel : X × X → Prop := fun p ↦
    ∀ i j : Fin (s + 1), (p.1 : V) i * (p.2 : V) j = (p.1 : V) j * (p.2 : V) i
  let normSqC : V → ℂ := fun v ↦ ∑ i : Fin (s + 1), conj (v i) * v i
  -- Global continuous formula for the scalar: ⟨x, y⟩ / ‖x‖².
  let recovered : X × X → ℂ := fun p ↦
    (∑ i : Fin (s + 1), conj ((p.2 : V) i) * (p.1 : V) i) / normSqC (p.2 : V)
  have coe_ne_zero (x : X) : (x : V) ≠ 0 := x.property
  have normSqC_ne_zero {v : V} (hv : v ≠ 0) : normSqC v ≠ 0 := by
    intro h
    have hsumC : ∑ i : Fin (s + 1), (normSq (v i) : ℂ) = 0 := by
      simpa [normSqC, normSq_eq_conj_mul_self] using h
    have hsum : ∑ i : Fin (s + 1), normSq (v i) = 0 := by
      apply ofReal_injective
      rw [ofReal_sum, ofReal_zero]
      exact hsumC
    obtain ⟨i, hi⟩ := ne_iff.mp hv
    have hle : normSq (v i) ≤ ∑ j : Fin (s + 1), normSq (v j) :=
      Finset.single_le_sum (fun j _ ↦ normSq_nonneg (v j)) (Finset.mem_univ i)
    have hzero : normSq (v i) = 0 :=
      le_antisymm (by simpa [hsum] using hle) (normSq_nonneg _)
    exact hi (normSq_eq_zero.mp hzero)
  have hcoord1 (i : Fin (s + 1)) : Continuous (fun p : X × X ↦ (p.1 : V) i) :=
    (continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)
  have hcoord2 (i : Fin (s + 1)) : Continuous (fun p : X × X ↦ (p.2 : V) i) :=
    (continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd)
  have hcont_rec : Continuous recovered := by
    have hnum : Continuous (fun p : X × X ↦
        ∑ i : Fin (s + 1), conj ((p.2 : V) i) * (p.1 : V) i) := by
      refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
      exact ((continuous_conj.comp (hcoord2 i)).mul (hcoord1 i))
    have hden : Continuous (fun p : X × X ↦ normSqC (p.2 : V)) := by
      have hnorm : Continuous normSqC := by
        refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
        exact (continuous_conj.comp (continuous_apply i)).mul (continuous_apply i)
      exact hnorm.comp (continuous_subtypeVal.comp continuous_snd)
    exact hnum.div₀ hden fun p ↦ normSqC_ne_zero (coe_ne_zero p.2)
  have exists_coord (x : X) : ∃ i, (x : V) i ≠ 0 := by
    obtain ⟨i, hi⟩ := ne_iff.mp (coe_ne_zero x)
    exact ⟨i, hi⟩
  have coord_smul (g : ℂˣ) (x : X) (k : Fin (s + 1)) :
      ((g • x : X) : V) k = (g : ℂ) * (x : V) k := by
    rw [SubMulAction.val_smul, Pi.smul_apply, Units.smul_def, smul_eq_mul]
  have parallel_coord (p : X × X) (hp : parallel p) (i : Fin (s + 1))
      (hi : (p.2 : V) i ≠ 0) :
      (p.1 : V) = ((p.1 : V) i / (p.2 : V) i) • (p.2 : V) := by
    ext j
    rw [Pi.smul_apply, smul_eq_mul]
    apply mul_right_cancel₀ hi
    calc
      (p.1 : V) j * (p.2 : V) i = (p.1 : V) i * (p.2 : V) j := (hp i j).symm
      _ = ((p.1 : V) i / (p.2 : V) i * (p.2 : V) i) * (p.2 : V) j := by
          rw [div_mul_cancel₀ _ hi]
      _ = (p.1 : V) i / (p.2 : V) i * ((p.2 : V) i * (p.2 : V) j) := by
          rw [mul_assoc]
      _ = (p.1 : V) i / (p.2 : V) i * ((p.2 : V) j * (p.2 : V) i) := by
          rw [mul_comm ((p.2 : V) i) ((p.2 : V) j)]
      _ = (p.1 : V) i / (p.2 : V) i * (p.2 : V) j * (p.2 : V) i := by
          rw [← mul_assoc]
  have parallel_φ (g : ℂˣ) (x : X) : parallel (g • x, x) := by
    intro i j
    show ((g • x : X) : V) i * (x : V) j = ((g • x : X) : V) j * (x : V) i
    rw [coord_smul g x i, coord_smul g x j]
    rw [mul_assoc, mul_comm ((x : V) i) ((x : V) j), ← mul_assoc]
  have recovered_smul (g : ℂˣ) (x : X) : recovered (g • x, x) = (g : ℂ) := by
    unfold recovered
    simp_rw [coord_smul g x]
    have hterm (i : Fin (s + 1)) :
        conj ((x : V) i) * ((g : ℂ) * (x : V) i) =
          (g : ℂ) * (conj ((x : V) i) * (x : V) i) := by
      rw [← mul_assoc, mul_comm (conj ((x : V) i)) (g : ℂ), mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ _ (normSqC_ne_zero (coe_ne_zero x))
  have recovered_eq_div (p : X × X) (hp : parallel p) (i : Fin (s + 1))
      (hi : (p.2 : V) i ≠ 0) :
      recovered p = (p.1 : V) i / (p.2 : V) i := by
    set c : ℂ := (p.1 : V) i / (p.2 : V) i
    have hy : (p.1 : V) = c • (p.2 : V) := parallel_coord p hp i hi
    have hpt (k : Fin (s + 1)) : (p.1 : V) k = c * (p.2 : V) k := by
      rw [hy, Pi.smul_apply, smul_eq_mul]
    unfold recovered
    simp_rw [hpt]
    have hterm (k : Fin (s + 1)) :
        conj ((p.2 : V) k) * (c * (p.2 : V) k) =
          c * (conj ((p.2 : V) k) * (p.2 : V) k) := by
      rw [← mul_assoc, mul_comm (conj ((p.2 : V) k)) c, mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ _ (normSqC_ne_zero (coe_ne_zero p.2))
  have recovered_eq (p : X × X) (hp : parallel p) :
      (p.1 : V) = recovered p • (p.2 : V) := by
    obtain ⟨i, hi⟩ := exists_coord p.2
    rw [recovered_eq_div p hp i hi]
    exact parallel_coord p hp i hi
  have recovered_ne (p : X × X) (hp : parallel p) : recovered p ≠ 0 := by
    intro h0
    apply coe_ne_zero p.1
    rw [recovered_eq p hp, h0, zero_smul]
  have hclosed : IsClosed {p : X × X | parallel p} := by
    have heq :
        {p : X × X | parallel p} =
          ⋂ i : Fin (s + 1), ⋂ j : Fin (s + 1),
            {p : X × X | (p.1 : V) i * (p.2 : V) j = (p.1 : V) j * (p.2 : V) i} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter, parallel]
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    exact isClosed_eq ((hcoord1 i).mul (hcoord2 j)) ((hcoord1 j).mul (hcoord2 i))
  let Z := {p : X × X // parallel p}
  let φ' : ℂˣ × X → Z := fun gx ↦ ⟨φ gx, parallel_φ gx.1 gx.2⟩
  let ψ₁ : Z → ℂˣ := fun z ↦ Units.mk0 (recovered z.1) (recovered_ne z.1 z.2)
  let ψ : Z → ℂˣ × X := fun z ↦ (ψ₁ z, z.1.2)
  have hleft : LeftInverse ψ φ' := by
    rintro ⟨g, x⟩
    apply Prod.ext
    · apply Units.ext
      simp only [ψ, ψ₁, φ', Units.val_mk0]
      exact recovered_smul g x
    · rfl
  have hright : LeftInverse φ' ψ := by
    intro z
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      simp only [φ', ψ, ψ₁]
      exact (recovered_eq z.1 z.2).symm
    · rfl
  have hcont_φ : Continuous φ :=
    (continuous_smul.comp (continuous_fst.prodMk continuous_snd)).prodMk continuous_snd
  have hcont_φ' : Continuous φ' := hcont_φ.subtype_mk fun gx ↦ parallel_φ gx.1 gx.2
  have hcont_ψ₁ : Continuous ψ₁ := by
    rw [Units.isEmbedding_val₀.toIsInducing.continuous_iff]
    have hcoe : (Units.val : ℂˣ → ℂ) ∘ ψ₁ = fun z ↦ recovered z.1 := by
      ext z
      simp [ψ₁, Units.val_mk0]
    rw [hcoe]
    exact hcont_rec.comp continuous_subtypeVal
  have hcont_ψ : Continuous ψ :=
    hcont_ψ₁.prodMk (continuous_snd.comp continuous_subtypeVal)
  have hInd_φ' : IsInducing φ' := by
    refine IsInducing.of_comp hcont_φ' hcont_ψ ?_
    have hid : ψ ∘ φ' = id := funext hleft
    rw [hid]
    exact IsInducing.id
  have hφ_eq : Subtype.val ∘ φ' = φ := by
    funext gx
    rfl
  have hφ'_closed : IsClosedEmbedding φ' :=
    ⟨⟨hInd_φ', LeftInverse.injective hleft⟩,
      by
        rw [range_eq_univ.mpr (LeftInverse.surjective hright)]
        exact isClosed_univ⟩
  have hembed : IsClosedEmbedding φ := by
    rw [← hφ_eq]
    exact (IsClosedEmbedding.subtypeVal hclosed).comp hφ'_closed
  exact hembed.isProperMap

end HodgeAtoms
