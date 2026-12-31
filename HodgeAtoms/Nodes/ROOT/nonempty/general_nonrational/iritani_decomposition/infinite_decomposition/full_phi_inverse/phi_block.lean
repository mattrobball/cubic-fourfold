module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.laurent_plus
public import TauCeti.LinearAlgebra.Graded.LinearMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.v1_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.plus_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.matrices
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.scaled_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.diagonal_scalar

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredGradedRing

set_option autoImplicit false

/-- Let `Φ` be a degree preserving endomorphism of a finite free module over the completed
coefficient ring `A`, and let `M = T⁻¹ Φ S` for families `S`, `T` of invertible homogeneous Laurent
scalars. If the reduction of `M` at the zero curve class and the zero bulk monomial agrees with an
invertible homogeneous matrix `L` over the subring without negative powers up to terms of positive
order, then `Φ` and `M` are invertible, and the inverses of the reduction and of `M` are the sums of
the two geometric series in the error matrices. -/
theorem phi_block (r : ℤ) {A : Type} [Ring A] [Algebra ℂ A] {N B : Type} [AddCommMonoid N]
    [DecidableEq N] [DecidableEq B]
    (coeff : N → B → A →ₗ[ℂ] (blowupLaurent ℂ r).carrier)
    (curveDegree : N →+ ℤ) (bulkDegree : B → ℤ) (bulkParity : B → ZMod 2) (E₀ : B)
    (hB0 : bulkDegree E₀ = 0) (hP0 : bulkParity E₀ = 0)
    (grading : ℤ × ZMod 2 → Submodule ℤ A) [GradedRing grading]
    (hgrading : ∀ w x, x ∈ grading w ↔ ∀ β ν z k,
      (blowupLaurent ℂ r).presentation.coefficient z k (coeff β ν x) ≠ 0 →
        curveDegree β + bulkDegree ν + 2 * (z : ℤ) + k * (if Even r then -2 else -1) = w.1 ∧
          bulkParity ν = w.2)
    (σ : (blowupLaurent ℂ r).carrier →+* A) (π : A →+* (blowupLaurent ℂ r).carrier)
    (hσ : ∀ β ν x, coeff β ν (σ x) = if β = 0 ∧ ν = E₀ then x else 0)
    (hπ : ∀ x, π x = coeff 0 E₀ x)
    (Rplus : Subring (blowupLaurent ℂ r).carrier)
    (hRplus : ∀ x, x ∈ Rplus ↔ x ∈ laurentOrderFiltration (blowupLaurent ℂ r) 0)
    (Jplus : ℕ → Ideal Rplus) (Ipos : ℕ → Ideal A)
    (hJplus : ∀ (p : ℕ) (x : Rplus), x ∈ Jplus p ↔ ∀ (z : ℕ) (k : ℤ), k < (p : ℤ) →
      (blowupLaurent ℂ r).presentation.coefficient z k x.val = 0)
    (hcompl : completeSeparatedFilteredGradedRing A grading Ipos)
    (htwo : ∀ p, (Ipos p).IsTwoSided) (hker : RingHom.ker π = Ipos 1)
    {κ : Type} [Fintype κ] [DecidableEq κ] (sh shS shT : κ → ℤ × ZMod 2)
    (S T : κ → (blowupLaurent ℂ r).carrier) (hS : ∀ i, IsUnit (S i)) (hT : ∀ i, IsUnit (T i))
    (hSg : ∀ i, S i ∈ (blowupLaurent ℂ r).grading (sh i - shS i).1)
    (hSp : ∀ i, (sh i - shS i).2 = 0)
    (hTg : ∀ i, Ring.inverse (T i) ∈ (blowupLaurent ℂ r).grading (shT i - sh i).1)
    (hTp : ∀ i, (shT i - sh i).2 = 0)
    (grS grT : ℤ × ZMod 2 → AddSubgroup (κ → A))
    (hgrS : ∀ w f, f ∈ grS w ↔ ∀ i, f i ∈ grading (w - shS i))
    (hgrT : ∀ w f, f ∈ grT w ↔ ∀ i, f i ∈ grading (w - shT i))
    (Φ : Module.End A (κ → A)) (hΦ : LinearMap.IsHomogeneous Φ grS grT 0)
    (L : Module.End Rplus (κ → Rplus)) (hLu : IsUnit L)
    (hL : ∀ i j z k, (blowupLaurent ℂ r).presentation.coefficient z k
      (L (Pi.basisFun Rplus κ j) i).val ≠ 0 →
        2 * (z : ℤ) + k * (if Even r then -2 else -1) = (sh j - sh i).1 ∧ (sh j - sh i).2 = 0)
    (bd : κ → κ → ℤ) (hbd : ∀ i j, 1 ≤ bd i j)
    (hco : ∀ i j z k, k < bd i j → (blowupLaurent ℂ r).presentation.coefficient z k
      (S j * π (Φ (Pi.basisFun A κ j) i) * Ring.inverse (T i) -
        (L (Pi.basisFun Rplus κ j) i).val) = 0) :
    let bplus := Pi.basisFun Rplus κ
    let b₀ := Pi.basisFun (blowupLaurent ℂ r).carrier κ
    let b𝓡 := Pi.basisFun A κ
    let extendplus (f : Module.End Rplus (κ → Rplus)) :
        Module.End (blowupLaurent ℂ r).carrier (κ → (blowupLaurent ℂ r).carrier) :=
      b₀.constr (blowupLaurent ℂ r).carrier (fun j i => (f (bplus j) i).val)
    let extend (f : Module.End (blowupLaurent ℂ r).carrier (κ → (blowupLaurent ℂ r).carrier)) :
        Module.End A (κ → A) := b𝓡.constr ℕ (fun j i => σ (f (b₀ j) i))
    let reduce (f : Module.End A (κ → A)) :
        Module.End (blowupLaurent ℂ r).carrier (κ → (blowupLaurent ℂ r).carrier) :=
      b₀.constr (blowupLaurent ℂ r).carrier (fun j i => π (f (b𝓡 j) i))
    let Sdiag : Module.End A (κ → A) := b𝓡.constr ℕ (fun j => σ (S j) • b𝓡 j)
    let Tdiag : Module.End A (κ → A) := b𝓡.constr ℕ (fun j => σ (T j) • b𝓡 j)
    let M := Ring.inverse Tdiag * Φ * Sdiag
    IsUnit Φ ∧ (∀ i j, reduce M (b₀ j) i ∈ Rplus) ∧
      ∀ M₀ : Module.End Rplus (κ → Rplus),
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
          (blowupLaurent ℂ r).presentation.coefficient z k (Eexc (bplus j) i).val = 0) ∧
        (∀ n i j, (Cplus - ∑ k ∈ Finset.range n, termplus k) (bplus j) i ∈ Jplus n) ∧
        (∀ i j, Δ (b𝓡 j) i ∈ Ipos 1) ∧
        (∀ n i j, (Ring.inverse M - ∑ k ∈ Finset.range n, term k) (b𝓡 j) i ∈ Ipos n) ∧
        Ring.inverse Φ = Sdiag * Ring.inverse M * Ring.inverse Tdiag := by
  intro bplus b₀ b𝓡 extendplus extend reduce Sdiag Tdiag M
  have hsep := laurent_eq_of_coefficient (blowupLaurent ℂ r)
  have hR : ∀ x, x ∈ Rplus ↔ ∀ z k, k < 0 →
      (blowupLaurent ℂ r).presentation.coefficient z k x = 0 := fun x =>
    (hRplus x).trans (mem_laurentOrderFiltration_iff _ 0 x)
  obtain ⟨gA, instA, hgA⟩ := exists_plus_grading (blowupLaurent ℂ r).presentation hsep Rplus hR
  have hu : blowupMonomial r 1 1 ∈ Rplus := (hR _).2 fun z k hk => by
    rw [blowupCoefficient_monomial_one, ite_eq_right fun h => by omega]
  obtain ⟨hA, hAtwo, -, -⟩ := laurentPlus_clauses r Rplus hRplus ⟨_, hu⟩ rfl Jplus hJplus gA hgA
  have hσg : ∀ {n : ℤ} {x : (blowupLaurent ℂ r).carrier},
      x ∈ (blowupLaurent ℂ r).grading n → σ x ∈ grading (n, 0) := fun hx =>
    sigma_mem_grading_gen grading curveDegree bulkDegree bulkParity coeff
      (blowupLaurent ℂ r).presentation.coefficient _
      (fun hs j k hne => coeff_degree_gen (blowupLaurent ℂ r).presentation _ rfl hs hne)
      hgrading (map_zero curveDegree) hB0 hP0 σ hσ hx
  have hσw : ∀ {w : ℤ × ZMod 2} {x : (blowupLaurent ℂ r).carrier},
      x ∈ (blowupLaurent ℂ r).grading w.1 → w.2 = 0 → σ x ∈ grading w := by
    rintro ⟨n, p⟩ x hx hp
    obtain rfl : p = 0 := hp
    exact hσg hx
  have hπσ : ∀ x, π (σ x) = x := fun x =>
    (hπ _).trans ((hσ 0 E₀ x).trans (ite_eq_left ⟨rfl, rfl⟩))
  have hσA : ∀ w (x : Rplus), x ∈ gA w → σ x.val ∈ grading w := by
    intro w x hx
    have h := (hgA w x).1 hx
    by_cases h0 : w.2 = 0
    · rw [ite_eq_left h0] at h
      exact hσw h h0
    · rw [ite_eq_right h0] at h
      have h2 : σ x.val = 0 := by
        rw [h]
        exact map_zero σ
      rw [h2]
      exact zero_mem _
  have hAmem : ∀ w (x : Rplus), (∀ z k,
      (blowupLaurent ℂ r).presentation.coefficient z k x.val ≠ 0 →
        2 * (z : ℤ) + k * (if Even r then -2 else -1) = w.1 ∧ w.2 = 0) → x ∈ gA w := by
    intro w x hx
    rw [hgA]
    by_cases h0 : w.2 = 0
    · rw [ite_eq_left h0]
      exact laurent_mem_grading_of_coefficient _ _ _ fun z k hne => by
        rw [mul_comm]
        exact (hx z k hne).1
    · rw [ite_eq_right h0]
      refine Subtype.ext (hsep _ _ fun z k => ?_)
      by_contra hne
      exact h0 (hx z k fun h => hne (h.trans (map_zero _).symm)).2
  have hπg : ∀ w (x : Rplus) y, y ∈ grading w → π y = x.val → x ∈ gA w := by
    intro w x y hy hxy
    refine hAmem w x fun z k hne => ?_
    rw [← hxy, hπ] at hne
    have h := (hgrading w y).1 hy 0 E₀ z k hne
    rw [map_zero, hB0, hP0, add_zero, zero_add] at h
    exact ⟨h.1, h.2.symm⟩
  have hbas : ∀ j, Pi.basisFun A κ j ∈ grS (shS j) := by
    intro j
    rw [hgrS]
    intro i
    rw [Pi.basisFun_apply]
    by_cases hij : i = j
    · subst hij
      rw [Pi.single_eq_same, sub_self]
      exact SetLike.one_mem_graded grading
    · rw [Pi.single_eq_of_ne hij]
      exact zero_mem _
  have hΦe : ∀ i j, Φ (Pi.basisFun A κ j) i ∈ grading (shS j - shT i) := by
    intro i j
    have h := (hgrT _ _).1 (LinearMap.isHomogeneous_def.1 hΦ _ _ (hbas j)) i
    rwa [add_zero] at h
  let e : κ → κ → Rplus := fun i j =>
    ⟨S j * π (Φ (Pi.basisFun A κ j) i) * Ring.inverse (T i) - (L (Pi.basisFun Rplus κ j) i).val,
      (hR _).2 fun z k hk => hco i j z k (by linarith [hbd i j])⟩
  obtain ⟨hΦu, hMπ, hmain⟩ := scaled_two_stage_expansion Rplus gA Jplus hA hAtwo grading Ipos hcompl
    htwo σ π hπσ (fun y hy => hker ▸ hy) hσA hπg sh shS shT S T hS hT
    (fun i => hσw (hSg i) (hSp i)) (fun i => hσw (hTg i) (hTp i)) Φ hΦe L hLu
    (fun i j => hAmem _ _ (hL i j)) e
    (fun i j => (hJplus 1 _).2 fun z k hk => hco i j z k (by push_cast at hk; linarith [hbd i j]))
    (fun i j => (add_sub_cancel _ _).symm) Sdiag Tdiag M rfl rfl rfl
  have hred : ∀ i j, reduce M (b₀ j) i = π (M (Pi.basisFun A κ j) i) := by
    intro i j
    exact congrFun (Module.Basis.constr_basis b₀ (blowupLaurent ℂ r).carrier
      (fun j i => π (M (b𝓡 j) i)) j) i
  have hext : ∀ f, extend (extendplus f) = matrixEndExtend (σ.comp Rplus.subtype) f := by
    intro f
    refine (Pi.basisFun A κ).ext fun j => funext fun i => ?_
    rw [matrixEndExtend_basis_apply]
    refine (congrFun (Module.Basis.constr_basis b𝓡 ℕ
      (fun j i => σ (extendplus f (b₀ j) i)) j) i).trans ?_
    exact congrArg σ (congrFun (Module.Basis.constr_basis b₀ (blowupLaurent ℂ r).carrier
      (fun j i => (f (bplus j) i).val) j) i)
  refine ⟨hΦu, fun i j => ?_, fun M₀ hM₀ => ?_⟩
  · rw [hred, hMπ]
    exact add_mem (L (Pi.basisFun Rplus κ j) i).2 (e i j).2
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      hmain M₀ fun i j => (hM₀ i j).trans (hred i j)
    intro Eexc Cplus C₀ Δ termplus term
    refine ⟨h1, h2, hLu, h3, h4, fun i j => ?_, fun i j z k hk => ?_, h6, ?_, ?_, h9⟩
    · change (M₀ - L) (Pi.basisFun Rplus κ j) i ∈ _
      rw [h5, hJplus]
      exact fun z k hk => hco i j z k (by push_cast at hk; linarith [hbd i j])
    · change (blowupLaurent ℂ r).presentation.coefficient z k
        ((M₀ - L) (Pi.basisFun Rplus κ j) i).val = 0
      rw [h5]
      exact hco i j z k hk
    · change ∀ i j, (M - extend (extendplus M₀)) (Pi.basisFun A κ j) i ∈ _
      rw [hext]
      exact h7
    · change ∀ n i j, (Ring.inverse M - ∑ k ∈ Finset.range n,
        (-(extend (extendplus (Ring.inverse M₀)) * (M - extend (extendplus M₀)))) ^ k *
          extend (extendplus (Ring.inverse M₀))) (Pi.basisFun A κ j) i ∈ _
      rw [hext, hext]
      exact h8

end HodgeAtoms
