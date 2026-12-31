module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.e7a1281afbb0d1e7e51d724a
public import TauCeti.LinearAlgebra.Graded.LinearMap
import TauCeti.Algebra.Module.GradedModule.Internal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.end_completion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.matrices
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.two_stage_filtered_inverse.v1.geometric_unit
import HodgeAtoms.Nodes.Concepts.PiGradedDecomposition
import HodgeAtoms.Nodes.Concepts.HomogeneousUnitInverse
import HodgeAtoms.Nodes.Concepts.FilteredDegreePreservingEvenEndomorphismRing.api

public section

namespace HodgeAtoms

open HodgeAtoms.Nodes.Concepts.FilteredDegreePreservingEvenEndomorphismRing
open HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredGradedRing

set_option autoImplicit false

/-- Let `L` be an invertible degree preserving endomorphism of a finite free graded module over a
completed filtered graded ring, and let `E` be a degree preserving endomorphism whose matrix has
entries in the first ideal. Then `L + E` is invertible, and its inverse is the sum of the series
with terms `(-(L⁻¹ E)) ^ k L⁻¹`: the difference to the sum of the first `n` terms has its matrix
entries in the `n`-th ideal. -/
theorem isUnit_add_and_expansion {A : Type*} [Ring A] {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    (grading : Γ → Submodule ℤ A) [GradedRing grading] (J : ℕ → Ideal A)
    (hJ : completeSeparatedFilteredGradedRing A grading J) (hJtwo : ∀ p, (J p).IsTwoSided)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (shift : κ → Γ) (G : Γ → AddSubgroup (κ → A))
    (hG : ∀ w, G w = (Submodule.pi Set.univ (fun i : κ => grading (w - shift i))).toAddSubgroup)
    (L E : Module.End A (κ → A)) (hLu : IsUnit L) (hL : LinearMap.IsHomogeneous L G G 0)
    (hE : LinearMap.IsHomogeneous E G G 0) (h1 : ∀ i j, E (Pi.basisFun A κ j) i ∈ J 1) :
    IsUnit (L + E) ∧ ∀ n i j, (Ring.inverse (L + E) - ∑ k ∈ Finset.range n,
      (-(Ring.inverse L * E)) ^ k * Ring.inverse L) (Pi.basisFun A κ j) i ∈ J n := by
  classical
  obtain rfl : G = _ := funext hG
  have := hJtwo
  have hfilt : Antitone (fun n : ℕ => J n • (⊤ : Submodule A (κ → A))) :=
    fun m n h => Submodule.smul_mono_left (hJ.2.1 h)
  have hcomp := endRing_isCompleteFiltration grading J hJ hJtwo shift hfilt
  letI : DirectSum.Decomposition (fun w =>
      (Submodule.pi Set.univ (fun i : κ => grading (w - shift i))).toAddSubgroup) :=
    HodgeAtoms.Nodes.Concepts.PiGradedDecomposition.piGradedDecomposition grading shift
  have hLi := homogeneous_ringInverse hL hLu
  set F := filteredDegreePreservingEvenEndomorphismRing
    (fun w => (Submodule.pi Set.univ (fun i : κ => grading (w - shift i))).toAddSubgroup)
    (fun n : ℕ => J n • (⊤ : Submodule A (κ → A))) hfilt with hF
  -- every endomorphism respects the filtration
  have hsmul : ∀ e : Module.End A (κ → A),
      LinearMap.IsHomogeneous e (fun n : ℕ => J n • (⊤ : Submodule A (κ → A)))
        (fun n : ℕ => J n • (⊤ : Submodule A (κ → A))) 0 := fun e =>
    end_isHomogeneous_adic_of_entries J hJ.2.2.1 0 e fun i j => by
      rw [hJ.1]
      exact Submodule.mem_top
  have hE1 := LinearMap.isHomogeneous_def.1
    (end_isHomogeneous_adic_of_entries J hJ.2.2.1 1 E h1)
  have hyhom : LinearMap.IsHomogeneous (Ring.inverse L * E) (fun w =>
      (Submodule.pi Set.univ (fun i : κ => grading (w - shift i))).toAddSubgroup) (fun w =>
      (Submodule.pi Set.univ (fun i : κ => grading (w - shift i))).toAddSubgroup) 0 := by
    have h := hLi.comp hE
    rw [add_zero] at h
    exact h
  let y : F.1 := ⟨Ring.inverse L * E,
    (filteredDegreePreservingEvenEndomorphismRing_mem_iff _ _ hfilt _).2 ⟨hyhom, hsmul _⟩⟩
  have hy : y ∈ F.2.1 1 := by
    rw [filteredDegreePreservingEvenEndomorphismRing_mem_filtration_iff,
      LinearMap.isHomogeneous_def]
    intro n x hx
    have h2 := LinearMap.isHomogeneous_def.1 (hsmul (Ring.inverse L)) (n + 1) (E x) (hE1 n x hx)
    exact h2
  obtain ⟨W, hW1, hW2, hW⟩ := Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.two_stage_filtered_inverse.v1.geometricUnit
    (fun p => F.2.1 p) F.2.2.2.1 F.2.2.2.2 hcomp y hy
  have hW1' : (1 + Ring.inverse L * E) * W.1 = 1 := congrArg Subtype.val hW1
  have hW2' : W.1 * (1 + Ring.inverse L * E) = 1 := congrArg Subtype.val hW2
  have hLE : L + E = L * (1 + Ring.inverse L * E) := by
    rw [mul_add, mul_one, ← mul_assoc, Ring.mul_inverse_cancel L hLu, one_mul]
  have hu : IsUnit (1 + Ring.inverse L * E) := ⟨⟨_, W.1, hW1', hW2'⟩, rfl⟩
  have hLEu : IsUnit (L + E) := hLE ▸ hLu.mul hu
  have hprod : (L + E) * (W.1 * Ring.inverse L) = 1 := by
    rw [hLE, mul_assoc, ← mul_assoc _ W.1, hW1', one_mul, Ring.mul_inverse_cancel L hLu]
  have hinv : Ring.inverse (L + E) = W.1 * Ring.inverse L := by
    have h := congrArg (fun f => Ring.inverse (L + E) * f) hprod
    rw [← mul_assoc, Ring.inverse_mul_cancel _ hLEu, one_mul, mul_one] at h
    exact h.symm
  refine ⟨hLEu, fun n i j => ?_⟩
  have h2 := hW n
  rw [filteredDegreePreservingEvenEndomorphismRing_mem_filtration_iff,
    LinearMap.isHomogeneous_def] at h2
  have h3 := h2 0 (Ring.inverse L (Pi.basisFun A κ j)) (by
    rw [hJ.1, Submodule.top_smul]
    exact Submodule.mem_top)
  rw [zero_add] at h3
  have h4 := (ideal_smul_top_pi_iff (J n) _).1 h3 i
  rw [hinv, ← Finset.sum_mul, ← sub_mul]
  have h5 : ((W - ∑ k ∈ Finset.range n, (-y) ^ k : F.1) : Module.End A (κ → A)) =
      W.1 - ∑ k ∈ Finset.range n, (-(Ring.inverse L * E)) ^ k := by
    change F.1.subtype (W - ∑ k ∈ Finset.range n, (-y) ^ k) = _
    rw [map_sub, map_sum]
    refine congrArg (W.1 - ·) (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_pow]
    rfl
  rw [h5] at h4
  exact h4

/-- A degree preserving endomorphism of a finite free graded module over a completed filtered
graded ring whose matrix differs from the identity by entries of the first ideal is invertible. -/
theorem isUnit_of_sub_one_mem {A : Type*} [Ring A] {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    (grading : Γ → Submodule ℤ A) [GradedRing grading] (J : ℕ → Ideal A)
    (hJ : completeSeparatedFilteredGradedRing A grading J) (hJtwo : ∀ p, (J p).IsTwoSided)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (shift : κ → Γ) (G : Γ → AddSubgroup (κ → A))
    (hG : ∀ w, G w = (Submodule.pi Set.univ (fun i : κ => grading (w - shift i))).toAddSubgroup)
    (f : Module.End A (κ → A)) (hf : LinearMap.IsHomogeneous f G G 0)
    (h1 : ∀ i j, (f - 1) (Pi.basisFun A κ j) i ∈ J 1) : IsUnit f := by
  have hone : LinearMap.IsHomogeneous (1 : Module.End A (κ → A)) G G 0 :=
    LinearMap.isHomogeneous_id G
  have h := (isUnit_add_and_expansion grading J hJ hJtwo shift G hG 1 (f - 1) isUnit_one hone
    (hf.sub hone) h1).1
  rwa [add_sub_cancel] at h

/-- The inverse of an invertible endomorphism that is homogeneous of degree zero from one grading
to another one is homogeneous of degree zero in the other direction. -/
theorem isHomogeneous_ringInverse_between {ι R M : Type*} [DecidableEq ι] [AddGroup ι]
    [Semiring R] [AddCommGroup M] [Module R M] {ℳ 𝒩 : ι → AddSubgroup M}
    [DirectSum.Decomposition ℳ] [DirectSum.Decomposition 𝒩] {f : Module.End R M}
    (hf : LinearMap.IsHomogeneous f ℳ 𝒩 0) (hu : IsUnit f) :
    LinearMap.IsHomogeneous (Ring.inverse f) 𝒩 ℳ 0 := by
  let e : M ≃ₗ[R] M := LinearEquiv.ofLinear f (Ring.inverse f)
    (Ring.mul_inverse_cancel f hu) (Ring.inverse_mul_cancel f hu)
  exact LinearMap.IsHomogeneous.linearEquiv_symm (e := e) hf

end HodgeAtoms
