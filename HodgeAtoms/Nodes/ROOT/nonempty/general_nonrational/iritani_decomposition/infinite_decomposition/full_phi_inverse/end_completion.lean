module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.matrices
public import HodgeAtoms.Nodes.Concepts.FilteredDegreePreservingEvenEndomorphismRing.api
public import HodgeAtoms.Nodes.change.e7a1281afbb0d1e7e51d724a
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
public import TauCeti.LinearAlgebra.Graded.LinearMap

public section

namespace HodgeAtoms

open HodgeAtoms.Nodes.Concepts.FilteredDegreePreservingEvenEndomorphismRing
open HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredGradedRing

/-- An endomorphism of a finite free module whose matrix has its entries in the `p`-th ideal of a
multiplicative filtration raises the filtration of the module by `p`. -/
theorem end_isHomogeneous_adic_of_entries {A : Type*} [Ring A] {κ : Type*} [Fintype κ]
    [DecidableEq κ] (J : ℕ → Ideal A) (hmul : ∀ i j, J i * J j ≤ J (i + j)) (p : ℕ)
    [(J p).IsTwoSided] (f : Module.End A (κ → A)) (h : ∀ i j, f (Pi.basisFun A κ j) i ∈ J p) :
    LinearMap.IsHomogeneous f (fun n : ℕ => J n • (⊤ : Submodule A (κ → A)))
      (fun n : ℕ => J n • (⊤ : Submodule A (κ → A))) p := by
  rw [LinearMap.isHomogeneous_def]
  intro n x hx
  refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) fun x y hx hy => ?_
  · rw [map_smul]
    have h2 : f y ∈ J p • (⊤ : Submodule A (κ → A)) := (end_ideal_smul_top_pi_iff (J p) f).2 h y
    have h3 : a • f y ∈ J n • (J p • (⊤ : Submodule A (κ → A))) := Submodule.smul_mem_smul ha h2
    rw [← Submodule.mul_smul] at h3
    exact Submodule.smul_mono_left (hmul n p) h3
  · rw [map_add]
    exact add_mem hx hy

/-- The filtration of the degree-preserving even endomorphism ring of a finite free graded
module over a completed separated filtered graded ring is complete and separated. -/
theorem endRing_isCompleteFiltration
    {A : Type*} [Ring A] {ι : Type*} [AddCommGroup ι] [DecidableEq ι]
    (grading : ι → Submodule ℤ A) [GradedRing grading]
    (J : ℕ → Ideal A)
    (hJ : completeSeparatedFilteredGradedRing A grading J)
    (hJtwo : ∀ p, (J p).IsTwoSided)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (shift : κ → ι)
    (hfilt : Antitone (fun n : ℕ => J n • (⊤ : Submodule A (κ → A)))) :
    TauCeti.IsCompleteFiltration (fun p : ℕ =>
      ((filteredDegreePreservingEvenEndomorphismRing
        (fun w : ι => (Submodule.pi Set.univ (fun i : κ =>
          grading (w - shift i))).toAddSubgroup)
        (fun n : ℕ => J n • (⊤ : Submodule A (κ → A))) hfilt).2.1 p).toIntSubmodule) := by
  classical
  have hmem : ∀ (f : (filteredDegreePreservingEvenEndomorphismRing
        (fun w : ι => (Submodule.pi Set.univ (fun i : κ =>
          grading (w - shift i))).toAddSubgroup)
        (fun n : ℕ => J n • (⊤ : Submodule A (κ → A))) hfilt).1) (p : ℕ),
      f ∈ (filteredDegreePreservingEvenEndomorphismRing
        (fun w : ι => (Submodule.pi Set.univ (fun i : κ =>
          grading (w - shift i))).toAddSubgroup)
        (fun n : ℕ => J n • (⊤ : Submodule A (κ → A))) hfilt).2.1 p ↔
        ∀ i j, f.1 (Pi.basisFun A κ j) i ∈ J p := by
    intro f p
    have := hJtwo p
    rw [filteredDegreePreservingEvenEndomorphismRing_mem_filtration_iff]
    refine ⟨fun h i j => ?_, fun h => end_isHomogeneous_adic_of_entries J hJ.2.2.1 p f.1 h⟩
    have h1 := LinearMap.isHomogeneous_def.1 h 0 (Pi.basisFun A κ j) (by
      rw [hJ.1, Submodule.top_smul]
      exact Submodule.mem_top)
    rw [zero_add] at h1
    exact (ideal_smul_top_pi_iff (J p) _).1 h1 i
  have hentry : ∀ (f : (filteredDegreePreservingEvenEndomorphismRing
        (fun w : ι => (Submodule.pi Set.univ (fun i : κ =>
          grading (w - shift i))).toAddSubgroup)
        (fun n : ℕ => J n • (⊤ : Submodule A (κ → A))) hfilt).1) (i j : κ),
      f.1 (Pi.basisFun A κ j) i ∈ grading (shift j - shift i) := by
    intro f i j
    have h1 := LinearMap.isHomogeneous_def.1
      (filteredDegreePreservingEvenEndomorphismRing_isHomogeneous _ _ hfilt f) (shift j) (Pi.basisFun A κ j) (by
      intro k _
      rw [Pi.basisFun_apply]
      by_cases hk : k = j
      · subst hk
        rw [Pi.single_eq_same]
        change (1 : A) ∈ grading (shift k - shift k)
        rw [sub_self]
        exact SetLike.one_mem_graded grading
      · rw [Pi.single_eq_of_ne hk]
        exact zero_mem (grading (shift j - shift k)))
    rw [add_zero] at h1
    exact h1 i (Set.mem_univ i)
  refine ⟨fun m n hmn f hf => ?_, fun f hf => ?_, fun x hx => ?_⟩
  · exact (hmem f m).2 fun i j => hJ.2.1 hmn ((hmem f n).1 hf i j)
  · refine Subtype.ext ((Pi.basisFun A κ).ext fun j => funext fun i => ?_)
    have h1 := (hJ.2.2.2.2 (shift j - shift i)).eq_zero_of_forall_mem ⟨_, hentry f i j⟩
      fun n => (hmem f n).1 (hf n) i j
    exact congrArg Subtype.val h1
  · have hL : ∀ i j, ∃ L : grading (shift j - shift i),
        ∀ n, L.1 - (x n).1 (Pi.basisFun A κ j) i ∈ J n := by
      intro i j
      obtain ⟨L, hL⟩ := (hJ.2.2.2.2 (shift j - shift i)).exists_limit
        (fun n => ⟨_, hentry (x n) i j⟩) fun n => (hmem _ n).1 (hx n) i j
      exact ⟨L, hL⟩
    choose L hL using hL
    let f : Module.End A (κ → A) :=
      (Pi.basisFun A κ).constr ℕ (fun j i => (L i j).1)
    have hf : ∀ i j, f (Pi.basisFun A κ j) i = (L i j).1 := fun i j => by
      rw [Module.Basis.constr_basis]
    have := hJtwo 0
    refine ⟨⟨f, (filteredDegreePreservingEvenEndomorphismRing_mem_iff _ _ hfilt f).2
      ⟨isHomogeneous_of_matrix_entries (fun w => (grading w).toAddSubgroup) shift
      (fun _ _ _ _ ha hb => SetLike.GradedMul.mul_mem (A := grading) ha hb)
      (fun w : ι => (Submodule.pi Set.univ (fun i : κ => grading (w - shift i))).toAddSubgroup)
      (fun _ _ => ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩) f
      (fun i j => by rw [hf]; exact (L i j).2),
      end_isHomogeneous_adic_of_entries J hJ.2.2.1 0 f fun i j => by
        rw [hJ.1]; exact Submodule.mem_top⟩⟩, fun n => (hmem _ n).2 fun i j => ?_⟩
    change f (Pi.basisFun A κ j) i - (x n).1 (Pi.basisFun A κ j) i ∈ J n
    rw [hf]
    exact hL i j n

end HodgeAtoms
