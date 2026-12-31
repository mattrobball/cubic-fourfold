module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.JacobsonSpace

public section

open scoped Topology

namespace HodgeAtoms

/-- In a compact Jacobson preconnected space, if a continuous map sends every closed
point into exactly one of a family of open sets indexed by integers, then every point
maps into a single one of those open sets. -/
@[blueprint "closed_point_open_constancy"]
theorem closedPointOpen_constancy
    {Y P : Type*} [TopologicalSpace Y] [TopologicalSpace P]
    [CompactSpace Y] [JacobsonSpace Y] [PreconnectedSpace Y] [Nonempty Y]
    {g : Y → P} (hg : Continuous g) {U : ℤ → Set P}
    (hUopen : ∀ b : ℤ, IsOpen (U b))
    (hsingle : ∀ y : Y, IsClosed ({y} : Set Y) →
      ∃ b : ℤ, g y ∈ U b ∧ ∀ c : ℤ, g y ∈ U c → c = b) :
    ∃ β : ℤ, ∀ y : Y, g y ∈ U β := by
  classical
  set V : ℤ → Set Y := fun b => g ⁻¹' U b with hVdef
  have hVopen : ∀ b : ℤ, IsOpen (V b) := fun b => (hUopen b).preimage hg
  have hcoverClosed : ∀ y : Y, IsClosed ({y} : Set Y) → ∃ b : ℤ, y ∈ V b := by
    intro y hy
    obtain ⟨b, hb, -⟩ := hsingle y hy
    exact ⟨b, hb⟩
  have hunion : (⋃ b : ℤ, V b) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    by_contra hy
    have hclosedW : IsClosed (⋃ b : ℤ, V b)ᶜ :=
      isClosed_compl_iff.mpr (isOpen_iUnion hVopen)
    have hclosure := JacobsonSpace.closure_inter_closedPoints hclosedW
    have hinter : ((⋃ b : ℤ, V b)ᶜ ∩ closedPoints Y).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, closure_empty] at hclosure
      have hyW : y ∈ (⋃ b : ℤ, V b)ᶜ := hy
      rw [← hclosure] at hyW
      exact Set.notMem_empty y hyW
    obtain ⟨w, hwW, hwcp⟩ := hinter
    obtain ⟨b, hb⟩ := hcoverClosed w (mem_closedPoints_iff.mp hwcp)
    exact hwW (Set.mem_iUnion_of_mem b hb)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun b : ℤ => V b) hVopen
    (by rw [hunion])
  set W : ℤ → Set Y := fun b => (⋃ c ∈ s.erase b, V c)ᶜ with hWdef
  have hWclosed : ∀ b : ℤ, IsClosed (W b) := by
    intro b
    exact isClosed_compl_iff.mpr
      (isOpen_biUnion (fun c _ => hVopen c))
  have hcoverV : ∀ y : Y, ∃ d ∈ s, y ∈ V d := by
    intro y
    have hy := hs (Set.mem_univ y)
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hy
    obtain ⟨hds, hdV⟩ := Set.mem_iUnion.mp hd
    exact ⟨d, hds, hdV⟩
  have hnotmem_of_memW : ∀ {y : Y} {b d : ℤ}, y ∈ W b → d ∈ s.erase b → y ∉ V d := by
    intro y b d hyb hd hyVd
    exact hyb (Set.mem_biUnion hd hyVd)
  have hWcoverClosed : ∀ y : Y, IsClosed ({y} : Set Y) → ∃ b ∈ s, y ∈ W b := by
    intro y hy
    obtain ⟨b, hbV, hbuniq⟩ := hsingle y hy
    obtain ⟨d, hds, hdV⟩ := hcoverV y
    have hdb : d = b := hbuniq d hdV
    subst hdb
    refine ⟨d, hds, ?_⟩
    intro hyW
    obtain ⟨c, hc, hcV⟩ := Set.mem_iUnion₂.mp hyW
    exact absurd (hbuniq c hcV) (Finset.mem_erase.mp hc).1
  have hWdisj : ∀ b ∈ s, ∀ c ∈ s, b ≠ c → Disjoint (W b) (W c) := by
    intro b hbs c hcs hbc
    rw [Set.disjoint_left]
    intro y hyb hyc
    obtain ⟨d, hds, hdV⟩ := hcoverV y
    have hdb : d = b := by
      by_contra hne
      exact hnotmem_of_memW hyb (Finset.mem_erase.mpr ⟨hne, hds⟩) hdV
    have hdc : d = c := by
      by_contra hne
      exact hnotmem_of_memW hyc (Finset.mem_erase.mpr ⟨hne, hds⟩) hdV
    exact hbc (hdb.symm.trans hdc)
  have hWunionClosed : IsClosed (⋃ b ∈ s, W b) :=
    isClosed_biUnion_finset (fun b _ => hWclosed b)
  have hWunionUniv : (⋃ b ∈ s, W b) = Set.univ := by
    have hsub : closedPoints Y ⊆ ⋃ b ∈ s, W b := by
      intro y hy
      obtain ⟨b, hb, hyb⟩ := hWcoverClosed y (mem_closedPoints_iff.mp hy)
      exact Set.mem_biUnion hb hyb
    have h := closure_minimal hsub hWunionClosed
    rw [closure_closedPoints] at h
    exact Set.eq_univ_of_univ_subset h
  obtain ⟨y0⟩ : Nonempty Y := inferInstance
  have hy0W : y0 ∈ ⋃ b ∈ s, W b := hWunionUniv ▸ Set.mem_univ y0
  obtain ⟨β, hβs, hβy0⟩ := Set.mem_iUnion₂.mp hy0W
  have hcompl : (W β)ᶜ = ⋃ b ∈ s.erase β, W b := by
    ext y
    constructor
    · intro hy
      have hyU : y ∈ ⋃ b ∈ s, W b := hWunionUniv ▸ Set.mem_univ y
      obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp hyU
      have hne : b ≠ β := by
        intro hbe
        subst hbe
        exact hy hyb
      exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, hb⟩) hyb
    · intro hy
      obtain ⟨b, hb, hyb⟩ := Set.mem_iUnion₂.mp hy
      have hbs : b ∈ s := (Finset.mem_erase.mp hb).2
      have hbne : b ≠ β := (Finset.mem_erase.mp hb).1
      intro hyβ
      exact Set.disjoint_left.mp (hWdisj b hbs β hβs hbne) hyb hyβ
  have hWβopen : IsOpen (W β) := by
    have hcl : IsClosed (W β)ᶜ := by
      rw [hcompl]
      exact isClosed_biUnion_finset (fun b _ => hWclosed b)
    exact isClosed_compl_iff.mp hcl
  have hWβeq : W β = Set.univ :=
    IsClopen.eq_univ ⟨hWclosed β, hWβopen⟩ ⟨y0, hβy0⟩
  refine ⟨β, fun y => ?_⟩
  have hyW : y ∈ W β := hWβeq ▸ Set.mem_univ y
  obtain ⟨d, hds, hdV⟩ := hcoverV y
  have hdb : d = β := by
    by_contra hne
    exact hnotmem_of_memW hyW (Finset.mem_erase.mpr ⟨hne, hds⟩) hdV
  subst hdb
  exact hdV

end HodgeAtoms
