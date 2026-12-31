module

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import Mathlib.Topology.Connected.Clopen

public noncomputable section
namespace HodgeAtoms

/-- A connected set covered by finitely many fixed sections is contained in one. -/
theorem seidelConnectedFixedSection (k : ℤ) (Y : Type) [TopologicalSpace Y]
    [T1Space Y] [MulAction ℂˣ Y] (D : Set (SeidelSpace k Y)) (hc : IsConnected D)
    (hf : let A := {y : Y | ∃ v : SeidelVector, seidelMk k v y ∈ D}
          A.Finite ∧ ∀ y ∈ A, ∀ s : ℂˣ, s • y = y) :
    ∃ w : Y, (∀ s : ℂˣ, s • w = w) ∧
      ∀ z ∈ D, ∃ v : SeidelVector, z = seidelMk k v w := by
  classical
  let A := {y : Y | ∃ v : SeidelVector, seidelMk k v y ∈ D}
  let C := fun B : Set Y => {z | ∃ y ∈ B, ∃ v : SeidelVector, z = seidelMk k v y}
  let q := fun p : SeidelVector × Y => seidelMk k p.1 p.2
  have hq : Topology.IsQuotientMap q := by
    let _ := cocharacterTwistAction k Y
    exact isQuotientMap_quotient_mk'
  have hpre (B : Set Y) (hB : B ⊆ A) : q ⁻¹' C B = Prod.snd ⁻¹' B := by
    ext ⟨v,y⟩
    constructor
    · rintro ⟨w,hw,u,he⟩
      obtain ⟨s,_,hs⟩ := (seidelMk_eq_seidelMk_iff (k := k) (Y := Y)
        (v := v) (y := y) (v' := u) (y' := w)).mp he
      rw [hf.2 w (hB hw)] at hs
      exact hs ▸ hw
    · intro hy
      exact ⟨y,hy,v,rfl⟩
  have closed (B : Set Y) (hB : B ⊆ A) : IsClosed (C B) := by
    apply ((Topology.isQuotientMap_iff_isClosed.mp hq).2 _).mpr
    rw [hpre B hB]
    exact (hf.1.subset hB).isClosed.preimage continuous_snd
  obtain ⟨x,hx⟩ := hc.nonempty
  obtain ⟨⟨v,w⟩,rfl⟩ := hq.surjective x
  have hw : w ∈ A := ⟨v,hx⟩
  have hs : ({w} : Set Y) ⊆ A := Set.singleton_subset_iff.mpr hw
  have hd : A \ {w} ⊆ A := Set.sdiff_subset
  have cover : D ⊆ C {w} ∪ C (A \ {w}) := by
    intro z hz
    obtain ⟨⟨u,y⟩,rfl⟩ := hq.surjective z
    by_cases hy : y = w
    · exact Or.inl ⟨y,hy,u,rfl⟩
    · exact Or.inr ⟨y,⟨⟨u,hz⟩,hy⟩,u,rfl⟩
  have hsub : D ⊆ C {w} := by
    by_contra h
    obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp h
    obtain ⟨z,_,h1,h2⟩ := isPreconnected_closed_iff.mp hc.isPreconnected _ _
      (closed _ hs) (closed _ hd) cover ⟨_,hx,w,rfl,v,rfl⟩
      ⟨z,hz,(cover hz).resolve_left hz'⟩
    obtain ⟨p,rfl⟩ := hq.surjective z
    have h1' : p ∈ q ⁻¹' C {w} := h1
    have h2' : p ∈ q ⁻¹' C (A \ {w}) := h2
    rw [hpre _ hs] at h1'
    rw [hpre _ hd] at h2'
    exact h2'.2 h1'
  refine ⟨w,hf.2 w hw,fun z hz => ?_⟩
  obtain ⟨y,hy,he⟩ := hsub hz
  exact (show y = w from hy) ▸ he

end HodgeAtoms
