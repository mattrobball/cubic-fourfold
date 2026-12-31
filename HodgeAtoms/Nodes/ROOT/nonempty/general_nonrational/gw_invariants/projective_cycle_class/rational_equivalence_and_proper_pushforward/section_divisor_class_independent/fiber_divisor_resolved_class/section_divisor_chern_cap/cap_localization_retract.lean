module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.Homotopy.LocallyContractible
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.homeomorph_locally_contractible
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction

public section

open Topology unitInterval

namespace HodgeAtoms

/-- In a compact locally contractible space which embeds in a Euclidean space, a compact locally
contractible subset `S` has an open neighbourhood which retracts onto `S`, such that the inclusion
of the neighbourhood is homotopic to the retraction. -/
@[blueprint "HodgeAtoms.capLocalization_retraction"]
theorem capLocalization_retraction
    {M : Type} [TopologicalSpace M] [CompactSpace M] (n : ℕ)
    (φ : M → EuclideanSpace ℝ (Fin n)) (hφ : IsEmbedding φ) (hM : LocallyContractibleSpace M)
    (S : Set M) (hS : IsCompact S) (hLC : LocallyContractibleSpace S) :
    ∃ (N : Set M) (_ : IsOpen N) (hSN : S ⊆ N) (ρ : C(N, S)),
      (∀ s : S, ρ ⟨s.1, hSN s.2⟩ = s) ∧
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(N, M)).Homotopic
          ((⟨Subtype.val, continuous_subtypeVal⟩ : C(S, M)).comp ρ) := by
  -- the ambient retraction
  have eA : M ≃ₜ Set.range φ := hφ.toHomeomorph
  obtain ⟨UA, hUA, hAU, qA, hqA, hfixA⟩ := compact_locallyContractible_neighborhoodRetract n
    (Set.range φ) (isCompact_range hφ.continuous)
    (Homeomorph.locallyContractibleSpace hφ.toHomeomorph hM)
  -- the retraction onto `S`
  have hφS : IsEmbedding (fun s : S => φ s.1) := hφ.comp IsEmbedding.subtypeVal
  obtain ⟨UB, hUB, hBU, qB, hqB, hfixB⟩ := compact_locallyContractible_neighborhoodRetract n
    (Set.range (fun s : S => φ s.1))
    (by
      have : CompactSpace S := isCompact_iff_compactSpace.1 hS
      exact isCompact_range hφS.continuous)
    (Homeomorph.locallyContractibleSpace hφS.toHomeomorph hLC)
  let V : Set M := φ ⁻¹' UB
  have hV : IsOpen V := hUB.preimage hφ.continuous
  let r : V → S := fun x => hφS.toHomeomorph.symm (qB ⟨φ x.1, x.2⟩)
  have hr : Continuous r := hφS.toHomeomorph.symm.continuous.comp
    (hqB.comp ((hφ.continuous.comp continuous_subtypeVal).subtype_mk _))
  have hSV : S ⊆ V := fun s hs => hBU ⟨⟨s, hs⟩, rfl⟩
  have hrS : ∀ s : S, r ⟨s.1, hSV s.2⟩ = s := by
    intro s
    change hφS.toHomeomorph.symm (qB ⟨φ s.1, hSV s.2⟩) = s
    rw [hfixB ⟨φ s.1, ⟨s, rfl⟩⟩]
    exact hφS.toHomeomorph.symm_apply_apply s
  let seg : unitInterval × V → EuclideanSpace ℝ (Fin n) := fun p =>
    (1 - (p.1 : ℝ)) • φ p.2.1 + (p.1 : ℝ) • φ (r p.2).1
  have hseg : Continuous seg := by
    have h1 : Continuous fun p : unitInterval × V => (p.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    have h2 : Continuous fun p : unitInterval × V => φ p.2.1 :=
      hφ.continuous.comp (continuous_subtypeVal.comp continuous_snd)
    have h3 : Continuous fun p : unitInterval × V => φ (r p.2).1 :=
      hφ.continuous.comp (continuous_subtypeVal.comp (hr.comp continuous_snd))
    exact ((continuous_const.sub h1).smul h2).add (h1.smul h3)
  let N' : Set V := {x | ∀ t : unitInterval, seg (t, x) ∈ UA}
  have hN' : IsOpen N' := by
    have h1 : IsClosed (Prod.snd '' (seg ⁻¹' UA)ᶜ : Set V) :=
      isClosedMap_snd_of_compactSpace _ (hUA.preimage hseg).isClosed_compl
    have h2 : N' = (Prod.snd '' (seg ⁻¹' UA)ᶜ)ᶜ := by
      ext x
      constructor
      · rintro hx ⟨⟨t, y⟩, hty, rfl⟩
        exact hty (hx t)
      · intro hx t
        by_contra h
        exact hx ⟨(t, x), h, rfl⟩
    rw [h2]
    exact h1.isOpen_compl
  let N : Set M := Subtype.val '' N'
  have hN : IsOpen N := hV.isOpenMap_subtypeVal _ hN'
  have hNV : N ⊆ V := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hNN' : ∀ x : N, (⟨x.1, hNV x.2⟩ : V) ∈ N' := by
    rintro ⟨_, y, hy, rfl⟩
    exact hy
  have hSN : S ⊆ N := by
    intro s hs
    refine ⟨⟨s, hSV hs⟩, fun t => ?_, rfl⟩
    have h1 : seg (t, ⟨s, hSV hs⟩) = φ s := by
      change (1 - (t : ℝ)) • φ s + (t : ℝ) • φ (r ⟨s, hSV hs⟩).1 = φ s
      rw [hrS ⟨s, hs⟩, ← add_smul, sub_add_cancel, one_smul]
    rw [h1]
    exact hAU ⟨s, rfl⟩
  let ρ : C(N, S) := ⟨fun x => r ⟨x.1, hNV x.2⟩,
    hr.comp (continuous_subtypeVal.subtype_mk _)⟩
  refine ⟨N, hN, hSN, ρ, fun s => hrS s, ⟨?_⟩⟩
  let H : unitInterval × N → M := fun p =>
    hφ.toHomeomorph.symm (qA ⟨seg (p.1, ⟨p.2.1, hNV p.2.2⟩), hNN' p.2 p.1⟩)
  have hH : Continuous H := by
    refine hφ.toHomeomorph.symm.continuous.comp (hqA.comp (Continuous.subtype_mk ?_ _))
    exact hseg.comp (continuous_fst.prodMk
      ((continuous_subtypeVal.comp continuous_snd).subtype_mk _))
  have hend : ∀ (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ UA) (m : M), z = φ m →
      hφ.toHomeomorph.symm (qA ⟨z, hz⟩) = m := by
    intro z hz m h
    subst h
    rw [hfixA ⟨φ m, ⟨m, rfl⟩⟩]
    exact hφ.toHomeomorph.symm_apply_apply m
  exact
    { toFun := H
      continuous_toFun := hH
      map_zero_left := fun x => hend _ _ x.1 (by
        change (1 - (0 : ℝ)) • φ x.1 + (0 : ℝ) • _ = φ x.1
        rw [sub_zero, one_smul, zero_smul, add_zero])
      map_one_left := fun x => hend _ _ (ρ x).1 (by
        change (1 - (1 : ℝ)) • φ x.1 + (1 : ℝ) • φ (ρ x).1 = φ (ρ x).1
        rw [sub_self, zero_smul, one_smul, zero_add]) }

end HodgeAtoms
