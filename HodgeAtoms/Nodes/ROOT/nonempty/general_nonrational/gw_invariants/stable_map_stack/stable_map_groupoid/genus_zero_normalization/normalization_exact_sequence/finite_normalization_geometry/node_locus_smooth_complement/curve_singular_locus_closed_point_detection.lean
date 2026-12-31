module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Topology.KrullDimension.ClosedCover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement.curve_singular_locus_closed_point_detection.child1
import Mathlib.RingTheory.DedekindDomain.Basic

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

noncomputable section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement.curve_singular_locus_closed_point_detection"]
theorem curve_singular_locus_closed_point_detection
    (k : Type u) [Field k] [IsAlgClosed k] (D : Scheme.{u})
    (ρ : D ⟶ Scheme.Spec.obj (op (CommRingCat.of k)))
    [LocallyOfFiniteType ρ] [QuasiCompact ρ] [IsReduced D]
    (hDim : ∀ Z ∈ irreducibleComponents D, topologicalKrullDim Z = 1) :
    letI : IsLocallyNoetherian (Scheme.Spec.obj (op (CommRingCat.of k))) :=
      isLocallyNoetherian_Spec.mpr
        ((isNoetherianRing_iff_ideal_fg k).2 (fun I => by
          rcases I.eq_bot_or_top with h | h
          · rw [h]
            exact Submodule.fg_bot
          · rw [h]
            exact (Submodule.fg_top ⊤).mp Module.Finite.fg_top))
    letI : LocallyOfFinitePresentation ρ := inferInstance
    ∀ x : D,
      IsClosed ({x} : Set D) ∨
        (∃ Z : {Z : Set D // Z ∈ irreducibleComponents D},
          x = IsIrreducible.genericPoint Z.property.1 ∧ x ∈ ρ.smoothLocus) := by
  intro x
  by_cases hx : IsClosed ({x} : Set D)
  · exact Or.inl hx
  · right
    -- `D` is nonempty, so its dimension is the common dimension of its components.
    have hDimD : topologicalKrullDim D = 1 := by
      have : Nonempty (irreducibleComponents D) :=
        ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩⟩
      rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
      exact (iSup_congr fun C : irreducibleComponents D => hDim C.1 C.2).trans iSup_const
    obtain ⟨Z, hxZ⟩ :=
      _root_.nonclosed_point_is_genericPoint k D ρ hDimD x hx
    refine ⟨Z, hxZ, ?_⟩
    -- Near `x` the scheme `D` is the integral open `U`, the complement of the other components.
    have : IsLocallyNoetherian (Scheme.Spec.obj (op (CommRingCat.of k))) :=
      isLocallyNoetherian_Spec.mpr inferInstance
    have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian ρ
    have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace ρ
    have : IsNoetherian D := {}
    have hfin : (irreducibleComponents D).Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
    have hcl := closure_sUnion_irreducibleComponents_sdiff_singleton hfin Z.1 Z.2
    have hopen : IsOpen (⋃₀ (irreducibleComponents D \ {Z.1}))ᶜ :=
      ((hfin.subset Set.sdiff_subset).isClosed_sUnion fun t ht =>
        isClosed_of_mem_irreducibleComponents t ht.1).isOpen_compl
    let U : D.Opens := ⟨_, hopen⟩
    have hUZ : (U : Set D) ⊆ Z.1 := by
      have := subset_closure (s := (U : Set D))
      exact this.trans hcl.subset
    have hUne : (U : Set D).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have h' : closure (U : Set D) = ∅ := by rw [h, closure_empty]
      exact Z.2.1.nonempty.ne_empty (hcl.symm.trans h')
    have hgenZ : IsGenericPoint x Z.1 := by
      have := Z.property.1.isGenericPoint_genericPoint_closure
      rw [(isClosed_of_mem_irreducibleComponents _ Z.2).closure_eq] at this
      rwa [← hxZ] at this
    have hxU : x ∈ U := (hgenZ.mem_open_set_iff U.2).2 (hUne.mono fun y hy => ⟨hUZ hy, hy⟩)
    have : IrreducibleSpace U :=
      Subtype.irreducibleSpace ⟨hUne, Z.2.1.2.open_subset U.2 hUZ⟩
    have : IsIntegral U.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
    have hsm := Scheme.Hom.genericPoint_mem_smoothLocus_of_perfectField (K := k) (U.ι ≫ ρ)
    rw [← Scheme.Hom.preimage_smoothLocus_eq] at hsm
    have hgenU : IsGenericPoint (U.ι (genericPoint U)) Z.1 := by
      have := (genericPoint_spec U).image U.ι.continuous
      simpa [show closure (U : Set D) = Z.1 from hcl] using this
    have hEq : U.ι (genericPoint U) = x := hgenU.eq hgenZ
    exact hEq ▸ hsm

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.node_locus_smooth_complement

end
