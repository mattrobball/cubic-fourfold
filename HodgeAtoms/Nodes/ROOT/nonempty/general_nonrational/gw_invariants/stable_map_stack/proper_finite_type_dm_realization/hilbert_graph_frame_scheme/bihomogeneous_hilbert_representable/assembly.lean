module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.glue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.embedded
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.sheaf

public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open Stacks.AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- **Local-embedding assembly.** If a Grothendieck-projective morphism `w : W ⟶ S` is
Zariski-locally on `S` embedded into relative projective space with `(L₁ ⊗ L₂)^{⊗d}`
identified with the pullback of `O(1)`, then the bihomogeneous Hilbert functor is represented
by a proper scheme over `S`. -/
theorem exists_isProper_representableBy_of_local_embedding {S : Scheme.{u}} (W : Scheme.{u})
    (w : W ⟶ S) [IsGrothendieckProjective w] (L₁ L₂ : InvertibleSheaf W)
    (poly : MvPolynomial (Fin 2) ℚ)
    (h : ∀ s : S, ∃ V : S.Opens, s ∈ V ∧ ∃ (n d : ℕ)
      (i : (w ⁻¹ᵁ V).toScheme ⟶ projectiveSpaceOver n V.toScheme), IsClosedImmersion i ∧
        i ≫ (projectiveSpaceOver n V.toScheme ↘ V.toScheme) = w ∣_ V ∧
        Nonempty ((TauCeti.tensorPow (InvertibleSheaf.tensorProduct
            ((InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj L₁)
            ((InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj L₂)) d).obj ≅
          (Scheme.Modules.pullback i).obj
            (Stacks.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n V.toScheme))) :
    ∃ H : Over S, IsProper H.hom ∧
      Nonempty ((bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor.RepresentableBy H) := by
  refine exists_isProper_representableBy_of_local
    (bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor
    (isSheaf_bihomogeneousHilbertSubfunctor W w L₁ L₂ poly) ?_
  intro s
  obtain ⟨V, hsV, n, d, i, hi, hcomm, he⟩ := h s
  obtain ⟨e⟩ := he
  haveI : IsGrothendieckProjective (w ∣_ V) :=
    isGrothendieckProjective_morphismRestrict w V
  haveI : IsClosedImmersion i := hi
  obtain ⟨H, hproper, hr⟩ :=
    exists_isProper_representableBy_of_embedding (w ∣_ V) i hcomm
      ((InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj L₁)
      ((InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj L₂)
      d e poly
  obtain ⟨r⟩ := hr
  exact ⟨V, H, hsV, hproper, nonempty_representableBy_restrict W w L₁ L₂ poly V H r⟩

end HodgeAtoms.BihomogeneousHilbert
