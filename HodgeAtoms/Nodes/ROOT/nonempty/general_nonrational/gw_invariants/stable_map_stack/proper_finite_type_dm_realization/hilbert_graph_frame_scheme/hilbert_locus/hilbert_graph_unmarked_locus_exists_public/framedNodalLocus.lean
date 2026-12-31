module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_relative_projective_public.relativeProjectiveCarrier
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.graphPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.isFramedNodalPullback
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.closedImmersionLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.fibreAcyclic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.frameLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.genusZeroLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.isFramedNodalPullback.iff.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.nodalLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.pushforwardTwist

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf AtWorstNodalOfRelativeDimensionOne)
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.HilbertGraph

/-- A morphism factors through an open subscheme exactly when its image lies in the open. -/
theorem exists_comp_opensι_eq_iff {T S : Scheme.{0}} (U : S.Opens) (a : T ⟶ S) :
    (∃ b : T ⟶ U.toScheme, b ≫ U.ι = a) ↔ ∀ t, a t ∈ U := by
  constructor
  · rintro ⟨b, rfl⟩ t
    exact (b t).2
  · intro h
    have hr : Set.range a ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      exact h t
    exact ⟨IsOpenImmersion.lift U.ι a hr, IsOpenImmersion.lift_fac U.ι a hr⟩

/-- The locus in the base where the graph of a family of maps is a closed immersion is open. -/
theorem exists_opens_isClosedImmersion_graphPullback_iff {B Q X S : Scheme.{0}} (π : X ⟶ S)
    (p : X ⟶ Q) (s : S ⟶ B) (q : Q ⟶ B) (hp : p ≫ q = π ≫ s) [IsProper π] [IsProper q] :
    ∃ U : S.Opens, ∀ {T : Scheme.{0}} (a : T ⟶ S),
      (∃ b : T ⟶ U.toScheme, b ≫ U.ι = a) ↔ IsClosedImmersion (graphPullback π p s q hp a) := by
  let f : X ⟶ pullback s q := pullback.lift π p hp.symm
  have hf : f ≫ pullback.fst s q = π := pullback.lift_fst _ _ _
  have hfq : IsProper (f ≫ pullback.fst s q) := by
    rw [hf]
    infer_instance
  have hfp : IsProper f := IsProper.of_comp f (pullback.fst s q)
  obtain ⟨U, hU⟩ := exists_opens_isClosedImmersion_baseChange_iff f (pullback.fst s q)
  refine ⟨U, fun {T} a => ?_⟩
  let g : pullback (a ≫ s) q ⟶ pullback s q :=
    pullback.lift (pullback.fst (a ≫ s) q ≫ a) (pullback.snd (a ≫ s) q)
      (by rw [Category.assoc, pullback.condition])
  have hg1 : g ≫ pullback.fst s q = pullback.fst (a ≫ s) q ≫ a := pullback.lift_fst _ _ _
  have hg2 : g ≫ pullback.snd s q = pullback.snd (a ≫ s) q := pullback.lift_snd _ _ _
  have hsq : IsPullback g (pullback.fst (a ≫ s) q) (pullback.fst s q) a := by
    refine IsPullback.of_right (h₁₂ := pullback.snd s q) (h₂₂ := s) (v₁₃ := q) ?_ hg1
      (IsPullback.of_hasPullback s q).flip
    rw [hg2]
    exact (IsPullback.of_hasPullback (a ≫ s) q).flip
  have hG : graphPullback π p s q hp a ≫ pullback.fst (a ≫ s) q = pullback.snd π a := by
    simp [graphPullback]
  have hsq' : IsPullback (pullback.fst π a) (graphPullback π p s q hp a) f g := by
    refine IsPullback.of_bot (v₂₁ := pullback.fst (a ≫ s) q) (v₂₂ := pullback.fst s q)
      (h₃₁ := a) ?_ ?_ hsq
    · rw [hG, hf]
      exact IsPullback.of_hasPullback π a
    · apply pullback.hom_ext
      · simp [f, g, graphPullback, pullback.condition]
      · simp [f, g, graphPullback]
  exact hU hsq' hsq

/-- For a proper flat family of finite presentation with a map to relative projective space of
positive dimension, the conditions of a framed nodal pullback are represented by an open of the
base. -/
theorem exists_opens_isFramedNodalPullback_iff {B X S : Scheme.{0}} (e : ℕ) (he : 1 ≤ e)
    (π : X ⟶ S) [IsProper π] [Flat π] [LocallyOfFinitePresentation π]
    (p : X ⟶ (relativeProjectiveE B e).left) (s : S ⟶ B)
    (hp : p ≫ (relativeProjectiveE B e).hom = π ≫ s) :
    ∃ U : S.Opens, ∀ {T : Scheme.{0}} (a : T ⟶ S),
      (∃ b : T ⟶ U.toScheme, b ≫ U.ι = a) ↔
        isFramedNodalPullback (relativeProjectiveE B e).hom (relativeProjectiveO1 B e)
          π p s hp a := by
  have hproj : IsGrothendieckProjective (relativeProjectiveE B e).hom :=
    (relativeProjectiveE_package B e).1
  have hproper : IsProper (relativeProjectiveE B e).hom := inferInstance
  obtain ⟨U₁, h₁⟩ := exists_opens_isClosedImmersion_graphPullback_iff π p s
    (relativeProjectiveE B e).hom hp
  obtain ⟨U₂, h₂⟩ := exists_opens_atWorstNodal_pullback_iff π
  obtain ⟨U₃, h₃⟩ := exists_opens_genusZero_pullback_iff π
  let V : S.Opens := U₁ ⊓ U₂ ⊓ U₃
  have hnod : AtWorstNodalOfRelativeDimensionOne (pullback.snd π V.ι) :=
    (h₂ V.ι).mp ((exists_comp_opensι_eq_iff U₂ V.ι).mpr fun t => t.2.1.2)
  have hgen : Stack.GenusZero (pullback.snd π V.ι) :=
    (h₃ V.ι).mp ((exists_comp_opensι_eq_iff U₃ V.ι).mpr fun t => t.2.2)
  have hp' : (pullback.fst π V.ι ≫ p) ≫ (relativeProjectiveE B e).hom =
      pullback.snd π V.ι ≫ V.ι ≫ s := by
    rw [Category.assoc, hp, pullback.condition_assoc]
  have hac : ∀ (x : V.toScheme) (i : ℕ), 1 ≤ i → Subsingleton (Cohomology
      ((Scheme.Modules.pullback ((pullback.snd π V.ι).fiberι x)).obj
        ((Scheme.Modules.pullback (pullback.fst π V.ι ≫ p)).obj
          (relativeProjectiveO1 B e).obj)) i) := fun x i hi =>
    subsingleton_cohomology_fiber_pullback_relativeProjectiveO1 e _ hnod x
      (subsingleton_cohomology_fiber_of_genusZero _ hgen x) _ _ hp' i hi
  obtain ⟨U₄, h₄⟩ := exists_opens_isIso_pushforwardBaseChange_iff (relativeProjectiveE B e).hom
    (relativeProjectiveO1 B e).obj
    ((InvertibleSheaf.toFiniteLocallyFree _).obj (relativeProjectiveO1 B e)).property
    (isFiniteLocallyFree_pushforward_relativeProjectiveO1 B e he)
    (pullback.snd π V.ι) (pullback.fst π V.ι ≫ p) (V.ι ≫ s) hp' hac
  refine ⟨V.ι ''ᵁ U₄, fun {T} a => ?_⟩
  have hsq : CommSq (pullback.fst π a ≫ p) (pullback.snd π a) (relativeProjectiveE B e).hom
      (a ≫ s) := ⟨by rw [Category.assoc, hp, pullback.condition_assoc]⟩
  have key : ∀ a' : T ⟶ V.toScheme, a' ≫ V.ι = a →
      ((∃ b : T ⟶ U₄.toScheme, b ≫ U₄.ι = a') ↔
        IsIso ((Scheme.Modules.pushforwardBaseChange hsq).app (relativeProjectiveO1 B e).obj)) := by
    intro a' ha'
    let r : pullback π a ⟶ pullback π V.ι :=
      pullback.lift (pullback.fst π a) (pullback.snd π a ≫ a')
        (by rw [Category.assoc, ha', pullback.condition])
    have hr1 : r ≫ pullback.fst π V.ι = pullback.fst π a := pullback.lift_fst _ _ _
    have hr : IsPullback r (pullback.snd π a) (pullback.snd π V.ι) a' := by
      refine IsPullback.of_right (h₁₂ := pullback.fst π V.ι) (h₂₂ := V.ι) (v₁₃ := π) ?_
        (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback π V.ι)
      rw [hr1, ha']
      exact IsPullback.of_hasPullback π a
    exact h₄ hr (by rw [← Category.assoc, hr1]) (by rw [← Category.assoc, ha']) hsq
  rw [isFramedNodalPullback_iff _ _ _ _ _ _ _ hsq, ← h₁ a, ← h₂ a, ← h₃ a,
    exists_comp_opensι_eq_iff, exists_comp_opensι_eq_iff, exists_comp_opensι_eq_iff,
    exists_comp_opensι_eq_iff]
  constructor
  · intro h
    have hV : ∀ t, a t ∈ V := fun t => by
      obtain ⟨v, -, hv⟩ := h t
      rw [← hv]
      exact v.2
    obtain ⟨a', ha'⟩ := (exists_comp_opensι_eq_iff V a).mpr hV
    refine ⟨fun t => (hV t).1.1, fun t => (hV t).1.2, fun t => (hV t).2,
      (key a' ha').mp ((exists_comp_opensι_eq_iff U₄ a').mpr fun t => ?_)⟩
    obtain ⟨v, hv, hvt⟩ := h t
    have hat : V.ι (a' t) = a t := by
      rw [← ha']
      rfl
    have hav : a' t = v := V.ι.isOpenEmbedding.injective (hat.trans hvt.symm)
    rw [hav]
    exact hv
  · rintro ⟨g₁, g₂, g₃, g₄⟩ t
    obtain ⟨a', ha'⟩ := (exists_comp_opensι_eq_iff V a).mpr
      fun t => ⟨⟨g₁ t, g₂ t⟩, g₃ t⟩
    have hat : V.ι (a' t) = a t := by
      rw [← ha']
      rfl
    exact ⟨a' t, (exists_comp_opensι_eq_iff U₄ a').mp ((key a' ha').mpr g₄) t, hat⟩

end HodgeAtoms.HilbertGraph
