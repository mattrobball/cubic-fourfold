module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- The base change of a Grothendieck-projective morphism is Grothendieck-projective. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.projective_base_change"]
theorem isGrothendieckProjective_pullback_snd {X S T : Scheme.{0}} (f : X ⟶ S)
    [IsGrothendieckProjective f] (g : T ⟶ S) :
    IsGrothendieckProjective (pullback.snd f g) := by
  obtain ⟨E, _, _, i, hi, hif⟩ := IsGrothendieckProjective.exists_isClosedImmersion (f := f)
  obtain ⟨hG, e, he⟩ := projective_bundle_base_change g E
    ((Scheme.Modules.pullback g).obj E) (Iso.refl _)
  have hft : SheafOfModules.IsFiniteType ((Scheme.Modules.pullback g).obj E) := inferInstance
  let m : pullback f g ⟶ pullback E.projectiveBundleπ g :=
    pullback.lift (pullback.fst f g ≫ i) (pullback.snd f g)
      (by rw [Category.assoc, hif, pullback.condition])
  have hm₁ : m ≫ pullback.fst _ _ = pullback.fst f g ≫ i := pullback.lift_fst _ _ _
  have hm₂ : m ≫ pullback.snd _ _ = pullback.snd f g := pullback.lift_snd _ _ _
  have hm : IsPullback m (pullback.fst f g) (pullback.fst _ _) i := by
    refine (IsPullback.of_right (h₁₂ := pullback.snd E.projectiveBundleπ g) (h₂₂ := ?_)
      (v₁₃ := g) ?_ hm₁ ?_)
    · exact E.projectiveBundleπ
    · rw [hm₂, hif]
      exact (IsPullback.of_hasPullback f g).flip
    · exact (IsPullback.of_hasPullback E.projectiveBundleπ g).flip
  have : IsClosedImmersion m := MorphismProperty.of_isPullback hm.flip hi
  refine ⟨⟨_, hG, hft, m ≫ e.inv, inferInstance, ?_⟩⟩
  rw [Category.assoc, ← he, Iso.inv_hom_id_assoc, hm₂]

end HodgeAtoms
