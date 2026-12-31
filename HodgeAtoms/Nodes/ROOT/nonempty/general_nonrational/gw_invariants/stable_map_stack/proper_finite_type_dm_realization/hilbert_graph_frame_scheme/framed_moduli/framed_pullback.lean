module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.isFramedNodalPullback
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_condition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.coordinate_embedding
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- A nodal genus-zero family which is the pullback of an embedded family, and on which the
coordinate sections of the frame space pull back to a frame restricting to a basis on every
geometric fibre, satisfies the framed nodal condition. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.framed_pullback"]
theorem isFramedNodalPullback_of_frames {B Q X S T C : Scheme.{0}} {qB : Q ⟶ B} [IsSeparated qB]
    {O : InvertibleSheaf Q} {π₀ : X ⟶ S} {p : X ⟶ Q} {s : S ⟶ B} {hp : p ≫ qB = π₀ ≫ s}
    {a₀ : T ⟶ S} {π : C ⟶ T} [IsProper π] (hnod : AtWorstNodalOfRelativeDimensionOne π)
    (hgen : Stack.GenusZero π) (γ : C ⟶ X) (hγ : IsPullback γ π π₀ a₀)
    (A : InvertibleSheaf C) {e : ℕ}
    (coords : SheafOfModules.free (R := B.ringCatSheaf) (Fin (e + 1)) ≅
      (Scheme.Modules.pushforward qB).obj O.obj)
    (hx : ⨆ k, O.obj.nonvanishingLocus ((Scheme.Modules.Hom.app (X := B) coords.hom ⊤)
      (TauCeti.SheafOfModules.freeBasis (R := B.sheaf) (Fin (e + 1)) (op ⊤) k)) = ⊤)
    (φ : SheafOfModules.free (R := T.ringCatSheaf) (Fin (e + 1)) ≅
      (Scheme.Modules.pushforward π).obj A.obj)
    (jP : C ⟶ Q) (hjP : γ ≫ p = jP) (ψ : (Scheme.Modules.pullback jP).obj O.obj ≅ A.obj)
    (h : ∀ k, (Scheme.Modules.Hom.app (X := C) ψ.hom ⊤) (jP.pullbackSectionsLE O.obj ⊤ ⊤
        jP.preimage_top.ge ((Scheme.Modules.Hom.app (X := B) coords.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := B.sheaf) (Fin (e + 1)) (op ⊤) k))) =
      (Scheme.Modules.Hom.app (X := T) φ.hom ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := T.sheaf) (Fin (e + 1)) (op ⊤) k))
    (hfib : ∀ (K : Type) [Field K] [IsAlgClosed K] (y : Spec (.of K) ⟶ T),
      letI : (pullback π y).Over (Spec (.of K)) := ⟨pullback.snd π y⟩
      let A' := (InvertibleSheaf.pullback (pullback.fst π y)).obj A
      Module.finrank K Γ(A'.obj, ⊤) = e + 1 ∧ IsVeryAmple K (pullback π y) A' ∧
        ∃ b : Module.Basis (Fin (e + 1)) K Γ(A'.obj, ⊤), ∀ a, b a =
          (pullback.fst π y).pullbackSectionsLE A.obj ⊤ ⊤ (Scheme.Hom.preimage_top _).ge
            ((Scheme.Modules.Hom.app (X := T) φ.hom ⊤)
              (TauCeti.SheafOfModules.freeBasis (R := T.sheaf) (Fin (e + 1)) (op ⊤) a))) :
    isFramedNodalPullback qB O π₀ p s hp a₀ := by
  let κ : C ≅ pullback π₀ a₀ := hγ.isoPullback
  have hκ₁ : κ.hom ≫ pullback.fst π₀ a₀ = γ := hγ.isoPullback_hom_fst
  have hκ₂ : κ.hom ≫ pullback.snd π₀ a₀ = π := hγ.isoPullback_hom_snd
  have hκ₃ : κ.inv ≫ π = pullback.snd π₀ a₀ := by rw [Iso.inv_comp_eq, hκ₂]
  have hκ₄ : κ.inv ≫ jP = pullback.fst π₀ a₀ ≫ p := by
    rw [Iso.inv_comp_eq, ← Category.assoc, hκ₁, hjP]
  have hT : IsPullback κ.inv (pullback.snd π₀ a₀) π (𝟙 T) :=
    IsPullback.of_horiz_isIso ⟨by rw [hκ₃, Category.comp_id]⟩
  have hw : jP ≫ qB = π ≫ a₀ ≫ s := by
    rw [← hjP, Category.assoc, hp, ← Category.assoc, hγ.w, Category.assoc]
  refine isFramedNodalPullback.intro ?_ (MorphismProperty.of_isPullback hT hnod)
    (Stack.GenusZero.of_isPullback hT hgen) fun hsq => ?_
  · let G := graphPullback π₀ p s qB hp a₀
    have hG₁ : G ≫ pullback.fst (a₀ ≫ s) qB = pullback.snd π₀ a₀ := pullback.lift_fst _ _ _
    have hG₂ : G ≫ pullback.snd (a₀ ≫ s) qB = pullback.fst π₀ a₀ ≫ p := pullback.lift_snd _ _ _
    have hc : IsClosedImmersion (κ.hom ≫ G) :=
      isClosedImmersion_of_projection π A e _ hfib (pullback.fst (a₀ ≫ s) qB) (κ.hom ≫ G)
        (by rw [Category.assoc, hG₁, hκ₂]) (pullback.snd (a₀ ≫ s) qB) jP
        (by rw [Category.assoc, hG₂, ← hκ₄, Iso.hom_inv_id_assoc]) O _ hx ψ h
    have hGe : G = κ.inv ≫ κ.hom ≫ G := (Iso.inv_hom_id_assoc κ G).symm
    change IsClosedImmersion G
    rw [hGe]
    infer_instance
  · exact isIso_pushforwardBaseChange_of_frames jP hw O A.obj coords φ ψ h κ.inv hκ₃ hκ₄ hsq

end HodgeAtoms.HilbertGraph
