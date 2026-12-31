module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf2
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.HilbertGraphRigidifiedCut
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.torsor_and_induced_frame
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.comparisonSheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_relative_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.projective_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.base_change_iso_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.data_leaf2_public.Loci.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.testBase.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.marked_to_hilbert.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.isFramedNodalPullback.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- A line bundle whose twist by the dual of another is trivial on a geometric fibre gives an
isomorphism of the two lines on that fibre. -/
theorem nonempty_relativeLineIsomorphismFiber_of_tensor_dual_trivial
    {C S : Scheme.{0}} (π : C ⟶ S) (L M : InvertibleSheaf C)
    (K : Type) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
    (h : Nonempty ((InvertibleSheaf.pullback (pullback.fst π t)).obj
        (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)) ≅
        InvertibleSheaf.trivial (pullback π t))) :
    Nonempty (relativeLineIsomorphismFiber C S π L M (Over.mk t)) := by
  obtain ⟨e⟩ := h
  let f := pullback.fst π t
  let Lp : InvertibleSheaf (pullback π t) := (InvertibleSheaf.pullback f).obj L
  let Mp : InvertibleSheaf (pullback π t) := (InvertibleSheaf.pullback f).obj M
  let htriv : Lp.tensorProduct (InvertibleSheaf.dual Mp) ≅
      InvertibleSheaf.trivial (pullback π t) :=
    (InvertibleSheaf.tensorProductCongrRight (InvertibleSheaf.pullbackDualIso f M)).symm ≪≫
      (InvertibleSheaf.pullbackTensorProductIso f L (InvertibleSheaf.dual M)).symm ≪≫ e
  let dualTensor : (InvertibleSheaf.dual Mp).tensorProduct Mp ≅
      InvertibleSheaf.trivial (pullback π t) :=
    InvertibleSheaf.tensorProductComm (InvertibleSheaf.dual Mp) Mp ≪≫
      InvertibleSheaf.tensorDualIso Mp
  let isoLpMp : Lp ≅ Mp :=
    (InvertibleSheaf.tensorTrivialRightIso Lp).symm ≪≫
      InvertibleSheaf.tensorProductCongrRight dualTensor.symm ≪≫
      (InvertibleSheaf.tensorProductAssoc Lp (InvertibleSheaf.dual Mp) Mp).symm ≪≫
      InvertibleSheaf.tensorProductCongrLeft htriv ≪≫
      InvertibleSheaf.tensorTrivialLeftIso Mp
  refine ⟨(eqToIso (InvertibleSheaf.pullback_obj_obj f L)).symm ≪≫
    (ObjectProperty.ι _).mapIso isoLpMp ≪≫
    eqToIso (InvertibleSheaf.pullback_obj_obj f M)⟩

/-- The relative line-isomorphism scheme of two lines with fiberwise trivial twist has Zariski-local
sections, and the relative Gm action on the target acts by scalars. -/
theorem relativeLineIsomorphism_local_sections_and_scalar_action_of_tensor_dual_trivial
    {C S : Scheme.{0}} (π : C ⟶ S)
    [TauCeti.AlgebraicGeometry.PrestableFamily π]
    (hGenus : HodgeAtoms.Stack.GenusZero π)
    (L M : InvertibleSheaf C)
    (hTriv : ∀ (K : Type) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S),
      Nonempty ((InvertibleSheaf.pullback (pullback.fst π t)).obj
          (InvertibleSheaf.tensorProduct L (InvertibleSheaf.dual M)) ≅
        InvertibleSheaf.trivial (pullback π t))) :
    let P : Over S := (relativeLineIsomorphismRepresentingData C S π L M).1
    let F := relativeLineIsomorphismFunctor C S π L M
    let G := (abelianSheafToGrpSheaf _).obj (Scheme.Gm S)
    (∀ x : S, ∃ V : S.Opens, x ∈ V ∧ Nonempty (Over.mk V.ι ⟶ P)) ∧
    (∃ (τ : Sheaf.Torsor G) (i : τ.sheaf.obj ≅ F),
      ∀ (T : Over S) (g : G.obj.obj (op T)) (a : τ.sheaf.obj.obj (op T)),
        letI := τ.mulAction (op T)
        let u : Γ(T.left, ⊤)ˣ := (abelianSheafToGrpSheafObjEquiv (Scheme.Gm S) (op T)).symm g
        let M_T := (Scheme.Modules.pullback (pullback.fst π T.hom)).obj M.obj
        (i.hom.app (op T) (g • a)).hom =
          (i.hom.app (op T) a).hom ≫
            M_T.globalSectionsSmul ((pullback.snd π T.hom).appTop u)) := by
  have hFib : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      Nonempty (relativeLineIsomorphismFiber C S π L M (Over.mk s)) :=
    fun K _ _ s => nonempty_relativeLineIsomorphismFiber_of_tensor_dual_trivial π L M K s (hTriv K s)
  obtain ⟨hloc, ⟨τ, i, scalar, hscalar, -, haction⟩, -⟩ :=
    relativeLineIsomorphism_torsor_and_induced_frame C S π hGenus L M hFib
  refine ⟨hloc, τ, i, ?_⟩
  intro T g a
  have h : (i.hom.app (op T) (g • a)).hom =
      (i.hom.app (op T) a).hom ≫ ((scalar T g).asIso).hom :=
    congrArg Iso.hom (haction T g a)
  rw [hscalar T g] at h
  exact h

/-- A pullback of an iterated pullback along an isomorphism of the total curve is cartesian over
the composite base map. -/
theorem isPullback_of_iso_iteratedPullback {X S L M T T' C : Scheme.{0}} (πX : X ⟶ S)
    (i : L ⟶ S) (g : M ⟶ L) (a : T ⟶ M) (π : C ⟶ T)
    (θ : C ≅ pullback (pullback.snd (pullback.snd πX i) g) a)
    (hθ : θ.hom ≫ pullback.snd (pullback.snd (pullback.snd πX i) g) a = π) (b : T' ⟶ T) :
    IsPullback (pullback.fst π b ≫ θ.hom ≫ pullback.fst (pullback.snd (pullback.snd πX i) g) a ≫
        pullback.fst (pullback.snd πX i) g ≫ pullback.fst πX i)
      (pullback.snd π b) πX (b ≫ a ≫ g ≫ i) := by
  have h1 := (IsPullback.of_hasPullback (pullback.snd πX i) g).paste_horiz
    (IsPullback.of_hasPullback πX i)
  have h2 := (IsPullback.of_hasPullback (pullback.snd (pullback.snd πX i) g) a).paste_horiz h1
  have h3 : IsPullback θ.hom π (pullback.snd (pullback.snd (pullback.snd πX i) g) a) (𝟙 T) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hθ]⟩
  have h4 := h3.paste_horiz h2
  rw [Category.id_comp] at h4
  have h5 := (IsPullback.of_hasPullback π b).paste_horiz h4
  simpa only [Category.assoc] using h5

/-- A framed nodal pullback gives a commutative square along any further cartesian proper base
change, on which pushforward of the line bundle of the frame space commutes with base change. -/
theorem exists_commSq_isIso_pushforwardBaseChange_of_framed
    {B Q X S T Z : Scheme.{0}} (qB : Q ⟶ B) (L : InvertibleSheaf Q) (πX : X ⟶ S) (pX : X ⟶ Q)
    (s : S ⟶ B) (hp : pX ≫ qB = πX ≫ s) (a : T ⟶ S)
    (h : isFramedNodalPullback qB L πX pX s hp a) (πZ : Z ⟶ T) [IsProper πZ] (r : Z ⟶ X)
    (hr : IsPullback r πZ πX a) (p' : Z ⟶ Q) (hp' : r ≫ pX = p') (t : T ⟶ B) (ht : a ≫ s = t) :
    ∃ sq : CommSq p' πZ qB t,
      IsIso ((Scheme.Modules.pushforwardBaseChange sq).app L.obj) := by
  subst hp' ht
  have sq : CommSq (r ≫ pX) πZ qB (a ≫ s) := ⟨by rw [Category.assoc, hp, hr.w_assoc]⟩
  have hsq : CommSq (pullback.fst πX a ≫ pX) (pullback.snd πX a) qB (a ≫ s) :=
    ⟨by rw [Category.assoc, hp, pullback.condition_assoc]⟩
  have : IsProper (pullback.snd πX a) := by
    rw [← hr.isoPullback_inv_snd]
    infer_instance
  exact ⟨sq, isIso_pushforwardBaseChange_app_of_isIso_source hsq hr.isoPullback.hom
    (hr.isoPullback_hom_snd) (by rw [hr.isoPullback_hom_fst_assoc]) sq L.obj
    (isFramedNodalPullback.isIso_pushforwardBaseChange h hsq)⟩

end HodgeAtoms.HilbertGraph
