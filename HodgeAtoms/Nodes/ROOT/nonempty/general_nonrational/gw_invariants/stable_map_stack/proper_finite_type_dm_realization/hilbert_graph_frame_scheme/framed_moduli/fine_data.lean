module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.fine_moduli_scheme_of_framed_stable_maps_data
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.bijection_of_key
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_rigid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.data_leaf3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

variable {Y : Over Base} {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
    letI : (pullback Y.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.hom s⟩
    IsVeryAmple K (pullback Y.hom s) ((InvertibleSheaf.pullback (pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd)

/-- A framed stable map `(u, frameU)` over a base scheme `P` of finite type through which every
framed stable map factors in exactly one way is the universal pair of fine moduli data. The data is
returned together with the principle that every property of `(P, u, frameU)` is a property of its
base, its universal map and its universal frame. -/
theorem exists_fineModuliData_of_key
    (hsheaf : ∀ (T : Over Base) (v : MarkedMapObject Y.hom T.hom n),
      pol.sheaf T v = stableMapPolarization v.of.obj.curve
        (v.of.obj.map ≫ pullback.fst Y.hom T.hom) H)
    (P : Over Base) (hft : LocallyOfFiniteType P.hom) (hqc : QuasiCompact P.hom)
    (u : MarkedMapObject Y.hom P.hom n) (hu : PrestableMap.IsStableMap u.of.obj)
    (hudeg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ P.left),
      fiberEulerDegree u.of.obj.curve.toBase (u.of.obj.map ≫ pullback.fst Y.hom P.hom)
        H K s = (d : ℤ))
    (frameU : SheafOfModules.free (R := P.left.ringCatSheaf) (ULift.{0} (Fin (3 * d + n - 1))) ≅
      (Scheme.Modules.pushforward u.of.obj.curve.toBase).obj (pol.sheaf P u).obj)
    (key_exists : ∀ (S : Over Base) (v : MarkedMapObject Y.hom S.hom n)
      (_ : PrestableMap.IsStableMap v.of.obj)
      (_ : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
        let C_s := pullback v.of.obj.curve.toBase s
        let p_C : C_s ⟶ v.of.obj.curve.total := pullback.fst v.of.obj.curve.toBase s
        letI : C_s.Over (Spec (.of K)) := ⟨pullback.snd v.of.obj.curve.toBase s⟩
        InvertibleSheaf.eulerDegree K
          ((InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ pullback.fst _ _))).obj H) = (d : ℤ))
      (frame_v : SheafOfModules.free (R := S.left.ringCatSheaf) (ULift.{0} (Fin (3 * d + n - 1))) ≅
        (Scheme.Modules.pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj),
      ∃ (a : S ⟶ P) (m : v.of.obj.curve.total ⟶ u.of.obj.curve.total)
        (h_pb : IsPullback m v.of.obj.curve.toBase u.of.obj.curve.toBase a.left)
        (h_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ m = a.left ≫ u.of.obj.curve.marking i)
        (h_f : m ≫ (u.of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _)),
        ∀ i, (Scheme.Modules.Hom.app (pol.pullbackIso a v u m h_pb h_mark h_f).hom.hom ⊤)
            (m.pullbackSectionsLE (pol.sheaf P u).obj ⊤ ⊤ m.preimage_top.ge
              ((Scheme.Modules.Hom.app (X := P.left) frameU.hom ⊤)
                (TauCeti.SheafOfModules.freeBasis (R := P.left.sheaf)
                  (ULift.{0} (Fin (3 * d + n - 1))) (op ⊤) i))) =
          (Scheme.Modules.Hom.app (X := S.left) frame_v.hom ⊤)
            (TauCeti.SheafOfModules.freeBasis (R := S.left.sheaf)
              (ULift.{0} (Fin (3 * d + n - 1))) (op ⊤) i))
    (key_unique : ∀ (S : Over Base) (v : MarkedMapObject Y.hom S.hom n)
      (sk : ULift.{0} (Fin (3 * d + n - 1)) → Γ((pol.sheaf S v).obj, ⊤))
      (a a' : S ⟶ P) (m m' : v.of.obj.curve.total ⟶ u.of.obj.curve.total)
      (h_pb : IsPullback m v.of.obj.curve.toBase u.of.obj.curve.toBase a.left)
      (h_pb' : IsPullback m' v.of.obj.curve.toBase u.of.obj.curve.toBase a'.left)
      (h_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ m = a.left ≫ u.of.obj.curve.marking i)
      (h_mark' : ∀ i : Fin n, v.of.obj.curve.marking i ≫ m' = a'.left ≫ u.of.obj.curve.marking i)
      (h_f : m ≫ (u.of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _))
      (h_f' : m' ≫ (u.of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _)),
      (∀ i, (Scheme.Modules.Hom.app (pol.pullbackIso a v u m h_pb h_mark h_f).hom.hom ⊤)
          (m.pullbackSectionsLE (pol.sheaf P u).obj ⊤ ⊤ m.preimage_top.ge
            ((Scheme.Modules.Hom.app (X := P.left) frameU.hom ⊤)
              (TauCeti.SheafOfModules.freeBasis (R := P.left.sheaf)
                (ULift.{0} (Fin (3 * d + n - 1))) (op ⊤) i))) = sk i) →
      (∀ i, (Scheme.Modules.Hom.app (pol.pullbackIso a' v u m' h_pb' h_mark' h_f').hom.hom ⊤)
          (m'.pullbackSectionsLE (pol.sheaf P u).obj ⊤ ⊤ m'.preimage_top.ge
            ((Scheme.Modules.Hom.app (X := P.left) frameU.hom ⊤)
              (TauCeti.SheafOfModules.freeBasis (R := P.left.sheaf)
                (ULift.{0} (Fin (3 * d + n - 1))) (op ⊤) i))) = sk i) → a = a') :
    ∃ fine : FineModuliSchemeOfFramedStableMapsData Y H hH n d hd pol,
      ∀ C : (P' : Over Base) → (u' : MarkedMapObject Y.hom P'.hom n) →
        (SheafOfModules.free (R := P'.left.ringCatSheaf) (ULift.{0} (Fin (3 * d + n - 1))) ≅
          (Scheme.Modules.pushforward u'.of.obj.curve.toBase).obj (pol.sheaf P' u').obj) → Prop,
        C P u frameU → C fine.P fine.u_univ fine.frame_univ := by
  have hudeg' : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ P.left),
      let C_s := pullback u.of.obj.curve.toBase s
      let p_C : C_s ⟶ u.of.obj.curve.total := pullback.fst u.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨pullback.snd u.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p_C ≫ (u.of.obj.map ≫ pullback.fst _ _))).obj H) = (d : ℤ) := by
    intro K _ _ s
    have h1 := hudeg K s
    rw [fiberEulerDegree_def] at h1
    exact h1
  have hbc : ∀ (S : Over Base) (a : S ⟶ P),
      IsIso ((Scheme.Modules.pushforwardBaseChange
        (CommSq.mk (pullback.condition (f := u.of.obj.curve.toBase) (g := a.left)))).app
          (pol.sheaf P u).obj) := fun S a =>
    framedModuli_isIso_pushforwardBaseChange Y H hH n d hd P ⟨u, hu⟩ hudeg'
      (pol.sheaf P u) (hsheaf P u) S.left a.left
  let pbFrame : ∀ (S : Over Base) (a : S ⟶ P),
      SheafOfModules.free (R := S.left.ringCatSheaf) (ULift.{0} (Fin (3 * d + n - 1))) ≅
        (Scheme.Modules.pushforward ((markedMapPull Y.hom n a).obj u).of.obj.curve.toBase).obj
          (pol.sheaf S ((markedMapPull Y.hom n a).obj u)).obj := fun S a =>
    pulledFrame (CommSq.mk (pullback.condition (f := u.of.obj.curve.toBase) (g := a.left)))
      ((ObjectProperty.ι _).mapIso
        (pol.pullbackIso a ((markedMapPull Y.hom n a).obj u) u
          (pullback.fst u.of.obj.curve.toBase a.left) (IsPullback.of_hasPullback _ _)
          (fun i => PointedPrestableFamily.pullback_marking_fst u.of.obj.curve a.left i)
          (markedMapPull_map_fst Y.hom n a u).symm))
      frameU (hbc S a)
  refine ⟨{
    P := P
    finiteType := hft
    quasiCompact := hqc
    u_univ := u
    u_univ_stable := hu
    u_univ_degree := hudeg'
    frame_univ := frameU
    pullbackObj := fun S a => (markedMapPull Y.hom n a).obj u
    pullbackObj_eq := fun S a => (markedMapSlicePseudofunctor_map_obj Y.hom n a u).symm
    pullback_stable := fun S a => markedMapPull_isStableMap Y.hom n a u hu
    pullback_degree := fun S a K _ _ s => by
      have h1 := markedMapPull_degree Y.hom n H (d : ℤ) a u hudeg K s
      rw [fiberEulerDegree_def] at h1
      exact h1
    pullbackCurveHom := fun S a => pullback.fst u.of.obj.curve.toBase a.left
    pullbackCurve_isPullback := fun S a => IsPullback.of_hasPullback _ _
    pullbackCurve_markings := fun S a i =>
      PointedPrestableFamily.pullback_marking_fst u.of.obj.curve a.left i
    pullbackCurve_f := fun S a => (markedMapPull_map_fst Y.hom n a u).symm
    pullbackFrame := pbFrame
    pullbackFrame_compat := fun S a k =>
      pulledFrame_compat (CommSq.mk (pullback.condition (f := u.of.obj.curve.toBase) (g := a.left)))
        ((ObjectProperty.ι _).mapIso
          (pol.pullbackIso a ((markedMapPull Y.hom n a).obj u) u
            (pullback.fst u.of.obj.curve.toBase a.left) (IsPullback.of_hasPullback _ _)
            (fun i => PointedPrestableFamily.pullback_marking_fst u.of.obj.curve a.left i)
            (markedMapPull_map_fst Y.hom n a u).symm))
        frameU (hbc S a) (ULift.up k)
    framed_aut_eq_refl := fun S v v_stable v_deg frame_v iso_v c_v hc_v h_pb h_mark hc_f
        hc_base h_frame =>
      iso_eq_refl_of_frame Y H hH n d hd S v v_stable v_deg (pol.sheaf S v)
        (hsheaf S v) frame_v iso_v c_v hc_v hc_base
        ((ObjectProperty.ι _).mapIso (pol.pullbackIso (𝟙 S) v v c_v h_pb h_mark hc_f)) h_frame
    universal_bijection := fun S v v_stable v_deg frame_v =>
      universal_bijection_of_key Y H hH n d hd pol hsheaf P u _ S v v_stable v_deg frame_v
        (pbFrame S)
        (fun a _ _ _ i => pulledFrame_app_freeBasis
          (CommSq.mk (pullback.condition (f := u.of.obj.curve.toBase) (g := a.left))) _ frameU
          (hbc S a) i)
        (key_exists S v v_stable v_deg frame_v)
        (key_unique S v _) }, fun C hC => hC⟩

end HodgeAtoms.HilbertGraph
