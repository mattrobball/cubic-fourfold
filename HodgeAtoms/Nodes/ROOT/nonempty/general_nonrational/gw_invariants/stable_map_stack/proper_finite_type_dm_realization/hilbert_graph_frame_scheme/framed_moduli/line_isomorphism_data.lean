module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.fine_moduli_scheme_of_framed_stable_maps_data
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf1
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.fine_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.universal_key
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

variable {Y : Over Base} {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
    letI : (pullback Y.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.hom s⟩
    IsVeryAmple K (pullback Y.hom s) ((InvertibleSheaf.pullback (pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd)

/-- Let `x` be a stable map over `B'` with a line bundle `A` isomorphic to its polarization, a map
`p` from its curve to a scheme `Q` with a line bundle `O`, and let `R` represent the isomorphisms
from `p^* O` to `A` over `B'`. If the coordinate sections of `O` give a frame of `A` over `R`, if maps to
`Q` are determined by the coordinates, if maps to `x` are determined by their maps to `Q` and to the
target, and if every framed stable map has a point of `B'` and a line isomorphism with the matching
sections, then the pull-back of `x` to `R` with this frame is the universal pair of fine moduli
data. -/
theorem exists_fineModuliData_of_line_isomorphisms
    (hsheaf : ∀ (T : Over Base) (v : MarkedMapObject Y.hom T.hom n),
      pol.sheaf T v = stableMapPolarization v.of.obj.curve
        (v.of.obj.map ≫ pullback.fst Y.hom T.hom) H)
    {B' : Over Base} (x : MarkedMapObject Y.hom B'.hom n) (hxst : PrestableMap.IsStableMap x.of.obj)
    (hxdeg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B'.left),
      fiberEulerDegree x.of.obj.curve.toBase (x.of.obj.map ≫ pullback.fst Y.hom B'.hom)
        H K s = (d : ℤ))
    {Q : Scheme.{0}} (O : InvertibleSheaf Q) (p : x.of.obj.curve.total ⟶ Q)
    (A : InvertibleSheaf x.of.obj.curve.total) (η : A.obj ≅ (pol.sheaf B' x).obj)
    {R : Over B'.left}
    (rep : (relativeLineIsomorphismFunctor x.of.obj.curve.total B'.left x.of.obj.curve.toBase
      ((InvertibleSheaf.pullback p).obj O) A).RepresentableBy R)
    (hft : LocallyOfFiniteType (R.hom ≫ B'.hom)) (hqc : QuasiCompact (R.hom ≫ B'.hom))
    {J : Type} [Finite J] (xs : J → Γ(O.obj, ⊤)) (hcover : ⨆ k, O.obj.nonvanishingLocus (xs k) = ⊤)
    (e1 : ULift.{0} (Fin (3 * d + n - 1)) ≃ J)
    (frame0 : SheafOfModules.free (R := R.left.ringCatSheaf) J ≅
      (Scheme.Modules.pushforward (pullback.snd x.of.obj.curve.toBase R.hom)).obj
        ((Scheme.Modules.pullback (pullback.fst x.of.obj.curve.toBase R.hom)).obj A.obj))
    (hframe0 : ∀ k : J, (Scheme.Modules.Hom.app (X := R.left) frame0.hom ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := R.left.sheaf) J (op ⊤) k) =
      (Scheme.Modules.Hom.app (X := pullback x.of.obj.curve.toBase R.hom)
        (rep.homEquiv (𝟙 R)).hom ⊤)
        ((pullback.fst x.of.obj.curve.toBase R.hom).pullbackSectionsLE
          ((InvertibleSheaf.pullback p).obj O).obj ⊤ ⊤ (Scheme.Hom.preimage_top _).ge
          (p.pullbackSectionsLE O.obj ⊤ ⊤ p.preimage_top.ge (xs k))))
    {qB : Q ⟶ Base} (hp : p ≫ qB = x.of.obj.curve.toBase ≫ B'.hom)
    (hcoord : ∀ {X : Scheme.{0}} (L : InvertibleSheaf X) (s : J → Γ(L.obj, ⊤)) (g₁ g₂ : X ⟶ Q)
      (_ : g₁ ≫ qB = g₂ ≫ qB)
      (θ₁ : (Scheme.Modules.pullback g₁).obj O.obj ≅ L.obj)
      (θ₂ : (Scheme.Modules.pullback g₂).obj O.obj ≅ L.obj)
      (_ : ∀ k, θ₁.hom.app ⊤ (g₁.pullbackSectionsLE O.obj ⊤ ⊤ g₁.preimage_top.ge (xs k)) = s k)
      (_ : ∀ k, θ₂.hom.app ⊤ (g₂.pullbackSectionsLE O.obj ⊤ ⊤ g₂.preimage_top.ge (xs k)) = s k),
      g₁ = g₂)
    (hcut : ∀ (T : Over Base) (v : MarkedMapObject Y.hom T.hom n) (a₁ a₂ : T.left ⟶ B'.left)
      (_ : a₁ ≫ B'.hom = a₂ ≫ B'.hom)
      (t₁ t₂ : v.of.obj.curve.total ⟶ x.of.obj.curve.total)
      (_ : IsPullback t₁ v.of.obj.curve.toBase x.of.obj.curve.toBase a₁)
      (_ : IsPullback t₂ v.of.obj.curve.toBase x.of.obj.curve.toBase a₂)
      (_ : ∀ i, v.of.obj.curve.marking i ≫ t₁ = a₁ ≫ x.of.obj.curve.marking i)
      (_ : ∀ i, v.of.obj.curve.marking i ≫ t₂ = a₂ ≫ x.of.obj.curve.marking i)
      (_ : t₁ ≫ p = t₂ ≫ p)
      (_ : t₁ ≫ (x.of.obj.map ≫ pullback.fst _ _) = t₂ ≫ (x.of.obj.map ≫ pullback.fst _ _)),
      a₁ = a₂ ∧ t₁ = t₂)
    (hpoint : ∀ (S : Over Base) (v : MarkedMapObject Y.hom S.hom n)
      (_ : PrestableMap.IsStableMap v.of.obj)
      (_ : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
        let C_s := pullback v.of.obj.curve.toBase s
        let p_C : C_s ⟶ v.of.obj.curve.total := pullback.fst v.of.obj.curve.toBase s
        letI : C_s.Over (Spec (.of K)) := ⟨pullback.snd v.of.obj.curve.toBase s⟩
        InvertibleSheaf.eulerDegree K
          ((InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ pullback.fst _ _))).obj H) = (d : ℤ))
      (frame_v : SheafOfModules.free (R := S.left.ringCatSheaf) (ULift.{0} (Fin (3 * d + n - 1))) ≅
        (Scheme.Modules.pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj),
      ∃ (a₁ : S.left ⟶ B'.left) (_ : a₁ ≫ B'.hom = S.hom)
        (t : v.of.obj.curve.total ⟶ x.of.obj.curve.total) (jP : v.of.obj.curve.total ⟶ Q)
        (θ : (Scheme.Modules.pullback jP).obj O.obj ≅ (pol.sheaf S v).obj),
        IsPullback t v.of.obj.curve.toBase x.of.obj.curve.toBase a₁ ∧
        (∀ i, v.of.obj.curve.marking i ≫ t = a₁ ≫ x.of.obj.curve.marking i) ∧
        t ≫ (x.of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _) ∧
        t ≫ p = jP ∧
        ∀ j, θ.hom.app ⊤ (jP.pullbackSectionsLE O.obj ⊤ ⊤ jP.preimage_top.ge (xs (e1 j))) =
          (Scheme.Modules.Hom.app (X := S.left) frame_v.hom ⊤)
            (TauCeti.SheafOfModules.freeBasis (R := S.left.sheaf)
              (ULift.{0} (Fin (3 * d + n - 1))) (op ⊤) j)) :
    ∃ (fine : FineModuliSchemeOfFramedStableMapsData Y H hH n d hd pol)
      (b : fine.P ⟶ B') (a : Over.mk b.left ≅ R),
      ∃ (c : fine.u_univ.of.obj.curve.total ≅ pullback x.of.obj.curve.toBase (Over.mk b.left).hom)
        (_ : c.hom ≫ pullback.snd x.of.obj.curve.toBase (Over.mk b.left).hom = fine.u_univ.of.obj.curve.toBase),
        (∀ i, fine.u_univ.of.obj.curve.marking i ≫ c.hom ≫ pullback.fst x.of.obj.curve.toBase (Over.mk b.left).hom =
          b.left ≫ x.of.obj.curve.marking i) ∧
        c.hom ≫ pullback.fst x.of.obj.curve.toBase (Over.mk b.left).hom ≫ (x.of.obj.map ≫ pullback.fst _ _) =
          fine.u_univ.of.obj.map ≫ pullback.fst Y.hom fine.P.hom ∧
        ∃ line : (Scheme.Modules.pullback c.hom).obj
            ((Scheme.Modules.pullback (pullback.fst x.of.obj.curve.toBase (Over.mk b.left).hom)).obj A.obj) ≅
              (pol.sheaf fine.P fine.u_univ).obj,
          ∀ k : Fin (3 * d + n - 1),
            (line.hom.app ⊤) (c.hom.pullbackSectionsLE _ ⊤ ⊤ le_rfl
              ((Scheme.Modules.Hom.app (X := pullback x.of.obj.curve.toBase (Over.mk b.left).hom)
                  (rep.homEquiv a.hom).hom ⊤)
                ((pullback.fst x.of.obj.curve.toBase (Over.mk b.left).hom).pullbackSectionsLE
                  ((InvertibleSheaf.pullback p).obj O).obj ⊤ ⊤ le_rfl
                  (p.pullbackSectionsLE O.obj ⊤ ⊤ le_rfl (xs (e1 (ULift.up k))))))) =
              (Scheme.Modules.Hom.app (X := fine.P.left) fine.frame_univ.hom ⊤)
                (TauCeti.SheafOfModules.freeBasis (R := fine.P.left.sheaf)
                  (ULift.{0} (Fin (3 * d + n - 1))) (op ⊤) (ULift.up k)) := by
  have h_pb₀ : IsPullback (pullback.fst x.of.obj.curve.toBase R.hom)
      ((markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over Base) ⟶ B')).obj x).of.obj.curve.toBase x.of.obj.curve.toBase
      (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over Base) ⟶ B').left :=
    IsPullback.of_hasPullback _ _
  have h_mark₀ : ∀ i : Fin n, ((markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over Base) ⟶ B')).obj x).of.obj.curve.marking i ≫
      pullback.fst x.of.obj.curve.toBase R.hom =
      (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over Base) ⟶ B').left ≫
        x.of.obj.curve.marking i := fun i =>
    PointedPrestableFamily.pullback_marking_fst x.of.obj.curve R.hom i
  have h_f₀ : pullback.fst x.of.obj.curve.toBase R.hom ≫ (x.of.obj.map ≫ pullback.fst _ _) =
      (((markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over Base) ⟶ B')).obj x).of.obj.map ≫ pullback.fst _ _) :=
    (markedMapPull_map_fst Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over Base) ⟶ B') x).symm
  let line0 : (Scheme.Modules.pullback (pullback.fst x.of.obj.curve.toBase R.hom)).obj A.obj ≅
      (pol.sheaf (Over.mk (R.hom ≫ B'.hom)) ((markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over Base) ⟶ B')).obj x)).obj :=
    (Scheme.Modules.pullback (pullback.fst x.of.obj.curve.toBase R.hom)).mapIso η ≪≫
      (ObjectProperty.ι _).mapIso (pol.pullbackIso
        (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over Base) ⟶ B') ((markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over Base) ⟶ B')).obj x) x
        (pullback.fst x.of.obj.curve.toBase R.hom) h_pb₀ h_mark₀ h_f₀)
  let frameU : SheafOfModules.free (R := R.left.ringCatSheaf)
      (ULift.{0} (Fin (3 * d + n - 1))) ≅
      (Scheme.Modules.pushforward ((markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over Base) ⟶ B')).obj x).of.obj.curve.toBase).obj
        (pol.sheaf (Over.mk (R.hom ≫ B'.hom)) ((markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over Base) ⟶ B')).obj x)).obj :=
    reindexedFrame (pullback.snd x.of.obj.curve.toBase R.hom) e1 frame0 line0
  have hy : ∀ k, (Scheme.Modules.Hom.app (X := R.left) frameU.hom ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := R.left.sheaf)
          (ULift.{0} (Fin (3 * d + n - 1))) (op ⊤) k) =
      (Scheme.Modules.Hom.app line0.hom ⊤)
        (Scheme.Modules.Hom.app (X := pullback x.of.obj.curve.toBase R.hom)
          (rep.homEquiv (𝟙 R)).hom ⊤
          ((pullback.fst x.of.obj.curve.toBase R.hom).pullbackSectionsLE
            ((InvertibleSheaf.pullback p).obj O).obj ⊤ ⊤ (Scheme.Hom.preimage_top _).ge
            (p.pullbackSectionsLE O.obj ⊤ ⊤ p.preimage_top.ge (xs (e1 k))))) := fun k =>
    (reindexedFrame_app_freeBasis (pullback.snd x.of.obj.curve.toBase R.hom) e1 frame0 line0 k).trans
      (congrArg (fun z => Scheme.Modules.Hom.app line0.hom ⊤ z) (hframe0 (e1 k)))
  have hcover' : ⨆ k, O.obj.nonvanishingLocus (xs (e1 k)) = ⊤ :=
    (e1.iSup_comp (g := fun k => O.obj.nonvanishingLocus (xs k))).trans hcover
  obtain ⟨fine, hfine⟩ := exists_fineModuliData_of_key pol hsheaf (Over.mk (R.hom ≫ B'.hom)) hft hqc
    ((markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over Base) ⟶ B')).obj x) (markedMapPull_isStableMap Y.hom n
      (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over Base) ⟶ B') x hxst)
    (markedMapPull_degree Y.hom n H (d : ℤ)
      (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over Base) ⟶ B') x hxdeg) frameU
    (fun S v v_stable v_deg frame_v => by
      obtain ⟨a₁, ha₁, t, jP, θ, ht, hσ, hf, hjP, hθ⟩ := hpoint S v v_stable v_deg frame_v
      obtain ⟨a, m, k₁, k₂, k₃, hk⟩ := universal_key_exists pol x p O
        (rep.homEquiv (𝟙 R)) η h_pb₀ h_mark₀ h_f₀ (fun k => xs (e1 k)) _ hy rep rfl
        v a₁ ha₁ t ht hσ hf jP hjP θ
      exact ⟨a, m, k₁, k₂, k₃, fun k => (hk k).trans (hθ k)⟩)
    (fun S v sk => universal_key_unique pol x p O (rep.homEquiv (𝟙 R)) η h_pb₀ h_mark₀ h_f₀
      (fun k => xs (e1 k)) _ hy rep rfl hcover' hp v sk
      (fun g₁ g₂ hb θ₁ θ₂ h₁ h₂ => hcoord (pol.sheaf S v) (fun k => sk (e1.symm k)) g₁ g₂ hb θ₁ θ₂
        (fun k => by
          have h := h₁ (e1.symm k)
          rwa [Equiv.apply_symm_apply] at h)
        (fun k => by
          have h := h₂ (e1.symm k)
          rwa [Equiv.apply_symm_apply] at h))
      (hcut S v))
  refine ⟨fine, hfine (fun P' u' fr => ∃ (b : P' ⟶ B') (a : Over.mk b.left ≅ R),
      ∃ (c : u'.of.obj.curve.total ≅ pullback x.of.obj.curve.toBase (Over.mk b.left).hom)
        (_ : c.hom ≫ pullback.snd x.of.obj.curve.toBase (Over.mk b.left).hom = u'.of.obj.curve.toBase),
        (∀ i, u'.of.obj.curve.marking i ≫ c.hom ≫ pullback.fst x.of.obj.curve.toBase (Over.mk b.left).hom =
          b.left ≫ x.of.obj.curve.marking i) ∧
        c.hom ≫ pullback.fst x.of.obj.curve.toBase (Over.mk b.left).hom ≫ (x.of.obj.map ≫ pullback.fst _ _) =
          u'.of.obj.map ≫ pullback.fst Y.hom P'.hom ∧
        ∃ line : (Scheme.Modules.pullback c.hom).obj
            ((Scheme.Modules.pullback (pullback.fst x.of.obj.curve.toBase (Over.mk b.left).hom)).obj A.obj) ≅
              (pol.sheaf P' u').obj,
          ∀ k : Fin (3 * d + n - 1),
            (line.hom.app ⊤) (c.hom.pullbackSectionsLE _ ⊤ ⊤ le_rfl
              ((Scheme.Modules.Hom.app (X := pullback x.of.obj.curve.toBase (Over.mk b.left).hom)
                  (rep.homEquiv a.hom).hom ⊤)
                ((pullback.fst x.of.obj.curve.toBase (Over.mk b.left).hom).pullbackSectionsLE
                  ((InvertibleSheaf.pullback p).obj O).obj ⊤ ⊤ le_rfl
                  (p.pullbackSectionsLE O.obj ⊤ ⊤ le_rfl (xs (e1 (ULift.up k))))))) =
              (Scheme.Modules.Hom.app (X := P'.left) fr.hom ⊤)
                (TauCeti.SheafOfModules.freeBasis (R := P'.left.sheaf)
                  (ULift.{0} (Fin (3 * d + n - 1))) (op ⊤) (ULift.up k))) ?_⟩
  refine ⟨Over.homMk R.hom rfl, Iso.refl R, Iso.refl _, Category.id_comp _, fun i => ?_, ?_, ?_⟩
  · exact (congrArg (((markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over Base) ⟶ B')).obj x).of.obj.curve.marking i ≫ ·) (Category.id_comp _)).trans (h_mark₀ i)
  · exact (Category.id_comp _).trans h_f₀
  · refine ⟨(Scheme.Modules.pullbackId _).app _ ≪≫ line0, fun k => ?_⟩
    refine Eq.trans ?_ (hy (ULift.up k)).symm
    exact congrArg (fun z => Scheme.Modules.Hom.app line0.hom ⊤ z)
      (pullbackId_app_pullbackSectionsLE _ _)

end HodgeAtoms.HilbertGraph
