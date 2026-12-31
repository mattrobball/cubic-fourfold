module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.free_hom_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_rigid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.marked_map_pull_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.polarization_sections

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- The frame condition for an isomorphism with a marked map is the equality of the pulled back
basis sections with the given ones. -/
private theorem frame_iff_sections {C C' S : Scheme.{0}} {π' : C' ⟶ S} {π : C ⟶ S}
    (c : C ⟶ C') (hb : c ≫ π' = π) {A' : C'.Modules} {A : C.Modules}
    (θ : (Scheme.Modules.pullback c).obj A' ⟶ A) {I : Type} [Finite I]
    (φ' : SheafOfModules.free (R := S.ringCatSheaf) I ⟶ (Scheme.Modules.pushforward π').obj A')
    (φ : SheafOfModules.free (R := S.ringCatSheaf) I ⟶ (Scheme.Modules.pushforward π).obj A) :
    φ' ≫ (Scheme.Modules.pushforward π').map
        ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app A' ≫
          (Scheme.Modules.pushforward c).map θ) ≫
      (Scheme.Modules.pushforwardComp c π').hom.app A ≫
      (Scheme.Modules.pushforwardCongr hb).hom.app A = φ ↔
    ∀ i, (Scheme.Modules.Hom.app (X := C) θ ⊤) (c.pullbackSectionsLE A' ⊤ ⊤ c.preimage_top.ge
        ((Scheme.Modules.Hom.app (X := S) φ' ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := S.sheaf) I (op ⊤) i))) =
      (Scheme.Modules.Hom.app (X := S) φ ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := S.sheaf) I (op ⊤) i) := by
  have key : ∀ i, (Scheme.Modules.Hom.app (X := S) (φ' ≫ (Scheme.Modules.pushforward π').map
        ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app A' ≫
          (Scheme.Modules.pushforward c).map θ) ≫
      (Scheme.Modules.pushforwardComp c π').hom.app A ≫
      (Scheme.Modules.pushforwardCongr hb).hom.app A) ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := S.sheaf) I (op ⊤) i) =
      (Scheme.Modules.Hom.app (X := C) θ ⊤) (c.pullbackSectionsLE A' ⊤ ⊤ c.preimage_top.ge
        ((Scheme.Modules.Hom.app (X := S) φ' ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := S.sheaf) I (op ⊤) i))) := fun i =>
    frameAction_app c hb θ ⊤ ((Scheme.Modules.Hom.app (X := S) φ' ⊤)
      (TauCeti.SheafOfModules.freeBasis (R := S.sheaf) I (op ⊤) i)) c.preimage_top.ge
  constructor
  · intro h i
    rw [← h]
    exact (key i).symm
  · intro h
    exact freeHom_ext_basis _ _ fun i => (key i).trans (h i)

variable (Y : Over Base) (H : InvertibleSheaf Y.left)
  (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
    letI : (pullback Y.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.hom s⟩
    IsVeryAmple K (pullback Y.hom s) ((InvertibleSheaf.pullback (pullback.fst Y.hom s)).obj H))
  (n d : ℕ) (hd : 3 ≤ 3 * d + n) (pol : StableMapPolarizationData Y H hH n d hd)

/-- A framed stable map is a pullback of the framed family `u` along exactly one point, with a unique
isomorphism, once this holds for cartesian maps of curves matching the basis sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.bijection_of_key"]
theorem universal_bijection_of_key
    (hsheaf : ∀ (T : Over Base) (v : MarkedMapObject Y.hom T.hom n),
      pol.sheaf T v = stableMapPolarization v.of.obj.curve
        (v.of.obj.map ≫ pullback.fst Y.hom T.hom) H)
    {I : Type} [Finite I] (P : Over Base) (u : MarkedMapObject Y.hom P.hom n)
    (y : I → Γ((pol.sheaf P u).obj, ⊤))
    (S : Over Base) (v : MarkedMapObject Y.hom S.hom n)
    (v_stable : PrestableMap.IsStableMap v.of.obj)
    (v_deg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let C_s := pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨pullback.snd v.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ pullback.fst _ _))).obj H) = (d : ℤ))
    (frame_v : SheafOfModules.free (R := S.left.ringCatSheaf) I ≅
      (Scheme.Modules.pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj)
    (frame : ∀ a : S ⟶ P, SheafOfModules.free (R := S.left.ringCatSheaf) I ≅
      (Scheme.Modules.pushforward ((markedMapPull Y.hom n a).obj u).of.obj.curve.toBase).obj
        (pol.sheaf S ((markedMapPull Y.hom n a).obj u)).obj)
    (hframe : ∀ (a : S ⟶ P)
      (h_pb : IsPullback (pullback.fst u.of.obj.curve.toBase a.left)
        ((markedMapPull Y.hom n a).obj u).of.obj.curve.toBase u.of.obj.curve.toBase a.left)
      (h_mark : ∀ i : Fin n, ((markedMapPull Y.hom n a).obj u).of.obj.curve.marking i ≫
        pullback.fst u.of.obj.curve.toBase a.left = a.left ≫ u.of.obj.curve.marking i)
      (h_f : pullback.fst u.of.obj.curve.toBase a.left ≫ (u.of.obj.map ≫ pullback.fst _ _) =
        (((markedMapPull Y.hom n a).obj u).of.obj.map ≫ pullback.fst _ _)) (i : I),
      (Scheme.Modules.Hom.app (X := S.left) (frame a).hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := S.left.sheaf) I (op ⊤) i) =
        (Scheme.Modules.Hom.app (pol.pullbackIso a ((markedMapPull Y.hom n a).obj u) u
          (pullback.fst u.of.obj.curve.toBase a.left) h_pb h_mark h_f).hom.hom ⊤)
          ((pullback.fst u.of.obj.curve.toBase a.left).pullbackSectionsLE (pol.sheaf P u).obj ⊤ ⊤
            (Scheme.Hom.preimage_top _).ge (y i)))
    (key_exists : ∃ (a : S ⟶ P) (m : v.of.obj.curve.total ⟶ u.of.obj.curve.total)
      (h_pb : IsPullback m v.of.obj.curve.toBase u.of.obj.curve.toBase a.left)
      (h_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ m = a.left ≫ u.of.obj.curve.marking i)
      (h_f : m ≫ (u.of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _)),
      ∀ i, (Scheme.Modules.Hom.app (pol.pullbackIso a v u m h_pb h_mark h_f).hom.hom ⊤)
          (m.pullbackSectionsLE (pol.sheaf P u).obj ⊤ ⊤ m.preimage_top.ge (y i)) =
        (Scheme.Modules.Hom.app (X := S.left) frame_v.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := S.left.sheaf) I (op ⊤) i))
    (key_unique : ∀ (a a' : S ⟶ P) (m m' : v.of.obj.curve.total ⟶ u.of.obj.curve.total)
      (h_pb : IsPullback m v.of.obj.curve.toBase u.of.obj.curve.toBase a.left)
      (h_pb' : IsPullback m' v.of.obj.curve.toBase u.of.obj.curve.toBase a'.left)
      (h_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ m = a.left ≫ u.of.obj.curve.marking i)
      (h_mark' : ∀ i : Fin n, v.of.obj.curve.marking i ≫ m' = a'.left ≫ u.of.obj.curve.marking i)
      (h_f : m ≫ (u.of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _))
      (h_f' : m' ≫ (u.of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _)),
      (∀ i, (Scheme.Modules.Hom.app (pol.pullbackIso a v u m h_pb h_mark h_f).hom.hom ⊤)
          (m.pullbackSectionsLE (pol.sheaf P u).obj ⊤ ⊤ m.preimage_top.ge (y i)) =
        (Scheme.Modules.Hom.app (X := S.left) frame_v.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := S.left.sheaf) I (op ⊤) i)) →
      (∀ i, (Scheme.Modules.Hom.app (pol.pullbackIso a' v u m' h_pb' h_mark' h_f').hom.hom ⊤)
          (m'.pullbackSectionsLE (pol.sheaf P u).obj ⊤ ⊤ m'.preimage_top.ge (y i)) =
        (Scheme.Modules.Hom.app (X := S.left) frame_v.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := S.left.sheaf) I (op ⊤) i)) → a = a') :
    let pb := fun a : S ⟶ P => (markedMapPull Y.hom n a).obj u
    (∃! a : S ⟶ P,
      Nonempty { iso : pb a ≅ v //
        ∃ (c : v.of.obj.curve.total ⟶ (pb a).of.obj.curve.total)
          (_ : c = iso.inv.iso.hom.hom.curve.hom)
          (h_pb : IsPullback c v.of.obj.curve.toBase (pb a).of.obj.curve.toBase
            (CommaMorphism.left (𝟙 S)))
          (h_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ c =
            CommaMorphism.left (𝟙 S) ≫ (pb a).of.obj.curve.marking i)
          (hc_f : c ≫ ((pb a).of.obj.map ≫ pullback.fst _ _) =
            (v.of.obj.map ≫ pullback.fst _ _))
          (hc_base : c ≫ (pb a).of.obj.curve.toBase = v.of.obj.curve.toBase),
          (frame a).hom ≫
            (Scheme.Modules.pushforward (pb a).of.obj.curve.toBase).map
              ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app
                (pol.sheaf S (pb a)).obj ≫
                (Scheme.Modules.pushforward c).map
                  (pol.pullbackIso (𝟙 S) v (pb a) c h_pb h_mark hc_f).hom.hom) ≫
            (Scheme.Modules.pushforwardComp c (pb a).of.obj.curve.toBase).hom.app
              (pol.sheaf S v).obj ≫
            (Scheme.Modules.pushforwardCongr hc_base).hom.app (pol.sheaf S v).obj =
          frame_v.hom }) ∧
    (∀ a : S ⟶ P,
      Subsingleton { iso : pb a ≅ v //
        ∃ (c : v.of.obj.curve.total ⟶ (pb a).of.obj.curve.total)
          (_ : c = iso.inv.iso.hom.hom.curve.hom)
          (h_pb : IsPullback c v.of.obj.curve.toBase (pb a).of.obj.curve.toBase
            (CommaMorphism.left (𝟙 S)))
          (h_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ c =
            CommaMorphism.left (𝟙 S) ≫ (pb a).of.obj.curve.marking i)
          (hc_f : c ≫ ((pb a).of.obj.map ≫ pullback.fst _ _) =
            (v.of.obj.map ≫ pullback.fst _ _))
          (hc_base : c ≫ (pb a).of.obj.curve.toBase = v.of.obj.curve.toBase),
          (frame a).hom ≫
            (Scheme.Modules.pushforward (pb a).of.obj.curve.toBase).map
              ((Scheme.Modules.pullbackPushforwardAdjunction c).unit.app
                (pol.sheaf S (pb a)).obj ≫
                (Scheme.Modules.pushforward c).map
                  (pol.pullbackIso (𝟙 S) v (pb a) c h_pb h_mark hc_f).hom.hom) ≫
            (Scheme.Modules.pushforwardComp c (pb a).of.obj.curve.toBase).hom.app
              (pol.sheaf S v).obj ≫
            (Scheme.Modules.pushforwardCongr hc_base).hom.app (pol.sheaf S v).obj =
          frame_v.hom }) := by
  intro pb
  -- the projection of the pulled back curve and its compatibilities
  have k_pb : ∀ a : S ⟶ P, IsPullback (pullback.fst u.of.obj.curve.toBase a.left)
      (pb a).of.obj.curve.toBase u.of.obj.curve.toBase a.left := fun a =>
    IsPullback.of_hasPullback _ _
  have k_mark : ∀ (a : S ⟶ P) (i : Fin n), (pb a).of.obj.curve.marking i ≫
      pullback.fst u.of.obj.curve.toBase a.left = a.left ≫ u.of.obj.curve.marking i := fun a i =>
    PointedPrestableFamily.pullback_marking_fst u.of.obj.curve a.left i
  have k_f : ∀ a : S ⟶ P, pullback.fst u.of.obj.curve.toBase a.left ≫
      (u.of.obj.map ≫ pullback.fst _ _) = ((pb a).of.obj.map ≫ pullback.fst _ _) := fun a =>
    (markedMapPull_map_fst Y.hom n a u).symm
  have hid : ∀ a : S ⟶ P, 𝟙 S ≫ a = a := fun a => Category.id_comp a
  -- the sections of the frame condition
  have hsec : ∀ (a : S ⟶ P) (c : v.of.obj.curve.total ⟶ (pb a).of.obj.curve.total)
      (h_pb : IsPullback c v.of.obj.curve.toBase (pb a).of.obj.curve.toBase
        (CommaMorphism.left (𝟙 S)))
      (h_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ c =
        CommaMorphism.left (𝟙 S) ≫ (pb a).of.obj.curve.marking i)
      (hc_f : c ≫ ((pb a).of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _))
      (m : v.of.obj.curve.total ⟶ u.of.obj.curve.total)
      (hm : c ≫ pullback.fst u.of.obj.curve.toBase a.left = m)
      (m_pb : IsPullback m v.of.obj.curve.toBase u.of.obj.curve.toBase a.left)
      (m_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ m = a.left ≫ u.of.obj.curve.marking i)
      (m_f : m ≫ (u.of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _)) (i : I),
      (Scheme.Modules.Hom.app (pol.pullbackIso (𝟙 S) v (pb a) c h_pb h_mark hc_f).hom.hom ⊤)
        (c.pullbackSectionsLE (pol.sheaf S (pb a)).obj ⊤ ⊤ c.preimage_top.ge
          ((Scheme.Modules.Hom.app (X := S.left) (frame a).hom ⊤)
            (TauCeti.SheafOfModules.freeBasis (R := S.left.sheaf) I (op ⊤) i))) =
      (Scheme.Modules.Hom.app (pol.pullbackIso a v u m m_pb m_mark m_f).hom.hom ⊤)
        (m.pullbackSectionsLE (pol.sheaf P u).obj ⊤ ⊤ m.preimage_top.ge (y i)) := by
    intro a c h_pb h_mark hc_f m hm m_pb m_mark m_f i
    have h1 := hframe a (k_pb a) (k_mark a) (k_f a) i
    have h2 := polarization_pullbackIso_app_pulled pol (𝟙 S) a a (hid a) v (pb a) u c
      (pullback.fst u.of.obj.curve.toBase a.left) m hm h_pb h_mark hc_f (k_pb a) (k_mark a)
      (k_f a) m_pb m_mark m_f (y i)
    exact (congrArg (fun z =>
      (Scheme.Modules.Hom.app (pol.pullbackIso (𝟙 S) v (pb a) c h_pb h_mark hc_f).hom.hom ⊤)
        (c.pullbackSectionsLE (pol.sheaf S (pb a)).obj ⊤ ⊤ c.preimage_top.ge z)) h1).trans h2
  -- a point with an isomorphism matching the frames gives a map of curves matching the sections
  have hto : ∀ (a : S ⟶ P) (c : v.of.obj.curve.total ⟶ (pb a).of.obj.curve.total)
      (h_pb : IsPullback c v.of.obj.curve.toBase (pb a).of.obj.curve.toBase
        (CommaMorphism.left (𝟙 S)))
      (h_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ c =
        CommaMorphism.left (𝟙 S) ≫ (pb a).of.obj.curve.marking i)
      (hc_f : c ≫ ((pb a).of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _)),
      ∃ (m : v.of.obj.curve.total ⟶ u.of.obj.curve.total)
        (_ : c ≫ pullback.fst u.of.obj.curve.toBase a.left = m)
        (_ : IsPullback m v.of.obj.curve.toBase u.of.obj.curve.toBase a.left)
        (_ : ∀ i : Fin n, v.of.obj.curve.marking i ≫ m = a.left ≫ u.of.obj.curve.marking i),
        m ≫ (u.of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _) := by
    intro a c h_pb h_mark hc_f
    have hl : (CommaMorphism.left (𝟙 S)) ≫ a.left = a.left := Category.id_comp a.left
    refine ⟨_, rfl, ?_, fun i => ?_, ?_⟩
    · have h1 := h_pb.paste_horiz (k_pb a)
      rwa [hl] at h1
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ pullback.fst u.of.obj.curve.toBase a.left) (h_mark i)).trans
          ((Category.assoc _ _ _).trans ((congrArg (CommaMorphism.left (𝟙 S) ≫ ·) (k_mark a i)).trans
            ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ u.of.obj.curve.marking i) hl)))))
    · exact (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (k_f a)).trans hc_f)
  refine ⟨?_, fun a => ⟨?_⟩⟩
  · obtain ⟨a, m, m_pb, m_mark, m_f, hm⟩ := key_exists
    refine ⟨a, ?_, ?_⟩
    · obtain ⟨e, he₁, he₂⟩ := exists_markedMapPull_iso Y.hom n a u v m m_pb m_mark m_f
      have hi : IsIso e.inv.iso.hom.hom.curve.hom := inferInstance
      have hbase : e.inv.iso.hom.hom.curve.hom ≫ (pb a).of.obj.curve.toBase =
        v.of.obj.curve.toBase := he₂
      have c_pb : IsPullback e.inv.iso.hom.hom.curve.hom v.of.obj.curve.toBase
          (pb a).of.obj.curve.toBase (CommaMorphism.left (𝟙 S)) :=
        IsPullback.of_horiz_isIso ⟨hbase.trans (Category.comp_id _).symm⟩
      have c_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ e.inv.iso.hom.hom.curve.hom =
          CommaMorphism.left (𝟙 S) ≫ (pb a).of.obj.curve.marking i := fun i =>
        (e.inv.iso.hom.hom.curve.marking_comp_hom i).trans (Category.id_comp _).symm
      have c_f : e.inv.iso.hom.hom.curve.hom ≫ ((pb a).of.obj.map ≫ pullback.fst _ _) =
          (v.of.obj.map ≫ pullback.fst _ _) := by
        rw [← Category.assoc]
        exact congrArg (· ≫ pullback.fst Y.hom S.hom) e.inv.iso.hom.hom.hom_comp_map
      refine ⟨⟨e, _, rfl, c_pb, c_mark, c_f, hbase, ?_⟩⟩
      refine (frame_iff_sections _ hbase _ _ _).mpr fun i => ?_
      exact (hsec a _ c_pb c_mark c_f m he₁ m_pb m_mark m_f i).trans (hm i)
    · rintro a' ⟨⟨e, c, -, c_pb, c_mark, c_f, hbase, hfr⟩⟩
      obtain ⟨m', hm', m_pb', m_mark', m_f'⟩ := hto a' c c_pb c_mark c_f
      refine key_unique a' a m' m m_pb' m_pb m_mark' m_mark m_f' m_f (fun i => ?_) hm
      exact (hsec a' c c_pb c_mark c_f m' hm' m_pb' m_mark' m_f' i).symm.trans
        ((frame_iff_sections c hbase _ _ _).mp hfr i)
  · rintro ⟨e₁, c₁, hc₁, p₁, k₁, f₁, b₁, h₁⟩ ⟨e₂, c₂, hc₂, p₂, k₂, f₂, b₂, h₂⟩
    refine Subtype.ext ?_
    exact eq_of_frame_compat Y H hH n d hd S v v_stable v_deg (pol.sheaf S v) (hsheaf S v) frame_v
      (pb a) (pol.sheaf S (pb a)).obj (frame a).hom e₁ e₂ c₁ c₂ hc₁ hc₂ b₁ b₂
      ((ObjectProperty.ι _).mapIso (pol.pullbackIso (𝟙 S) v (pb a) c₁ p₁ k₁ f₁))
      ((ObjectProperty.ι _).mapIso (pol.pullbackIso (𝟙 S) v (pb a) c₂ p₂ k₂ f₂)) h₁ h₂

end HodgeAtoms.HilbertGraph
