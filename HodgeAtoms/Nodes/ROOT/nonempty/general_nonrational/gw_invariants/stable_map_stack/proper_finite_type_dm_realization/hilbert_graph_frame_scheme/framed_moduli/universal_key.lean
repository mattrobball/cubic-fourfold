module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf1
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.line_iso_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.section_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

namespace HodgeAtoms.HilbertGraph

/-- The comparison `f^* g^* M ⟶ k^* M` for `f ≫ g = k` on global sections. -/
local notation3 "cmp(" f ", " g ", " h ", " M ")" => fun z =>
  Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr h).hom.app M) ⊤
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp f g).hom.app M) ⊤ z)

variable {B Q : Scheme.{0}} {Y : Over B} {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B),
    letI : (pullback Y.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.hom s⟩
    IsVeryAmple K (pullback Y.hom s) ((InvertibleSheaf.pullback (pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd)
  {B' : Over B} (x : MarkedMapObject Y.hom B'.hom n) (p : x.of.obj.curve.total ⟶ Q)
  (O : InvertibleSheaf Q) {A : InvertibleSheaf x.of.obj.curve.total} {R : Over B'.left}
  (ψ : (Scheme.Modules.pullback (pullback.fst x.of.obj.curve.toBase R.hom)).obj
      ((InvertibleSheaf.pullback p).obj O).obj ≅
    (Scheme.Modules.pullback (pullback.fst x.of.obj.curve.toBase R.hom)).obj A.obj)
  (η : A.obj ≅ (pol.sheaf B' x).obj)


variable
  (h_pb₀ : IsPullback ((pullback.fst x.of.obj.curve.toBase R.hom)) ((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.curve.toBase x.of.obj.curve.toBase ((Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')).left)
  (h_mark₀ : ∀ i : Fin n, ((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.curve.marking i ≫ (pullback.fst x.of.obj.curve.toBase R.hom) =
    ((Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')).left ≫ x.of.obj.curve.marking i)
  (h_f₀ : (pullback.fst x.of.obj.curve.toBase R.hom) ≫ (x.of.obj.map ≫ pullback.fst _ _) = (((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.map ≫ pullback.fst _ _))
  {J : Type} (xs : J → Γ(O.obj, ⊤)) (y : J → Γ((pol.sheaf (Over.mk (R.hom ≫ B'.hom) : Over B) (Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).obj, ⊤))
  (hy : ∀ k, y k = Scheme.Modules.Hom.app ((Scheme.Modules.pullback (pullback.fst x.of.obj.curve.toBase R.hom)).mapIso η ≪≫
      (ObjectProperty.ι _).mapIso (pol.pullbackIso (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B') (Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x) x (pullback.fst x.of.obj.curve.toBase R.hom) h_pb₀ h_mark₀ h_f₀)).hom ⊤
    (Scheme.Modules.Hom.app ψ.hom ⊤
      (((pullback.fst x.of.obj.curve.toBase R.hom)).pullbackSectionsLE ((InvertibleSheaf.pullback p).obj O).obj ⊤ ⊤
        (Scheme.Hom.preimage_top _).ge
          (p.pullbackSectionsLE O.obj ⊤ ⊤ p.preimage_top.ge (xs k)))))

include hy

/-- The pulled back sections of the universal frame are the images of the universal isomorphism. -/
private theorem universal_sections {T : Over B} (v : MarkedMapObject Y.hom T.hom n)
    (a : T ⟶ (Over.mk (R.hom ≫ B'.hom) : Over B)) (c : T ⟶ B') (hc : a ≫ (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B') = c)
    (m : v.of.obj.curve.total ⟶ ((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.curve.total)
    (t : v.of.obj.curve.total ⟶ x.of.obj.curve.total) (hm : m ≫ (pullback.fst x.of.obj.curve.toBase R.hom) = t)
    (h_pb : IsPullback m v.of.obj.curve.toBase ((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.curve.toBase a.left)
    (h_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ m = a.left ≫ ((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.curve.marking i)
    (h_f : m ≫ (((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _))
    (t_pb : IsPullback t v.of.obj.curve.toBase x.of.obj.curve.toBase c.left)
    (t_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ t = c.left ≫ x.of.obj.curve.marking i)
    (t_f : t ≫ (x.of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _)) (k : J) :
    (Scheme.Modules.Hom.app (pol.pullbackIso a v (Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x) m h_pb h_mark h_f).hom.hom ⊤)
        (m.pullbackSectionsLE (pol.sheaf (Over.mk (R.hom ≫ B'.hom) : Over B) (Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).obj ⊤ ⊤ m.preimage_top.ge (y k)) =
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullback t).mapIso η ≪≫
        (ObjectProperty.ι _).mapIso (pol.pullbackIso c v x t t_pb t_mark t_f)).hom ⊤)
        (cmp(m, (pullback.fst x.of.obj.curve.toBase R.hom), hm, A.obj) (m.pullbackSectionsLE _ ⊤ ⊤ m.preimage_top.ge
          (Scheme.Modules.Hom.app ψ.hom ⊤
            (((pullback.fst x.of.obj.curve.toBase R.hom)).pullbackSectionsLE ((InvertibleSheaf.pullback p).obj O).obj ⊤ ⊤
              (Scheme.Hom.preimage_top _).ge
                (p.pullbackSectionsLE O.obj ⊤ ⊤ p.preimage_top.ge (xs k)))))) := by
  rw [hy k]
  exact polarization_section_formula pol a (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B') c hc v (Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x) x m (pullback.fst x.of.obj.curve.toBase R.hom) t hm h_pb h_mark h_f h_pb₀ h_mark₀
    h_f₀ t_pb t_mark t_f η _

/-- A marked map cartesian over `x`, whose polarization is identified with the pullback of the line
bundle of the frame space, is the pullback of the universal framed family along a point, and the
identification carries the pulled back frame sections to the pulled back coordinates. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.universal_key_exists"]
theorem universal_key_exists
    (rep : (relativeLineIsomorphismFunctor x.of.obj.curve.total B'.left x.of.obj.curve.toBase
      ((InvertibleSheaf.pullback p).obj O) A).RepresentableBy R) (hψ : ψ = rep.homEquiv (𝟙 R))
    {T : Over B} (v : MarkedMapObject Y.hom T.hom n) (a₁ : T.left ⟶ B'.left)
    (ha₁ : a₁ ≫ B'.hom = T.hom) (t : v.of.obj.curve.total ⟶ x.of.obj.curve.total)
    (ht : IsPullback t v.of.obj.curve.toBase x.of.obj.curve.toBase a₁)
    (hσ : ∀ i : Fin n, v.of.obj.curve.marking i ≫ t = a₁ ≫ x.of.obj.curve.marking i)
    (hf : t ≫ (x.of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _))
    (jP : v.of.obj.curve.total ⟶ Q) (hjP : t ≫ p = jP)
    (θ : (Scheme.Modules.pullback jP).obj O.obj ≅ (pol.sheaf T v).obj) :
    ∃ (a : T ⟶ (Over.mk (R.hom ≫ B'.hom) : Over B)) (m : v.of.obj.curve.total ⟶ ((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.curve.total)
      (h_pb : IsPullback m v.of.obj.curve.toBase ((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.curve.toBase a.left)
      (h_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ m =
        a.left ≫ ((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.curve.marking i)
      (h_f : m ≫ (((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _)),
      ∀ k, (Scheme.Modules.Hom.app (pol.pullbackIso a v (Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x) m h_pb h_mark h_f).hom.hom ⊤)
          (m.pullbackSectionsLE (pol.sheaf (Over.mk (R.hom ≫ B'.hom) : Over B) (Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).obj ⊤ ⊤ m.preimage_top.ge (y k)) =
        Scheme.Modules.Hom.app θ.hom ⊤
          (jP.pullbackSectionsLE O.obj ⊤ ⊤ jP.preimage_top.ge (xs k)) := by
  let c : T ⟶ B' := Over.homMk a₁ ha₁
  let Λ : (Scheme.Modules.pullback t).obj A.obj ≅ (pol.sheaf T v).obj :=
    (Scheme.Modules.pullback t).mapIso η ≪≫
      (ObjectProperty.ι _).mapIso (pol.pullbackIso c v x t ht hσ hf)
  obtain ⟨g, hg, m, hm, hpb, hsec⟩ := exists_lineIso_sections_point p O ψ rep hψ
    v.of.obj.curve.toBase a₁ t ht jP hjP θ Λ
  let a : T ⟶ (Over.mk (R.hom ≫ B'.hom) : Over B) := Over.homMk g (by
    change g ≫ R.hom ≫ B'.hom = T.hom
    rw [← Category.assoc, hg, ha₁])
  have hac : a ≫ (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B') = c := Over.OverMorphism.ext hg
  have hmark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ m =
      a.left ≫ ((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.curve.marking i := by
    intro i
    set U₀ : MarkedMapObject Y.hom ((Over.mk (R.hom ≫ B'.hom) : Over B).hom) n :=
      Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x with hU₀def
    refine h_pb₀.hom_ext ?_ ?_
    · calc (v.of.obj.curve.marking i ≫ m) ≫ (pullback.fst x.of.obj.curve.toBase R.hom)
          = v.of.obj.curve.marking i ≫ t := (Category.assoc _ _ _).trans (congrArg _ hm)
        _ = a₁ ≫ x.of.obj.curve.marking i := hσ i
        _ = a.left ≫ ((Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B').left ≫ x.of.obj.curve.marking i) := by
            rw [← Category.assoc]
            exact congrArg (· ≫ x.of.obj.curve.marking i) hg.symm
        _ = a.left ≫ (U₀.of.obj.curve.marking i ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) :=
            congrArg (a.left ≫ ·) (h_mark₀ i).symm
        _ = (a.left ≫ U₀.of.obj.curve.marking i) ≫ (pullback.fst x.of.obj.curve.toBase R.hom) :=
            (Category.assoc _ _ _).symm
    · have h1 : U₀.of.obj.curve.marking i ≫ U₀.of.obj.curve.toBase = 𝟙 _ :=
        U₀.of.obj.curve.marking_comp_toBase i
      have h2 := v.of.obj.curve.marking_comp_toBase i
      have h3 : m ≫ U₀.of.obj.curve.toBase = v.of.obj.curve.toBase ≫ a.left := hpb.w
      calc (v.of.obj.curve.marking i ≫ m) ≫ U₀.of.obj.curve.toBase
          = v.of.obj.curve.marking i ≫ (v.of.obj.curve.toBase ≫ a.left) :=
            (Category.assoc _ _ _).trans (congrArg _ h3)
        _ = (v.of.obj.curve.marking i ≫ v.of.obj.curve.toBase) ≫ a.left :=
            (Category.assoc _ _ _).symm
        _ = a.left := by rw [h2, Category.id_comp]
        _ = a.left ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = a.left ≫ (U₀.of.obj.curve.marking i ≫ U₀.of.obj.curve.toBase) :=
            congrArg (a.left ≫ ·) h1.symm
        _ = (a.left ≫ U₀.of.obj.curve.marking i) ≫ U₀.of.obj.curve.toBase :=
            (Category.assoc _ _ _).symm
  have hmf : m ≫ (((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _) := by
    set U₀ : MarkedMapObject Y.hom ((Over.mk (R.hom ≫ B'.hom) : Over B).hom) n :=
      Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x with hU₀def
    calc m ≫ (U₀.of.obj.map ≫ pullback.fst Y.hom ((Over.mk (R.hom ≫ B'.hom) : Over B).hom))
        = m ≫ ((pullback.fst x.of.obj.curve.toBase R.hom) ≫ (x.of.obj.map ≫ pullback.fst Y.hom B'.hom)) :=
          congrArg (m ≫ ·) h_f₀.symm
      _ = (m ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) ≫ (x.of.obj.map ≫ pullback.fst Y.hom B'.hom) :=
          (Category.assoc _ _ _).symm
      _ = t ≫ (x.of.obj.map ≫ pullback.fst Y.hom B'.hom) := congrArg (· ≫ _) hm
      _ = v.of.obj.map ≫ pullback.fst Y.hom T.hom := hf
  refine ⟨a, m, hpb, hmark, hmf, fun k => ?_⟩
  exact (universal_sections pol x p O ψ η h_pb₀ h_mark₀ h_f₀ xs y hy v a c hac m t hm hpb hmark hmf
    ht hσ hf k).trans (hsec (xs k))

/-- A point of the scheme of isomorphisms along which a framed marked map is the pullback of the
universal framed family is unique, when maps to the frame space are determined by the coordinate
sections and points of the space carrying `x` are determined by the maps of the curve. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.universal_key_unique"]
theorem universal_key_unique
    (rep : (relativeLineIsomorphismFunctor x.of.obj.curve.total B'.left x.of.obj.curve.toBase
      ((InvertibleSheaf.pullback p).obj O) A).RepresentableBy R) (hψ : ψ = rep.homEquiv (𝟙 R))
    (hxs : ⨆ k, O.obj.nonvanishingLocus (xs k) = ⊤) {qB : Q ⟶ B}
    (hp : p ≫ qB = x.of.obj.curve.toBase ≫ B'.hom)
    {T : Over B} (v : MarkedMapObject Y.hom T.hom n) (sk : J → Γ((pol.sheaf T v).obj, ⊤))
    (hcoord : ∀ (g₁ g₂ : v.of.obj.curve.total ⟶ Q) (_ : g₁ ≫ qB = g₂ ≫ qB)
      (θ₁ : (Scheme.Modules.pullback g₁).obj O.obj ≅ (pol.sheaf T v).obj)
      (θ₂ : (Scheme.Modules.pullback g₂).obj O.obj ≅ (pol.sheaf T v).obj)
      (_ : ∀ k, θ₁.hom.app ⊤ (g₁.pullbackSectionsLE O.obj ⊤ ⊤ g₁.preimage_top.ge (xs k)) = sk k)
      (_ : ∀ k, θ₂.hom.app ⊤ (g₂.pullbackSectionsLE O.obj ⊤ ⊤ g₂.preimage_top.ge (xs k)) = sk k),
      g₁ = g₂)
    (hcut : ∀ (a₁ a₂ : T.left ⟶ B'.left) (_ : a₁ ≫ B'.hom = a₂ ≫ B'.hom)
      (t₁ t₂ : v.of.obj.curve.total ⟶ x.of.obj.curve.total)
      (_ : IsPullback t₁ v.of.obj.curve.toBase x.of.obj.curve.toBase a₁)
      (_ : IsPullback t₂ v.of.obj.curve.toBase x.of.obj.curve.toBase a₂)
      (_ : ∀ i, v.of.obj.curve.marking i ≫ t₁ = a₁ ≫ x.of.obj.curve.marking i)
      (_ : ∀ i, v.of.obj.curve.marking i ≫ t₂ = a₂ ≫ x.of.obj.curve.marking i)
      (_ : t₁ ≫ p = t₂ ≫ p)
      (_ : t₁ ≫ (x.of.obj.map ≫ pullback.fst _ _) = t₂ ≫ (x.of.obj.map ≫ pullback.fst _ _)),
      a₁ = a₂ ∧ t₁ = t₂)
    (a a' : T ⟶ (Over.mk (R.hom ≫ B'.hom) : Over B)) (m m' : v.of.obj.curve.total ⟶ ((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.curve.total)
    (h_pb : IsPullback m v.of.obj.curve.toBase ((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.curve.toBase a.left)
    (h_pb' : IsPullback m' v.of.obj.curve.toBase ((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.curve.toBase a'.left)
    (h_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ m = a.left ≫ ((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.curve.marking i)
    (h_mark' : ∀ i : Fin n, v.of.obj.curve.marking i ≫ m' =
      a'.left ≫ ((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.curve.marking i)
    (h_f : m ≫ (((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _))
    (h_f' : m' ≫ (((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _))
    (h : ∀ k, (Scheme.Modules.Hom.app (pol.pullbackIso a v (Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x) m h_pb h_mark h_f).hom.hom ⊤)
      (m.pullbackSectionsLE (pol.sheaf (Over.mk (R.hom ≫ B'.hom) : Over B) (Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).obj ⊤ ⊤ m.preimage_top.ge (y k)) = sk k)
    (h' : ∀ k, (Scheme.Modules.Hom.app (pol.pullbackIso a' v (Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x) m' h_pb' h_mark' h_f').hom.hom ⊤)
      (m'.pullbackSectionsLE (pol.sheaf (Over.mk (R.hom ≫ B'.hom) : Over B) (Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).obj ⊤ ⊤ m'.preimage_top.ge (y k)) = sk k) :
    a = a' := by
  -- the composite with the projection to the curve of `x`
  have key : ∀ (a₀ : T ⟶ (Over.mk (R.hom ≫ B'.hom) : Over B)) (m₀ : v.of.obj.curve.total ⟶ ((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.curve.total)
      (_ : IsPullback m₀ v.of.obj.curve.toBase ((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.curve.toBase a₀.left)
      (_ : ∀ i : Fin n, v.of.obj.curve.marking i ≫ m₀ =
        a₀.left ≫ ((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.curve.marking i)
      (_ : m₀ ≫ (((Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x)).of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _)),
      IsPullback (m₀ ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) v.of.obj.curve.toBase x.of.obj.curve.toBase (a₀ ≫ (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')).left ∧
      (∀ i, v.of.obj.curve.marking i ≫ m₀ ≫ (pullback.fst x.of.obj.curve.toBase R.hom) =
        (a₀ ≫ (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')).left ≫ x.of.obj.curve.marking i) ∧
      (m₀ ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) ≫ (x.of.obj.map ≫ pullback.fst _ _) = (v.of.obj.map ≫ pullback.fst _ _) ∧
      ((m₀ ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) ≫ p) ≫ qB = v.of.obj.curve.toBase ≫ T.hom := by
    set U₀ : MarkedMapObject Y.hom ((Over.mk (R.hom ≫ B'.hom) : Over B).hom) n :=
      Functor.obj (markedMapPull Y.hom n (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) x with hU₀def
    intro a₀ m₀ k₁ k₂ k₃
    have e₁ : IsPullback (m₀ ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) v.of.obj.curve.toBase x.of.obj.curve.toBase
        (a₀ ≫ (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')).left := k₁.paste_horiz h_pb₀
    refine ⟨e₁, fun i => ?_, ?_, ?_⟩
    · calc v.of.obj.curve.marking i ≫ m₀ ≫ (pullback.fst x.of.obj.curve.toBase R.hom)
          = (v.of.obj.curve.marking i ≫ m₀) ≫ (pullback.fst x.of.obj.curve.toBase R.hom) :=
            (Category.assoc _ _ _).symm
        _ = (a₀.left ≫ U₀.of.obj.curve.marking i) ≫ (pullback.fst x.of.obj.curve.toBase R.hom) :=
            congrArg (· ≫ _) (k₂ i)
        _ = a₀.left ≫ (U₀.of.obj.curve.marking i ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) :=
            Category.assoc _ _ _
        _ = a₀.left ≫ ((Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B').left ≫ x.of.obj.curve.marking i) :=
            congrArg (a₀.left ≫ ·) (h_mark₀ i)
        _ = (a₀ ≫ (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')).left ≫ x.of.obj.curve.marking i :=
            (Category.assoc _ _ _).symm
    · calc (m₀ ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) ≫ (x.of.obj.map ≫ pullback.fst Y.hom B'.hom)
          = m₀ ≫ ((pullback.fst x.of.obj.curve.toBase R.hom) ≫ (x.of.obj.map ≫ pullback.fst Y.hom B'.hom)) :=
            Category.assoc _ _ _
        _ = m₀ ≫ (U₀.of.obj.map ≫ pullback.fst Y.hom ((Over.mk (R.hom ≫ B'.hom) : Over B).hom)) :=
            congrArg (m₀ ≫ ·) h_f₀
        _ = v.of.obj.map ≫ pullback.fst Y.hom T.hom := k₃
    · rw [Category.assoc, hp, ← Category.assoc, e₁.w, Category.assoc, Over.w (a₀ ≫ (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B'))]
  obtain ⟨t_pb, t_mark, t_f, t_b⟩ := key a m h_pb h_mark h_f
  obtain ⟨t_pb', t_mark', t_f', t_b'⟩ := key a' m' h_pb' h_mark' h_f'
  have hs := fun k => (universal_sections pol x p O ψ η h_pb₀ h_mark₀ h_f₀ xs y hy v a (a ≫ (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) rfl
    m (m ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) rfl h_pb h_mark h_f t_pb t_mark t_f k).symm.trans (h k)
  have hs' := fun k => (universal_sections pol x p O ψ η h_pb₀ h_mark₀ h_f₀ xs y hy v a' (a' ≫ (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B'))
    rfl m' (m' ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) rfl h_pb' h_mark' h_f' t_pb' t_mark' t_f' k).symm.trans (h' k)
  obtain ⟨θ, hθ⟩ := exists_iso_of_lineIso p O ψ (m ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) m rfl _ rfl
    ((Scheme.Modules.pullback (m ≫ (pullback.fst x.of.obj.curve.toBase R.hom))).mapIso η ≪≫ (ObjectProperty.ι _).mapIso
      (pol.pullbackIso (a ≫ (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) v x (m ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) t_pb t_mark t_f))
  obtain ⟨θ', hθ'⟩ := exists_iso_of_lineIso p O ψ (m' ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) m' rfl _ rfl
    ((Scheme.Modules.pullback (m' ≫ (pullback.fst x.of.obj.curve.toBase R.hom))).mapIso η ≪≫ (ObjectProperty.ι _).mapIso
      (pol.pullbackIso (a' ≫ (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) v x (m' ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) t_pb' t_mark' t_f'))
  have hpp : (m ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) ≫ p = (m' ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) ≫ p :=
    hcoord _ _ (t_b.trans t_b'.symm) θ θ' (fun k => (hθ (xs k)).trans (hs k))
      fun k => (hθ' (xs k)).trans (hs' k)
  obtain ⟨hl, htt⟩ := hcut _ _ ((Over.w (a ≫ (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B'))).trans (Over.w (a' ≫ (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B'))).symm) _ _ t_pb t_pb'
    t_mark t_mark' hpp (t_f.trans t_f'.symm)
  have hcc : a' ≫ (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B') = a ≫ (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B') := Over.OverMorphism.ext hl.symm
  have hs'' := fun k => (universal_sections pol x p O ψ η h_pb₀ h_mark₀ h_f₀ xs y hy v a' (a ≫ (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B'))
    hcc m' (m ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) htt.symm h_pb' h_mark' h_f' t_pb t_mark t_f k).symm.trans (h' k)
  refine Over.OverMorphism.ext ?_
  exact lineIso_sections_point_unique p O ψ rep hψ v.of.obj.curve.toBase (m ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) a.left a'.left hl
    m m' rfl htt.symm h_pb h_pb' xs hxs
    ((Scheme.Modules.pullback (m ≫ (pullback.fst x.of.obj.curve.toBase R.hom))).mapIso η ≪≫ (ObjectProperty.ι _).mapIso
      (pol.pullbackIso (a ≫ (Over.homMk R.hom rfl : (Over.mk (R.hom ≫ B'.hom) : Over B) ⟶ B')) v x (m ≫ (pullback.fst x.of.obj.curve.toBase R.hom)) t_pb t_mark t_f))
    fun k => (hs k).trans (hs'' k).symm

end HodgeAtoms.HilbertGraph
