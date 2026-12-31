module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.fine_moduli_scheme_of_framed_stable_maps_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1.data_leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_marked_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_marked
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_pullback_maps

public section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.Stack

variable {B : Scheme.{u}} {Y : Over B} {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B),
    letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
    HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
      ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} {pol : StableMapPolarizationData Y H hH n d hd}

/-- The curve map of an isomorphism of marked maps over `T`, composed with the maps in the fine
moduli data, is the transport of the polarized direct image. -/
@[blueprint "HodgeAtoms.Stack.frameComparison_eq_markedTransport"]
theorem frameComparison_eq_markedTransport {T : Over B} (w v : MarkedMapObject Y.hom T.hom n)
    (iso : w ≅ v) (c : v.of.obj.curve.total ⟶ w.of.obj.curve.total)
    (hc : c = iso.inv.iso.hom.hom.curve.hom)
    (h_pb : IsPullback c v.of.obj.curve.toBase w.of.obj.curve.toBase (𝟙 T : T ⟶ T).left)
    (h_mark : ∀ k, v.of.obj.curve.marking k ≫ c =
      (𝟙 T : T ⟶ T).left ≫ w.of.obj.curve.marking k)
    (hc_f : c ≫ (w.of.obj.map ≫ pullback.fst _ _) = v.of.obj.map ≫ pullback.fst _ _)
    (hc_base : c ≫ w.of.obj.curve.toBase = v.of.obj.curve.toBase) :
    (pushforward w.of.obj.curve.toBase).map
        ((pullbackPushforwardAdjunction c).unit.app (pol.sheaf T w).obj ≫
          (pushforward c).map (pol.pullbackIso (𝟙 T) v w c h_pb h_mark hc_f).hom.hom) ≫
      (pushforwardComp c w.of.obj.curve.toBase).hom.app (pol.sheaf T v).obj ≫
        (pushforwardCongr hc_base).hom.app (pol.sheaf T v).obj =
      (markedTransport pol T w v iso.hom).hom := by
  have hinv : iso.inv = Groupoid.inv iso.hom := by
    rw [Groupoid.inv_eq_inv]
    exact (IsIso.Iso.inv_hom iso).symm
  have hc' : c = iso.hom.iso.inv.hom.curve.hom := by
    rw [hc, hinv]
    rfl
  subst hc'
  exact (polBaseChange_over_id pol T v w _ h_pb h_mark hc_f hc_base).symm.trans
    (markedTransport_hom pol T w v iso.hom h_pb h_mark hc_f).symm

variable (D : FineModuliSchemeOfFramedStableMapsData Y H hH n d hd pol)

/-- A stable marked map of degree `d` with a frame has exactly one classifying morphism to the
fine moduli scheme, with a morphism of marked maps carrying the tautological frame to the given
one. -/
@[blueprint "HodgeAtoms.Stack.framedModuli_existsUnique"]
theorem framedModuli_existsUnique (T : Over B) (v : MarkedMapObject Y.hom T.hom n)
    (v_stable : PrestableMap.IsStableMap v.of.obj)
    (v_deg : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left),
      let C_s := Limits.pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := Limits.pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd v.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ pullback.fst _ _))).obj H) = (d : ℤ))
    (φ : SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{u} (Fin (3 * d + n - 1))) ≅
      (pushforward v.of.obj.curve.toBase).obj (pol.sheaf T v).obj) :
    ∃! a : T ⟶ D.P, ∃ g : D.pullbackObj T a ⟶ v,
      D.pullbackFrame T a ≪≫ markedTransport pol T _ v g = φ := by
  obtain ⟨⟨a, ⟨⟨iso, c, hc, h_pb, h_mark, hc_f, hc_base, heq⟩⟩, huniq⟩, -⟩ :=
    D.universal_bijection T v v_stable v_deg φ
  refine ⟨a, ⟨iso.hom, Iso.ext ?_⟩, ?_⟩
  · have h := frameComparison_eq_markedTransport (pol := pol) _ v iso c hc h_pb h_mark hc_f
      hc_base
    exact (congrArg (fun k => (D.pullbackFrame T a).hom ≫ k) h.symm).trans heq
  · rintro a' ⟨g, hg⟩
    let iso' : D.pullbackObj T a' ≅ v :=
      ⟨g, Groupoid.inv g, Groupoid.comp_inv g, Groupoid.inv_comp g⟩
    have F := markedMapHom_cartesian g
    refine huniq a' ⟨⟨iso', g.iso.inv.hom.curve.hom, rfl, F.1, F.2.1, F.2.2.1, F.2.2.2, ?_⟩⟩
    have h := frameComparison_eq_markedTransport (pol := pol) _ v iso'
      g.iso.inv.hom.curve.hom rfl F.1 F.2.1 F.2.2.1 F.2.2.2
    exact (congrArg (fun k => (D.pullbackFrame T a').hom ≫ k) h).trans (congrArg Iso.hom hg)

/-- A morphism from a tautological family to a stable marked map is determined by the frame it
produces. -/
@[blueprint "HodgeAtoms.Stack.framedModuli_hom_ext"]
theorem framedModuli_hom_ext (T : Over B) (v : MarkedMapObject Y.hom T.hom n)
    (v_stable : PrestableMap.IsStableMap v.of.obj)
    (v_deg : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T.left),
      let C_s := Limits.pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := Limits.pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd v.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ pullback.fst _ _))).obj H) = (d : ℤ))
    (a : T ⟶ D.P) (g g' : D.pullbackObj T a ⟶ v)
    (hg : D.pullbackFrame T a ≪≫ markedTransport pol T _ v g =
      D.pullbackFrame T a ≪≫ markedTransport pol T _ v g') : g = g' := by
  have U := (D.universal_bijection T v v_stable v_deg
    (D.pullbackFrame T a ≪≫ markedTransport pol T _ v g)).2 a
  have mk : ∀ k : D.pullbackObj T a ⟶ v,
      D.pullbackFrame T a ≪≫ markedTransport pol T _ v k =
        D.pullbackFrame T a ≪≫ markedTransport pol T _ v g →
      ∃ (iso : D.pullbackObj T a ≅ v), iso.hom = k ∧
        ∃ (c : v.of.obj.curve.total ⟶ (D.pullbackObj T a).of.obj.curve.total)
          (_ : c = iso.inv.iso.hom.hom.curve.hom)
          (h_pb : IsPullback c v.of.obj.curve.toBase (D.pullbackObj T a).of.obj.curve.toBase
            (𝟙 T : T ⟶ T).left)
          (h_mark : ∀ i : Fin n, v.of.obj.curve.marking i ≫ c =
            (𝟙 T : T ⟶ T).left ≫ (D.pullbackObj T a).of.obj.curve.marking i)
          (hc_f : c ≫ ((D.pullbackObj T a).of.obj.map ≫ pullback.fst _ _) =
            v.of.obj.map ≫ pullback.fst _ _)
          (hc_base : c ≫ (D.pullbackObj T a).of.obj.curve.toBase = v.of.obj.curve.toBase),
          (D.pullbackFrame T a).hom ≫
            (pushforward (D.pullbackObj T a).of.obj.curve.toBase).map
              ((pullbackPushforwardAdjunction c).unit.app (pol.sheaf T (D.pullbackObj T a)).obj ≫
                (pushforward c).map (pol.pullbackIso (𝟙 T) v (D.pullbackObj T a) c h_pb h_mark
                  hc_f).hom.hom) ≫
            (pushforwardComp c (D.pullbackObj T a).of.obj.curve.toBase).hom.app
              (pol.sheaf T v).obj ≫
            (pushforwardCongr hc_base).hom.app (pol.sheaf T v).obj =
          (D.pullbackFrame T a ≪≫ markedTransport pol T _ v g).hom := by
    intro k hk
    let iso : D.pullbackObj T a ≅ v :=
      ⟨k, Groupoid.inv k, Groupoid.comp_inv k, Groupoid.inv_comp k⟩
    have F := markedMapHom_cartesian k
    refine ⟨iso, rfl, k.iso.inv.hom.curve.hom, rfl, F.1, F.2.1, F.2.2.1, F.2.2.2, ?_⟩
    have h := frameComparison_eq_markedTransport (pol := pol) _ v iso
      k.iso.inv.hom.curve.hom rfl F.1 F.2.1 F.2.2.1 F.2.2.2
    exact (congrArg (fun m => (D.pullbackFrame T a).hom ≫ m) h).trans (congrArg Iso.hom hk)
  obtain ⟨i1, e1, w1⟩ := mk g rfl
  obtain ⟨i2, e2, w2⟩ := mk g' hg.symm
  have := @Subsingleton.elim _ U ⟨i1, w1⟩ ⟨i2, w2⟩
  rw [← e1, ← e2]
  exact congrArg (fun z => z.1.hom) this

/-- The pullback of the tautological frame along any cartesian map of marked families over `a` is
the tautological frame at `a`, up to the transport identifying the two families. -/
@[blueprint "HodgeAtoms.Stack.framedModuli_pullbackFrame"]
theorem framedModuli_pullbackFrame (T : Over B) (a : T ⟶ D.P)
    (w : MarkedMapObject Y.hom T.hom n)
    (c : w.of.obj.curve.total ⟶ D.u_univ.of.obj.curve.total)
    (hb : IsPullback c w.of.obj.curve.toBase D.u_univ.of.obj.curve.toBase a.left)
    (hm : ∀ i : Fin n, w.of.obj.curve.marking i ≫ c = a.left ≫ D.u_univ.of.obj.curve.marking i)
    (hf : c ≫ (D.u_univ.of.obj.map ≫ pullback.fst _ _) = w.of.obj.map ≫ pullback.fst _ _) :
    ∃ lam : w ⟶ D.pullbackObj T a,
      (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom
          (ULift.{u} (Fin (3 * d + n - 1)))).inv ≫
        (Scheme.Modules.pullback a.left).map D.frame_univ.hom ≫
          ((pushforwardBaseChange hb.toCommSq).app (pol.sheaf D.P D.u_univ).obj ≫
            (pushforward w.of.obj.curve.toBase).map
              (pol.pullbackIso a w D.u_univ c hb hm hf).hom.hom) ≫
          (markedTransport pol T w _ lam).hom =
        (D.pullbackFrame T a).hom := by
  obtain ⟨lam, hlam⟩ := markedMapHom_of_cartesian a w (D.pullbackObj T a) D.u_univ c hb hm hf
    (D.pullbackCurveHom T a) (D.pullbackCurve_isPullback T a) (D.pullbackCurve_markings T a)
    (D.pullbackCurve_f T a)
  refine ⟨lam, ?_⟩
  have h1 := markedTransport_post pol a w (D.pullbackObj T a) D.u_univ lam c hb hm hf
    (D.pullbackCurveHom T a) hlam.symm (D.pullbackCurve_isPullback T a)
    (D.pullbackCurve_markings T a) (D.pullbackCurve_f T a)
  have h2 := frame_eq_of_compat pol a (D.pullbackObj T a) D.u_univ (D.pullbackCurveHom T a)
    (D.pullbackCurve_isPullback T a) (D.pullbackCurve_markings T a) (D.pullbackCurve_f T a)
    (ULift.{u} (Fin (3 * d + n - 1))) D.frame_univ.hom (D.pullbackFrame T a).hom
    (fun i => D.pullbackFrame_compat T a i.down)
  refine Eq.trans ?_ h2.symm
  exact congrArg (fun k => (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom
    (ULift.{u} (Fin (3 * d + n - 1)))).inv ≫
      (Scheme.Modules.pullback a.left).map D.frame_univ.hom ≫ k) h1

end HodgeAtoms.Stack

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.data_leaf1

/-- The frame change action carries the tautological frame to its transform by the matrix of the
group element. -/
@[blueprint "HodgeAtoms.Stack.frameChange_pullbackFrame"]
theorem frameChange_pullbackFrame {R : Type u} [CommRing R] {Y : Over (Spec (.of R))}
    {H : InvertibleSheaf Y.left}
    {hH : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Spec (.of R)),
      letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
      HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
        ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
    {n d : ℕ} {hd : 3 ≤ 3 * d + n} {pol : StableMapPolarizationData Y H hH n d hd}
    {D : FineModuliSchemeOfFramedStableMapsData Y H hH n d hd pol}
    (F : FrameChangeTransformation Y H hH n d hd pol D) (T : Over (Spec (.of R)))
    (g : T ⟶ (TauCeti.GeneralLinear.groupScheme R (3 * d + n - 1)).X) (a a' : T ⟶ D.P)
    (ha : a' = F.act T g a) :
    ∃ h : D.pullbackObj T a' ⟶ D.pullbackObj T a,
      D.pullbackFrame T a' ≪≫ markedTransport pol T _ _ h =
        (F.glAut T g).symm ≪≫ D.pullbackFrame T a := by
  subst ha
  obtain ⟨⟨iso, c, hc, h_pb, h_mark, hc_f, hc_base, heq⟩⟩ := F.act_eq T g a
  have h := frameComparison_eq_markedTransport (pol := pol) _ _ iso c hc h_pb h_mark hc_f hc_base
  exact ⟨iso.hom, Iso.ext
    ((congrArg (fun k => (D.pullbackFrame T (F.act T g a)).hom ≫ k) h.symm).trans heq)⟩

end HodgeAtoms.Stack
