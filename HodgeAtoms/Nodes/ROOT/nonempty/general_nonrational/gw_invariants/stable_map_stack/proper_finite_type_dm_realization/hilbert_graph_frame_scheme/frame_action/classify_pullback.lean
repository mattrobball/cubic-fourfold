module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.fine_moduli_scheme_of_framed_stable_maps_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_marked_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_pullback_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_universal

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

/-- If a point `f` of the framed moduli scheme classifies a marked map `v` with the frame carried
over by `g`, then the composite `b ≫ f` classifies every pullback of `v` along `b`, with the
pulled back frame. -/
theorem framedModuli_classify_pullback (D : FineModuliSchemeOfFramedStableMapsData Y H hH n d hd pol)
    {S T : Over B} (f : S ⟶ D.P) (v : MarkedMapObject Y.hom S.hom n)
    (g : D.pullbackObj S f ⟶ v) (b : T ⟶ S) (w : MarkedMapObject Y.hom T.hom n)
    (c : w.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (hb : IsPullback c w.of.obj.curve.toBase v.of.obj.curve.toBase b.left)
    (hm : ∀ i : Fin n, w.of.obj.curve.marking i ≫ c = b.left ≫ v.of.obj.curve.marking i)
    (hf : c ≫ (v.of.obj.map ≫ pullback.fst _ _) = w.of.obj.map ≫ pullback.fst _ _) :
    ∃ g' : D.pullbackObj T (b ≫ f) ⟶ w,
      (D.pullbackFrame T (b ≫ f)).hom ≫ (markedTransport pol T _ w g').hom =
        (SheafOfModules.pullbackObjFreeIso b.left.toRingCatSheafHom
            (ULift.{u} (Fin (3 * d + n - 1)))).inv ≫
          (Scheme.Modules.pullback b.left).map
            ((D.pullbackFrame S f).hom ≫ (markedTransport pol S _ v g).hom) ≫
          ((pushforwardBaseChange hb.toCommSq).app (pol.sheaf S v).obj ≫
            (pushforward w.of.obj.curve.toBase).map
              (pol.pullbackIso b w v c hb hm hf).hom.hom) := by
  have h1 := frame_eq_of_compat pol f (D.pullbackObj S f) D.u_univ (D.pullbackCurveHom S f)
    (D.pullbackCurve_isPullback S f) (D.pullbackCurve_markings S f) (D.pullbackCurve_f S f)
    (ULift.{u} (Fin (3 * d + n - 1))) D.frame_univ.hom (D.pullbackFrame S f).hom
    (fun i => D.pullbackFrame_compat S f i.down)
  obtain ⟨c2, hb2, hm2, hf2, e2⟩ := polBaseChange_transport pol f (D.pullbackObj S f) v D.u_univ g
    (D.pullbackCurveHom S f) (D.pullbackCurve_isPullback S f) (D.pullbackCurve_markings S f)
    (D.pullbackCurve_f S f)
  have h2 : (D.pullbackFrame S f).hom ≫ (markedTransport pol S _ v g).hom =
      (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom
          (ULift.{u} (Fin (3 * d + n - 1)))).inv ≫
        (Scheme.Modules.pullback f.left).map D.frame_univ.hom ≫
          ((pushforwardBaseChange hb2.toCommSq).app (pol.sheaf D.P D.u_univ).obj ≫
            (pushforward v.of.obj.curve.toBase).map
              (pol.pullbackIso f v D.u_univ c2 hb2 hm2 hf2).hom.hom) := by
    refine (congrArg (fun k => k ≫ (markedTransport pol S _ v g).hom) h1).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (fun k => _ ≫ k) ?_)
    refine (Category.assoc _ _ _).trans (congrArg (fun k => _ ≫ k) ?_)
    exact e2
  have hb3 : IsPullback (c ≫ c2) w.of.obj.curve.toBase D.u_univ.of.obj.curve.toBase
      (b ≫ f).left := hb.paste_horiz hb2
  have hm3 : ∀ i : Fin n, w.of.obj.curve.marking i ≫ (c ≫ c2) =
      (b ≫ f).left ≫ D.u_univ.of.obj.curve.marking i := by
    intro i
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun m => m ≫ c2) (hm i)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (fun m => b.left ≫ m) (hm2 i)).trans ?_)
    exact (Category.assoc _ _ _).symm
  have hf3 : (c ≫ c2) ≫ (D.u_univ.of.obj.map ≫ pullback.fst _ _) =
      w.of.obj.map ≫ pullback.fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (fun m => c ≫ m) hf2).trans hf)
  have e3 := markedTransport_baseChange_comp pol f b w w v D.u_univ c c2 hb hm hf hb2 hm2 hf2
    (c ≫ c2) hb3 hm3 hf3 (𝟙 w) (Category.id_comp _)
  have h3 := framePull_comp f.left b.left (ULift.{u} (Fin (3 * d + n - 1))) _ _ _ _ _ _ _ _
    D.frame_univ.hom e3
  obtain ⟨lam, hlam⟩ := framedModuli_pullbackFrame D T (b ≫ f) w (c ≫ c2) hb3 hm3 hf3
  refine ⟨Groupoid.inv lam, ?_⟩
  have h4 : (markedTransport pol T w _ lam).hom ≫
      (markedTransport pol T _ w (Groupoid.inv lam)).hom = 𝟙 _ := by
    have h := markedTransport_comp pol T w _ w lam (Groupoid.inv lam)
    rw [Groupoid.comp_inv, markedTransport_id] at h
    exact (congrArg Iso.hom h).symm
  have h5 : (markedTransport pol T w w (𝟙 w)).hom = 𝟙 _ :=
    congrArg Iso.hom (markedTransport_id pol T w)
  refine Eq.trans ((congrArg (fun k => k ≫
    (markedTransport pol T _ w (Groupoid.inv lam)).hom) hlam.symm).trans ?_)
    (congrArg (fun k => (SheafOfModules.pullbackObjFreeIso b.left.toRingCatSheafHom
        (ULift.{u} (Fin (3 * d + n - 1)))).inv ≫ (Scheme.Modules.pullback b.left).map k ≫
      ((pushforwardBaseChange hb.toCommSq).app (pol.sheaf S v).obj ≫
        (pushforward w.of.obj.curve.toBase).map
          (pol.pullbackIso b w v c hb hm hf).hom.hom)) h2.symm)
  refine Eq.trans ?_ (h3.trans ((congrArg (fun k => _ ≫ k) h5).trans (Category.comp_id _)))
  refine (Category.assoc _ _ _).trans (congrArg (fun k => _ ≫ k) ?_)
  refine (Category.assoc _ _ _).trans (congrArg (fun k => _ ≫ k) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (fun k => _ ≫ k) h4).trans ?_)
  exact Category.comp_id _

end HodgeAtoms.Stack
