module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackFreeComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_marked
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack

public section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.Stack

/-- The identification of the pullback of a free sheaf along a composite is the composite of the
identifications for the two maps. -/
@[blueprint "HodgeAtoms.Stack.freeIso_inv_comp_pullback_map"]
theorem freeIso_inv_comp_pullback_map {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (I : Type u)
    (M : Z.Modules) (φ : SheafOfModules.free (R := Z.ringCatSheaf) I ⟶ M) :
    (SheafOfModules.pullbackObjFreeIso (f ≫ g).toRingCatSheafHom I).inv ≫
        (Scheme.Modules.pullback (f ≫ g)).map φ =
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).inv ≫
        (Scheme.Modules.pullback f).map
          ((SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom I).inv ≫
            (Scheme.Modules.pullback g).map φ) ≫
          (Scheme.Modules.pullbackComp f g).hom.app M := by
  have h := Stacks.SheafOfModules.pullbackComp_hom_app_free_comp_pullbackObjFreeIso_hom
    g.toRingCatSheafHom f.toRingCatSheafHom I
  have n := (Scheme.Modules.pullbackComp f g).hom.naturality φ
  have h0 : (Scheme.Modules.pullbackComp f g).hom.app (SheafOfModules.free I) ≫
        (SheafOfModules.pullbackObjFreeIso (f ≫ g).toRingCatSheafHom I).hom =
      (Scheme.Modules.pullback f).map
          (SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom I).hom ≫
        (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom := h
  have h' : (SheafOfModules.pullbackObjFreeIso (f ≫ g).toRingCatSheafHom I).inv =
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).inv ≫
        (Scheme.Modules.pullback f).map
          (SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom I).inv ≫
          (Scheme.Modules.pullbackComp f g).hom.app (SheafOfModules.free I) := by
    refine Iso.inv_ext ?_
    refine (Iso.cancel_iso_hom_left
      ((Scheme.Modules.pullbackComp f g).app (SheafOfModules.free I)) _ _).1 ?_
    erw [← Category.assoc, h0, Category.assoc, Iso.hom_inv_id_assoc,
      ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  refine (congrArg (· ≫ (Scheme.Modules.pullback (f ≫ g)).map φ) h').trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) n.symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact ((Scheme.Modules.pullback f).map_comp _ _).symm

/-- The pullback of marked maps comes with cartesian maps of source curves, natural in the marked
map and compatible with composition of base changes. -/
@[blueprint "HodgeAtoms.Stack.markedMapPullback_exists"]
theorem markedMapPullback_exists {B : Scheme.{u}} (Y : Over B) (n : ℕ) :
    ∃ q : ∀ {S T : Over B} (a : T ⟶ S) (X : MarkedMapObject Y.hom S.hom n),
        ((markedMapPull Y.hom n a).obj X).of.obj.curve.total ⟶ X.of.obj.curve.total,
      (∀ {S T : Over B} (a : T ⟶ S) (X : MarkedMapObject Y.hom S.hom n),
        IsPullback (q a X) ((markedMapPull Y.hom n a).obj X).of.obj.curve.toBase
            X.of.obj.curve.toBase a.left ∧
          (∀ i : Fin n, ((markedMapPull Y.hom n a).obj X).of.obj.curve.marking i ≫ q a X =
            a.left ≫ X.of.obj.curve.marking i) ∧
          q a X ≫ (X.of.obj.map ≫ pullback.fst _ _) =
            ((markedMapPull Y.hom n a).obj X).of.obj.map ≫ pullback.fst _ _) ∧
      (∀ {S T : Over B} (a : T ⟶ S) (X X' : MarkedMapObject Y.hom S.hom n) (f : X ⟶ X'),
        ((markedMapPull Y.hom n a).map f).iso.inv.hom.curve.hom ≫ q a X =
          q a X' ≫ f.iso.inv.hom.curve.hom) ∧
      (∀ {R S T : Over B} (a : S ⟶ T) (b : R ⟶ S) (X : MarkedMapObject Y.hom T.hom n),
        ((markedMapPullComp Y.hom n a b).inv.app X).iso.inv.hom.curve.hom ≫
            q b ((markedMapPull Y.hom n a).obj X) ≫ q a X = q (b ≫ a) X) := by
  refine ⟨fun a X => pullback.fst X.of.obj.curve.toBase a.left, ?_, ?_, ?_⟩
  · intro S T a X
    refine ⟨IsPullback.of_hasPullback X.of.obj.curve.toBase a.left, fun i => ?_,
      (MarkedMapPrestack.pull_map_fst a X).symm⟩
    exact pullback.lift_fst _ _ _
  · intro S T a X X' f
    have h : (markedMapPull Y.hom n a).map (Groupoid.inv f) =
        Groupoid.inv ((markedMapPull Y.hom n a).map f) := by
      simp only [Groupoid.inv_eq_inv, Functor.map_inv]
    have h2 := MarkedMapPrestack.pull_map_curve a (Groupoid.inv f)
    rw [h] at h2
    change ((markedMapPull Y.hom n a).map f).iso.inv.hom.curve.hom = _ at h2
    rw [h2]
    exact pullback.lift_fst _ _ _
  · intro R S T a b X
    change ((markedMapPullComp Y.hom n a b).hom.app X).iso.hom.hom.curve.hom ≫ _ = _
    rw [MarkedMapPrestack.pullComp_hom_curve]
    exact pullbackLeftPullbackSndIso_inv_fst _ _ _

/-- Two cartesian maps of marked maps into the same marked map over the same base change differ by
an isomorphism of marked maps. -/
@[blueprint "HodgeAtoms.Stack.markedMapHom_of_cartesian"]
theorem markedMapHom_of_cartesian {B : Scheme.{u}} {Y : Over B} {n : ℕ} {S T : Over B}
    (a : T ⟶ S) (w w' : MarkedMapObject Y.hom T.hom n) (v : MarkedMapObject Y.hom S.hom n)
    (c : w.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (hb : IsPullback c w.of.obj.curve.toBase v.of.obj.curve.toBase a.left)
    (hm : ∀ i : Fin n, w.of.obj.curve.marking i ≫ c = a.left ≫ v.of.obj.curve.marking i)
    (hf : c ≫ (v.of.obj.map ≫ pullback.fst _ _) = w.of.obj.map ≫ pullback.fst _ _)
    (c' : w'.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (hb' : IsPullback c' w'.of.obj.curve.toBase v.of.obj.curve.toBase a.left)
    (hm' : ∀ i : Fin n, w'.of.obj.curve.marking i ≫ c' = a.left ≫ v.of.obj.curve.marking i)
    (hf' : c' ≫ (v.of.obj.map ≫ pullback.fst _ _) = w'.of.obj.map ≫ pullback.fst _ _) :
    ∃ κ : w ⟶ w', κ.iso.inv.hom.curve.hom ≫ c = c' := by
  let θ : w.of.obj.curve.total ≅ w'.of.obj.curve.total := hb.isoIsPullback _ _ hb'
  have θfst : θ.hom ≫ c' = c := hb.isoIsPullback_hom_fst _ _ hb'
  have θfst' : θ.inv ≫ c = c' := hb.isoIsPullback_inv_fst _ _ hb'
  have θsnd : θ.hom ≫ w'.of.obj.curve.toBase = w.of.obj.curve.toBase :=
    hb.isoIsPullback_hom_snd _ _ hb'
  have θm : ∀ i : Fin n, w.of.obj.curve.marking i ≫ θ.hom = w'.of.obj.curve.marking i := by
    intro i
    refine hb'.hom_ext ?_ ?_
    · rw [Category.assoc, θfst, hm i, hm' i]
    · rw [Category.assoc, θsnd, w.of.obj.curve.marking_comp_toBase, w'.of.obj.curve.marking_comp_toBase]
  have θmap : θ.hom ≫ w'.of.obj.map = w.of.obj.map := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, ← hf', ← Category.assoc, θfst, hf]
    · rw [Category.assoc, w'.of.obj.w, θsnd, w.of.obj.w]
  let e : w.of.obj ≅ w'.of.obj :=
    PrestableMap.isoMk (PointedPrestableFamily.isoMk θ θsnd θm)
      ((congrArg (· ≫ w'.of.obj.map) (PointedPrestableFamily.isoMk_hom_hom θ θsnd θm)).trans θmap)
  have he : e.inv.curve.hom = θ.inv := by
    refine (congrArg PointedPrestableFamily.Hom.hom (PrestableMap.isoMk_inv_curve _ _)).trans ?_
    exact PointedPrestableFamily.isoMk_inv_hom θ θsnd θm
  refine ⟨⟨ObjectProperty.isoMk _ e⟩, ?_⟩
  exact (congrArg (· ≫ c) he).trans θfst'

variable {B : Scheme.{u}} {Y : Over B} {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B),
    letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
    HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
      ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd)

/-- A frame compatible basis element by basis element with the pullback of a frame along a
cartesian map of marked families is the base change of that frame. -/
@[blueprint "HodgeAtoms.Stack.frame_eq_of_compat"]
theorem frame_eq_of_compat {S T : Over B} (a : T ⟶ S)
    (w : MarkedMapObject Y.hom T.hom n) (v : MarkedMapObject Y.hom S.hom n)
    (c : w.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (hb : IsPullback c w.of.obj.curve.toBase v.of.obj.curve.toBase a.left)
    (hm : ∀ i : Fin n, w.of.obj.curve.marking i ≫ c = a.left ≫ v.of.obj.curve.marking i)
    (hf : c ≫ (v.of.obj.map ≫ pullback.fst _ _) = w.of.obj.map ≫ pullback.fst _ _)
    (I : Type u)
    (frame : SheafOfModules.free (R := S.left.ringCatSheaf) I ⟶
      (pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj)
    (frame' : SheafOfModules.free (R := T.left.ringCatSheaf) I ⟶
      (pushforward w.of.obj.curve.toBase).obj (pol.sheaf T w).obj)
    (compat : ∀ i : I, SheafOfModules.ιFree i ≫ frame ≫
        (pushforward v.of.obj.curve.toBase).map
          ((pullbackPushforwardAdjunction c).unit.app (pol.sheaf S v).obj ≫
            (pushforward c).map (pol.pullbackIso a w v c hb hm hf).hom.hom) ≫
        (pushforwardComp c v.of.obj.curve.toBase).hom.app (pol.sheaf T w).obj ≫
          (pushforwardCongr hb.w).hom.app (pol.sheaf T w).obj ≫
            (pushforwardComp w.of.obj.curve.toBase a.left).inv.app (pol.sheaf T w).obj =
      SheafOfModules.unitToPushforwardObjUnit a.left.toRingCatSheafHom ≫
        (pushforward a.left).map (SheafOfModules.ιFree i ≫ frame')) :
    frame' = (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom I).inv ≫
      (Scheme.Modules.pullback a.left).map frame ≫
        (pushforwardBaseChange hb.toCommSq).app (pol.sheaf S v).obj ≫
          (pushforward w.of.obj.curve.toBase).map (pol.pullbackIso a w v c hb hm hf).hom.hom := by
  refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I) _ _ (fun i => ?_)
  change SheafOfModules.ιFree i ≫ _ = SheafOfModules.ιFree i ≫ _
  have adj := polBaseChange_adjoint pol a w v c hb hm hf
  have h := compat i
  erw [← adj] at h
  have n1 : (SheafOfModules.ιFree i ≫ frame) ≫
        (pullbackPushforwardAdjunction a.left).unit.app
          ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj) =
      (pullbackPushforwardAdjunction a.left).unit.app (SheafOfModules.unit S.left.ringCatSheaf) ≫
        (pushforward a.left).map
          ((Scheme.Modules.pullback a.left).map (SheafOfModules.ιFree i ≫ frame)) :=
    (pullbackPushforwardAdjunction a.left).unit.naturality (SheafOfModules.ιFree i ≫ frame)
  have h2 : SheafOfModules.unitToPushforwardObjUnit a.left.toRingCatSheafHom ≫
        (pushforward a.left).map (SheafOfModules.ιFree i ≫ frame') =
      (pullbackPushforwardAdjunction a.left).unit.app (SheafOfModules.unit S.left.ringCatSheaf) ≫
        (pushforward a.left).map ((Scheme.Modules.pullback a.left).map
          (SheafOfModules.ιFree i ≫ frame) ≫
          (pushforwardBaseChange hb.toCommSq).app (pol.sheaf S v).obj ≫
            (pushforward w.of.obj.curve.toBase).map
              (pol.pullbackIso a w v c hb hm hf).hom.hom) := by
    refine h.symm.trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) n1).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    rw [Functor.map_comp (pushforward a.left), Functor.map_comp (pushforward a.left)]
    rfl
  have hu : SheafOfModules.unitToPushforwardObjUnit a.left.toRingCatSheafHom =
      (SheafOfModules.pullbackPushforwardAdjunction a.left.toRingCatSheafHom).unit.app
          (SheafOfModules.unit S.left.ringCatSheaf) ≫
        (SheafOfModules.pushforward a.left.toRingCatSheafHom).map
          (SheafOfModules.pullbackObjUnitToUnit a.left.toRingCatSheafHom) := by
    exact ((Equiv.apply_symm_apply ((SheafOfModules.pullbackPushforwardAdjunction
      a.left.toRingCatSheafHom).homEquiv _ _) _).symm).trans (Adjunction.homEquiv_unit _ _ _ _)
  have h3 : SheafOfModules.pullbackObjUnitToUnit a.left.toRingCatSheafHom ≫
        (SheafOfModules.ιFree i ≫ frame') =
      (Scheme.Modules.pullback a.left).map (SheafOfModules.ιFree i ≫ frame) ≫
        (pushforwardBaseChange hb.toCommSq).app (pol.sheaf S v).obj ≫
          (pushforward w.of.obj.curve.toBase).map (pol.pullbackIso a w v c hb hm hf).hom.hom := by
    apply ((SheafOfModules.pullbackPushforwardAdjunction
      a.left.toRingCatSheafHom).homEquiv _ _).injective
    refine (Adjunction.homEquiv_unit _ _ _ _).trans
      (Eq.trans ?_ (Adjunction.homEquiv_unit _ _ _ _).symm)
    refine Eq.trans ?_ h2
    exact (congrArg (_ ≫ ·) ((SheafOfModules.pushforward _).map_comp _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hu.symm))
  have e := SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom
    a.left.toRingCatSheafHom i
  have e' : SheafOfModules.pullbackObjUnitToUnit a.left.toRingCatSheafHom ≫ SheafOfModules.ιFree i ≫
        (SheafOfModules.pullbackObjFreeIso a.left.toRingCatSheafHom I).inv =
      (Scheme.Modules.pullback a.left).map (SheafOfModules.ιFree i) :=
    (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2 e.symm)
  refine (cancel_epi (SheafOfModules.pullbackObjUnitToUnit a.left.toRingCatSheafHom)).1
    (h3.trans ?_)
  refine (congrArg (· ≫ _) ((Scheme.Modules.pullback a.left).map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (· ≫ _) e'.symm).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

end HodgeAtoms.Stack
