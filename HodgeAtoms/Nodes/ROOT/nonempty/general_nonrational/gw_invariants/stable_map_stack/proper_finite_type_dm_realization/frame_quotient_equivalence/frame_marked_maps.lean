module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_marked
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack

public noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms.Stack

variable {B : Scheme.{u}} {Y : Over B} {H : InvertibleSheaf Y.left}
  {hH : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B),
    letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
    HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
      ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd)

/-- A morphism of marked maps over `T` gives, read backwards on the source curves, a cartesian map
over the identity of `T` that respects the markings and the maps to the target. -/
@[blueprint "HodgeAtoms.Stack.markedMapHom_cartesian"]
theorem markedMapHom_cartesian {T : Over B} {X X' : MarkedMapObject Y.hom T.hom n} (f : X ⟶ X') :
    IsPullback f.iso.inv.hom.curve.hom X'.of.obj.curve.toBase X.of.obj.curve.toBase (𝟙 T : T ⟶ T).left ∧
      (∀ i : Fin n, X'.of.obj.curve.marking i ≫ f.iso.inv.hom.curve.hom =
        (𝟙 T : T ⟶ T).left ≫ X.of.obj.curve.marking i) ∧
      f.iso.inv.hom.curve.hom ≫ (X.of.obj.map ≫ pullback.fst _ _) =
        X'.of.obj.map ≫ pullback.fst _ _ ∧
      f.iso.inv.hom.curve.hom ≫ X.of.obj.curve.toBase = X'.of.obj.curve.toBase := by
  have hb : f.iso.inv.hom.curve.hom ≫ X.of.obj.curve.toBase = X'.of.obj.curve.toBase :=
    f.iso.inv.hom.curve.hom_comp_toBase
  have hm : ∀ i : Fin n, X'.of.obj.curve.marking i ≫ f.iso.inv.hom.curve.hom =
      X.of.obj.curve.marking i := fun i => f.iso.inv.hom.curve.marking_comp_hom i
  have hf : f.iso.inv.hom.curve.hom ≫ X.of.obj.map = X'.of.obj.map := f.iso.inv.hom.hom_comp_map
  have : IsIso f.iso.inv.hom.curve.hom :=
    ⟨f.iso.hom.hom.curve.hom, MarkedMapPrestack.curve_inv_hom f,
      MarkedMapPrestack.curve_hom_inv f⟩
  refine ⟨IsPullback.of_horiz_isIso ⟨?_⟩, fun i => ?_, ?_, hb⟩
  · exact hb.trans (Category.comp_id _).symm
  · exact (hm i).trans (Category.id_comp _).symm
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst _ _) hf)

/-- Composition of polarized base change with a morphism of marked maps over the source base. -/
@[blueprint "HodgeAtoms.Stack.polBaseChange_post"]
theorem polBaseChange_post {S T : Over B} (a : T ⟶ S)
    (w w' : MarkedMapObject Y.hom T.hom n) (v : MarkedMapObject Y.hom S.hom n) (f : w ⟶ w')
    (c : w.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (hb : IsPullback c w.of.obj.curve.toBase v.of.obj.curve.toBase a.left)
    (hm : ∀ i : Fin n, w.of.obj.curve.marking i ≫ c = a.left ≫ v.of.obj.curve.marking i)
    (hf : c ≫ (v.of.obj.map ≫ pullback.fst _ _) = w.of.obj.map ≫ pullback.fst _ _)
    (c' : w'.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (hc' : c' = f.iso.inv.hom.curve.hom ≫ c)
    (hb' : IsPullback c' w'.of.obj.curve.toBase v.of.obj.curve.toBase a.left)
    (hm' : ∀ i : Fin n, w'.of.obj.curve.marking i ≫ c' = a.left ≫ v.of.obj.curve.marking i)
    (hf' : c' ≫ (v.of.obj.map ≫ pullback.fst _ _) = w'.of.obj.map ≫ pullback.fst _ _)
    (h1 : IsPullback f.iso.inv.hom.curve.hom w'.of.obj.curve.toBase w.of.obj.curve.toBase
      (𝟙 T : T ⟶ T).left)
    (h2 : ∀ i : Fin n, w'.of.obj.curve.marking i ≫ f.iso.inv.hom.curve.hom =
      (𝟙 T : T ⟶ T).left ≫ w.of.obj.curve.marking i)
    (h3 : f.iso.inv.hom.curve.hom ≫ (w.of.obj.map ≫ pullback.fst _ _) =
      w'.of.obj.map ≫ pullback.fst _ _) :
    ((pushforwardBaseChange hb.toCommSq).app (pol.sheaf S v).obj ≫
        (pushforward w.of.obj.curve.toBase).map (pol.pullbackIso a w v c hb hm hf).hom.hom) ≫
      (pullbackId T.left).inv.app
        ((pushforward w.of.obj.curve.toBase).obj (pol.sheaf T w).obj) ≫
        (pushforwardBaseChange h1.toCommSq).app (pol.sheaf T w).obj ≫
          (pushforward w'.of.obj.curve.toBase).map
            (pol.pullbackIso (𝟙 T) w' w f.iso.inv.hom.curve.hom h1 h2 h3).hom.hom =
      (pushforwardBaseChange hb'.toCommSq).app (pol.sheaf S v).obj ≫
        (pushforward w'.of.obj.curve.toBase).map (pol.pullbackIso a w' v c' hb' hm' hf').hom.hom := by
  subst hc'
  have key : ∀ (a' : T ⟶ S) (_ : a' = a)
      (k1 : IsPullback (f.iso.inv.hom.curve.hom ≫ c) w'.of.obj.curve.toBase
        v.of.obj.curve.toBase a'.left)
      (k2 : ∀ i : Fin n, w'.of.obj.curve.marking i ≫ (f.iso.inv.hom.curve.hom ≫ c) =
        a'.left ≫ v.of.obj.curve.marking i),
      ∃ e : (Scheme.Modules.pullback a'.left).obj
          ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj) =
            (Scheme.Modules.pullback a.left).obj
              ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj),
        (pushforwardBaseChange k1.toCommSq).app (pol.sheaf S v).obj ≫
            (pushforward w'.of.obj.curve.toBase).map
              (pol.pullbackIso a' w' v _ k1 k2 hf').hom.hom =
          eqToHom e ≫ (pushforwardBaseChange hb'.toCommSq).app (pol.sheaf S v).obj ≫
            (pushforward w'.of.obj.curve.toBase).map
              (pol.pullbackIso a w' v _ hb' hm' hf').hom.hom := by
    intro a' ha' k1 k2
    subst ha'
    exact ⟨rfl, (Category.id_comp _).symm⟩
  have h12 : IsPullback (f.iso.inv.hom.curve.hom ≫ c) w'.of.obj.curve.toBase
      v.of.obj.curve.toBase (𝟙 T ≫ a : T ⟶ S).left := h1.paste_horiz hb
  have m12 : ∀ i : Fin n, w'.of.obj.curve.marking i ≫ (f.iso.inv.hom.curve.hom ≫ c) =
      (𝟙 T ≫ a : T ⟶ S).left ≫ v.of.obj.curve.marking i := by
    intro i
    rw [← Category.assoc, h2 i, Category.assoc, hm i]
    exact (Category.assoc _ _ _).symm
  have C := polBaseChange_comp pol (𝟙 T) a w' w v f.iso.inv.hom.curve.hom c h1 h2 h3 hb hm hf
    h12 m12 hf'
  obtain ⟨e, he⟩ := key (𝟙 T ≫ a) (Category.id_comp a) h12 m12
  rw [he] at C
  have nat := (pullbackId T.left).inv.naturality
    ((pushforwardBaseChange hb.toCommSq).app (pol.sheaf S v).obj ≫
      (pushforward w.of.obj.curve.toBase).map (pol.pullbackIso a w v c hb hm hf).hom.hom)
  simp only [Functor.id_map] at nat
  rw [← Category.assoc, nat, Category.assoc]
  have ru := Scheme.Modules.pseudofunctor_right_unitality_app a.left
    ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj)
  have ru' : (pullbackId T.left).inv.app ((Scheme.Modules.pullback a.left).obj
        ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj)) =
      eqToHom (by simp) ≫ (pullbackComp (𝟙 T.left) a.left).inv.app
        ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj) := by
    rw [← cancel_mono ((pullbackId T.left).hom.app ((Scheme.Modules.pullback a.left).obj
        ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj)))]
    rw [Iso.inv_hom_id_app, Category.assoc]
    erw [ru]
    rfl
  erw [ru']
  rw [Category.assoc]
  erw [← C]
  exact Category.id_comp _

/-- Composition of the pullback of a morphism of marked maps over the target base with polarized
base change. -/
@[blueprint "HodgeAtoms.Stack.polBaseChange_pre"]
theorem polBaseChange_pre {S T : Over B} (a : T ⟶ S)
    (z : MarkedMapObject Y.hom T.hom n) (v v' : MarkedMapObject Y.hom S.hom n) (g : v ⟶ v')
    (c' : z.of.obj.curve.total ⟶ v'.of.obj.curve.total)
    (hb' : IsPullback c' z.of.obj.curve.toBase v'.of.obj.curve.toBase a.left)
    (hm' : ∀ i : Fin n, z.of.obj.curve.marking i ≫ c' = a.left ≫ v'.of.obj.curve.marking i)
    (hf' : c' ≫ (v'.of.obj.map ≫ pullback.fst _ _) = z.of.obj.map ≫ pullback.fst _ _)
    (c : z.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (hc : c = c' ≫ g.iso.inv.hom.curve.hom)
    (hb : IsPullback c z.of.obj.curve.toBase v.of.obj.curve.toBase a.left)
    (hm : ∀ i : Fin n, z.of.obj.curve.marking i ≫ c = a.left ≫ v.of.obj.curve.marking i)
    (hf : c ≫ (v.of.obj.map ≫ pullback.fst _ _) = z.of.obj.map ≫ pullback.fst _ _)
    (h1 : IsPullback g.iso.inv.hom.curve.hom v'.of.obj.curve.toBase v.of.obj.curve.toBase
      (𝟙 S : S ⟶ S).left)
    (h2 : ∀ i : Fin n, v'.of.obj.curve.marking i ≫ g.iso.inv.hom.curve.hom =
      (𝟙 S : S ⟶ S).left ≫ v.of.obj.curve.marking i)
    (h3 : g.iso.inv.hom.curve.hom ≫ (v.of.obj.map ≫ pullback.fst _ _) =
      v'.of.obj.map ≫ pullback.fst _ _) :
    (Scheme.Modules.pullback a.left).map
        ((pullbackId S.left).inv.app
          ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj) ≫
          (pushforwardBaseChange h1.toCommSq).app (pol.sheaf S v).obj ≫
            (pushforward v'.of.obj.curve.toBase).map
              (pol.pullbackIso (𝟙 S) v' v g.iso.inv.hom.curve.hom h1 h2 h3).hom.hom) ≫
      (pushforwardBaseChange hb'.toCommSq).app (pol.sheaf S v').obj ≫
        (pushforward z.of.obj.curve.toBase).map (pol.pullbackIso a z v' c' hb' hm' hf').hom.hom =
      (pushforwardBaseChange hb.toCommSq).app (pol.sheaf S v).obj ≫
        (pushforward z.of.obj.curve.toBase).map (pol.pullbackIso a z v c hb hm hf).hom.hom := by
  subst hc
  have key : ∀ (a' : T ⟶ S) (_ : a' = a)
      (k1 : IsPullback (c' ≫ g.iso.inv.hom.curve.hom) z.of.obj.curve.toBase
        v.of.obj.curve.toBase a'.left)
      (k2 : ∀ i : Fin n, z.of.obj.curve.marking i ≫ (c' ≫ g.iso.inv.hom.curve.hom) =
        a'.left ≫ v.of.obj.curve.marking i),
      ∃ e : (Scheme.Modules.pullback a'.left).obj
          ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj) =
            (Scheme.Modules.pullback a.left).obj
              ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj),
        (pushforwardBaseChange k1.toCommSq).app (pol.sheaf S v).obj ≫
            (pushforward z.of.obj.curve.toBase).map
              (pol.pullbackIso a' z v _ k1 k2 hf).hom.hom =
          eqToHom e ≫ (pushforwardBaseChange hb.toCommSq).app (pol.sheaf S v).obj ≫
            (pushforward z.of.obj.curve.toBase).map
              (pol.pullbackIso a z v _ hb hm hf).hom.hom := by
    intro a' ha' k1 k2
    subst ha'
    exact ⟨rfl, (Category.id_comp _).symm⟩
  have h12 : IsPullback (c' ≫ g.iso.inv.hom.curve.hom) z.of.obj.curve.toBase
      v.of.obj.curve.toBase (a ≫ 𝟙 S : T ⟶ S).left := hb'.paste_horiz h1
  have m12 : ∀ i : Fin n, z.of.obj.curve.marking i ≫ (c' ≫ g.iso.inv.hom.curve.hom) =
      (a ≫ 𝟙 S : T ⟶ S).left ≫ v.of.obj.curve.marking i := by
    intro i
    rw [← Category.assoc, hm' i, Category.assoc, h2 i]
    exact (Category.assoc _ _ _).symm
  have C := polBaseChange_comp pol a (𝟙 S) z v' v c' g.iso.inv.hom.curve.hom hb' hm' hf' h1 h2 h3
    h12 m12 hf
  obtain ⟨e, he⟩ := key (a ≫ 𝟙 S) (Category.comp_id a) h12 m12
  rw [he] at C
  have lu := Scheme.Modules.pseudofunctor_left_unitality_app a.left
    ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj)
  have lu' : (pullbackComp a.left (𝟙 S.left)).inv.app
        ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj) =
      eqToHom (by simp) ≫ (Scheme.Modules.pullback a.left).map ((pullbackId S.left).inv.app
        ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj)) := by
    rw [← cancel_mono ((Scheme.Modules.pullback a.left).map ((pullbackId S.left).hom.app
        ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj)))]
    erw [lu]
    rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  erw [lu'] at C
  rw [Category.assoc] at C
  have C' := (cancel_epi (eqToHom _)).1 C
  rw [Functor.map_comp, Category.assoc]
  exact C'.symm

private def markedTransportHom (T : Over B) (X X' : MarkedMapObject Y.hom T.hom n) (f : X ⟶ X') :
    (pushforward X.of.obj.curve.toBase).obj (pol.sheaf T X).obj ⟶
      (pushforward X'.of.obj.curve.toBase).obj (pol.sheaf T X').obj :=
  (pullbackId T.left).inv.app ((pushforward X.of.obj.curve.toBase).obj (pol.sheaf T X).obj) ≫
    (pushforwardBaseChange (markedMapHom_cartesian f).1.toCommSq).app (pol.sheaf T X).obj ≫
      (pushforward X'.of.obj.curve.toBase).map
        (pol.pullbackIso (𝟙 T) X' X _ (markedMapHom_cartesian f).1
          (markedMapHom_cartesian f).2.1 (markedMapHom_cartesian f).2.2.1).hom.hom

private theorem markedTransportHom_post {S T : Over B} (a : T ⟶ S)
    (w w' : MarkedMapObject Y.hom T.hom n) (v : MarkedMapObject Y.hom S.hom n) (f : w ⟶ w')
    (c : w.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (hb : IsPullback c w.of.obj.curve.toBase v.of.obj.curve.toBase a.left)
    (hm : ∀ i : Fin n, w.of.obj.curve.marking i ≫ c = a.left ≫ v.of.obj.curve.marking i)
    (hf : c ≫ (v.of.obj.map ≫ pullback.fst _ _) = w.of.obj.map ≫ pullback.fst _ _)
    (c' : w'.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (hc' : c' = f.iso.inv.hom.curve.hom ≫ c)
    (hb' : IsPullback c' w'.of.obj.curve.toBase v.of.obj.curve.toBase a.left)
    (hm' : ∀ i : Fin n, w'.of.obj.curve.marking i ≫ c' = a.left ≫ v.of.obj.curve.marking i)
    (hf' : c' ≫ (v.of.obj.map ≫ pullback.fst _ _) = w'.of.obj.map ≫ pullback.fst _ _) :
    ((pushforwardBaseChange hb.toCommSq).app (pol.sheaf S v).obj ≫
        (pushforward w.of.obj.curve.toBase).map (pol.pullbackIso a w v c hb hm hf).hom.hom) ≫
      markedTransportHom pol T w w' f =
      (pushforwardBaseChange hb'.toCommSq).app (pol.sheaf S v).obj ≫
        (pushforward w'.of.obj.curve.toBase).map
          (pol.pullbackIso a w' v c' hb' hm' hf').hom.hom :=
  polBaseChange_post pol a w w' v f c hb hm hf c' hc' hb' hm' hf' (markedMapHom_cartesian f).1
    (markedMapHom_cartesian f).2.1 (markedMapHom_cartesian f).2.2.1

private theorem markedTransportHom_id (T : Over B) (X : MarkedMapObject Y.hom T.hom n) :
    markedTransportHom pol T X X (𝟙 X) = 𝟙 _ := by
  have h := polBaseChange_id pol T X (markedMapHom_cartesian (𝟙 X)).1
    (markedMapHom_cartesian (𝟙 X)).2.1 (markedMapHom_cartesian (𝟙 X)).2.2.1
  exact (congrArg (fun k => (pullbackId T.left).inv.app _ ≫ k) h).trans (Iso.inv_hom_id_app _ _)

private theorem markedTransportHom_comp (T : Over B) (X X' X'' : MarkedMapObject Y.hom T.hom n)
    (f : X ⟶ X') (g : X' ⟶ X'') :
    markedTransportHom pol T X X'' (f ≫ g) =
      markedTransportHom pol T X X' f ≫ markedTransportHom pol T X' X'' g := by
  have h := markedTransportHom_post pol (𝟙 T) X' X'' X g _ (markedMapHom_cartesian f).1
    (markedMapHom_cartesian f).2.1 (markedMapHom_cartesian f).2.2.1
    (f ≫ g).iso.inv.hom.curve.hom rfl (markedMapHom_cartesian (f ≫ g)).1
    (markedMapHom_cartesian (f ≫ g)).2.1 (markedMapHom_cartesian (f ≫ g)).2.2.1
  exact (congrArg (fun k => (pullbackId T.left).inv.app _ ≫ k) h.symm).trans
    (Category.assoc _ _ _).symm

/-- The transport of the polarized direct image along a morphism of marked maps. -/
@[blueprint "HodgeAtoms.Stack.markedTransport"]
def markedTransport (T : Over B) (X X' : MarkedMapObject Y.hom T.hom n) (f : X ⟶ X') :
    (pushforward X.of.obj.curve.toBase).obj (pol.sheaf T X).obj ≅
      (pushforward X'.of.obj.curve.toBase).obj (pol.sheaf T X').obj where
  hom := markedTransportHom pol T X X' f
  inv := markedTransportHom pol T X' X (Groupoid.inv f)
  hom_inv_id := by
    rw [← markedTransportHom_comp, Groupoid.comp_inv, markedTransportHom_id]
  inv_hom_id := by
    rw [← markedTransportHom_comp, Groupoid.inv_comp, markedTransportHom_id]

/-- The transport along a morphism of marked maps is the polarized base change over the identity of
the base. -/
@[blueprint "HodgeAtoms.Stack.markedTransport_hom"]
theorem markedTransport_hom (T : Over B) (X X' : MarkedMapObject Y.hom T.hom n) (f : X ⟶ X')
    (hb : IsPullback f.iso.inv.hom.curve.hom X'.of.obj.curve.toBase X.of.obj.curve.toBase
      (𝟙 T : T ⟶ T).left)
    (hm : ∀ i : Fin n, X'.of.obj.curve.marking i ≫ f.iso.inv.hom.curve.hom =
      (𝟙 T : T ⟶ T).left ≫ X.of.obj.curve.marking i)
    (hf : f.iso.inv.hom.curve.hom ≫ (X.of.obj.map ≫ pullback.fst _ _) =
      X'.of.obj.map ≫ pullback.fst _ _) :
    (markedTransport pol T X X' f).hom = (pullbackId T.left).inv.app
        ((pushforward X.of.obj.curve.toBase).obj (pol.sheaf T X).obj) ≫
      (pushforwardBaseChange hb.toCommSq).app (pol.sheaf T X).obj ≫
        (pushforward X'.of.obj.curve.toBase).map
          (pol.pullbackIso (𝟙 T) X' X _ hb hm hf).hom.hom :=
  (rfl)

/-- The transport along the identity is the identity. -/
@[blueprint "HodgeAtoms.Stack.markedTransport_id"]
theorem markedTransport_id (T : Over B) (X : MarkedMapObject Y.hom T.hom n) :
    markedTransport pol T X X (𝟙 X) = Iso.refl _ :=
  Iso.ext (markedTransportHom_id pol T X)

/-- The transport is compatible with composition. -/
@[blueprint "HodgeAtoms.Stack.markedTransport_comp"]
theorem markedTransport_comp (T : Over B) (X X' X'' : MarkedMapObject Y.hom T.hom n)
    (f : X ⟶ X') (g : X' ⟶ X'') :
    markedTransport pol T X X'' (f ≫ g) =
      markedTransport pol T X X' f ≪≫ markedTransport pol T X' X'' g :=
  Iso.ext (markedTransportHom_comp pol T X X' X'' f g)

/-- Polarized base change followed by a transport over the source base is polarized base change
along the composite curve map. -/
@[blueprint "HodgeAtoms.Stack.markedTransport_post"]
theorem markedTransport_post {S T : Over B} (a : T ⟶ S)
    (w w' : MarkedMapObject Y.hom T.hom n) (v : MarkedMapObject Y.hom S.hom n) (f : w ⟶ w')
    (c : w.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (hb : IsPullback c w.of.obj.curve.toBase v.of.obj.curve.toBase a.left)
    (hm : ∀ i : Fin n, w.of.obj.curve.marking i ≫ c = a.left ≫ v.of.obj.curve.marking i)
    (hf : c ≫ (v.of.obj.map ≫ pullback.fst _ _) = w.of.obj.map ≫ pullback.fst _ _)
    (c' : w'.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (hc' : c' = f.iso.inv.hom.curve.hom ≫ c)
    (hb' : IsPullback c' w'.of.obj.curve.toBase v.of.obj.curve.toBase a.left)
    (hm' : ∀ i : Fin n, w'.of.obj.curve.marking i ≫ c' = a.left ≫ v.of.obj.curve.marking i)
    (hf' : c' ≫ (v.of.obj.map ≫ pullback.fst _ _) = w'.of.obj.map ≫ pullback.fst _ _) :
    ((pushforwardBaseChange hb.toCommSq).app (pol.sheaf S v).obj ≫
        (pushforward w.of.obj.curve.toBase).map (pol.pullbackIso a w v c hb hm hf).hom.hom) ≫
      (markedTransport pol T w w' f).hom =
      (pushforwardBaseChange hb'.toCommSq).app (pol.sheaf S v).obj ≫
        (pushforward w'.of.obj.curve.toBase).map
          (pol.pullbackIso a w' v c' hb' hm' hf').hom.hom :=
  markedTransportHom_post pol a w w' v f c hb hm hf c' hc' hb' hm' hf'

/-- Polarized base change commutes with transports on the two sides. -/
@[blueprint "HodgeAtoms.Stack.markedTransport_naturality"]
theorem markedTransport_naturality {S T : Over B} (a : T ⟶ S)
    (w w' : MarkedMapObject Y.hom T.hom n) (v v' : MarkedMapObject Y.hom S.hom n)
    (g : v ⟶ v') (κ : w ⟶ w')
    (c : w.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (hb : IsPullback c w.of.obj.curve.toBase v.of.obj.curve.toBase a.left)
    (hm : ∀ i : Fin n, w.of.obj.curve.marking i ≫ c = a.left ≫ v.of.obj.curve.marking i)
    (hf : c ≫ (v.of.obj.map ≫ pullback.fst _ _) = w.of.obj.map ≫ pullback.fst _ _)
    (c' : w'.of.obj.curve.total ⟶ v'.of.obj.curve.total)
    (hb' : IsPullback c' w'.of.obj.curve.toBase v'.of.obj.curve.toBase a.left)
    (hm' : ∀ i : Fin n, w'.of.obj.curve.marking i ≫ c' = a.left ≫ v'.of.obj.curve.marking i)
    (hf' : c' ≫ (v'.of.obj.map ≫ pullback.fst _ _) = w'.of.obj.map ≫ pullback.fst _ _)
    (hc : κ.iso.inv.hom.curve.hom ≫ c = c' ≫ g.iso.inv.hom.curve.hom) :
    (Scheme.Modules.pullback a.left).map (markedTransport pol S v v' g).hom ≫
        (pushforwardBaseChange hb'.toCommSq).app (pol.sheaf S v').obj ≫
          (pushforward w'.of.obj.curve.toBase).map
            (pol.pullbackIso a w' v' c' hb' hm' hf').hom.hom =
      ((pushforwardBaseChange hb.toCommSq).app (pol.sheaf S v).obj ≫
        (pushforward w.of.obj.curve.toBase).map (pol.pullbackIso a w v c hb hm hf).hom.hom) ≫
          (markedTransport pol T w w' κ).hom := by
  have k1 := markedMapHom_cartesian κ
  have k2 := markedMapHom_cartesian g
  have hbc : IsPullback (c' ≫ g.iso.inv.hom.curve.hom) w'.of.obj.curve.toBase
      v.of.obj.curve.toBase a.left := by
    have h := hb'.paste_horiz k2.1
    change IsPullback _ _ _ (a.left ≫ 𝟙 S.left) at h
    rwa [Category.comp_id] at h
  have hmc : ∀ i : Fin n, w'.of.obj.curve.marking i ≫ (c' ≫ g.iso.inv.hom.curve.hom) =
      a.left ≫ v.of.obj.curve.marking i := by
    intro i
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ g.iso.inv.hom.curve.hom) (hm' i)).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (a.left ≫ ·) ?_)
    exact (k2.2.1 i).trans (Category.id_comp _)
  have hfc : (c' ≫ g.iso.inv.hom.curve.hom) ≫ (v.of.obj.map ≫ pullback.fst _ _) =
      w'.of.obj.map ≫ pullback.fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (c' ≫ ·) k2.2.2.1).trans hf')
  have h1 := polBaseChange_pre pol a w' v v' g c' hb' hm' hf' (c' ≫ g.iso.inv.hom.curve.hom) rfl
    hbc hmc hfc k2.1 k2.2.1 k2.2.2.1
  have h2 := markedTransport_post pol a w w' v κ c hb hm hf (c' ≫ g.iso.inv.hom.curve.hom)
    hc.symm hbc hmc hfc
  rw [markedTransport_hom pol S v v' g k2.1 k2.2.1 k2.2.2.1]
  exact h1.trans h2.symm

/-- Polarized base change along a composite is the composite of the polarized base changes, up to
the transport identifying the two pullbacks of the family. -/
@[blueprint "HodgeAtoms.Stack.markedTransport_baseChange_comp"]
theorem markedTransport_baseChange_comp {R S T : Over B} (a : S ⟶ T) (b : R ⟶ S)
    (x3 x2 : MarkedMapObject Y.hom R.hom n) (x1 : MarkedMapObject Y.hom S.hom n)
    (x : MarkedMapObject Y.hom T.hom n)
    (u₁ : x2.of.obj.curve.total ⟶ x1.of.obj.curve.total)
    (u₂ : x1.of.obj.curve.total ⟶ x.of.obj.curve.total)
    (h_pb1 : IsPullback u₁ x2.of.obj.curve.toBase x1.of.obj.curve.toBase b.left)
    (h_mark1 : ∀ i : Fin n, x2.of.obj.curve.marking i ≫ u₁ = b.left ≫ x1.of.obj.curve.marking i)
    (h_f1 : u₁ ≫ (x1.of.obj.map ≫ pullback.fst _ _) = x2.of.obj.map ≫ pullback.fst _ _)
    (h_pb2 : IsPullback u₂ x1.of.obj.curve.toBase x.of.obj.curve.toBase a.left)
    (h_mark2 : ∀ i : Fin n, x1.of.obj.curve.marking i ≫ u₂ = a.left ≫ x.of.obj.curve.marking i)
    (h_f2 : u₂ ≫ (x.of.obj.map ≫ pullback.fst _ _) = x1.of.obj.map ≫ pullback.fst _ _)
    (u₃ : x3.of.obj.curve.total ⟶ x.of.obj.curve.total)
    (h_pb : IsPullback u₃ x3.of.obj.curve.toBase x.of.obj.curve.toBase (b ≫ a).left)
    (h_mark : ∀ i : Fin n, x3.of.obj.curve.marking i ≫ u₃ = (b ≫ a).left ≫ x.of.obj.curve.marking i)
    (h_f : u₃ ≫ (x.of.obj.map ≫ pullback.fst _ _) = x3.of.obj.map ≫ pullback.fst _ _)
    (κ : x2 ⟶ x3) (hκ : κ.iso.inv.hom.curve.hom ≫ u₁ ≫ u₂ = u₃) :
    (Scheme.Modules.pullback b.left).map
        ((pushforwardBaseChange h_pb2.toCommSq).app (pol.sheaf T x).obj ≫
          (pushforward x1.of.obj.curve.toBase).map
            (pol.pullbackIso a x1 x u₂ h_pb2 h_mark2 h_f2).hom.hom) ≫
      ((pushforwardBaseChange h_pb1.toCommSq).app (pol.sheaf S x1).obj ≫
        (pushforward x2.of.obj.curve.toBase).map
          (pol.pullbackIso b x2 x1 u₁ h_pb1 h_mark1 h_f1).hom.hom) ≫
        (markedTransport pol R x2 x3 κ).hom =
      (pullbackComp b.left a.left).hom.app
          ((pushforward x.of.obj.curve.toBase).obj (pol.sheaf T x).obj) ≫
        (pushforwardBaseChange h_pb.toCommSq).app (pol.sheaf T x).obj ≫
          (pushforward x3.of.obj.curve.toBase).map
            (pol.pullbackIso (b ≫ a) x3 x u₃ h_pb h_mark h_f).hom.hom := by
  have h12 : IsPullback (u₁ ≫ u₂) x2.of.obj.curve.toBase x.of.obj.curve.toBase (b ≫ a).left :=
    h_pb1.paste_horiz h_pb2
  have m12 : ∀ i : Fin n, x2.of.obj.curve.marking i ≫ (u₁ ≫ u₂) =
      (b ≫ a).left ≫ x.of.obj.curve.marking i := by
    intro i
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ u₂) (h_mark1 i)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (b.left ≫ ·) (h_mark2 i)).trans (Category.assoc _ _ _).symm
  have f12 : (u₁ ≫ u₂) ≫ (x.of.obj.map ≫ pullback.fst _ _) = x2.of.obj.map ≫ pullback.fst _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (u₁ ≫ ·) h_f2).trans h_f1)
  have h1 := polBaseChange_comp pol b a x2 x1 x u₁ u₂ h_pb1 h_mark1 h_f1 h_pb2 h_mark2 h_f2 h12
    m12 f12
  have h2 := markedTransport_post pol (b ≫ a) x2 x3 x κ (u₁ ≫ u₂) h12 m12 f12 u₃ hκ.symm
    h_pb h_mark h_f
  rw [h1] at h2
  refine Eq.trans ?_ (congrArg (fun k => (pullbackComp b.left a.left).hom.app _ ≫ k) h2)
  refine Eq.symm ((congrArg (fun k => (pullbackComp b.left a.left).hom.app _ ≫ k)
    (Category.assoc _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (fun k => k ≫ _) (Iso.hom_inv_id_app _ _)).trans ?_)
  exact (Category.id_comp _).trans (Category.assoc _ _ _)

end HodgeAtoms.Stack
