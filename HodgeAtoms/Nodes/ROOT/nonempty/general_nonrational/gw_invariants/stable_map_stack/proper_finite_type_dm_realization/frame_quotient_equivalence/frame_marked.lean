module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stable_map_polarization_data
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_calculus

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
  {n d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd)

/-- The base change maps of polarized direct images compose along composable cartesian maps of
marked families. -/
@[blueprint "HodgeAtoms.Stack.polBaseChange_comp"]
theorem polBaseChange_comp {R S T : Over B} (a₁ : R ⟶ S) (a₂ : S ⟶ T)
    (z : MarkedMapObject Y.hom R.hom n) (y : MarkedMapObject Y.hom S.hom n)
    (x : MarkedMapObject Y.hom T.hom n)
    (u₁ : z.of.obj.curve.total ⟶ y.of.obj.curve.total)
    (u₂ : y.of.obj.curve.total ⟶ x.of.obj.curve.total)
    (h_pb1 : IsPullback u₁ z.of.obj.curve.toBase y.of.obj.curve.toBase a₁.left)
    (h_mark1 : ∀ i : Fin n, z.of.obj.curve.marking i ≫ u₁ = a₁.left ≫ y.of.obj.curve.marking i)
    (h_f1 : u₁ ≫ (y.of.obj.map ≫ pullback.fst _ _) = z.of.obj.map ≫ pullback.fst _ _)
    (h_pb2 : IsPullback u₂ y.of.obj.curve.toBase x.of.obj.curve.toBase a₂.left)
    (h_mark2 : ∀ i : Fin n, y.of.obj.curve.marking i ≫ u₂ = a₂.left ≫ x.of.obj.curve.marking i)
    (h_f2 : u₂ ≫ (x.of.obj.map ≫ pullback.fst _ _) = y.of.obj.map ≫ pullback.fst _ _)
    (h_pb : IsPullback (u₁ ≫ u₂) z.of.obj.curve.toBase x.of.obj.curve.toBase (a₁ ≫ a₂).left)
    (h_mark : ∀ i : Fin n,
      z.of.obj.curve.marking i ≫ (u₁ ≫ u₂) = (a₁ ≫ a₂).left ≫ x.of.obj.curve.marking i)
    (h_f : (u₁ ≫ u₂) ≫ (x.of.obj.map ≫ pullback.fst _ _) = z.of.obj.map ≫ pullback.fst _ _) :
    (pushforwardBaseChange h_pb.toCommSq).app (pol.sheaf T x).obj ≫
        (pushforward z.of.obj.curve.toBase).map
          (pol.pullbackIso (a₁ ≫ a₂) z x (u₁ ≫ u₂) h_pb h_mark h_f).hom.hom =
      (pullbackComp a₁.left a₂.left).inv.app
          ((pushforward x.of.obj.curve.toBase).obj (pol.sheaf T x).obj) ≫
        (Scheme.Modules.pullback a₁.left).map
          ((pushforwardBaseChange h_pb2.toCommSq).app (pol.sheaf T x).obj ≫
            (pushforward y.of.obj.curve.toBase).map
              (pol.pullbackIso a₂ y x u₂ h_pb2 h_mark2 h_f2).hom.hom) ≫
          (pushforwardBaseChange h_pb1.toCommSq).app (pol.sheaf S y).obj ≫
            (pushforward z.of.obj.curve.toBase).map
              (pol.pullbackIso a₁ z y u₁ h_pb1 h_mark1 h_f1).hom.hom := by
  have e : (pol.pullbackIso (a₁ ≫ a₂) z x (u₁ ≫ u₂) h_pb h_mark h_f).hom.hom =
      (pullbackComp u₁ u₂).inv.app (pol.sheaf T x).obj ≫
        (Scheme.Modules.pullback u₁).map (pol.pullbackIso a₂ y x u₂ h_pb2 h_mark2 h_f2).hom.hom ≫
          (pol.pullbackIso a₁ z y u₁ h_pb1 h_mark1 h_f1).hom.hom := by
    rw [pol.pullbackIso_comp a₁ a₂ z y x u₁ u₂ h_pb1 h_mark1 h_f1 h_pb2 h_mark2 h_f2
      h_pb h_mark h_f]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv,
      ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
      InvertibleSheaf.pullback_map, Category.assoc]
    rfl
  rw [e]
  exact directImageBaseChange_comp h_pb2.toCommSq h_pb1.toCommSq h_pb.toCommSq
    (pol.sheaf T x).obj (pol.sheaf S y).obj (pol.sheaf R z).obj
    (pol.pullbackIso a₂ y x u₂ h_pb2 h_mark2 h_f2).hom.hom
    (pol.pullbackIso a₁ z y u₁ h_pb1 h_mark1 h_f1).hom.hom

/-- The base change map of the polarized direct image along identities is the identity
comparison. -/
@[blueprint "HodgeAtoms.Stack.polBaseChange_id"]
theorem polBaseChange_id (S : Over B) (y : MarkedMapObject Y.hom S.hom n)
    (h_pb : IsPullback (𝟙 y.of.obj.curve.total) y.of.obj.curve.toBase y.of.obj.curve.toBase
      (𝟙 S : S ⟶ S).left)
    (h_mark : ∀ i : Fin n, y.of.obj.curve.marking i ≫ 𝟙 y.of.obj.curve.total =
      (𝟙 S : S ⟶ S).left ≫ y.of.obj.curve.marking i)
    (h_f : 𝟙 y.of.obj.curve.total ≫ (y.of.obj.map ≫ pullback.fst _ _) =
      y.of.obj.map ≫ pullback.fst _ _) :
    (pushforwardBaseChange h_pb.toCommSq).app (pol.sheaf S y).obj ≫
        (pushforward y.of.obj.curve.toBase).map
          (pol.pullbackIso (𝟙 S) y y (𝟙 _) h_pb h_mark h_f).hom.hom =
      (pullbackId S.left).hom.app
        ((pushforward y.of.obj.curve.toBase).obj (pol.sheaf S y).obj) := by
  have e : (pol.pullbackIso (𝟙 S) y y (𝟙 _) h_pb h_mark h_f).hom.hom =
      (pullbackId y.of.obj.curve.total).hom.app (pol.sheaf S y).obj := by
    rw [pol.pullbackIso_id S y h_pb h_mark h_f]
    simp only [Iso.app_hom, InvertibleSheaf.pullbackId_hom_app_hom]
    exact Category.id_comp _
  rw [e]
  exact directImageBaseChange_id h_pb.toCommSq (pol.sheaf S y).obj

/-- Over the identity of the base, the base change map of the polarized direct image is the direct
image of the pullback of sections along the map of curves. -/
@[blueprint "HodgeAtoms.Stack.polBaseChange_over_id"]
theorem polBaseChange_over_id (S : Over B) (w v : MarkedMapObject Y.hom S.hom n)
    (c : w.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (h_pb : IsPullback c w.of.obj.curve.toBase v.of.obj.curve.toBase (𝟙 S : S ⟶ S).left)
    (h_mark : ∀ i : Fin n, w.of.obj.curve.marking i ≫ c =
      (𝟙 S : S ⟶ S).left ≫ v.of.obj.curve.marking i)
    (h_f : c ≫ (v.of.obj.map ≫ pullback.fst _ _) = w.of.obj.map ≫ pullback.fst _ _)
    (h_base : c ≫ v.of.obj.curve.toBase = w.of.obj.curve.toBase) :
    (pullbackId S.left).inv.app ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj) ≫
        (pushforwardBaseChange h_pb.toCommSq).app (pol.sheaf S v).obj ≫
          (pushforward w.of.obj.curve.toBase).map
            (pol.pullbackIso (𝟙 S) w v c h_pb h_mark h_f).hom.hom =
      (pushforward v.of.obj.curve.toBase).map
          ((pullbackPushforwardAdjunction c).unit.app (pol.sheaf S v).obj ≫
            (pushforward c).map (pol.pullbackIso (𝟙 S) w v c h_pb h_mark h_f).hom.hom) ≫
        (pushforwardComp c v.of.obj.curve.toBase).hom.app (pol.sheaf S w).obj ≫
          (pushforwardCongr h_base).hom.app (pol.sheaf S w).obj := by
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext s
  have h1 : (((pullbackId S.left).inv.app
        ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj)).app U) s =
      Scheme.Hom.pullbackSections (𝟙 S.left)
        ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj) U s := by
    conv_lhs => rw [← Scheme.Hom.pullbackSections_id
      ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj) U s]
    have hh : ((pullbackId S.left).hom.app
          ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj)).app U ≫
        ((pullbackId S.left).inv.app
          ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj)).app U = 𝟙 _ := by
      rw [← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id_app]
      rfl
    exact congrArg (fun k => (ConcreteCategory.hom k)
      (Scheme.Hom.pullbackSections (𝟙 S.left)
        ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj) U s)) hh
  have h2 := pushforwardBaseChange_app_app_pullbackSections h_pb.toCommSq (pol.sheaf S v).obj U s
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, pushforward_map_app,
    pushforwardComp_hom_app_app, pushforwardCongr_hom_app_app]
  erw [h1, h2]
  have nat : ∀ (P : (Scheme.Modules.pullback c).obj (pol.sheaf S v).obj ⟶ (pol.sheaf _ w).obj)
      {V W : w.of.obj.curve.total.Opens} (i : W ⟶ V)
      (x : Γ((Scheme.Modules.pullback c).obj (pol.sheaf S v).obj, V)),
      (ConcreteCategory.hom (P.app W))
          ((ConcreteCategory.hom (((Scheme.Modules.pullback c).obj
            (pol.sheaf S v).obj).presheaf.map i.op)) x) =
        (ConcreteCategory.hom ((pol.sheaf _ w).obj.presheaf.map i.op))
          ((ConcreteCategory.hom (P.app V)) x) :=
    fun P _ _ i x => PresheafOfModules.naturality_apply P.val i.op x
  refine (nat (pol.pullbackIso (𝟙 S) w v c h_pb h_mark h_f).hom.hom _ _).trans ?_
  erw [Scheme.Hom.pullbackSections_apply]
  rfl

/-- The adjoint form of the base change map of the polarized direct image. -/
@[blueprint "HodgeAtoms.Stack.polBaseChange_adjoint"]
theorem polBaseChange_adjoint {S T : Over B} (a : T ⟶ S)
    (w : MarkedMapObject Y.hom T.hom n) (v : MarkedMapObject Y.hom S.hom n)
    (c : w.of.obj.curve.total ⟶ v.of.obj.curve.total)
    (h_pb : IsPullback c w.of.obj.curve.toBase v.of.obj.curve.toBase a.left)
    (h_mark : ∀ i : Fin n, w.of.obj.curve.marking i ≫ c = a.left ≫ v.of.obj.curve.marking i)
    (h_f : c ≫ (v.of.obj.map ≫ pullback.fst _ _) = w.of.obj.map ≫ pullback.fst _ _) :
    (pullbackPushforwardAdjunction a.left).unit.app
          ((pushforward v.of.obj.curve.toBase).obj (pol.sheaf S v).obj) ≫
        (pushforward a.left).map ((pushforwardBaseChange h_pb.toCommSq).app (pol.sheaf S v).obj ≫
          (pushforward w.of.obj.curve.toBase).map (pol.pullbackIso a w v c h_pb h_mark h_f).hom.hom) =
      (pushforward v.of.obj.curve.toBase).map
          ((pullbackPushforwardAdjunction c).unit.app (pol.sheaf S v).obj ≫
            (pushforward c).map (pol.pullbackIso a w v c h_pb h_mark h_f).hom.hom) ≫
        (pushforwardComp c v.of.obj.curve.toBase).hom.app (pol.sheaf T w).obj ≫
          (pushforwardCongr h_pb.w).hom.app (pol.sheaf T w).obj ≫
            (pushforwardComp w.of.obj.curve.toBase a.left).inv.app (pol.sheaf T w).obj := by
  rw [Functor.map_comp, ← Category.assoc, unit_comp_pushforward_map_pushforwardBaseChange_app]
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext s
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, pushforward_map_app,
    pushforwardComp_hom_app_app, pushforwardComp_inv_app_app, pushforwardCongr_hom_app_app]
  have nat : ∀ (P : (Scheme.Modules.pullback c).obj (pol.sheaf S v).obj ⟶ (pol.sheaf _ w).obj)
      {V W : w.of.obj.curve.total.Opens} (i : W ⟶ V)
      (x : Γ((Scheme.Modules.pullback c).obj (pol.sheaf S v).obj, V)),
      (ConcreteCategory.hom (P.app W))
          ((ConcreteCategory.hom (((Scheme.Modules.pullback c).obj
            (pol.sheaf S v).obj).presheaf.map i.op)) x) =
        (ConcreteCategory.hom ((pol.sheaf _ w).obj.presheaf.map i.op))
          ((ConcreteCategory.hom (P.app V)) x) :=
    fun P _ _ i x => PresheafOfModules.naturality_apply P.val i.op x
  refine (nat (pol.pullbackIso a w v c h_pb h_mark h_f).hom.hom _ _).trans ?_
  rfl

end HodgeAtoms.Stack
