module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {𝒳 : StackOver S}
  {U : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
  {a b : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X}

private theorem eqToIso_inv' {C : Type*} [Category C] {X Y : C} (p : X = Y) :
    (eqToIso p).inv = eqToHom p.symm := by
  cases p
  rfl

private theorem objOf_fst_eq' (R : SpaceRep a b) {T : Scheme.{u}} (x : R.space.obj (op T)) :
    (R.objOf x).fst = mapObj (R.toSource.app (op T) x) :=
  (mapObj_eq _).symm ▸ ULift.ext (Discrete.ext (R.toSource_app (op T) x).symm)

private theorem objOf_snd_eq' (R : SpaceRep a b) {T : Scheme.{u}} (x : R.space.obj (op T)) :
    (R.objOf x).snd = mapObj (R.toBase.app (op T) x) :=
  (mapObj_eq _).symm ▸ ULift.ext (Discrete.ext (R.toBase_app (op T) x).symm)

private theorem castIso_eq' {T : Scheme.{u}} {u : T ⟶ U.left.obj}
    {c d : CategoricalPullback (a.app (.mk (op T))).toFunctor (b.app (.mk (op T))).toFunctor}
    (hc1 : c.fst = mapObj u) (hc2 : c.snd = mapObj u)
    (hd1 : d.fst = mapObj u) (hd2 : d.snd = mapObj u) (e : c ≅ d) :
    (eqToIso (congrArg (a.app (.mk (op T))).toFunctor.obj hc1)).symm ≪≫ c.iso ≪≫
        eqToIso (congrArg (b.app (.mk (op T))).toFunctor.obj hc2) =
      (eqToIso (congrArg (a.app (.mk (op T))).toFunctor.obj hd1)).symm ≪≫ d.iso ≪≫
        eqToIso (congrArg (b.app (.mk (op T))).toFunctor.obj hd2) := by
  obtain ⟨x1, y1, e1⟩ := c
  obtain ⟨x2, y2, e2⟩ := d
  cases hc1
  cases hc2
  cases hd1
  cases hd2
  have hfst : e.hom.fst = 𝟙 _ := Discrete.hom_eq
  have hsnd : e.hom.snd = 𝟙 _ := Discrete.hom_eq
  have hw := e.hom.w
  rw [hfst, hsnd] at hw
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso_inv', CategoryTheory.eqToIso.hom]
  erw [show eqToHom (congrArg (a.app (.mk (op T))).toFunctor.obj (Eq.refl (mapObj u))).symm = 𝟙 _ from
        eqToHom_refl _ _,
    show eqToHom (congrArg (b.app (.mk (op T))).toFunctor.obj (Eq.refl (mapObj u))) = 𝟙 _ from
        eqToHom_refl _ _]
  erw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at hw
  exact hw.symm

private theorem objOf_pointOf_iso' (R : SpaceRep a b) {T : Scheme.{u}}
    (c : CategoricalPullback (a.app (.mk (op T))).toFunctor (b.app (.mk (op T))).toFunctor) :
    Nonempty (R.objOf (R.pointOf c) ≅ c) := by
  haveI := R.isEquivalence (op T)
  exact ⟨(R.equiv (op T)).asEquivalence.counitIso.app c⟩

private theorem ι_app_injective' (R : SpaceRep a b) {T : Scheme.{u}} :
    Function.Injective ((Limits.equalizer.ι R.toSource R.toBase).app (op T)) := by
  haveI : Mono ((Limits.equalizer.ι R.toSource R.toBase).app (op T)) :=
    inferInstanceAs (Mono ((Limits.equalizer.ι R.toSource R.toBase).app (op T)))
  exact CategoryTheory.injective_of_mono _

/-- The fibre isomorphism attached to a section of `Isom_U(a, b)` over `u`, via `R.objOf`. -/
noncomputable def fwdIso' (R : SpaceRep a b) {T : Scheme.{u}} (u : T ⟶ U.left.obj)
    (s : {s : R.isomSpace.obj (op T) // R.isomToBase.app (op T) s = u}) :
    (a.app (.mk (op T))).toFunctor.obj
        (mapObj u) ≅
      (b.app (.mk (op T))).toFunctor.obj
        (mapObj u) := by
  set x := (Limits.equalizer.ι R.toSource R.toBase).app (op T) s.val with hx_def
  have hEq : R.toSource.app (op T) x = R.toBase.app (op T) x :=
    ConcreteCategory.congr_hom (congrArg
      (fun η : R.isomSpace ⟶ yoneda.obj U.left.obj => η.app (op T))
      (Limits.equalizer.condition R.toSource R.toBase)) s.val
  have hbase : R.toBase.app (op T) x = u := s.property
  have hf : (R.objOf x).fst = mapObj u :=
    (objOf_fst_eq' R x).trans (congrArg mapObj (hEq.trans hbase))
  have hs : (R.objOf x).snd = mapObj u :=
    (objOf_snd_eq' R x).trans (congrArg mapObj hbase)
  exact (eqToIso (congrArg (a.app (.mk (op T))).toFunctor.obj hf)).symm ≪≫
    (R.objOf x).iso ≪≫ eqToIso (congrArg (b.app (.mk (op T))).toFunctor.obj hs)

/-- The section over `u` obtained by applying the inverse pointwise map to `(u, i)`. -/
noncomputable def invSec' (R : SpaceRep a b) {T : Scheme.{u}} (u : T ⟶ U.left.obj)
    (i : (a.app (.mk (op T))).toFunctor.obj (mapObj u) ≅
      (b.app (.mk (op T))).toFunctor.obj (mapObj u)) :
    {s : R.isomSpace.obj (op T) // R.isomToBase.app (op T) s = u} :=
  ⟨(isomPointwiseInv R).app (op T) ⟨u, i⟩, isomPointwiseInv_toBase_app R (op T) u i⟩

/-- Transport along the representing equivalence: sections of the relative Isom presheaf
`Isom_U(a, b)` over `T` lying over `u : T ⟶ U` correspond bijectively to isomorphisms in the
fibre of `𝒳` over `T` between the values of `a` and `b` at `u`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_isom_points.equiv_transport_iso"]
noncomputable def equiv_transport_iso (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (𝒳 : StackOver S) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (a b : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X)
    (R : SpaceRep a b) (T : Scheme.{u}) (u : T ⟶ U.left.obj) :
    {s : R.isomSpace.obj (op T) // R.isomToBase.app (op T) s = u} ≃
      ((a.app (.mk (op T))).toFunctor.obj
          ⟨⟨u⟩⟩ ≅
        (b.app (.mk (op T))).toFunctor.obj
          ⟨⟨u⟩⟩) := by
  refine Equiv.trans ?_ (Equiv.cast (mapObjIso_eq a b u u))
  have hEqSelf : ∀ {C : Type (u + 1)} [Category.{u} C] {Y : C} (p : Y = Y), eqToHom p = 𝟙 Y :=
    fun p => eqToHom_refl _ _
  refine ⟨fwdIso' R u, invSec' R u, ?_, ?_⟩
  · intro s
    apply Subtype.ext
    apply ι_app_injective' R
    have hInv : (Limits.equalizer.ι R.toSource R.toBase).app (op T)
        (invSec' R u (fwdIso' R u s)).val =
        R.pointOf ⟨mapObj u, mapObj u, fwdIso' R u s⟩ :=
      isomPointwiseInv_ι_app R (op T) ⟨u, fwdIso' R u s⟩
    rw [hInv]
    set x := (Limits.equalizer.ι R.toSource R.toBase).app (op T) s.val with hx_def
    have hEq : R.toSource.app (op T) x = R.toBase.app (op T) x :=
      ConcreteCategory.congr_hom (congrArg
        (fun η : R.isomSpace ⟶ yoneda.obj U.left.obj => η.app (op T))
        (Limits.equalizer.condition R.toSource R.toBase)) s.val
    have hbase : R.toBase.app (op T) x = u := s.property
    have hf : (R.objOf x).fst = mapObj u :=
      (objOf_fst_eq' R x).trans (congrArg mapObj (hEq.trans hbase))
    have hs : (R.objOf x).snd = mapObj u :=
      (objOf_snd_eq' R x).trans (congrArg mapObj hbase)
    have hiso : Nonempty ((⟨mapObj u, mapObj u, fwdIso' R u s⟩ :
        CategoricalPullback (a.app (.mk (op T))).toFunctor
          (b.app (.mk (op T))).toFunctor) ≅ R.objOf x) := by
      refine ⟨CategoricalPullback.mkIso (eqToIso hf.symm) (eqToIso hs.symm) ?_⟩
      simp only [fwdIso', eqToHom_map, CategoryTheory.eqToIso.hom, Iso.trans_hom, Iso.symm_hom,
        eqToIso_inv', Category.assoc, eqToHom_trans, hEqSelf, Category.id_comp, Category.comp_id]
      rfl
    exact (R.pointOf_eq_iff.mpr hiso).trans (R.pointOf_objOf x)
  · intro i
    let s := invSec' R u i
    let x := (Limits.equalizer.ι R.toSource R.toBase).app (op T) s.val
    have hEq : R.toSource.app (op T) x = R.toBase.app (op T) x :=
      ConcreteCategory.congr_hom (congrArg
        (fun η : R.isomSpace ⟶ yoneda.obj U.left.obj => η.app (op T))
        (Limits.equalizer.condition R.toSource R.toBase)) s.val
    have hbase : R.toBase.app (op T) x = u := s.property
    have hf : (R.objOf x).fst = mapObj u :=
      (objOf_fst_eq' R x).trans (congrArg mapObj (hEq.trans hbase))
    have hs : (R.objOf x).snd = mapObj u :=
      (objOf_snd_eq' R x).trans (congrArg mapObj hbase)
    obtain ⟨e⟩ := objOf_pointOf_iso' R
      (⟨mapObj u, mapObj u, i⟩ :
        CategoricalPullback (a.app (.mk (op T))).toFunctor (b.app (.mk (op T))).toFunctor)
    have hInv : (Limits.equalizer.ι R.toSource R.toBase).app (op T)
        (invSec' R u i).val =
        R.pointOf ⟨mapObj u, mapObj u, i⟩ :=
      isomPointwiseInv_ι_app R (op T) ⟨u, i⟩
    have hcast := castIso_eq' hf hs rfl rfl
      (eqToIso (congrArg R.objOf hInv) ≪≫ e)
    simp only [fwdIso']
    exact hcast.trans (by simp)

/-- Naturality of the transport equivalence: restricting a section of `Isom_U(a, b)` along
`v` corresponds under `equiv_transport_iso` to transporting the fibre isomorphism along `v`. -/
theorem fwdIso'_naturality (R : SpaceRep a b) {T₁ T₂ : Scheme.{u}} (v : T₂ ⟶ T₁)
    (u₁ : T₁ ⟶ U.left.obj) (u₂ : T₂ ⟶ U.left.obj) (h : u₂ = v ≫ u₁)
    (s : {s : R.isomSpace.obj (op T₁) // R.isomToBase.app (op T₁) s = u₁}) :
    (equiv_transport_iso B S hS 𝒳 U a b R T₂ u₂).toFun
        ⟨R.isomSpace.map (op v) s.val, by
          show R.isomToBase.app (op T₂) (R.isomSpace.map (op v) s.val) = u₂
          rw [h]
          simp [NatTrans.naturality_apply, s.property]⟩ =
      cast (congrArg (fun q : T₂ ⟶ U.left.obj =>
          (a.app (.mk (op T₂))).toFunctor.obj ⟨⟨q⟩⟩ ≅
            (b.app (.mk (op T₂))).toFunctor.obj ⟨⟨q⟩⟩) h.symm)
        (cast (mapObjIso_eq a b (v ≫ u₁) (v ≫ u₁))
          (transpIso (α := a) (β := b) v
            (cast (mapObjIso_eq a b u₁ u₁).symm
              ((equiv_transport_iso B S hS 𝒳 U a b R T₁ u₁).toFun s)))) := by
  subst h
  have happ {T : Scheme.{u}} (p : T ⟶ U.left.obj)
      (t : {s : R.isomSpace.obj (op T) // R.isomToBase.app (op T) s = p}) :
      (isomPointwiseHom R).app (op T) t.val =
        (⟨p, fwdIso' R p t⟩ : (isomPointwise a b).obj (op T)) := by
    let x := (Limits.equalizer.ι R.toSource R.toBase).app (op T) t.val
    have hEq : R.toSource.app (op T) x = R.toBase.app (op T) x :=
      ConcreteCategory.congr_hom (congrArg
        (fun η : R.isomSpace ⟶ yoneda.obj U.left.obj => η.app (op T))
        (Limits.equalizer.condition R.toSource R.toBase)) t.val
    have hbase : R.toBase.app (op T) x = p := t.property
    have hf : (R.objOf x).fst = mapObj p :=
      (objOf_fst_eq' R x).trans (congrArg mapObj (hEq.trans hbase))
    have hs : (R.objOf x).snd = mapObj p :=
      (objOf_snd_eq' R x).trans (congrArg mapObj hbase)
    exact isomPointwiseHom_app R (op T) t.val t.property hf hs
  have ht : R.isomToBase.app (op T₂) (R.isomSpace.map (op v) s.val) = v ≫ u₁ := by
    simp [NatTrans.naturality_apply, s.property]
  have hnat := ConcreteCategory.congr_hom ((isomPointwiseHom R).naturality (op v)) s.val
  change (isomPointwiseHom R).app (op T₂) (R.isomSpace.map (op v) s.val) =
    (isomPointwise a b).map (op v) ((isomPointwiseHom R).app (op T₁) s.val) at hnat
  rw [happ u₁ s, happ (v ≫ u₁) ⟨_, ht⟩, isomPointwise_map_apply] at hnat
  have hIso : fwdIso' R (v ≫ u₁) ⟨R.isomSpace.map (op v) s.val, ht⟩ =
      transpIso (α := a) (β := b) v (fwdIso' R u₁ s) :=
    eq_of_heq (Sigma.mk.inj hnat).2
  change cast (mapObjIso_eq a b (v ≫ u₁) (v ≫ u₁)) (fwdIso' R (v ≫ u₁) ⟨_, ht⟩) =
    cast (mapObjIso_eq a b (v ≫ u₁) (v ≫ u₁))
      (transpIso (α := a) (β := b) v
        (cast (mapObjIso_eq a b u₁ u₁).symm (cast (mapObjIso_eq a b u₁ u₁) (fwdIso' R u₁ s))))
  rw [cast_cast, cast_eq, hIso]

end HodgeAtoms.Stack.StacksBridge
