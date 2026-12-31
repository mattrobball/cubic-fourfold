module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import Mathlib.CategoryTheory.Sites.Descent.DescentData

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Restriction of a pair of morphisms with a common source in the total category: the source is
the restriction of `y₁` along `u`, mapped to `y₁` canonically and to `y₂` by `e` over `v`. -/
private theorem exists_restrict_span (Q : SchPseudofunctor.{u}) {M₀ T₀ W W' : Scheme.{u}}
    (y₁ : Q.obj ⟨op M₀⟩) (y₂ : Q.obj ⟨op T₀⟩) (u : W ⟶ M₀) (v : W ⟶ T₀) (h : W' ⟶ W)
    (e : (Q.map u.op.toLoc).toFunctor.obj y₁ ⟶ (Q.map v.op.toLoc).toFunctor.obj y₂) :
    ∃ κ : (⟨W', (Q.map (h ≫ u).op.toLoc).toFunctor.obj y₁⟩ : CoGrothendieck Q) ⟶
        ⟨W, (Q.map u.op.toLoc).toFunctor.obj y₁⟩, κ.base = h ∧
      κ ≫ (⟨u, 𝟙 _⟩ : (⟨W, (Q.map u.op.toLoc).toFunctor.obj y₁⟩ : CoGrothendieck Q) ⟶ ⟨M₀, y₁⟩) =
        ⟨h ≫ u, 𝟙 _⟩ ∧
      κ ≫ (⟨v, e⟩ : (⟨W, (Q.map u.op.toLoc).toFunctor.obj y₁⟩ : CoGrothendieck Q) ⟶ ⟨T₀, y₂⟩) =
        ⟨h ≫ v, LocallyDiscreteOpToCat.pullHom (F := Q) e h (h ≫ u) (h ≫ v) rfl rfl⟩ := by
  refine ⟨⟨h, (Q.mapComp u.op.toLoc h.op.toLoc).hom.toNatTrans.app y₁⟩, rfl, ?_, ?_⟩
  · refine CoGrothendieck.Hom.ext _ _ rfl ?_
    simp
  · refine CoGrothendieck.Hom.ext _ _ rfl ?_
    simp [LocallyDiscreteOpToCat.pullHom, Pseudofunctor.mapComp'_eq_mapComp]

/-- The pair of morphisms of `exists_restrict_span` obtained from two morphisms of the total
category with a common source `q`, restricted along a morphism to the base of `q`. -/
private theorem exists_span_of_maps (X : StackInGroupoids.{u})
    {q x v : CoGrothendieck X.toSchPseudofunctor} (z : q ⟶ x) (z' : q ⟶ v)
    [IsIso z'.fiber] {W' : Scheme.{u}} (h : W' ⟶ q.base) :
    ∃ e : (⟨W', (X.toSchPseudofunctor.map (h ≫ z'.base).op.toLoc).toFunctor.obj v.fiber⟩ :
        CoGrothendieck X.toSchPseudofunctor) ⟶ q, e.base = h ∧
      e ≫ z' = ⟨h ≫ z'.base, 𝟙 _⟩ ∧
      e ≫ z = ⟨h ≫ z.base, LocallyDiscreteOpToCat.pullHom (F := X.toSchPseudofunctor)
        (inv z'.fiber ≫ z.fiber) h (h ≫ z'.base) (h ≫ z.base) rfl rfl⟩ := by
  let Q := X.toSchPseudofunctor
  refine ⟨⟨h, (Q.mapComp z'.base.op.toLoc h.op.toLoc).hom.toNatTrans.app v.fiber ≫
    (Q.map h.op.toLoc).toFunctor.map (inv z'.fiber)⟩, rfl, ?_, ?_⟩
  · refine CoGrothendieck.Hom.ext _ _ rfl ?_
    simp [Q]
  · refine CoGrothendieck.Hom.ext _ _ rfl ?_
    simp [Q, LocallyDiscreteOpToCat.pullHom, Pseudofunctor.mapComp'_eq_mapComp]

/-- The isomorphism of a restricted object of the 2-fibre product of two classifying morphisms is
the restriction of its isomorphism. -/
private theorem twoFiberProduct_map_iso_hom' (Q : SchPseudofunctor.{u})
    {M₀ T₀ W W' : Scheme.{u}} (y₁ : Q.obj ⟨op M₀⟩) (y₂ : Q.obj ⟨op T₀⟩)
    (u : W ⟶ M₀) (v : W ⟶ T₀) (h : W' ⟶ W)
    (e : ((yonedaPullbackObj.{u + 1} Q M₀ y₁).app ⟨op W⟩).toFunctor.obj ⟨⟨u⟩⟩ ≅
      ((yonedaPullbackObj.{u + 1} Q T₀ y₂).app ⟨op W⟩).toFunctor.obj ⟨⟨v⟩⟩) :
    ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
        (yonedaPullbackObj.{u + 1} Q M₀ y₁) (yonedaPullbackObj.{u + 1} Q T₀ y₂) h.op).obj
        ⟨⟨⟨u⟩⟩, ⟨⟨v⟩⟩, e⟩).iso.hom =
      LocallyDiscreteOpToCat.pullHom (F := Q) e.hom h (h ≫ u) (h ≫ v) rfl rfl := by
  rw [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom]
  dsimp only [LocallyDiscreteOpToCat.pullHom]
  have h1 : ((yonedaPullbackObj.{u + 1} Q M₀ y₁).naturality h.op.toLoc).hom.toNatTrans.app ⟨⟨u⟩⟩ =
      (Q.mapComp' u.op.toLoc h.op.toLoc (h ≫ u).op.toLoc rfl).hom.toNatTrans.app y₁ :=
    yonedaPullbackNaturality_hom_toNatTrans_app.{u + 1} Q M₀ y₁ h.op.toLoc ⟨⟨u⟩⟩
  have h2 : ((yonedaPullbackObj.{u + 1} Q T₀ y₂).naturality h.op.toLoc).inv.toNatTrans.app ⟨⟨v⟩⟩ =
      (Q.mapComp' v.op.toLoc h.op.toLoc (h ≫ v).op.toLoc rfl).inv.toNatTrans.app y₂ :=
    yonedaPullbackNaturality_inv_toNatTrans_app.{u + 1} Q T₀ y₂ h.op.toLoc ⟨⟨v⟩⟩
  rw [h1, h2]
  rfl

/-- Isomorphic objects of the fibre of a 2-fibre product of two morphisms from schemes give the
same pair of morphisms in the total category. -/
private theorem exists_span_iso (Q : SchPseudofunctor.{u}) {M₀ T₀ W : Scheme.{u}}
    (y₁ : Q.obj ⟨op M₀⟩) (y₂ : Q.obj ⟨op T₀⟩)
    (o o' : CategoricalPullback ((yonedaPullbackObj.{u + 1} Q M₀ y₁).app ⟨op W⟩).toFunctor
      ((yonedaPullbackObj.{u + 1} Q T₀ y₂).app ⟨op W⟩).toFunctor) (l : o ≅ o') :
    ∃ j : (⟨W, (Q.map o.fst.down.as.op.toLoc).toFunctor.obj y₁⟩ : CoGrothendieck Q) ⟶
        ⟨W, (Q.map o'.fst.down.as.op.toLoc).toFunctor.obj y₁⟩, j.base = 𝟙 _ ∧
      j ≫ (⟨o'.fst.down.as, 𝟙 _⟩ : (⟨W, (Q.map o'.fst.down.as.op.toLoc).toFunctor.obj y₁⟩ :
        CoGrothendieck Q) ⟶ ⟨M₀, y₁⟩) = ⟨o.fst.down.as, 𝟙 _⟩ ∧
      j ≫ (⟨o'.snd.down.as, o'.iso.hom⟩ :
        (⟨W, (Q.map o'.fst.down.as.op.toLoc).toFunctor.obj y₁⟩ : CoGrothendieck Q) ⟶ ⟨T₀, y₂⟩) =
          ⟨o.snd.down.as, o.iso.hom⟩ := by
  have h : o = o' := by
    obtain ⟨⟨⟨f⟩⟩, ⟨⟨g⟩⟩, i₁⟩ := o
    obtain ⟨⟨⟨f'⟩⟩, ⟨⟨g'⟩⟩, i₂⟩ := o'
    obtain rfl : f = f' := congrArg (fun a => a.down.as) (IsDiscrete.eq_of_hom l.hom.fst)
    obtain rfl : g = g' := congrArg (fun a => a.down.as) (IsDiscrete.eq_of_hom l.hom.snd)
    have hw := l.hom.w
    rw [Subsingleton.elim l.hom.fst (𝟙 _), Subsingleton.elim l.hom.snd (𝟙 _),
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at hw
    have hi : i₁ = i₂ := Iso.ext (((Category.comp_id _).symm.trans hw.symm).trans
      (Category.id_comp _))
    rw [hi]
  subst h
  exact ⟨𝟙 _, rfl, Category.id_comp _, Category.id_comp _⟩

/-- The object of the 2-fibre product attached to a restricted point of a representing space is the
restriction of the object attached to the point. -/
private theorem objOf_map_iso {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t) {U W : Scheme.{u}}
    (x : R.space.obj (op U)) (k : W ⟶ U) :
    Nonempty (R.objOf (R.space.map k.op x) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t k.op).obj (R.objOf x)) := by
  let niso := (R.naturality k.op).app (ULift.up (Discrete.mk x))
  have hlhs : R.objOf (R.space.map k.op x) =
      (((Pseudofunctor.ofPresheaf.{u + 1} R.space).map k.op.toLoc).toFunctor ⋙
        R.equiv (op W)).obj (ULift.up (Discrete.mk x)) := R.objOf_eq (R.space.map k.op x)
  have hrhs : (R.equiv (op U) ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t k.op).obj
        (ULift.up (Discrete.mk x)) =
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t k.op).obj (R.objOf x) :=
    congrArg (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t k.op).obj (R.objOf_eq x).symm
  exact ⟨eqToIso hlhs ≪≫ niso ≪≫ eqToIso hrhs⟩

/-- The overlap of an étale chart `v` of a stack with an object `x`: an object `w` over a scheme
étale over the base of `x`, with morphisms to `x` and to `v`, through which every object with
morphisms to `x` and `v` factors étale locally. -/
theorem exists_etale_overlap {X : StackInGroupoids.{u}} (v x : CoGrothendieck X.toSchPseudofunctor)
    (hv : IsRepresentableWith (HoldsViaSome @Etale)
      ((StackInGroupoids.yonedaEquiv v.base X).inverse.obj v.fiber)) :
    ∃ (w : CoGrothendieck X.toSchPseudofunctor) (s : w ⟶ x) (s' : w ⟶ v), Etale s.base ∧
      ∀ (q : CoGrothendieck X.toSchPseudofunctor) (z : q ⟶ x) (z' : q ⟶ v),
        ∃ (q₁ : CoGrothendieck X.toSchPseudofunctor) (e : q₁ ⟶ q) (k : q₁ ⟶ w),
          Etale e.base ∧ Surjective e.base ∧ k ≫ s = e ≫ z ∧ k ≫ s' = e ≫ z' := by
  let Q := X.toSchPseudofunctor
  let f := yonedaPullbackObj.{u + 1} Q v.base v.fiber
  let t := yonedaPullbackObj.{u + 1} Q x.base x.fiber
  obtain ⟨R, hR⟩ : ∃ R : SpaceRep f t, HoldsViaSome @Etale R.toBase :=
    ((isRepresentableWith_iff _).1 hv).2.2 x.base t
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).1 hR
  let y₀ : R.space.obj (op π.U) := yonedaEquiv π.a
  let o := R.objOf y₀
  have hsnd : o.snd.down.as = yoneda.preimage (π.a ≫ R.toBase) := by
    have h1 : R.toBase.app (op π.U) y₀ = yoneda.preimage (π.a ≫ R.toBase) := by
      apply yonedaEquiv.symm.injective
      have h₃ : R.toBase.app (op π.U) y₀ = yonedaEquiv (π.a ≫ R.toBase) :=
        (yonedaEquiv_comp π.a R.toBase).symm
      rw [h₃, Equiv.symm_apply_apply]
      exact (yoneda.map_preimage _).symm
    exact (SpaceRep.toBase_app R (op π.U) y₀).symm.trans h1
  let w : CoGrothendieck Q := ⟨π.U, (Q.map o.fst.down.as.op.toLoc).toFunctor.obj v.fiber⟩
  let s : w ⟶ x := ⟨o.snd.down.as, o.iso.hom⟩
  let s' : w ⟶ v := ⟨o.fst.down.as, 𝟙 _⟩
  refine ⟨w, s, s', by change Etale o.snd.down.as; rw [hsnd]; exact hπ, fun q z z' => ?_⟩
  have hz' : IsIso z'.fiber := (X.isGroupoid q.base).all_isIso _
  have hz : IsIso z.fiber := (X.isGroupoid q.base).all_isIso _
  let iz : (Q.map z'.base.op.toLoc).toFunctor.obj v.fiber ≅
      (Q.map z.base.op.toLoc).toFunctor.obj x.fiber := asIso (inv z'.fiber ≫ z.fiber)
  let c : CategoricalPullback (f.app ⟨op q.base⟩).toFunctor (t.app ⟨op q.base⟩).toFunctor :=
    ⟨⟨⟨z'.base⟩⟩, ⟨⟨z.base⟩⟩, iz⟩
  let y := R.pointOf c
  obtain ⟨lc⟩ := R.objOf_pointOf_iso c
  have ha := π.isEtaleAtlas
  have rep := ha.etale.rep
  let m : yoneda.obj q.base ⟶ R.space := yonedaEquiv.symm y
  let e := rep.snd m
  let k := yoneda.preimage (rep.fst m)
  have heE : Etale e := ha.etale.property_snd m
  have heS : Surjective e := ha.surjective.property_snd m
  have hpt : R.space.map k.op y₀ = R.space.map e.op y := by
    have h1 : R.space.map e.op y = yonedaEquiv (yoneda.map e ≫ m) := by
      rw [← yonedaEquiv_naturality, Equiv.apply_symm_apply]
    rw [h1, yonedaEquiv_naturality, yoneda.map_preimage, (rep.isPullback m).w]
  obtain ⟨l₁⟩ := objOf_map_iso R y₀ k
  obtain ⟨l₂⟩ := objOf_map_iso R y e
  let l : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t k.op).obj o ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t e.op).obj c :=
    l₁.symm ≪≫ eqToIso (congrArg R.objOf hpt) ≪≫ l₂ ≪≫
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t e.op).mapIso lc
  obtain ⟨j, hj, hj₁, hj₂⟩ := exists_span_iso Q v.fiber x.fiber _ _ l
  obtain ⟨κ, -, hκ₁, hκ₂⟩ := exists_restrict_span Q v.fiber x.fiber o.fst.down.as o.snd.down.as k
    o.iso.hom
  obtain ⟨e₁, he₁, he₂, he₃⟩ := exists_span_of_maps X z z' e
  have hio := twoFiberProduct_map_iso_hom' Q v.fiber x.fiber o.fst.down.as o.snd.down.as k o.iso
  have hic := twoFiberProduct_map_iso_hom' Q v.fiber x.fiber z'.base z.base e iz
  refine ⟨_, j ≫ e₁, κ, ?_, ?_, ?_, ?_⟩
  · change Etale (j.base ≫ e₁.base)
    rw [hj, he₁]
    infer_instance
  · change Surjective (j.base ≫ e₁.base)
    rw [hj, he₁]
    infer_instance
  · refine hκ₂.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (j ≫ ·) he₃).symm
    refine Eq.trans ?_ (Eq.trans hj₂.symm ?_)
    · exact congrArg (fun φ : (Q.map (k ≫ o.fst.down.as).op.toLoc).toFunctor.obj v.fiber ⟶
          (Q.map (k ≫ o.snd.down.as).op.toLoc).toFunctor.obj x.fiber =>
        (⟨k ≫ o.snd.down.as, φ⟩ : (⟨_, (Q.map (k ≫ o.fst.down.as).op.toLoc).toFunctor.obj
          v.fiber⟩ : CoGrothendieck Q) ⟶ x)) hio.symm
    · exact congrArg (fun φ : (Q.map (e ≫ z'.base).op.toLoc).toFunctor.obj v.fiber ⟶
          (Q.map (e ≫ z.base).op.toLoc).toFunctor.obj x.fiber =>
        j ≫ (⟨e ≫ z.base, φ⟩ : (⟨_, (Q.map (e ≫ z'.base).op.toLoc).toFunctor.obj
          v.fiber⟩ : CoGrothendieck Q) ⟶ x)) hic
  · refine hκ₁.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (j ≫ ·) he₂).symm
    exact hj₁.symm

end HodgeAtoms.Stack
