module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Comma.Over.Basic
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Representations of the coordinate tests assemble on their presheaf wide
pullback whenever that wide pullback is an algebraic space. -/
@[blueprint "space_rep_for_indexed_power"]
theorem spaceRepForIndexedPower {F G : SchPseudofunctor.{u}} (f : F.StrongTrans G)
    {I : Type} (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans
      (G.comp (catPower I))) :
    ∃ tests : I → (schemeStack T).toSchPseudofunctor.StrongTrans G,
      (∀ (i : I) (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : (schemeStack T).toSchPseudofunctor.obj b),
        ((tests i).app b).toFunctor.obj x = ((t.app b).toFunctor.obj x) i) ∧
      ∀ (R : ∀ i, SpaceRep f (tests i)),
        IsAlgebraicSpace (widePullback (yoneda.obj T) (fun i => (R i).space)
          (fun i => (R i).toBase)) →
        ∃ W : SpaceRep (relativeCechPowerHom I f) t,
          Over.mk W.toBase =
            Over.mk (WidePullback.base (objs := fun i => (R i).space)
              (fun i => (R i).toBase)) := by
  classical
  -- The i-th test is t projected on objects, arrows and the naturality cells.
  let tests : I → (schemeStack T).toSchPseudofunctor.StrongTrans G := fun i =>
    { app := fun b => ((t.app b).toFunctor ⋙
        Pi.eval (fun _ : I => G.obj b) i).toCatHom
      naturality := fun v =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun x =>
            { hom := (t.naturality v).hom.toNatTrans.app x i
              inv := (t.naturality v).inv.toNatTrans.app x i
              hom_inv_id := congrFun (Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality v) x) i
              inv_hom_id := congrFun (Cat.Hom.inv_hom_id_toNatTrans_app (t.naturality v) x) i })
          (fun {_ _} g => congrFun ((t.naturality v).hom.toNatTrans.naturality g) i))
      naturality_naturality := by
        intro a b k l e
        obtain rfl : k = l := LocallyDiscrete.eq_of_hom e
        obtain rfl : e = 𝟙 k := Subsingleton.elim _ _
        rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
        ext x
        let v := (t.naturality k).hom.toNatTrans.app x i
        change (t.app b).toFunctor.map (𝟙 _) i ≫ v = v ≫ 𝟙 _
        rw [CategoryTheory.Functor.map_id]
        exact (Category.id_comp v).trans (Category.comp_id v).symm
      naturality_id := by
        intro b
        ext x
        have ht := congrArg (fun m => m.toNatTrans.app x i) (t.naturality_id b)
        let v := (t.naturality (𝟙 b)).hom.toNatTrans.app x i
        let w := (G.mapId b).hom.toNatTrans.app (((t.app b).toFunctor.obj x) i)
        let y := (schemeStack T).toSchPseudofunctor
        let r := (y.mapId b).hom.toNatTrans.app x
        change v ≫ (w ≫ 𝟙 _) = (t.app b).toFunctor.map r i ≫ 𝟙 _ ≫ 𝟙 _ at ht
        change v ≫ w = (t.app b).toFunctor.map r i ≫ 𝟙 _ ≫ 𝟙 _
        erw [Category.comp_id w] at ht
        exact ht
      naturality_comp := by
        intro a b c v w
        ext x
        have ht := congrArg (fun m => m.toNatTrans.app x i) (t.naturality_comp v w)
        let l := (t.naturality (v ≫ w)).hom.toNatTrans.app x i
        let q := (G.mapComp v w).hom.toNatTrans.app (((t.app a).toFunctor.obj x) i)
        let y := (schemeStack T).toSchPseudofunctor
        let r := (y.mapComp v w).hom.toNatTrans.app x
        let s := (t.naturality w).hom.toNatTrans.app ((y.map v).toFunctor.obj x) i
        let d := (G.map w).toFunctor.map ((t.naturality v).hom.toNatTrans.app x i)
        change l ≫ (q ≫ 𝟙 _) = (t.app c).toFunctor.map r i ≫ 𝟙 _ ≫ s ≫ 𝟙 _ ≫ d ≫ 𝟙 _ at ht
        change l ≫ q = (t.app c).toFunctor.map r i ≫ 𝟙 _ ≫ s ≫ 𝟙 _ ≫ d ≫ 𝟙 _
        erw [Category.comp_id q] at ht
        exact ht }
  refine ⟨tests, fun _ _ _ => rfl, ?_⟩
  intro R hR
  let W := widePullback (yoneda.obj T) (fun i => (R i).space) (fun i => (R i).toBase)
  let q : W ⟶ yoneda.obj T := WidePullback.base (objs := fun i => (R i).space)
    (fun i => (R i).toBase)
  let π : ∀ i, W ⟶ (R i).space := WidePullback.π (objs := fun i => (R i).space)
    (fun i => (R i).toBase)
  let C := fun b : Scheme.{u}ᵒᵖ =>
    CategoricalPullback ((relativeCechPowerHom I f).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  let D := fun (b : Scheme.{u}ᵒᵖ) (i : I) =>
    CategoricalPullback (f.app ⟨b⟩).toFunctor ((tests i).app ⟨b⟩).toFunctor
  let pr {b : Scheme.{u}ᵒᵖ} (i : I) (c : C b) : D b i :=
    ⟨c.fst i, c.snd,
      ⟨c.iso.hom i, c.iso.inv i, congrFun c.iso.hom_inv_id i, congrFun c.iso.inv_hom_id i⟩⟩
  let prMap {b : Scheme.{u}ᵒᵖ} (i : I) {c d : C b} (g : c ⟶ d) :
      pr i c ⟶ pr i d := ⟨g.fst i, g.snd, congrFun g.w i⟩
  have thin {b : Scheme.{u}ᵒᵖ} (c d : C b) : Subsingleton (c ⟶ d) := by
    refine ⟨fun g h => CategoricalPullback.hom_ext ?_ ?_⟩
    · funext i
      exact congrArg (fun k => k.fst) (((R i).subsingleton_hom b (pr i c) (pr i d)).elim
        (prMap i g) (prMap i h))
    · exact Discrete.hom_eq
  -- Objects over a common base with the same coordinate points are isomorphic.
  have glue {b : Scheme.{u}ᵒᵖ} (c d : C b) (e : c.snd = d.snd)
      (h : ∀ i, (R i).pointOf (pr i c) = (R i).pointOf (pr i d)) : Nonempty (c ≅ d) := by
    let a (i : I) := ((R i).pointOf_eq_iff.mp (h i)).some
    let l : c.fst ≅ d.fst :=
      { hom := fun i => (a i).hom.fst
        inv := fun i => (a i).inv.fst
        hom_inv_id := funext fun i => congrArg (fun m => m.fst) (a i).hom_inv_id
        inv_hom_id := funext fun i => congrArg (fun m => m.fst) (a i).inv_hom_id }
    refine ⟨CategoricalPullback.mkIso l (eqToIso e) ?_⟩
    funext i
    have w := (a i).hom.w
    have ew : (a i).hom.snd = (eqToIso e).hom := Discrete.hom_eq
    rw [ew] at w
    exact w
  -- A point of the wide pullback gives an object of each coordinate fibre.
  -- Move their second components to the common object of the discrete test stack.
  let B (b : Scheme.{u}ᵒᵖ) := Pseudofunctor.ofPresheaf.objEquiv.{u + 1}
    (P := yoneda.obj T) b
  let obj (b : Scheme.{u}ᵒᵖ) (x : W.obj b) (i : I) : D b i :=
    (R i).objOf ((π i).app b x)
  let sec (b : Scheme.{u}ᵒᵖ) (x : W.obj b) := (B b).symm (q.app b x)
  have es (b : Scheme.{u}ᵒᵖ) (x : W.obj b) (i : I) : (obj b x i).snd = sec b x := by
    apply (B b).injective
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
      ((R i).objOf ((π i).app b x)).snd = (B b) ((B b).symm (q.app b x))
    rw [Equiv.apply_symm_apply, ← SpaceRep.toBase_app]
    have hw : π i ≫ (R i).toBase = q :=
      WidePullback.π_arrow (objs := fun i => (R i).space) (fun i => (R i).toBase) i
    exact congrArg (fun k : W ⟶ yoneda.obj T => k.app b x) hw
  let co (b : Scheme.{u}ᵒᵖ) (x : W.obj b) (i : I) :=
    (obj b x i).iso ≪≫ ((tests i).app ⟨b⟩).toFunctor.mapIso (eqToIso (es b x i))
  let pick (b : Scheme.{u}ᵒᵖ) (x : W.obj b) : C b :=
    { fst := fun i => (obj b x i).fst
      snd := sec b x
      iso :=
        { hom := fun i => (co b x i).hom
          inv := fun i => (co b x i).inv
          hom_inv_id := funext fun i => (co b x i).hom_inv_id
          inv_hom_id := funext fun i => (co b x i).inv_hom_id } }
  have point (b : Scheme.{u}ᵒᵖ) (x : W.obj b) (i : I) :
      (R i).pointOf (pr i (pick b x)) = (π i).app b x := by
    have e : obj b x i ≅ pr i (pick b x) := by
      refine CategoricalPullback.mkIso (Iso.refl _) (eqToIso (es b x i)) ?_
      rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    exact ((R i).pointOf_eq_iff.mpr ⟨e.symm⟩).trans ((R i).pointOf_objOf _)
  have base (b : Scheme.{u}ᵒᵖ) (x : W.obj b) : B b (pick b x).snd = q.app b x :=
    (B b).apply_symm_apply _
  let P := Pseudofunctor.ofPresheaf.{u + 1} W
  let E (b : Scheme.{u}ᵒᵖ) : P.obj ⟨b⟩ ⥤ C b :=
    { obj := fun x => pick b (pt W (T := b.unop) x)
      map := fun g => eqToHom (congrArg (pick b) (hom_eq W (T := b.unop) g))
      map_id := fun _ => (thin _ _).elim _ _
      map_comp := fun _ _ => (thin _ _).elim _ _ }
  have equiv (b : Scheme.{u}ᵒᵖ) : (E b).IsEquivalence := by
    have : (E b).Faithful := ⟨fun {_ _} {_ _} _ => Discrete.hom_eq⟩
    have : (E b).Full := by
      refine ⟨fun {x y} m => ?_⟩
      refine ⟨homOfEq W (T := b.unop) ?_, (thin _ _).elim _ _⟩
      let X := pt W (T := b.unop) x
      let Y := pt W (T := b.unop) y
      change X = Y
      apply (yonedaEquiv (X := b.unop) (F := W)).symm.injective
      apply WidePullback.hom_ext
      · intro i
        change yonedaEquiv.symm X ≫ π i = yonedaEquiv.symm Y ≫ π i
        rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
        apply congrArg
        rw [← point b X i, ← point b Y i]
        have := (R i).isEquivalence b
        exact hom_eq (R i).space (T := b.unop) (((R i).equiv b).inv.map (prMap i m))
      · change yonedaEquiv.symm X ≫ q = yonedaEquiv.symm Y ≫ q
        rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right]
        apply congrArg
        rw [← base b X, ← base b Y]
        exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) m.snd
    have : (E b).EssSurj := by
      refine ⟨fun c => ?_⟩
      let t₀ : yoneda.obj b.unop ⟶ yoneda.obj T := yonedaEquiv.symm (B b c.snd)
      let g : ∀ i, yoneda.obj b.unop ⟶ (R i).space := fun i =>
        yonedaEquiv.symm ((R i).pointOf (pr i c))
      have w (i : I) : g i ≫ (R i).toBase = t₀ := by
        unfold g t₀
        rw [yonedaEquiv_symm_naturality_right, SpaceRep.toBase_app]
        apply congrArg
        obtain ⟨e⟩ := (R i).pointOf_eq_iff.mp ((R i).pointOf_objOf ((R i).pointOf (pr i c)))
        exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) e.hom.snd
      let l : yoneda.obj b.unop ⟶ W :=
        WidePullback.lift (objs := fun i => (R i).space) (arrows := fun i => (R i).toBase) t₀ g w
      let x := yonedaEquiv l
      refine ⟨(show ULift.{u + 1} (Discrete (W.obj b)) from ⟨⟨x⟩⟩), ?_⟩
      apply glue (pick b x) c
      · apply (B b).injective
        rw [base]
        change q.app (op b.unop) (yonedaEquiv l) = B b c.snd
        rw [← yonedaEquiv_comp]
        have h : l ≫ q = t₀ := WidePullback.lift_base _ t₀ g w
        rw [h]
        exact Equiv.apply_symm_apply _ _
      · intro i
        rw [point]
        change (π i).app (op b.unop) (yonedaEquiv l) = _
        rw [← yonedaEquiv_comp]
        have h : l ≫ π i = g i := WidePullback.lift_π _ t₀ g w i
        rw [h]
        exact Equiv.apply_symm_apply _ _
    exact { }
  -- Restriction is detected by the T-component and every represented coordinate.
  have nat {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') :
      (P.map v.toLoc).toFunctor ⋙ E b' ≅
        E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (relativeCechPowerHom I f) t v := by
    refine NatIso.ofComponents (fun x => ?_) (fun {_ _} _ => (thin _ _).elim _ _)
    let z := pt W (T := b.unop) x
    let c := pick b' (W.map v z)
    let d := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
      (relativeCechPowerHom I f) t v).obj (pick b z)
    refine (glue c d ?_ ?_).some
    · apply (B b').injective
      have h := ConcreteCategory.congr_hom (q.naturality v) z
      exact (base b' _).trans (h.trans
        ((congrArg ((yoneda.obj T).map v) (base b z).symm).trans
          (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
            (P := yoneda.obj T) v.toLoc (pick b z).snd).symm))
    · intro i
      have h := ConcreteCategory.congr_hom ((π i).naturality v) z
      exact (point b' _ i).trans (h.trans
        ((congrArg ((R i).space.map v) (point b z i).symm).trans
          ((R i).pointOf_restrict v (pr i (pick b z))).symm))
  let A : SpaceRep (relativeCechPowerHom I f) t := ⟨W, hR, E, equiv, nat⟩
  refine ⟨A, ?_⟩
  have h : A.toBase = q := by
    ext b x
    exact (A.toBase_app b x).trans (base b x)
  exact congrArg (fun p : W ⟶ yoneda.obj T => Over.mk p) h

end HodgeAtoms.Stack
