module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.isom_descent
import HodgeAtoms.Nodes.«def».stack_layer.yoneda_equiv_inverse_obj
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import Mathlib.CategoryTheory.HomCongr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.quotient_spans
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.connected_descent
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso

public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.frame_connected
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.SmoothConnected

public noncomputable section Fiber


open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

open StacksBridge
open scoped Pseudofunctor.StrongTrans Bicategory
universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Pullback to a geometrically connected fppf cover is bijective on
isomorphisms between objects over the same ground-field point. -/
theorem bijective_mapIso_of_geometricallyConnected {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))} (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {B X : Scheme.{u}} (p : X ⟶ B) [GeometricallyConnected p] [Flat p]
    [LocallyOfFinitePresentation p]
    (x y : Z.X.toSchPseudofunctor.obj ⟨op B⟩) (h : Z.str x = Z.str y) :
    Function.Bijective (fun i : x ≅ y => (Z.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.mapIso i) := by
  let Y := StackInGroupoids.yonedaEquiv B Z.X
  let a : StackInGroupoids.Hom (schemeStack B) Z.X := Y.inverse.obj x
  let b : StackInGroupoids.Hom (schemeStack B) Z.X := Y.inverse.obj y
  let x' := (a.app ⟨op B⟩).toFunctor.obj (mapObj (𝟙 B))
  let y' := (b.app ⟨op B⟩).toFunctor.obj (mapObj (𝟙 B))
  let e : x' ≅ x := by
    unfold x'
    rw [mapObj_eq]
    exact eqToIso (yonedaEquiv_inverse_obj B B Z.X x (𝟙 B)) ≪≫
      (Cat.Hom.toNatIso (Z.X.toSchPseudofunctor.mapId ⟨op B⟩)).app x
  let d : y' ≅ y := by
    unfold y'
    rw [mapObj_eq]
    exact eqToIso (yonedaEquiv_inverse_obj B B Z.X y (𝟙 B)) ≪≫
      (Cat.Hom.toNatIso (Z.X.toSchPseudofunctor.mapId ⟨op B⟩)).app y
  have hs : Z.str x' = Z.str y' := by
    have he : Z.str x' = Z.str x := hom_eq (yoneda.obj _) (T := B)
      ((Z.toBase.app ⟨op B⟩).toFunctor.map e.hom)
    have hd : Z.str y' = Z.str y := hom_eq (yoneda.obj _) (T := B)
      ((Z.toBase.app ⟨op B⟩).toFunctor.map d.hom)
    exact he.trans (h.trans hd.symm)
  let F := (Z.X.toSchPseudofunctor.map p.op.toLoc).toFunctor
  let c := Iso.isoCongr (appCompIso a p (𝟙 B)).symm (appCompIso b p (𝟙 B)).symm
  have tr (i : x' ≅ y') :
      transpIso (α := a) (β := b) (p := 𝟙 B) (q := 𝟙 B) p i = c (F.mapIso i) :=
    Iso.ext (transpIso_hom (α := a) (β := b) (p := 𝟙 B) (q := 𝟙 B) p i)
  have bij : Function.Bijective (fun i : x' ≅ y' => c (F.mapIso i)) := by
    apply (Function.bijective_iff_existsUnique _).mpr
    intro j
    let t : (isomPointwise a b).obj (op X) := ⟨p ≫ 𝟙 B, j⟩
    obtain ⟨⟨q, i⟩, ⟨hq, hi⟩, hu⟩ :=
      isomPointwise_descend_of_geometricallyConnected hDM hSep a b hs p t (Category.comp_id p)
    change q = 𝟙 B at hq
    subst q
    refine ⟨i, ?_, ?_⟩
    · change (⟨p ≫ 𝟙 B, transpIso (α := a) (β := b) (p := 𝟙 B) (q := 𝟙 B) p i⟩ :
          isomPointwiseObj a b (op X)) = ⟨p ≫ 𝟙 B, j⟩ at hi
      exact (tr i).symm.trans (eq_of_heq (Sigma.mk.inj hi).2)
    · intro k hk
      have eq : (⟨𝟙 B, k⟩ : isomPointwiseObj a b (op B)) = ⟨𝟙 B, i⟩ := by
        refine hu _ ⟨rfl, ?_⟩
        rw [← tr k] at hk
        exact congrArg (fun l => (⟨p ≫ 𝟙 B, l⟩ : isomPointwiseObj a b (op X))) hk
      exact eq_of_heq (Sigma.mk.inj eq).2
  have bij' : Function.Bijective (fun i : x' ≅ y' => F.mapIso i) :=
    ⟨fun _ _ h' => bij.1 (congrArg c h'), fun j => by
      obtain ⟨i, hi⟩ := bij.2 (c j)
      exact ⟨i, c.injective hi⟩⟩
  let l := Iso.isoCongr e d
  let r := Iso.isoCongr (F.mapIso e) (F.mapIso d)
  have comm (i : x' ≅ y') : F.mapIso (l i) = r (F.mapIso i) := by
    change F.mapIso (e.symm ≪≫ i ≪≫ d) = _
    rw [Functor.mapIso_trans, Functor.mapIso_trans, Functor.mapIso_symm]
    rfl
  constructor
  · intro i j hij
    obtain ⟨i, rfl⟩ := l.surjective i
    obtain ⟨j, rfl⟩ := l.surjective j
    exact congrArg l (bij'.1 (r.injective ((comm i).symm.trans (hij.trans (comm j)))))
  · intro j
    obtain ⟨j, rfl⟩ := r.surjective j
    obtain ⟨i, rfl⟩ := bij'.2 j
    exact ⟨l i, comm i⟩

open Pseudofunctor.CoGrothendieck

variable {K : Type u} [Field K] {Z : StackOver (Spec (CommRingCat.of K))}

/-- Lift a triangle in the total category through a connected cover.
Both its base factorization and the structure map of the fibre are prescribed. -/
theorem existsUnique_total_arrow_of_geometricallyConnected (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {x y w : Z.X.toSchPseudofunctor.CoGrothendieck} (p : w ⟶ x)
    [GeometricallyConnected p.base] [Flat p.base] [LocallyOfFinitePresentation p.base]
    (b : x.base ⟶ y.base) (hs : Z.str x.fiber =
      Z.str ((Z.X.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y.fiber))
    (t : w ⟶ y) (ht : t.base = p.base ≫ b) :
    ∃! k : x ⟶ y, k.base = b ∧ p ≫ k = t := by
  let F := Z.X.toSchPseudofunctor
  let z := (F.map b.op.toLoc).toFunctor.obj y.fiber
  let R := (F.map p.base.op.toLoc).toFunctor
  have bij := bijective_mapIso_of_geometricallyConnected hDM hSep p.base x.fiber z hs
  have hR : Function.Bijective (fun i : x.fiber ⟶ z => R.map i) := by
    constructor
    · intro i j hij
      have : IsIso i := IsGroupoid.all_isIso i
      have : IsIso j := IsGroupoid.all_isIso j
      have eq : asIso i = asIso j := bij.1 (Iso.ext hij)
      exact congrArg Iso.hom eq
    · intro j
      have : IsIso j := IsGroupoid.all_isIso j
      obtain ⟨i, hi⟩ := bij.2 (asIso j)
      exact ⟨i.hom, congrArg Iso.hom hi⟩
  have : IsIso p.fiber := IsGroupoid.all_isIso p.fiber
  let e := Iso.homCongr (asIso p.fiber).symm
    ((Cat.Hom.toNatIso (F.mapComp b.op.toLoc p.base.op.toLoc)).app y.fiber).symm
  rcases t with ⟨c, l⟩
  change c = p.base ≫ b at ht
  subst c
  obtain ⟨i, hi⟩ := hR.2 (e.symm l)
  have hil : e (R.map i) = l := (congrArg e hi).trans (e.apply_symm_apply l)
  refine ⟨⟨b, i⟩, ⟨rfl, ?_⟩, ?_⟩
  · exact congrArg (fun a => (⟨p.base ≫ b, a⟩ : w ⟶ y)) hil
  · rintro ⟨d, j⟩ ⟨hd, hj⟩
    change d = b at hd
    subst d
    have hjl : e (R.map j) = l := by
      have hh := Hom.congr hj
      simp only [eqToHom_refl, Category.comp_id] at hh
      exact hh
    exact congrArg (fun a => (⟨b, a⟩ : x ⟶ y)) (hR.1 (e.injective (hjl.trans hil.symm)))

/-- Two parallel arrows with the same base agree if they agree after
precomposition by an arrow over a geometrically connected fppf cover. -/
theorem total_arrow_cancel_connected (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {x y w : Z.X.toSchPseudofunctor.CoGrothendieck} (p : w ⟶ x)
    [GeometricallyConnected p.base] [Flat p.base] [LocallyOfFinitePresentation p.base]
    {f g : x ⟶ y} (hb : f.base = g.base) (h : p ≫ f = p ≫ g) : f = g := by
  have hs : Z.str x.fiber = Z.str ((Z.X.toSchPseudofunctor.map f.base.op.toLoc).toFunctor.obj
      y.fiber) := hom_eq (yoneda.obj _) (T := x.base)
        ((Z.toBase.app ⟨op x.base⟩).toFunctor.map f.fiber)
  exact (existsUnique_total_arrow_of_geometricallyConnected hDM hSep p f.base hs
    (p ≫ f) rfl).unique ⟨rfl, rfl⟩ ⟨hb.symm, h.symm⟩

end HodgeAtoms.Stack

end Fiber

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {K : Type u} [Field K] {Z : StackOver (Spec (CommRingCat.of K))}

/-- A triangle in a category fibred in groupoids lifts uniquely on the right. -/
theorem total_arrow_factor_right {M : StackInGroupoids.{u}}
    {x y z : M.toSchPseudofunctor.CoGrothendieck} (r : y ⟶ z) (b : x.base ⟶ y.base)
    (t : x ⟶ z) (ht : t.base = b ≫ r.base) :
    ∃! k : x ⟶ y, k.base = b ∧ k ≫ r = t := by
  let P := Pseudofunctor.CoGrothendieck.forget M.toSchPseudofunctor
  have : IsIso r.fiber := IsGroupoid.all_isIso r.fiber
  have : P.IsStronglyCartesian r.base r := isStronglyCartesian_of_isIso_fiber r
  have h := Functor.IsStronglyCartesian.universal_property P r.base r b (P.map t) ht t
  obtain ⟨k, hk, he⟩ := h.exists
  refine ⟨k, ⟨(IsHomLift.eq_of_isHomLift P b k).symm, he⟩, ?_⟩
  rintro l ⟨hl, hle⟩
  have hl' : P.IsHomLift b l := by
    rw [← hl]
    exact inferInstanceAs (P.IsHomLift (P.map l) l)
  exact h.unique ⟨hl', hle⟩ ⟨hk, he⟩

/-- Natural descent along a family of connected fppf covers, requiring
compatibility for just one lift of each arrow of the index category. -/
theorem exists_natIso_of_connected_lifts (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {C : Type*} [Category* C] (F G : C ⥤ Z.X.toSchPseudofunctor.CoGrothendieck)
    (e : F ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅
      G ⋙ Pseudofunctor.CoGrothendieck.forget _)
    (hs : ∀ x, Z.str (F.obj x).fiber = Z.str
      ((Z.X.toSchPseudofunctor.map (e.hom.app x).op.toLoc).toFunctor.obj (G.obj x).fiber))
    (D : C → C) (p : ∀ x, D x ⟶ x)
    (u : ∀ x, F.obj (D x) ⟶ G.obj (D x)) (hu : ∀ x, (u x).base = e.hom.app (D x))
    (lift : ∀ {x y} (f : x ⟶ y), ∃ m : D x ⟶ D y, m ≫ p y = p x ≫ f ∧
      F.map m ≫ u y = u x ≫ G.map m)
    (cov : ∀ x, GeometricallyConnected (F.map (p x)).base ∧ Flat (F.map (p x)).base ∧
      LocallyOfFinitePresentation (F.map (p x)).base) :
    ∃ t : F ≅ G, ∀ x, (t.hom.app x).base = e.hom.app x := by
  have nat {x y : C} (f : x ⟶ y) :
      (F.map f).base ≫ e.hom.app y = e.hom.app x ≫ (G.map f).base :=
    e.hom.naturality f
  have ex (x : C) : ∃ t : F.obj x ⟶ G.obj x, t.base = e.hom.app x ∧
      F.map (p x) ≫ t = u x ≫ G.map (p x) := by
    have : GeometricallyConnected (F.map (p x)).base := (cov x).1
    have : Flat (F.map (p x)).base := (cov x).2.1
    have : LocallyOfFinitePresentation (F.map (p x)).base := (cov x).2.2
    refine (existsUnique_total_arrow_of_geometricallyConnected hDM hSep
      (F.map (p x)) (e.hom.app x) (hs x) (u x ≫ G.map (p x)) ?_).exists
    change (u x).base ≫ (G.map (p x)).base = _
    rw [hu x, nat]
  choose t ht using ex
  have iso (x : C) : IsIso (t x) := by
    apply Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber
    · rw [(ht x).1]
      infer_instance
    · exact IsGroupoid.all_isIso _
  refine ⟨NatIso.ofComponents (fun x => asIso (t x)) ?_, fun x => (ht x).1⟩
  intro x y f
  change F.map f ≫ t y = t x ≫ G.map f
  obtain ⟨m, hp, hm⟩ := lift f
  have : GeometricallyConnected (F.map (p x)).base := (cov x).1
  have : Flat (F.map (p x)).base := (cov x).2.1
  have : LocallyOfFinitePresentation (F.map (p x)).base := (cov x).2.2
  apply total_arrow_cancel_connected hDM hSep (F.map (p x))
  · change (F.map f).base ≫ (t y).base = (t x).base ≫ (G.map f).base
    rw [(ht y).1, (ht x).1, nat]
  · rw [← Category.assoc, ← F.map_comp, ← hp, F.map_comp, Category.assoc, (ht y).2,
      ← Category.assoc, hm, Category.assoc, ← G.map_comp, hp, G.map_comp,
      ← Category.assoc (F.map (p x)), (ht x).2, Category.assoc]

/-- An isomorphism on one atlas test extends to a natural isomorphism
if every test has a compatible span through a connected fppf cover. -/
theorem exists_natIso_of_connected_spans (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {C : Type*} [Category* C] (F G : C ⥤ Z.X.toSchPseudofunctor.CoGrothendieck)
    (e : F ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅
      G ⋙ Pseudofunctor.CoGrothendieck.forget _)
    (hs : ∀ x, Z.str (F.obj x).fiber = Z.str
      ((Z.X.toSchPseudofunctor.map (e.hom.app x).op.toLoc).toFunctor.obj (G.obj x).fiber))
    (A : C) (D : C → C) (p : ∀ x, D x ⟶ x) (r : ∀ x, D x ⟶ A)
    (lift : ∀ {x y} (f : x ⟶ y), ∃ m : D x ⟶ D y, m ≫ p y = p x ≫ f ∧ m ≫ r y = r x)
    (cov : ∀ x, GeometricallyConnected (F.map (p x)).base ∧ Flat (F.map (p x)).base ∧
      LocallyOfFinitePresentation (F.map (p x)).base)
    (s : F.obj A ≅ G.obj A) (hb : s.hom.base = e.hom.app A) :
    ∃ t : F ≅ G, ∀ x, (t.hom.app x).base = e.hom.app x := by
  have nat {x y : C} (f : x ⟶ y) :
      (F.map f).base ≫ e.hom.app y = e.hom.app x ≫ (G.map f).base :=
    e.hom.naturality f
  have eu (x : C) : ∃! u : F.obj (D x) ⟶ G.obj (D x), u.base = e.hom.app (D x) ∧
      u ≫ G.map (r x) = F.map (r x) ≫ s.hom := by
    apply total_arrow_factor_right
    change (F.map (r x)).base ≫ s.hom.base = _
    rw [hb, nat]
  choose u hu using fun x => (eu x).exists
  refine exists_natIso_of_connected_lifts hDM hSep F G e hs D p u (fun x => (hu x).1) ?_ cov
  intro x y f
  obtain ⟨m, hp, hr⟩ := lift f
  refine ⟨m, hp, ?_⟩
  have uniq := total_arrow_factor_right (G.map (r y)) (e.hom.app (D x) ≫ (G.map m).base)
    (F.map (r x) ≫ s.hom) (by
      change (F.map (r x)).base ≫ s.hom.base = _
      rw [hb, nat, Category.assoc]
      exact congrArg (e.hom.app (D x) ≫ ·) (by
        change (G.map (r x)).base = (G.map m).base ≫ (G.map (r y)).base
        rw [← hr, G.map_comp]
        rfl))
  apply uniq.unique
  · constructor
    · change (F.map m).base ≫ (u y).base = _
      rw [(hu y).1, nat]
    · rw [Category.assoc, (hu y).2, ← Category.assoc, ← F.map_comp, hr]
  · constructor
    · change (u x).base ≫ (G.map m).base = _
      rw [(hu x).1]
    · rw [Category.assoc, ← G.map_comp, hr, (hu x).2]


open scoped MonObj
open QuotientStack

/-- For tests presented by a quotient with connected structure group,
pointwise existence over a fixed base isomorphism implies natural existence. -/
theorem exists_natIso_of_quotient_presentation (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {S : Scheme.{u}} (H P : Over S) [GrpObj H] [ModObj H P] [Smooth H.hom]
    [GeometricallyConnected H.hom]
    {C : Type*} [Category* C] (L : (quotientSlice H P).CoGrothendieck ⥤ C)
    (R : C ⥤ (quotientSlice H P).CoGrothendieck) (c : R ⋙ L ≅ 𝟭 C)
    (F G : C ⥤ Z.X.toSchPseudofunctor.CoGrothendieck)
    (a : Pseudofunctor.CoGrothendieck.forget (quotientSlice H P) ⋙ Over.forget S ≅
      (L ⋙ F) ⋙ Pseudofunctor.CoGrothendieck.forget _)
    (e : F ⋙ Pseudofunctor.CoGrothendieck.forget _ ≅
      G ⋙ Pseudofunctor.CoGrothendieck.forget _)
    (point : ∀ x, ∃ s : F.obj x ≅ G.obj x, s.hom.base = e.hom.app x) :
    ∃ t : F ≅ G, ∀ x, (t.hom.app x).base = e.hom.app x := by
  let Q := (quotientSlice H P).CoGrothendieck
  let A : Q := ⟨P, trivialQuotientStackObjAt H P P (𝟙 P)⟩
  let D : Q → Q := fun x =>
    ⟨x.fiber.E, trivialQuotientStackObjAt H P x.fiber.E x.fiber.eps⟩
  obtain ⟨p, r, hp, _, lift⟩ := quotientSlice_frame_spans H P
  have cov (x : Q) : GeometricallyConnected ((L ⋙ F).map (p x)).base ∧
      Flat ((L ⋙ F).map (p x)).base ∧ LocallyOfFinitePresentation ((L ⋙ F).map (p x)).base := by
    let X : QuotientStackObj H P x.base := x.fiber
    let := X.act
    have : IsFppfGTorsor (G := H) X.π := X.isTorsor
    have h : Arrow.mk X.π.left ≅ Arrow.mk ((L ⋙ F).map (p x)).base := by
      refine Arrow.isoMk (a.app (D x)) (a.app x) ?_
      have w : (p x).base.left ≫ a.hom.app x =
          a.hom.app (D x) ≫ ((L ⋙ F).map (p x)).base := a.hom.naturality (p x)
      rw [hp x] at w
      exact w.symm
    exact ⟨(MorphismProperty.arrow_mk_iso_iff (@GeometricallyConnected) h).mp
      (IsFppfGTorsor.geometricallyConnected (G := H) X.π),
      (MorphismProperty.arrow_mk_iso_iff (@Flat) h).mp X.isTorsor.isFlat,
      (MorphismProperty.arrow_mk_iso_iff (@LocallyOfFinitePresentation) h).mp
        X.isTorsor.locallyOfFinitePresentation⟩
  have hs (x : C) : Z.str (F.obj x).fiber = Z.str
      ((Z.X.toSchPseudofunctor.map (e.hom.app x).op.toLoc).toFunctor.obj (G.obj x).fiber) := by
    obtain ⟨i, hi⟩ := point x
    rw [← hi]
    exact hom_eq (yoneda.obj _) (T := (F.obj x).base)
      ((Z.toBase.app ⟨op (F.obj x).base⟩).toFunctor.map i.hom.fiber)
  obtain ⟨s, hb⟩ := point (L.obj A)
  obtain ⟨t, ht⟩ := exists_natIso_of_connected_spans hDM hSep (L ⋙ F) (L ⋙ G)
    (Functor.isoWhiskerLeft L e) (fun x => hs (L.obj x)) A D p r lift cov s hb
  let i : F ≅ R ⋙ L ⋙ F := Functor.isoWhiskerRight c.symm F
  let j : R ⋙ L ⋙ G ≅ G := Functor.isoWhiskerRight c G
  refine ⟨i ≪≫ Functor.isoWhiskerLeft R t ≪≫ j, ?_⟩
  intro x
  let B := Pseudofunctor.CoGrothendieck.forget Z.X.toSchPseudofunctor
  have h : (t.hom.app (R.obj x)).base = e.hom.app ((R ⋙ L).obj x) := ht (R.obj x)
  change (F ⋙ B).map (c.inv.app x) ≫ (t.hom.app (R.obj x)).base ≫
      (G ⋙ B).map (c.hom.app x) = e.hom.app x
  rw [h, ← e.hom.naturality, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    (F ⋙ B).map_id, Category.id_comp]
  rfl


open Limits
open scoped Pseudofunctor.StrongTrans Bicategory

/-- Pulling back a scheme cover to a stack gives a cover of each test
and compatible lifts of every arrow between tests. -/
theorem scheme_cover_total_lifts {M : StackInGroupoids.{u}} {U B : Scheme.{u}}
    (b : StackInGroupoids.Hom M (schemeStack B)) (π : U ⟶ B) :
    let C := M.toSchPseudofunctor.CoGrothendieck
    let P := TauCeti.Stack.twoFiberProduct.{u + 1, u} b (schemeStackMap π)
    let L := map (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} b (schemeStackMap π))
    ∃ (D : C → P.CoGrothendieck) (p : ∀ x, L.obj (D x) ⟶ x),
      (∀ x, ∃ (v : x.base ⟶ B), Nonempty (Arrow.mk (p x).base ≅ Arrow.mk (pullback.fst v π))) ∧
      ∀ {x y : C} (f : x ⟶ y), ∃ m : D x ⟶ D y, L.map m ≫ p y = p x ≫ f := by
  intro C P L
  let v (x : C) : x.base ⟶ B := ((b.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as
  let W (x : C) := pullback (v x) π
  let q (x : C) : W x ⟶ x.base := pullback.fst (v x) π
  let u (x : C) : W x ⟶ U := pullback.snd (v x) π
  let z (x : C) := (M.toSchPseudofunctor.map (q x).op.toLoc).toFunctor.obj x.fiber
  have hz (x : C) : ((b.app ⟨op (W x)⟩).toFunctor.obj (z x)).down.as = u x ≫ π := by
    have hn := ((b.naturality (q x).op.toLoc).hom.toNatTrans.app x.fiber).eq
    change ((b.app ⟨op (W x)⟩).toFunctor.obj (z x)).down.as = q x ≫ v x at hn
    exact hn.trans pullback.condition
  let D (x : C) : P.CoGrothendieck :=
    ⟨W x, ⟨z x, ⟨⟨u x⟩⟩, eqToIso (congrArg (fun g => ULift.up (Discrete.mk g)) (hz x))⟩⟩
  let p (x : C) : L.obj (D x) ⟶ x := ⟨q x, 𝟙 (z x)⟩
  refine ⟨D, p, fun x => ⟨v x, ⟨Iso.refl _⟩⟩, ?_⟩
  intro x y f
  have hv : v x = f.base ≫ v y := ((map b).map f).fiber.eq
  have hc : (q x ≫ f.base) ≫ v y = u x ≫ π := by
    rw [Category.assoc, ← hv]
    exact pullback.condition
  let l : W x ⟶ W y := pullback.lift (q x ≫ f.base) (u x) hc
  have hl : l ≫ q y = q x ≫ f.base := pullback.lift_fst _ _ _
  have hu : l ≫ u y = u x := pullback.lift_snd _ _ _
  obtain ⟨⟨d, k⟩, hd, hk⟩ := (total_arrow_factor_right (p y) l (p x ≫ f) hl.symm).exists
  change d = l at hd
  subst d
  let m : D x ⟶ D y :=
    ⟨l, ⟨k, eqToHom (congrArg (fun g => ULift.up (Discrete.mk g)) hu.symm),
      Discrete.hom_eq⟩⟩
  have eq : L.map m = (⟨l, k⟩ : L.obj (D x) ⟶ L.obj (D y)) := by
    change (⟨l, k ≫ 𝟙 _⟩ : L.obj (D x) ⟶ L.obj (D y)) = _
    rw [Category.comp_id]
  exact ⟨m, (congrArg (· ≫ p y) eq).trans hk⟩

/-- An isomorphism over a connected scheme cover of the base descends
to an isomorphism of the two stack morphisms. -/
theorem strongTransIso_of_connected_scheme_cover (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {M : StackInGroupoids.{u}} {U B : Scheme.{u}}
    (b : StackInGroupoids.Hom M (schemeStack B)) (π : U ⟶ B)
    [GeometricallyConnected π] [Flat π] [LocallyOfFinitePresentation π]
    (F G : M.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
    (hs : ∀ x : M.toSchPseudofunctor.CoGrothendieck,
      Z.str ((map F).obj x).fiber = Z.str ((map G).obj x).fiber) :
    let L := map (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} b (schemeStackMap π))
    ∀ t : L ⋙ map F ≅ L ⋙ map G, (∀ x, (t.hom.app x).base = 𝟙 x.base) →
      Nonempty (F ≅ G) := by
  intro L t ht
  obtain ⟨D, p, hp, lift⟩ := scheme_cover_total_lifts b π
  have cmp (x : M.toSchPseudofunctor.CoGrothendieck) :
      Z.str ((map F).obj x).fiber = Z.str
        ((Z.X.toSchPseudofunctor.map (𝟙 x.base).op.toLoc).toFunctor.obj ((map G).obj x).fiber) := by
    refine (hs x).trans ?_
    exact hom_eq (yoneda.obj _) (T := x.base)
      ((Z.toBase.app ⟨op x.base⟩).toFunctor.map
        ((Z.X.toSchPseudofunctor.mapId ⟨op x.base⟩).inv.toNatTrans.app ((map G).obj x).fiber))
  have cov (x : M.toSchPseudofunctor.CoGrothendieck) : GeometricallyConnected (p x).base ∧
      Flat (p x).base ∧ LocallyOfFinitePresentation (p x).base := by
    obtain ⟨v, ⟨i⟩⟩ := hp x
    exact ⟨(MorphismProperty.arrow_mk_iso_iff (@GeometricallyConnected) i).mpr inferInstance,
      (MorphismProperty.arrow_mk_iso_iff (@Flat) i).mpr inferInstance,
      (MorphismProperty.arrow_mk_iso_iff (@LocallyOfFinitePresentation) i).mpr inferInstance⟩
  have hl {x y : M.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) :
      ∃ m : L.obj (D x) ⟶ L.obj (D y), m ≫ p y = p x ≫ f ∧
        (map F).map m ≫ t.hom.app (D y) = t.hom.app (D x) ≫ (map G).map m := by
    obtain ⟨m, h⟩ := lift f
    exact ⟨L.map m, h, t.hom.naturality m⟩
  obtain ⟨tau, htau⟩ := exists_natIso_of_connected_lifts hDM hSep (map F) (map G)
    (Iso.refl (Pseudofunctor.CoGrothendieck.forget M.toSchPseudofunctor)) cmp
    (fun x => L.obj (D x)) p (fun x => t.hom.app (D x)) (fun x => ht (D x)) hl cov
  exact strongTransIso_of_mapIso F G tau htau

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

/-- A mixed-stage comparison needs only pointwise isomorphisms on the
principal cover once that cover is presented by a frame quotient. -/
theorem mixed_iso_of_pointwise_on_frame_presentation (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {r : ℕ} {v d : ℤ} {Q : StackOver (Spec (CommRingCat.of K))}
    (a : EdidinGrahamStablePair (K := K) r v d)
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))))
      (Over.mk (𝟙 (Spec (CommRingCat.of K))))))
    (F G : (a.mixed q).X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
    (hs : ∀ x : (a.mixed q).X.toSchPseudofunctor.CoGrothendieck,
      Z.str ((map F).obj x).fiber = Z.str ((map G).obj x).fiber)
    (n : ℕ) (P : Over (Spec (CommRingCat.of K)))
    [ModObj (TauCeti.GeneralLinear.groupScheme K n).X P]
    [Smooth (TauCeti.GeneralLinear.groupScheme K n).X.hom] :
    let C := (a.principalCover q).X.toSchPseudofunctor
    let D := quotientSlice (TauCeti.GeneralLinear.groupScheme K n).X P
    let z := map (a.principalProjection q).left
    ∀ (L : D.CoGrothendieck ⥤ C.CoGrothendieck) (R : C.CoGrothendieck ⥤ D.CoGrothendieck),
      (R ⋙ L ≅ 𝟭 C.CoGrothendieck) →
      (Pseudofunctor.CoGrothendieck.forget D ⋙ Over.forget _ ≅
        L ⋙ Pseudofunctor.CoGrothendieck.forget C) →
      (∀ x, ∃ s : (map F).obj (z.obj x) ≅ (map G).obj (z.obj x), s.hom.base = 𝟙 x.base) →
      Nonempty (F ≅ G) := by
  intro C D z L R c base point
  have := generalLinear_geometricallyConnected K n
  obtain ⟨t, ht⟩ := exists_natIso_of_quotient_presentation hDM hSep
    (TauCeti.GeneralLinear.groupScheme K n).X P L R c (z ⋙ map F) (z ⋙ map G) base
    (Iso.refl (Pseudofunctor.CoGrothendieck.forget C)) point
  let T := (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin r))).X
  have : GeometricallyConnected T.hom := by
    have : ConnectedSpace T.left := by
      change ConnectedSpace (TauCeti.DiagonalizableGroup.groupScheme K
        (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))).X.left
      rw [TauCeti.DiagonalizableGroup.groupScheme_def]
      have : IsDomain (MonoidAlgebra K (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))) :=
        NoZeroDivisors.to_isDomain _
      change ConnectedSpace (PrimeSpectrum
        (MonoidAlgebra K (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))))
      infer_instance
    let s : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ T := 1
    exact TauCeti.geometricallyConnected_of_section (s := s.left) (Over.w s)
  let X := a.pair.torsorObject
  let := X.act
  have : IsFppfGTorsor (G := T) X.π := X.isTorsor
  have : GeometricallyConnected X.π.left := IsFppfGTorsor.geometricallyConnected (G := T) X.π
  have : Flat X.π.left := X.isTorsor.isFlat
  have : LocallyOfFinitePresentation X.π.left := X.isTorsor.locallyOfFinitePresentation
  exact strongTransIso_of_connected_scheme_cover hDM hSep
    (StackOver.twoFibreProductSnd q a.classifying).left X.π.left F G hs t ht

end HodgeAtoms.Stack
