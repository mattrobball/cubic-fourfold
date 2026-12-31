module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsCompositeRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantWeakSerre
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_braided
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_toB.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor.api
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.RestrictionComparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vcomp_naturality_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.naturality_eqToHom_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_pushforward_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso.api
import StacksFrontier.CategoryTheory.Monoidal.NatTransIsMonoidalOfTensor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_theta
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_public.existsAdditiveQuotientPushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence_of_app_isEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_naturality
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_fibre
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction_composite

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w


/-- Left component of the canonical identification of the pulled-back arrow, as an `eqToHom`. -/
private theorem overmapCompositeFibre_eqToHom_left
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) :
    (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left =
      eqToHom (congrArg (fun α : Arrow (Sheaf (J.over V) AddCommGrpCat.{w}) => α.left)
        (congrArg (fun F => F.obj d) (congrArg Functor.mapArrow
          (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))) := by
    have h1 : ∀ {F G : Arrow (Sheaf J AddCommGrpCat.{w}) ⥤ Arrow (Sheaf (J.over V) AddCommGrpCat.{w})} (h : F = G)
        (d : Arrow (Sheaf J AddCommGrpCat.{w})), (eqToHom h).app d =
        eqToHom (congrArg (fun F => F.obj d) h) := by
      intro F G h d; cases h; rfl
    have h2 : ∀ {X Y : Arrow (Sheaf (J.over V) AddCommGrpCat.{w})} (h : X = Y),
        (eqToHom h).left = eqToHom (congrArg Arrow.left h) := by
      intro X Y h; cases h; rfl
    show ((eqToHom (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).app d).left = _
    rw [h1, h2]

/-- Right component of the canonical identification of the pulled-back arrow, as an `eqToHom`. -/
private theorem overmapCompositeFibre_eqToHom_right
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) :
    (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right =
      eqToHom (congrArg (fun α : Arrow (Sheaf (J.over V) AddCommGrpCat.{w}) => α.right)
        (congrArg (fun F => F.obj d) (congrArg Functor.mapArrow
          (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))) := by
    have h1 : ∀ {F G : Arrow (Sheaf J AddCommGrpCat.{w}) ⥤ Arrow (Sheaf (J.over V) AddCommGrpCat.{w})} (h : F = G)
        (d : Arrow (Sheaf J AddCommGrpCat.{w})), (eqToHom h).app d =
        eqToHom (congrArg (fun F => F.obj d) h) := by
      intro F G h d; cases h; rfl
    have h2 : ∀ {X Y : Arrow (Sheaf (J.over V) AddCommGrpCat.{w})} (h : X = Y),
        (eqToHom h).right = eqToHom (congrArg Arrow.right h) := by
      intro X Y h; cases h; rfl
    show ((eqToHom (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).app d).right = _
    rw [h1, h2]

/-- The canonical identification acts trivially on sections of the left sheaf over `T`. -/
private theorem overmapCompositeFibre_hψ
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    ∀ (W : Over T) (a : (((J.overMapPullback AddCommGrpCat.{w} f).obj ((J.overPullback AddCommGrpCat.{w} U).obj d.left)).over T).obj.obj (op W)),
      (((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map (Arrow.Hom.left ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d))))).hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv _ (op W) (Multiplicative.ofAdd a)) =
      abelianSheafToGrpSheafObjEquiv _ (op W) (Multiplicative.ofAdd a) := by
    have heqapp : ∀ {A₁ A₂ : Sheaf (J.over V) AddCommGrpCat.{w}} (h : A₁ = A₂) (W : Over V)
        (s : A₁.obj.obj (op W)), (eqToHom h).hom.app (op W) s =
        cast (congrArg (fun A => A.obj.obj (op W)) h) s := by
      intro A₁ A₂ h W s; cases h; rfl
    intro W a
    have hφ : (((J.over V).overPullback AddCommGrpCat.{w} T).map (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left).hom.app
        (op W) a = a := by
      show (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left.hom.app (op W.left) a = a
      rw [overmapCompositeFibre_eqToHom_left J f d]
      exact (heqapp (congrArg (fun α : Arrow (Sheaf (J.over V) AddCommGrpCat.{w}) => α.left)
        (congrArg (fun F => F.obj d) (congrArg Functor.mapArrow
          (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))) W.left a).trans
        (eq_of_heq (cast_heq _ a))
    rw [abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv]
    simp only [toAdd_ofAdd, hφ]
    rfl

/-- The canonical identification acts trivially on sections of the right sheaf over `T`. -/
private theorem overmapCompositeFibre_hψR
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    ∀ (W : Over T) (s : (((J.overMapPullback AddCommGrpCat.{w} f).obj
        ((J.overPullback AddCommGrpCat.{w} U).obj d.right)).over T).obj.obj (op W)),
      (((J.over V).overPullback AddCommGrpCat.{w} T).map (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right).hom.app
        (op W) s = s := by
    intro W s
    have heqapp : ∀ {A₁ A₂ : Sheaf (J.over V) AddCommGrpCat.{w}} (h : A₁ = A₂) (W : Over V)
        (s : A₁.obj.obj (op W)), (eqToHom h).hom.app (op W) s =
        cast (congrArg (fun A => A.obj.obj (op W)) h) s := by
      intro A₁ A₂ h W s; cases h; rfl
    show (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right.hom.app (op W.left) s = s
    rw [overmapCompositeFibre_eqToHom_right J f d]
    exact (heqapp (congrArg (fun α : Arrow (Sheaf (J.over V) AddCommGrpCat.{w}) => α.right)
      (congrArg (fun F => F.obj d) (congrArg Functor.mapArrow
        (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))) W.left s).trans
      (eq_of_heq (cast_heq _ s))

/-- The underlying sheaf morphism of the forward torsor hom for successive versus direct restriction. -/
private def overmapCompositeFibre_u
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V)
    (x : sliceQuotientObjects J d.left d.right d.hom T.left) :
    (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.sheaf ⟶ ((fwdFunctor J d.left d.right d.hom V T).obj x).torsor.sheaf) :=
  ObjectProperty.homMk
        { app := fun W => TypeCat.ofHom (fun q => fwdOfSection J d.left d.right d.hom V T x W.unop
            (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x
              ((overMapSliceForward f T).obj W.unop)
              (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
                ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W.unop q)))
          naturality := by
            intro X Y φ
            cases X with
            | op W =>
            cases Y with
            | op Z =>
              ext q
              exact (congrArg (fwdOfSection J d.left d.right d.hom V T x Z)
                ((congrArg (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj Z))
                  (overmapSection_map J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) φ.unop q)).trans
                (fwdSection_map J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).map φ.unop) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q)))).trans
                (fwdOfSection_map J d.left d.right d.hom V T x φ.unop _).symm
}

/-- The forward torsor hom for successive versus direct restriction, with its section formula. -/
private theorem overmapCompositeFibre_hom
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    ∀ x : sliceQuotientObjects J d.left d.right d.hom T.left, ∃ homT : (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x).torsor ⟶ ((fwdFunctor J d.left d.right d.hom V T).obj x).torsor), ∀ (W : Over T) (q : (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.sheaf.obj.obj (op W))), homT.hom.hom.app (op W) (((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) q) = (fwdOfSection J d.left d.right d.hom V T x W (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q))) := by
    intro x
    have hu : ∀ (U₀ : (Over T)ᵒᵖ)
        (g : (((abelianSheafToGrpSheaf ((J.over V).over T)).obj ((((J.overMapPullback AddCommGrpCat.{w} f).obj ((J.overPullback AddCommGrpCat.{w} U).obj d.left)).over T))).obj.obj U₀)) (p : ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.sheaf.obj.obj U₀),
        (overmapCompositeFibre_u J f d T x).hom.app U₀ (g • p) = (((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left)).hom.app U₀ g • (overmapCompositeFibre_u J f d T x).hom.app U₀ p) := by
      intro U₀ g p
      cases U₀ with
      | op W =>
        obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (((J.overMapPullback AddCommGrpCat.{w} f).obj ((J.overPullback AddCommGrpCat.{w} U).obj d.left)).over T) (op W)).surjective g
        show fwdOfSection J d.left d.right d.hom V T x W
            (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x
              ((overMapSliceForward f T).obj W)
              (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W
                (abelianSheafToGrpSheafObjEquiv _ (op W) (Multiplicative.ofAdd a) • p))) =
          (((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left)).hom.app (op W)
              (abelianSheafToGrpSheafObjEquiv _ (op W) (Multiplicative.ofAdd a)) •
            fwdOfSection J d.left d.right d.hom V T x W
              (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x
                ((overMapSliceForward f T).obj W)
                (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W p)))
        exact (congrArg (fwdOfSection J d.left d.right d.hom V T x W) (congrArg (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W)) (overmapSection_smul J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W a p))).trans ((congrArg (fwdOfSection J d.left d.right d.hom V T x W) (fwdSection_smul J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) a (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W p))).trans ((fwdOfSection_smul J d.left d.right d.hom V T x W a (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W p))).symm.trans (congrArg (· • fwdOfSection J d.left d.right d.hom V T x W (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W p))) (overmapCompositeFibre_hψ J f d T W a)).symm))
    let homT : ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x).torsor ⟶ ((fwdFunctor J d.left d.right d.hom V T).obj x).torsor := ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.mapLift (overmapCompositeFibre_u J f d T x) hu
    have h1 : ∀ (W : Over T) (q : ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.sheaf.obj.obj (op W)),
        homT.hom.hom.app (op W) ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) q) =
          fwdOfSection J d.left d.right d.hom V T x W
            (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x
              ((overMapSliceForward f T).obj W)
              (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q)) :=
      fun W q => congrFun (congrArg (fun k => k.hom.app (op W)) (Sheaf.Torsor.toMap_mapLift (overmapCompositeFibre_u J f d T x) hu)) q
    exact ⟨homT, h1⟩

/-- The underlying sheaf morphism of the inverse torsor hom for successive versus direct restriction. -/
private noncomputable def overmapCompositeFibre_v
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V)
    (x : sliceQuotientObjects J d.left d.right d.hom T.left) :
    (((fwdFunctor J d.left d.right d.hom V T).obj x).torsor.sheaf ⟶ ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x).torsor.sheaf) :=
  ObjectProperty.homMk
        { app := fun W => TypeCat.ofHom (fun p => ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app W
            (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W.unop
              (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x
                ((overMapSliceForward f T).obj W.unop)
                (fwdSection J d.left d.right d.hom V T x W.unop p)))))
          naturality := by
            intro X Y φ
            cases X with
            | op W =>
            cases Y with
            | op Z =>
              ext p
              show ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op Z) (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) Z (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj Z) (fwdSection J d.left d.right d.hom V T x Z ((((fwdFunctor J d.left d.right d.hom V T).obj x)).torsor.sheaf.obj.map φ.unop.op p)))) = ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x)).torsor.sheaf.obj.map φ.unop.op) (((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p))))
              rw [fwdSection_map J d.left d.right d.hom V T x φ.unop p]
              rw [show (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj Z) (x.torsor.sheaf.obj.map (T.iteratedSliceForward.map φ.unop).op (fwdSection J d.left d.right d.hom V T x W p))) = ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x)).torsor.sheaf.obj.map ((overMapSliceForward f T).map φ.unop).op) (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p)) from (fwdOfSection_map J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).map φ.unop) (fwdSection J d.left d.right d.hom V T x W p)).symm]
              rw [← overmapOfSection_map J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) φ.unop (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p))]
              exact NatTrans.naturality_apply ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom φ.unop.op (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p)))
}

/-- The inverse torsor hom for successive versus direct restriction, with its section formula. -/
private theorem overmapCompositeFibre_inv
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    ∀ x : sliceQuotientObjects J d.left d.right d.hom T.left, ∃ invT : (((fwdFunctor J d.left d.right d.hom V T).obj x).torsor ⟶ ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x).torsor), ∀ (W : Over T) (p : (((fwdFunctor J d.left d.right d.hom V T).obj x).torsor.sheaf.obj.obj (op W))), invT.hom.hom.app (op W) p = ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p))) := by
    intro x
    have hv : ∀ (U : (Over T)ᵒᵖ) (g : (((abelianSheafToGrpSheaf ((J.over V).over T)).obj (((J.overPullback AddCommGrpCat.{w} V).obj d.left).over T)).obj.obj U)
       ) (p : ((fwdFunctor J d.left d.right d.hom V T).obj x).torsor.sheaf.obj.obj U),
        (overmapCompositeFibre_v J f d T x).hom.app U (g • p) = g • (overmapCompositeFibre_v J f d T x).hom.app U p := by
      intro U g p
      cases U with
      | op W =>
        obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (((J.overPullback AddCommGrpCat.{w} V).obj d.left).over T) (op W)).surjective g
        show ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W)
            (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W
              (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x
                ((overMapSliceForward f T).obj W)
                (fwdSection J d.left d.right d.hom V T x W
                  (abelianSheafToGrpSheafObjEquiv _ (op W) (Multiplicative.ofAdd a) • p)))) =
          abelianSheafToGrpSheafObjEquiv _ (op W) (Multiplicative.ofAdd a) •
            ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W)
              (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W
                (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x
                  ((overMapSliceForward f T).obj W)
                  (fwdSection J d.left d.right d.hom V T x W p)))))
        exact (congrArg (fun s => ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) s))) (fwdSection_smul J d.left d.right d.hom V T x W a p)).trans ((congrArg (fun s => ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W s)) (fwdOfSection_smul J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) a (fwdSection J d.left d.right d.hom V T x W p)).symm).trans ((congrArg (fun s => ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) s) (overmapOfSection_smul J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W a (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p))).symm).trans ((Sheaf.Torsor.toMap_smul ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left)) (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor) (abelianSheafToGrpSheafObjEquiv _ (op W) (Multiplicative.ofAdd a)) (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p)))).trans (congrArg (· • ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p)))) (overmapCompositeFibre_hψ J f d T W a)))))
    let invT : ((fwdFunctor J d.left d.right d.hom V T).obj x).torsor ⟶ ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x).torsor := ⟨overmapCompositeFibre_v J f d T x, hv⟩
    exact ⟨invT, fun W p => rfl⟩

/-- The forward and inverse torsor homs for successive versus direct restriction compose to the identity on the successive side. -/
private theorem overmapCompositeFibre_hom_inv_id
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    ∀ (x : sliceQuotientObjects J d.left d.right d.hom T.left) (homT : (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x).torsor ⟶ ((fwdFunctor J d.left d.right d.hom V T).obj x).torsor)) (invT : (((fwdFunctor J d.left d.right d.hom V T).obj x).torsor ⟶ ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x).torsor)), (∀ (W : Over T) (q : (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.sheaf.obj.obj (op W))), homT.hom.hom.app (op W) (((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) q) = (fwdOfSection J d.left d.right d.hom V T x W (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q)))) → (∀ (W : Over T) (p : (((fwdFunctor J d.left d.right d.hom V T).obj x).torsor.sheaf.obj.obj (op W))), invT.hom.hom.app (op W) p = ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p)))) → homT ≫ invT = 𝟙 _ := by
    intro x homT invT hspec hinvspec
    apply Sheaf.Torsor.map_hom_ext
    ext ⟨W⟩ q
    show invT.hom.hom.app (op W) (homT.hom.hom.app (op W) (((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) q)) = ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) q
    rw [hspec W q, hinvspec]
    have eq1 : (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W (fwdOfSection J d.left d.right d.hom V T x W (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q)))))) = q := (congrArg (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W) ((congrArg (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W)) (fwdSection_fwdOfSection J d.left d.right d.hom V T x W (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q)))).trans (fwdOfSection_fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q)))).trans (overmapOfSection_overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q)
    rw [eq1]

/-- The inverse and forward torsor homs for successive versus direct restriction compose to the identity on the direct side. -/
private theorem overmapCompositeFibre_inv_hom_id
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    ∀ (x : sliceQuotientObjects J d.left d.right d.hom T.left) (homT : (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x).torsor ⟶ ((fwdFunctor J d.left d.right d.hom V T).obj x).torsor)) (invT : (((fwdFunctor J d.left d.right d.hom V T).obj x).torsor ⟶ ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x).torsor)), (∀ (W : Over T) (q : (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.sheaf.obj.obj (op W))), homT.hom.hom.app (op W) (((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) q) = (fwdOfSection J d.left d.right d.hom V T x W (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q)))) → (∀ (W : Over T) (p : (((fwdFunctor J d.left d.right d.hom V T).obj x).torsor.sheaf.obj.obj (op W))), invT.hom.hom.app (op W) p = ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p)))) → invT ≫ homT = 𝟙 _ := by
    intro x homT invT hspec hinvspec
    apply Sheaf.Torsor.Hom.ext
    ext ⟨W⟩ p
    show homT.hom.hom.app (op W) (invT.hom.hom.app (op W) p) = p
    rw [hinvspec W p]
    have h1p := hspec W (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p)))
    rw [h1p, overmapSection_overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p))]
    exact (congrArg (fwdOfSection J d.left d.right d.hom V T x W) (fwdSection_fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p))).trans (fwdOfSection_fwdSection J d.left d.right d.hom V T x W p)

/-- The pushforward torsor map to the right sheaf agrees with the right pushforward on transported generators. -/
private theorem overmapCompositeFibre_toB_spec
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    ∀ (x : sliceQuotientObjects J d.left d.right d.hom T.left) (W : Over T) (q : (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.sheaf.obj.obj (op W))), ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x).toB W ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) q) =
        (((J.over V).overPullback AddCommGrpCat.{w} T).map (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right).hom.app
          (op W) (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).toB W q) := by
    intro x W q
    have hspec := (Classical.choose_spec
      ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).exists_unique_pushforward_toB (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left) (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).right) (by rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]; exact congrArg (((J.over V).overPullback AddCommGrpCat.{w} T).map) (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).w.symm)) W (((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) q))).1 (Y := W) (g := 𝟙 W) (p := q) (ν := 0) (by simp only [CategoryTheory.op_id, CategoryTheory.Functor.map_id, CategoryTheory.id_apply, ofAdd_zero, map_one, one_smul])
    have h2 := hspec
    simp only [CategoryTheory.op_id, CategoryTheory.Functor.map_id, CategoryTheory.id_apply, map_zero, add_zero] at h2
    show QuotientObject.pushforwardToB (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left) (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).right) _ (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)) W (((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) q) = (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).right).hom.app (op W) ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).toB W q)
    rw [QuotientObject.pushforwardToB_def]
    exact h2
/-- The map to the right sheaf of a successively restricted object, on a transported generator. -/
private theorem overmapCompositeFibre_toBq
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    ∀ (x : sliceQuotientObjects J d.left d.right d.hom T.left) (W : Over T) (q : (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.sheaf.obj.obj (op W))), (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).toB W q = x.toB ((Over.mk (T.hom ≫ f)).iteratedSliceForward.obj ((overMapSliceForward f T).obj W)) (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q)) := by
    intro x W q
    exact (congrArg ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).toB W) (overmapOfSection_overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q).symm).trans ((overmapFunctor_toB J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q)).trans ((congrArg ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x)).toB ((overMapSliceForward f T).obj W)) (fwdOfSection_fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q)).symm).trans (fwdFunctor_toB J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q)))))

private theorem overmapCompositeFibre_toB
  {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
  [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
  [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
  [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
  [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
  (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
  ∀ (x : sliceQuotientObjects J d.left d.right d.hom T.left) (homT : (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x).torsor ⟶ ((fwdFunctor J d.left d.right d.hom V T).obj x).torsor)), (∀ (W : Over T) (q : (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.sheaf.obj.obj (op W))), homT.hom.hom.app (op W) (((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) q) = (fwdOfSection J d.left d.right d.hom V T x W (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q)))) → ∀ (W : Over T) (q : (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.sheaf.obj.obj (op W))), (((fwdFunctor J d.left d.right d.hom V T).obj x)).toB W (homT.hom.hom.app (op W) (((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) q)) = (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x)).toB W (((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) q) := by
    intro x homT hspec
    intro W q
    exact (congrArg ((((fwdFunctor J d.left d.right d.hom V T).obj x)).toB W) (hspec W q)).trans ((fwdFunctor_toB J d.left d.right d.hom V T x W (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q))).trans ((congrArg ((((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).right).hom.app (op W)) (overmapCompositeFibre_toBq J f d T x W q).symm).trans ((overmapCompositeFibre_hψR J f d T W ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).toB W q)).symm.trans (overmapCompositeFibre_toB_spec J f d T x W q).symm)))

/-- The forward torsor hom for successive versus direct restriction commutes with the maps to the right sheaf. -/
private theorem overmapCompositeFibre_compatible
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    ∀ (x : sliceQuotientObjects J d.left d.right d.hom T.left) (homT : (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x).torsor ⟶ ((fwdFunctor J d.left d.right d.hom V T).obj x).torsor)), (∀ (W : Over T) (q : (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.sheaf.obj.obj (op W))), homT.hom.hom.app (op W) (((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) q) = (fwdOfSection J d.left d.right d.hom V T x W (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q)))) → ∀ (W : Over T) (p : (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x).torsor.sheaf.obj.obj (op W))), (((fwdFunctor J d.left d.right d.hom V T).obj x)).toB W (homT.hom.hom.app (op W) p) = (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x)).toB W p := by
    intro x homT hspec W p
    have toBhom_fwd : (((fwdFunctor J d.left d.right d.hom V T).obj x)).torsor.sheaf ⟶ (sheafCompose ((J.over V).over T) (forget AddCommGrpCat.{w})).obj (((J.overPullback AddCommGrpCat.{w} V).obj d.right).over T) :=
      ObjectProperty.homMk
        { app := fun W => TypeCat.ofHom ((((fwdFunctor J d.left d.right d.hom V T).obj x)).toB W.unop)
          naturality := by
            intro X Y φ
            cases X with
            | op W =>
            cases Y with
            | op Z =>
              ext s
              exact ((((fwdFunctor J d.left d.right d.hom V T).obj x)).toB_natural φ.unop s).symm }
    have toBhom_comp : (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x)).torsor.sheaf ⟶ (sheafCompose ((J.over V).over T) (forget AddCommGrpCat.{w})).obj (((J.overPullback AddCommGrpCat.{w} V).obj d.right).over T) :=
      ObjectProperty.homMk
        { app := fun W => TypeCat.ofHom ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x)).toB W.unop)
          naturality := by
            intro X Y φ
            cases X with
            | op W =>
            cases Y with
            | op Z =>
              ext s
              exact ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x)).toB_natural φ.unop s).symm }
    refine CategoryTheory.Presieve.IsSeparatedFor.ext (P := ((sheafCompose ((J.over V).over T) (forget AddCommGrpCat.{w})).obj (((J.overPullback AddCommGrpCat.{w} V).obj d.right).over T)).obj) (R := CategoryTheory.Presheaf.imageSieve ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.mulRightPairing ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom p) ?_ ?_
    · exact (CategoryTheory.Presheaf.IsSheaf.isSheafFor ((sheafCompose ((J.over V).over T) (forget AddCommGrpCat.{w})).obj (((J.overPullback AddCommGrpCat.{w} V).obj d.right).over T)).property _ (CategoryTheory.Presheaf.imageSieve_mem ((J.over V).over T) ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.mulRightPairing ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom p)).isSeparatedFor
    · intro V₀ g hg
      have ht : ∃ t, (((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.mulRightPairing ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op V₀) t) = ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.map ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).sheaf.obj.map g.op p := hg
      obtain ⟨t, ht⟩ := ht
      obtain ⟨q, ν⟩ := t
      obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (((J.overPullback AddCommGrpCat.{w} V).obj d.left).over T) (op V₀)).surjective ν
      have hrestrict : (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x)).torsor.sheaf.obj.map g.op p = abelianSheafToGrpSheafObjEquiv (((J.overPullback AddCommGrpCat.{w} V).obj d.left).over T) (op V₀) (Multiplicative.ofAdd a) • ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op V₀) q := by
        show ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.map ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).sheaf.obj.map g.op p = (abelianSheafToGrpSheafObjEquiv (((J.overPullback AddCommGrpCat.{w} V).obj d.left).over T) (op V₀) (Multiplicative.ofAdd a)) • ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op V₀) q
        rw [← ht]
        exact (Sheaf.Torsor.mulRightPairing_hom_app ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left)) (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor (op V₀) q (abelianSheafToGrpSheafObjEquiv (((J.overPullback AddCommGrpCat.{w} V).obj d.left).over T) (op V₀) (Multiplicative.ofAdd a)))
      refine (QuotientObject.toB_natural _ g _).trans ?_
      refine (congrArg _ (NatTrans.naturality_apply homT.hom.hom g.op p).symm).trans ?_
      refine (congrArg _ (congrArg _ hrestrict)).trans ?_
      refine (congrArg _ (homT.map_smul _ _ _)).trans ?_
      refine (QuotientObject.equivariant _ _ _ _).trans ?_
      refine (congrArg _ (overmapCompositeFibre_toB J f d T x homT hspec V₀ q)).trans ?_
      refine (QuotientObject.equivariant _ _ _ _).symm.trans ?_
      refine (congrArg _ hrestrict.symm).trans ?_
      exact (QuotientObject.toB_natural _ g _).symm

  /-- The inverse torsor hom for successive versus direct restriction commutes with the maps to the right sheaf. -/
private theorem overmapCompositeFibre_compatible_inv
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    ∀ (x : sliceQuotientObjects J d.left d.right d.hom T.left) (invT : (((fwdFunctor J d.left d.right d.hom V T).obj x).torsor ⟶ ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x).torsor)), (∀ (W : Over T) (p : (((fwdFunctor J d.left d.right d.hom V T).obj x).torsor.sheaf.obj.obj (op W))), invT.hom.hom.app (op W) p = ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p)))) → ∀ (W : Over T) (p : (((fwdFunctor J d.left d.right d.hom V T).obj x).torsor.sheaf.obj.obj (op W))), (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).obj x)).toB W (invT.hom.hom.app (op W) p) = (((fwdFunctor J d.left d.right d.hom V T).obj x)).toB W p := by
    intro x invT hinvspec W p
    obtain ⟨homT, hspec⟩ := overmapCompositeFibre_hom J f d T x
    have happ : homT.hom.hom.app (op W) (invT.hom.hom.app (op W) p) = p := by
      rw [hinvspec W p, hspec W (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p)))]
      show fwdOfSection J d.left d.right d.hom V T x W (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p))))) = p
      have eq1 : fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p)))) = fwdSection J d.left d.right d.hom V T x W p := (congrArg (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W)) (overmapSection_overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p)))).trans (fwdSection_fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W p))
      rw [eq1, fwdOfSection_fwdSection]
    have hcomp := overmapCompositeFibre_compatible J f d T x homT hspec W (invT.hom.hom.app (op W) p)
    rw [happ] at hcomp
    exact hcomp.symm


/-- Naturality of the fibre comparison for successive versus direct restriction under pushforward of arrows. -/
private theorem overmapCompositeFibre_car
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    ∀ {x y : sliceQuotientObjects J d.left d.right d.hom T.left} (φ : x ⟶ y) (W : Over T)
      (q : ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.sheaf.obj.obj (op W)),
      (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T)).map φ).toIso.hom.hom.hom.app (op W)
        (((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) q)) =
      (((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj y).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W)
        (((overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).map ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).map φ)).toIso.hom.hom.hom.app (op W) q))) := by
    intro x y φ W q
    have heq := QuotientIso.pushforwardCarrierMap_toMap (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left) ((overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).map ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).map φ))))
    exact congrFun (congrArg (fun k => k.hom.app (op W)) heq) q
/-- The fibre comparison for successive versus direct restriction: forward transport to the
slice over `U`, then overmap transport along `f`, then push-forward along the canonical
identification of the pulled-back arrow with the direct arrow, is naturally isomorphic to
direct forward transport to the slice over `V`. The comparison sends the generator `[q, 0]`
to the transported generator. -/
theorem quotientPicard_overmapCompositeFibreIso
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    (d : Arrow (Sheaf J AddCommGrpCat.{w})) (T : Over V) :
    ∃ θ : (fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙
          overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
            ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
            ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙
          QuotientObject.slicePushforward
            ((eqToIso (congrArg Functor.mapArrow
              (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left
            ((eqToIso (congrArg Functor.mapArrow
              (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).right
            ((eqToIso (congrArg Functor.mapArrow
              (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).w.symm T) ≅
        (fwdFunctor J d.left d.right d.hom V T),
      ∀ (x : sliceQuotientObjects J d.left d.right d.hom T.left) (W : Over T)
        (q : ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙
          overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
            ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
            ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.sheaf.obj.obj (op W)),
        (θ.hom.app x).toIso.hom.hom.hom.app (op W)
            ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙
              overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
                ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
                ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over V).over T)).map
                (((J.over V).overPullback AddCommGrpCat.{w} T).map
                  ((eqToIso (congrArg Functor.mapArrow
                    (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app
              (op W) q) =
          fwdOfSection J d.left d.right d.hom V T x W
            (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x
              ((overMapSliceForward f T).obj W)
              (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left)
                ((J.overPullback AddCommGrpCat.{w} U).obj d.right)
                ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T
                ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q)) := by
  have hhom := fun x => overmapCompositeFibre_hom J f d T x
  have hinv := fun x => overmapCompositeFibre_inv J f d T x
  have hinv' : ∀ (z : sliceQuotientObjects J d.left d.right d.hom T.left) (W : Over T)
    (s : z.torsor.sheaf.obj.obj (op (T.iteratedSliceForward.obj W))), ((hinv z).choose).hom.hom.app (op W) (fwdOfSection J d.left d.right d.hom V T z W s) = ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj z)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) (overmapOfSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj z) W (fwdOfSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) z ((overMapSliceForward f T).obj W) s)) := by
    intro z W s
    rw [(hinv z).choose_spec W (fwdOfSection J d.left d.right d.hom V T z W s), fwdSection_fwdOfSection]
  have hcompapp : ∀ {x y z : sliceQuotientObjects (J.over V) (((J.overPullback AddCommGrpCat.{w} V).obj d.left)) (((J.overPullback AddCommGrpCat.{w} V).obj d.right)) (((J.overPullback AddCommGrpCat.{w} V).map d.hom)) T} (f : x ⟶ y) (g : y ⟶ z) (W : Over T) (s : x.torsor.sheaf.obj.obj (op W)), (f ≫ g).toIso.hom.hom.hom.app (op W) s = g.toIso.hom.hom.hom.app (op W) (f.toIso.hom.hom.hom.app (op W) s) := fun f g W s => rfl
  refine ⟨⟨⟨fun x => QuotientIso.mk { hom := (hhom x).choose, inv := (hinv x).choose, hom_inv_id := overmapCompositeFibre_hom_inv_id J f d T x (hhom x).choose (hinv x).choose (hhom x).choose_spec (hinv x).choose_spec, inv_hom_id := overmapCompositeFibre_inv_hom_id J f d T x (hhom x).choose (hinv x).choose (hhom x).choose_spec (hinv x).choose_spec } (overmapCompositeFibre_compatible J f d T x (hhom x).choose (hhom x).choose_spec), ?_⟩, ⟨fun x => QuotientIso.mk { hom := (hinv x).choose, inv := (hhom x).choose, hom_inv_id := overmapCompositeFibre_inv_hom_id J f d T x (hhom x).choose (hinv x).choose (hhom x).choose_spec (hinv x).choose_spec, inv_hom_id := overmapCompositeFibre_hom_inv_id J f d T x (hhom x).choose (hinv x).choose (hhom x).choose_spec (hinv x).choose_spec } (overmapCompositeFibre_compatible_inv J f d T x (hinv x).choose (hinv x).choose_spec), ?_⟩, ?_, ?_⟩,
    fun x W q => (hhom x).choose_spec W q⟩
  · intro x y φ
    apply QuotientIso.ext
    apply Iso.ext
    apply Sheaf.Torsor.map_hom_ext
    ext ⟨W⟩ q
    simp only [CategoryTheory.ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
    show (hhom y).choose.hom.hom.app (op W)
        ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).map φ).toIso.hom.hom.hom.app (op W))
          ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) q)) =
      (((fwdFunctor J d.left d.right d.hom V T).map φ).toIso.hom.hom.hom.app (op W))
        ((hhom x).choose.hom.hom.app (op W)
          ((((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T).obj x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over V).over T)).map (((J.over V).overPullback AddCommGrpCat.{w} T).map ((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)).hom.app d).left))).hom.app (op W) q))
    rw [overmapCompositeFibre_car J f d T, (hhom y).choose_spec, (hhom x).choose_spec]
    rw [fwdFunctor_map_app J d.left d.right d.hom V T φ W (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q))]
    rw [← overmapOfSection_overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q]
    rw [overmapFunctor_map_app, overmapSection_overmapOfSection]
    rw [← fwdOfSection_fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q)]
    rw [fwdFunctor_map_app J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) φ ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) x ((overMapSliceForward f T).obj W) (overmapSection J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f))).obj x) W q))]
    rw [overmapSection_overmapOfSection, fwdSection_fwdOfSection, fwdSection_fwdOfSection]
    exact rfl
  · intro x y φ
    apply QuotientIso.ext
    apply Iso.ext
    apply Sheaf.Torsor.Hom.ext
    ext ⟨W⟩ s
    rw [← fwdOfSection_fwdSection J d.left d.right d.hom V T x W s]
    show (hinv y).choose.hom.hom.app (op W)
        ((((fwdFunctor J d.left d.right d.hom V T).map φ).toIso.hom.hom.hom.app (op W))
          (fwdOfSection J d.left d.right d.hom V T x W (fwdSection J d.left d.right d.hom V T x W s))) =
      (((fwdFunctor J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) ⋙ overmapFunctor J f ((J.overPullback AddCommGrpCat.{w} U).obj d.left) ((J.overPullback AddCommGrpCat.{w} U).obj d.right) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) T ⋙ QuotientObject.slicePushforward (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).left (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).right (((eqToIso (congrArg Functor.mapArrow (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm))).hom.app d).w.symm T).map φ).toIso.hom.hom.hom.app (op W))
        ((hinv x).choose.hom.hom.app (op W)
          (fwdOfSection J d.left d.right d.hom V T x W (fwdSection J d.left d.right d.hom V T x W s)))
    rw [fwdFunctor_map_app]
    rw [hinv', hinv', overmapCompositeFibre_car J f d T, overmapFunctor_map_app]
    rw [fwdFunctor_map_app J d.left d.right d.hom U (Over.mk (T.hom ≫ f)) φ ((overMapSliceForward f T).obj W) (fwdSection J d.left d.right d.hom V T x W s)]
    exact rfl
  · ext x
    apply QuotientIso.ext
    apply Iso.ext
    exact overmapCompositeFibre_hom_inv_id J f d T x (hhom x).choose (hinv x).choose (hhom x).choose_spec (hinv x).choose_spec
  · ext x
    apply QuotientIso.ext
    apply Iso.ext
    exact overmapCompositeFibre_inv_hom_id J f d T x (hhom x).choose (hinv x).choose (hhom x).choose_spec (hinv x).choose_spec


end HodgeAtoms.Stack