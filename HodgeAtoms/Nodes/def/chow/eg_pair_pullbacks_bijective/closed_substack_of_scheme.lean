module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import StacksFrontier.AlgebraicGeometry.Morphisms.ProperComplementExtension

public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private def closedImmersionObjProp {C X : Scheme.{u}} (i : C ⟶ X) :
    Pseudofunctor.ObjectProperty (schemeStack X).toSchPseudofunctor where
  prop T f := ∃ g : unop T.as ⟶ C, g ≫ i = f.down.as

private instance closedImmersionObjProp_isIso {C X : Scheme.{u}} (i : C ⟶ X) :
    (closedImmersionObjProp i).IsClosedUnderIsomorphisms :=
  ⟨fun _ => ⟨fun e ⟨g, hg⟩ => ⟨g, hg.trans (Discrete.eq_of_hom e.hom)⟩⟩⟩

private instance closedImmersionObjProp_isRes {C X : Scheme.{u}} (i : C ⟶ X) :
    (closedImmersionObjProp i).IsClosedUnderMapObj :=
  ⟨fun {T₁ T₂ M} ⟨g, hg⟩ f => ⟨f.as.unop ≫ g, by
    change (f.as.unop ≫ g) ≫ i = f.as.unop ≫ M.down.as
    rw [Category.assoc, hg]⟩⟩

private lemma closedImmersionObjProp_isStack {C X : Scheme.{u}} (i : C ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] :
    (closedImmersionObjProp i).fullsubcategory.IsStack Scheme.fppfTopology := by
  have _ := (schemeStack X).isStack
  refine (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
    (fun S => (schemeStack X).isGroupoid S.unop) (closedImmersionObjProp i)).mpr ?_
  intro T x R hR hloc
  have hsh : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj C) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj C)
  let fam : Presieve.FamilyOfElements (yoneda.obj C) R.arrows := fun {T'} f hf =>
    (hloc f hf).choose
  have hfam_spec : ∀ {T' : Scheme.{u}} (f : T' ⟶ T) (hf : R.arrows f),
      fam f hf ≫ i = f ≫ x.down.as := fun f hf => (hloc f hf).choose_spec
  have hcompat : fam.Compatible := by
    intro Y₁ Y₂ Z' g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
    change g₁ ≫ fam f₁ hf₁ = g₂ ≫ fam f₂ hf₂
    apply (cancel_mono i).mp
    rw [Category.assoc, Category.assoc, hfam_spec f₁ hf₁, hfam_spec f₂ hf₂,
      ← Category.assoc, ← Category.assoc, hcomm]
  have hR' : Sieve.generate R.arrows ∈ Scheme.fppfTopology T := by
    simpa [Sieve.generate_sieve] using hR
  obtain ⟨g, hg_amalg, _⟩ := (hsh.isSheafFor R.arrows hR') fam hcompat
  refine ⟨g, ?_⟩
  have hshX : Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj X) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj X)
  apply (hshX.isSheafFor R.arrows hR').isSeparatedFor.ext
  intro T' f hf
  change f ≫ (g ≫ i) = f ≫ x.down.as
  rw [← Category.assoc]
  have hg' : f ≫ g = fam f hf := hg_amalg f hf
  rw [hg', hfam_spec f hf]

private lemma strongTrans_scheme_eval {S X : Scheme.{u}}
    (s : Pseudofunctor.StrongTrans (schemeStack S).toSchPseudofunctor
      (schemeStack X).toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ) (u : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩) :
    ((s.app ⟨b⟩).toFunctor.obj u).down.as =
      u.down.as ≫ ((s.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩).down.as := by
  have hnat := Discrete.eq_of_hom
    ((Cat.Hom.toNatIso (s.naturality u.down.as.op.toLoc)).hom.app ⟨⟨𝟙 S⟩⟩)
  have hu : (((schemeStack S).toSchPseudofunctor.map u.down.as.op.toLoc).toFunctor.obj ⟨⟨𝟙 S⟩⟩) = u := by
    rcases u with ⟨⟨u⟩⟩
    apply ULift.ext; apply Discrete.ext
    exact Category.comp_id u
  change ((s.app ⟨b⟩).toFunctor.obj
      (((schemeStack S).toSchPseudofunctor.map u.down.as.op.toLoc).toFunctor.obj ⟨⟨𝟙 S⟩⟩)).down.as =
    u.down.as ≫ ((s.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩).down.as at hnat
  rw [hu] at hnat
  exact hnat

private def closedImmersionPullbackObj {C X S : Scheme.{u}} (i : C ⟶ X)
    (s : Pseudofunctor.StrongTrans (schemeStack S).toSchPseudofunctor
      (schemeStack X).toSchPseudofunctor)
    (t : S ⟶ X)
    (ht : ∀ (b : Scheme.{u}ᵒᵖ) (u : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩),
      ((s.app ⟨b⟩).toFunctor.obj u).down.as = u.down.as ≫ t)
    (b : Scheme.{u}ᵒᵖ)
    (y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Limits.pullback i t))).obj ⟨b⟩) :
    Limits.CategoricalPullback ((closedImmersionObjProp i).ι.app ⟨b⟩).toFunctor
      (s.app ⟨b⟩).toFunctor where
  fst := ⟨⟨⟨y.down.as ≫ Limits.pullback.snd i t ≫ t⟩⟩,
    ⟨y.down.as ≫ Limits.pullback.fst i t, by
      change (y.down.as ≫ Limits.pullback.fst i t) ≫ i = y.down.as ≫ Limits.pullback.snd i t ≫ t
      rw [Category.assoc, Limits.pullback.condition]⟩⟩
  snd := ⟨⟨y.down.as ≫ Limits.pullback.snd i t⟩⟩
  iso := eqToIso (ULift.ext (Discrete.ext (by
    change y.down.as ≫ Limits.pullback.snd i t ≫ t =
      ((s.app ⟨b⟩).toFunctor.obj ⟨⟨y.down.as ≫ Limits.pullback.snd i t⟩⟩).down.as
    rw [ht b ⟨⟨y.down.as ≫ Limits.pullback.snd i t⟩⟩, Category.assoc])))

private def closedImmersionPullbackEquiv {C X S : Scheme.{u}} (i : C ⟶ X)
    (s : Pseudofunctor.StrongTrans (schemeStack S).toSchPseudofunctor
      (schemeStack X).toSchPseudofunctor)
    (t : S ⟶ X)
    (ht : ∀ (b : Scheme.{u}ᵒᵖ) (u : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩),
      ((s.app ⟨b⟩).toFunctor.obj u).down.as = u.down.as ≫ t)
    (b : Scheme.{u}ᵒᵖ) :
    (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Limits.pullback i t))).obj ⟨b⟩ ⥤
      Limits.CategoricalPullback ((closedImmersionObjProp i).ι.app ⟨b⟩).toFunctor
        (s.app ⟨b⟩).toFunctor where
  obj := closedImmersionPullbackObj i s t ht b
  map {y₁ y₂} k :=
    eqToHom (congrArg (closedImmersionPullbackObj i s t ht b)
      (ULift.ext (Discrete.ext (Discrete.eq_of_hom k))))
  map_id _ := by
    apply Limits.CategoricalPullback.hom_ext
    · apply ObjectProperty.hom_ext; exact Discrete.hom_eq
    · exact Discrete.hom_eq
  map_comp _ _ := by
    apply Limits.CategoricalPullback.hom_ext
    · apply ObjectProperty.hom_ext; exact Discrete.hom_eq
    · exact Discrete.hom_eq

private lemma closedImmersionPullbackEquiv_isEquiv {C X S : Scheme.{u}} (i : C ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i]
    (s : Pseudofunctor.StrongTrans (schemeStack S).toSchPseudofunctor
      (schemeStack X).toSchPseudofunctor)
    (t : S ⟶ X)
    (ht : ∀ (b : Scheme.{u}ᵒᵖ) (u : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩),
      ((s.app ⟨b⟩).toFunctor.obj u).down.as = u.down.as ≫ t)
    (b : Scheme.{u}ᵒᵖ) :
    (closedImmersionPullbackEquiv i s t ht b).IsEquivalence := by
  have _ : (closedImmersionPullbackEquiv i s t ht b).Faithful :=
    ⟨fun _ => Discrete.hom_eq⟩
  have _ : (closedImmersionPullbackEquiv i s t ht b).Full :=
    ⟨fun {y₁ y₂} m => by
      have hsnd : y₁.down.as ≫ Limits.pullback.snd i t = y₂.down.as ≫ Limits.pullback.snd i t :=
        Discrete.eq_of_hom m.snd
      have hfst : y₁.down.as ≫ Limits.pullback.fst i t = y₂.down.as ≫ Limits.pullback.fst i t := by
        apply (cancel_mono i).mp
        rw [Category.assoc, Category.assoc, Limits.pullback.condition, ← Category.assoc,
          ← Category.assoc, hsnd]
      have hy : y₁ = y₂ := ULift.ext (Discrete.ext (Limits.pullback.hom_ext hfst hsnd))
      refine ⟨eqToHom hy, ?_⟩
      apply Limits.CategoricalPullback.hom_ext
      · apply ObjectProperty.hom_ext; exact Discrete.hom_eq
      · exact Discrete.hom_eq⟩
  have _ : (closedImmersionPullbackEquiv i s t ht b).EssSurj :=
    ⟨fun c => by
      have hg : c.fst.property.choose ≫ i = c.snd.down.as ≫ t := by
        have h1 : c.fst.property.choose ≫ i = c.fst.obj.down.as := c.fst.property.choose_spec
        have h2 : c.fst.obj.down.as = ((s.app ⟨b⟩).toFunctor.obj c.snd).down.as :=
          Discrete.eq_of_hom c.iso.hom
        rw [h1, h2, ht b c.snd]
      let y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj (Limits.pullback i t))).obj ⟨b⟩ :=
        ⟨⟨Limits.pullback.lift c.fst.property.choose c.snd.down.as hg⟩⟩
      refine ⟨y, ⟨Limits.CategoricalPullback.mkIso
        (ObjectProperty.isoMk _ (eqToIso (ULift.ext (Discrete.ext ?_))))
        (eqToIso (ULift.ext (Discrete.ext ?_)))
        Discrete.hom_eq⟩⟩
      · change Limits.pullback.lift c.fst.property.choose c.snd.down.as hg ≫
            Limits.pullback.snd i t ≫ t = c.fst.obj.down.as
        rw [← Category.assoc, Limits.pullback.lift_snd]
        have h2 : c.fst.obj.down.as = ((s.app ⟨b⟩).toFunctor.obj c.snd).down.as :=
          Discrete.eq_of_hom c.iso.hom
        rw [← ht b c.snd, ← h2]
      · change Limits.pullback.lift c.fst.property.choose c.snd.down.as hg ≫
            Limits.pullback.snd i t = c.snd.down.as
        exact Limits.pullback.lift_snd _ _ _⟩
  exact {}

private lemma closedImmersionObjProp_isClosedImmersion {C X : Scheme.{u}} (i : C ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] :
    IsClosedImmersion
      (X := ⟨(closedImmersionObjProp i).fullsubcategory,
        objectProperty_fullsubcategory_isGroupoid (schemeStack X) (closedImmersionObjProp i),
        closedImmersionObjProp_isStack i⟩)
      (Y := schemeStack X) (closedImmersionObjProp i).ι := by
  refine ⟨objectProperty_fullsubcategory_isGroupoid (schemeStack X) (closedImmersionObjProp i),
    (schemeStack X).isGroupoid, ?_⟩
  intro S s
  let t : S ⟶ X := ((s.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩).down.as
  have ht : ∀ (b : Scheme.{u}ᵒᵖ) (u : (schemeStack S).toSchPseudofunctor.obj ⟨b⟩),
      ((s.app ⟨b⟩).toFunctor.obj u).down.as = u.down.as ≫ t := strongTrans_scheme_eval s
  let p₂ : Limits.pullback i t ⟶ S := Limits.pullback.snd i t
  have : AlgebraicGeometry.IsClosedImmersion p₂ := inferInstance
  let R : SpaceRep (closedImmersionObjProp i).ι s :=
    { space := yoneda.obj (Limits.pullback i t)
      isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj _
      equiv := closedImmersionPullbackEquiv i s t ht
      isEquivalence := closedImmersionPullbackEquiv_isEquiv i s t ht
      naturality := fun {b b'} u =>
        NatIso.ofComponents (fun y =>
          Limits.CategoricalPullback.mkIso
            (ObjectProperty.isoMk _ (eqToIso (ULift.ext (Discrete.ext (by
              change (u.unop ≫ y.down.as) ≫ p₂ ≫ t = u.unop ≫ y.down.as ≫ p₂ ≫ t
              rw [Category.assoc])))))
            (eqToIso (ULift.ext (Discrete.ext (by
              change (u.unop ≫ y.down.as) ≫ p₂ = u.unop ≫ y.down.as ≫ p₂
              rw [Category.assoc]))))
            Discrete.hom_eq)
          (fun _ => by
            apply Limits.CategoricalPullback.hom_ext
            · apply ObjectProperty.hom_ext; exact Discrete.hom_eq
            · exact Discrete.hom_eq) }
  refine ⟨R, ?_⟩
  have hto : R.toBase = yoneda.map p₂ := by
    ext b y
    rfl
  rw [hto]
  exact CategoryTheory.MorphismProperty.relative_map (f := p₂) inferInstance

/-- Every closed subset `Z` of a scheme `X` underlies a closed substack of `schemeStack X`,
characterized on reduced test schemes by set-theoretic containment in `Z`. -/
@[blueprint "eg_pair_closed_substack_of_scheme"]
theorem closedSubstack_of_isClosed_scheme
    {X : Scheme.{u}} (Z : Set X) (hZ : IsClosed Z) :
    ∃ W : ClosedSubstack (schemeStack X),
      (∀ (T : Scheme.{u}) (f : T ⟶ X),
        W.objects.prop ⟨op T⟩ ⟨⟨f⟩⟩ → Set.range f.base ⊆ Z) ∧
      (∀ (S : Scheme.{u}) [AlgebraicGeometry.IsReduced S] (f : S ⟶ X),
        W.objects.prop ⟨op S⟩ ⟨⟨f⟩⟩ ↔ Set.range f.base ⊆ Z) := by
  obtain ⟨C, i, hi, hrange⟩ := Stacks.AlgebraicGeometry.exists_isClosedImmersion_range_eq Z hZ
  refine ⟨ClosedSubstack.mk (closedImmersionObjProp i)
      (closedImmersionObjProp_isIso i)
      (closedImmersionObjProp_isRes i)
      (closedImmersionObjProp_isStack i)
      (closedImmersionObjProp_isClosedImmersion i), ?_, ?_⟩
  · intro T f ⟨g, hg⟩
    change g ≫ i = f at hg
    rw [← hrange, ← hg]
    rintro _ ⟨x, rfl⟩
    exact ⟨g.base x, rfl⟩
  · intro S _ f
    constructor
    · rintro ⟨g, hg⟩
      change g ≫ i = f at hg
      rw [← hrange, ← hg]
      rintro _ ⟨x, rfl⟩
      exact ⟨g.base x, rfl⟩
    · intro hf
      rw [← hrange] at hf
      exact ⟨Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced i f hf,
        Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced_fac i f hf⟩

/-- A closed immersion of schemes cuts out a closed substack of the scheme stack, whose
test objects are exactly the morphisms factoring through the closed immersion. -/
theorem closedSubstack_of_isClosedImmersion {C X : Scheme.{u}} (i : C ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] :
    ∃ W : ClosedSubstack (schemeStack X),
      ∀ (T : Scheme.{u}) (f : T ⟶ X),
        W.objects.prop ⟨op T⟩ ⟨⟨f⟩⟩ ↔ ∃ g : T ⟶ C, g ≫ i = f := by
  refine ⟨ClosedSubstack.mk (closedImmersionObjProp i)
      (closedImmersionObjProp_isIso i)
      (closedImmersionObjProp_isRes i)
      (closedImmersionObjProp_isStack i)
      (closedImmersionObjProp_isClosedImmersion i), fun T f => ?_⟩
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, hg⟩

end HodgeAtoms.Stack
