module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.def.chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.product_map
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import StacksFrontier.AlgebraicGeometry.Different.TheDifferent.SmoothFlat
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_to_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DimensionFormula
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

theorem bicatEq_fst_app_obj {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
    {a : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f a)
    (b : Scheme.{u}ᵒᵖ) (x : ULift.{u + 1} (Discrete (R.space.obj b))) :
    ((R.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a).app
        ⟨b⟩).toFunctor.obj x =
      ((R.equiv b).obj x).fst := rfl


private lemma bicatEq_snd_app_obj {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
    {a : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f a)
    (b : Scheme.{u}ᵒᵖ) (x : ULift.{u + 1} (Discrete (R.space.obj b))) :
    ((R.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a).app
        ⟨b⟩).toFunctor.obj x =
      ((R.equiv b).obj x).snd := rfl


/-- An isomorphism of presheaves induces a fibrewise equivalence on ofPresheafHom. -/
private lemma ofPresheafHom_isEquivalence_of_iso_local {P Q : SchemePresheaf.{u}} (e : P ≅ Q)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((ofPresheafHom e.hom).app b).toFunctor.IsEquivalence := by
  obtain ⟨b⟩ := b
  refine { faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
           full := ⟨fun {x y} f ↦ ?_⟩
           essSurj := ⟨fun y ↦ ?_⟩ }
  · obtain ⟨⟨x⟩⟩ := x
    obtain ⟨⟨y⟩⟩ := y
    have hxy : e.hom.app b x = e.hom.app b y := Discrete.eq_of_hom f
    have heq : x = y := by
      calc x = (e.hom.app b ≫ e.inv.app b) x := by rw [e.hom_inv_id_app]; rfl
        _ = (e.hom.app b ≫ e.inv.app b) y := congrArg (e.inv.app b) hxy
        _ = y := by rw [e.hom_inv_id_app]; rfl
    subst heq
    exact ⟨𝟙 _, Subsingleton.elim _ _⟩
  · obtain ⟨⟨y⟩⟩ := y
    refine ⟨⟨⟨e.inv.app b y⟩⟩, ⟨eqToIso ?_⟩⟩
    change ULift.up (Discrete.mk ((e.inv.app b ≫ e.hom.app b) y)) = ULift.up (Discrete.mk y)
    rw [e.inv_hom_id_app]; rfl


/-- The second component of a bundle representation fibre is the scheme point named by
the projection composed with the base projection. -/
theorem bundleSndEq {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
    {a : (schemeStack T).toSchPseudofunctor.StrongTrans G} (RB : SpaceRep f a)
    {Esch : Scheme.{u}} (π : Esch ⟶ T) (hSpace : RB.space = yoneda.obj Esch)
    (hto : eqToHom hSpace.symm ≫ RB.toBase = yoneda.map π)
    (b : Scheme.{u}ᵒᵖ) (h : b.unop ⟶ Esch) :
    ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).snd = ⟨⟨h ≫ π⟩⟩ := by
  have h1 : RB.toBase.app b ((eqToHom hSpace.symm).app b h) = h ≫ π := by
    have hh := congrArg (fun φ => φ.app b h) hto
    simpa using hh
  rw [← SpaceRep.objOf_eq, SpaceRep.objOf_snd, h1, schemePt_eq_mk]


/-- The square iso for a vector bundle pulled back along an atlas: the first projection
composed with the bundle projection is the scheme projection composed with the atlas. -/
private lemma bundleSquareIso {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {r : ℕ} (hX : IsDeligneMumford X.X) (M : StackFiniteLocallyFreeModule X.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r M)
    (A : SmoothAtlas X.X.toSchPseudofunctor)
    {Esch : Scheme.{u}} (π : Esch ⟶ A.U) (RB : SpaceRep V.proj A.map)
    (hSpace : RB.space = yoneda.obj Esch)
    (hto : eqToHom hSpace.symm ≫ RB.toBase = yoneda.map π) :
    ∃ e : ofPresheafHom (eqToHom hSpace.symm) ≫
        ((RB.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj A.map) ≫ V.proj) ≅
        ofPresheafHom (yoneda.map π) ≫ A.map,
      ∀ (b : Scheme.{u}ᵒᵖ) (h : b.unop ⟶ Esch),
        (e.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨h⟩⟩ =
          ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom ≫
            eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
              (bundleSndEq RB π hSpace hto b h)) := by
  let e12 : (RB.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj A.map) ≫ V.proj ≅
      ofPresheafHom RB.toBase ≫ A.map :=
    (α_ _ _ _) ≪≫
      Bicategory.whiskerLeftIso RB.bicategoricalEquivalence.hom
        (TauCeti.Stack.twoFiberProduct.iso V.proj A.map) ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso RB.bicategoricalEquivalenceToBase A.map
  let eToBase : ofPresheafHom (eqToHom hSpace.symm) ≫ ofPresheafHom RB.toBase ≅
      ofPresheafHom (yoneda.map π) :=
    (Pseudofunctor.ofPresheafMapComp (eqToHom hSpace.symm) RB.toBase).symm ≪≫
      eqToIso (congrArg ofPresheafHom hto)
  let e : ofPresheafHom (eqToHom hSpace.symm) ≫
        ((RB.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj A.map) ≫ V.proj) ≅
      ofPresheafHom (yoneda.map π) ≫ A.map :=
    Bicategory.whiskerLeftIso _ e12 ≪≫ (α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso eToBase A.map
  have thin : ∀ (Q : SchemePresheaf.{u}) (d : Scheme.{u}ᵒᵖ)
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q).obj ⟨d⟩) (k l : x ⟶ y),
      k = l := by
    intro Q d x y k l
    let x' : ULift.{u + 1} (Discrete (Q.obj d)) := x
    let y' : ULift.{u + 1} (Discrete (Q.obj d)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) _ _
  have hSndGen : ∀ (b : Scheme.{u}ᵒᵖ) (w : RB.space.obj b),
      ((RB.equiv b).obj ⟨⟨w⟩⟩).snd = ⟨⟨RB.toBase.app b w⟩⟩ := by
    intro b w
    rw [← SpaceRep.objOf_eq, SpaceRep.objOf_snd, schemePt_eq_mk]
  have hToBaseComp : ∀ (b : Scheme.{u}ᵒᵖ) (x : ULift.{u + 1} (Discrete (RB.space.obj b))),
      (RB.bicategoricalEquivalenceToBase.hom.as.app ⟨b⟩).toNatTrans.app x =
        eqToHom (hSndGen b x.down.as) := by
    intro b x
    have thin : ∀ (Q : SchemePresheaf.{u}) (d : Scheme.{u}ᵒᵖ)
        (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Q).obj ⟨d⟩) (k l : x ⟶ y),
        k = l := by
      intro Q d x y k l
      let x' : ULift.{u + 1} (Discrete (Q.obj d)) := x
      let y' : ULift.{u + 1} (Discrete (Q.obj d)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) _ _
    exact thin (yoneda.obj A.U) b _ _ _ _
  refine ⟨e, ?_⟩
  intro b h
  have h1 : (e.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨h⟩⟩ =
      (e12.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩ ≫
      ((α_ (ofPresheafHom (eqToHom hSpace.symm)) (ofPresheafHom RB.toBase) A.map).inv.as.app
        ⟨b⟩).toNatTrans.app ⟨⟨h⟩⟩ ≫
      (A.map.app ⟨b⟩).toFunctor.map ((eToBase.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨h⟩⟩) := by
    rfl
  have ha1 : ((α_ RB.bicategoricalEquivalence.hom
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj A.map) V.proj).hom.as.app
        ⟨b⟩).toNatTrans.app ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩ = 𝟙 _ := by
    first | rfl | simp [Pseudofunctor.StrongTrans.associator_hom_as_app, NatTrans.id_app]
  have ha2 : (((α_ RB.bicategoricalEquivalence.hom
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} V.proj A.map) A.map).symm).hom.as.app
        ⟨b⟩).toNatTrans.app ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩ = 𝟙 _ := by
    first | rfl | simp [Pseudofunctor.StrongTrans.associator_inv_as_app, NatTrans.id_app]
  have hw1 : ((Bicategory.whiskerLeftIso RB.bicategoricalEquivalence.hom
        (TauCeti.Stack.twoFiberProduct.iso V.proj A.map)).hom.as.app
        ⟨b⟩).toNatTrans.app ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩ =
      ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom := by
    first | rfl | simp [Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
      TauCeti.Stack.twoFiberProduct.iso, Pseudofunctor.StrongTrans.isoMk_hom_as_app,
      SpaceRep.bicategoricalEquivalence_hom_app_obj, CategoryTheory.NatIso.ofComponents_hom_app,
      Cat.Hom.isoMk_hom]
  have hw2 : ((Bicategory.whiskerRightIso RB.bicategoricalEquivalenceToBase A.map).hom.as.app
        ⟨b⟩).toNatTrans.app ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩ =
      eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
        (hSndGen b ((eqToHom hSpace.symm).app b h))) := by
    have step1 : ((Bicategory.whiskerRightIso RB.bicategoricalEquivalenceToBase A.map).hom.as.app
          ⟨b⟩).toNatTrans.app ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩ =
        (A.map.app ⟨b⟩).toFunctor.map
          ((RB.bicategoricalEquivalenceToBase.hom.as.app ⟨b⟩).toNatTrans.app
            ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩) := by
      rfl
    rw [step1, hToBaseComp]
    exact eqToHom_map _ _
  have h2 : (e12.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩ =
      ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom ≫
        eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
          (hSndGen b ((eqToHom hSpace.symm).app b h))) := by
    have hcomp : (e12.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩ =
        ((α_ RB.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj A.map) V.proj).hom.as.app
          ⟨b⟩).toNatTrans.app ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩ ≫
        ((Bicategory.whiskerLeftIso RB.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.iso V.proj A.map)).hom.as.app
          ⟨b⟩).toNatTrans.app ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩ ≫
        (((α_ RB.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} V.proj A.map) A.map).symm).hom.as.app
          ⟨b⟩).toNatTrans.app ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩ ≫
        ((Bicategory.whiskerRightIso RB.bicategoricalEquivalenceToBase A.map).hom.as.app
          ⟨b⟩).toNatTrans.app ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩ := rfl
    rw [hcomp, ha1, hw1, ha2, hw2]
    calc (𝟙 _ ≫ (((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom ≫ 𝟙 _ ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (hSndGen b ((eqToHom hSpace.symm).app b h)))))
        = ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom ≫ 𝟙 _ ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (hSndGen b ((eqToHom hSpace.symm).app b h))) := Category.id_comp _
      _ = ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (hSndGen b ((eqToHom hSpace.symm).app b h))) := by
          simp only [Category.assoc, Category.id_comp, Category.comp_id]
  have h3 : (eToBase.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨h⟩⟩ =
      eqToHom (congrArg (fun w => (⟨⟨w⟩⟩ :
        (schemeStack A.U).toSchPseudofunctor.obj ⟨b⟩))
        (congrArg (fun φ => φ.app b h) hto)) := by
    exact thin (yoneda.obj A.U) b _ _ _ _
  have haInv : ((α_ (ofPresheafHom (eqToHom hSpace.symm)) (ofPresheafHom RB.toBase)
        A.map).inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨h⟩⟩ = 𝟙 _ := rfl
  have hY : (A.map.app ⟨b⟩).toFunctor.map
      (eqToHom (congrArg (fun w => (⟨⟨w⟩⟩ :
        (schemeStack A.U).toSchPseudofunctor.obj ⟨b⟩))
        (congrArg (fun φ => φ.app b h) hto))) =
      eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj (bundleSndEq RB π hSpace hto b h)) :=
    eqToHom_map _ _
  rw [h1, h2, h3, haInv]
  calc (((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom ≫
        eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
          (hSndGen b ((eqToHom hSpace.symm).app b h)))) ≫ 𝟙 _ ≫
      (A.map.app ⟨b⟩).toFunctor.map
        (eqToHom (congrArg (fun w => (⟨⟨w⟩⟩ :
          (schemeStack A.U).toSchPseudofunctor.obj ⟨b⟩))
          (congrArg (fun φ => φ.app b h) hto)))
      = ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom ≫
        eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj (bundleSndEq RB π hSpace hto b h)) := by
        rw [hY]
        erw [Category.comp_id]
        try erw [Category.assoc]
        try erw [Category.id_comp]
        try erw [eqToHom_trans]
        try rfl


/-- Chart lemma: pulling a vector bundle back along a smooth atlas of the base gives a smooth
atlas of the total stack, over the atlas, with the scheme projection smooth of relative
dimension `r` and the expected structure-map compatibility. -/
theorem bundleSmoothAtlas {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {r : ℕ} (hX : IsDeligneMumford X.X) (M : StackFiniteLocallyFreeModule X.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r M)
    (A : SmoothAtlas X.X.toSchPseudofunctor) :
    ∃ (B : SmoothAtlas V.total.toSchPseudofunctor) (π : B.U ⟶ A.U)
      (RB : SpaceRep V.proj A.map)
      (hSpace : RB.space = yoneda.obj B.U)
      (hto : eqToHom hSpace.symm ≫ RB.toBase = yoneda.map π),
      ∃ (hBmap : B.map = ofPresheafHom (eqToHom hSpace.symm) ≫
          (RB.bicategoricalEquivalence.hom ≫
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj A.map)),
        SmoothOfRelativeDimension r π ∧
        (bundleTotalSpace hX V).atlasStr B = π ≫ X.atlasStr A ∧
        ∃ e : (B.map ≫ V.proj : (schemeStack B.U).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
          ofPresheafHom (yoneda.map π) ≫ A.map,
          ∀ (b : Scheme.{u}ᵒᵖ) (h : b.unop ⟶ B.U),
            (e.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨h⟩⟩ =
              eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj
                ((congrArg (fun μ => (μ.app ⟨b⟩).toFunctor.obj ⟨⟨h⟩⟩) hBmap).trans
                  (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩))) ≫
              ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom ≫
                eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
                  (bundleSndEq RB π hSpace hto b h)) := by
  obtain ⟨RB, hSpace, hto⟩ := bundle_spaceRep V.toBundleTotalGeography A.U A.map
  have hF : IsGroupoidValued V.total.toSchPseudofunctor := fun T => V.total.isGroupoid T
  have hRepS := SpaceRep.firstProjection_isRepresentableWith RB hF
    (P := HoldsViaSome @Smooth) A.isSmooth
  have hRepSurj := SpaceRep.firstProjection_isRepresentableWith RB hF
    (P := HoldsViaSome @Surjective) A.isSurjective
  let eps_ : (schemeStack _).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RB.space :=
    ofPresheafHom (eqToHom hSpace.symm)
  haveI : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (eps_.app b).toFunctor.IsEquivalence :=
    fun b => ofPresheafHom_isEquivalence_of_iso_local (eqToIso hSpace.symm) b
  let Eeps := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence eps_
  have hBsmooth : IsRepresentableWith (HoldsViaSome @Smooth)
      (eps_ ≫ (RB.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj A.map)) :=
    IsRepresentableWith.comp_equivalence Eeps hRepS
  have hBsurj : IsRepresentableWith (HoldsViaSome @Surjective)
      (eps_ ≫ (RB.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj A.map)) :=
    IsRepresentableWith.comp_equivalence Eeps hRepSurj
  let B : SmoothAtlas V.total.toSchPseudofunctor :=
    ⟨_, eps_ ≫ (RB.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj A.map), hBsmooth, hBsurj⟩
  let π₀ : B.U ⟶ A.U :=
    ((MorphismProperty.Over.forget _ _ A.U).obj ((totalSpaceScheme A.U).obj
      (M.pullback ⟨A.U, (A.map.app ⟨Opposite.op A.U⟩).toFunctor.obj ⟨⟨𝟙 A.U⟩⟩⟩))).hom
  obtain ⟨e, hecomp⟩ := bundleSquareIso hX M V A π₀ RB hSpace hto
  let eB : B.map ≫ V.proj ≅ ofPresheafHom (yoneda.map π₀) ≫ A.map :=
    (α_ eps_ (RB.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj A.map) V.proj) ≪≫ e
  have hcompB : ∀ (b : Scheme.{u}ᵒᵖ) (h : b.unop ⟶ B.U),
      (eB.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨h⟩⟩ =
        eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj
          (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩)) ≫
        ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π₀ hSpace hto b h)) := by
    intro b h
    have haB : ((α_ eps_ (RB.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj A.map) V.proj).hom.as.app
          ⟨b⟩).toNatTrans.app ⟨⟨h⟩⟩ = 𝟙 _ := by
      rfl
    have hF1 : eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj
        (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩)) = 𝟙 _ := rfl
    rw [show (eB.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨h⟩⟩ =
        ((α_ eps_ (RB.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj A.map) V.proj).hom.as.app
          ⟨b⟩).toNatTrans.app ⟨⟨h⟩⟩ ≫
        (e.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨h⟩⟩ from rfl, haB, hecomp, hF1]
    calc (𝟙 _ ≫ (((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π₀ hSpace hto b h))))
        = ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π₀ hSpace hto b h)) := Category.id_comp _
      _ = 𝟙 _ ≫ (((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π₀ hSpace hto b h))) := (Category.id_comp _).symm
  refine ⟨B, π₀, RB, hSpace, hto, rfl, ?_, ?_, eB, hcompB⟩
  · exact totalSpaceScheme_smoothOfRelativeDimension _
      (fun t => V.rank_eq ⟨A.U, (A.map.app ⟨Opposite.op A.U⟩).toFunctor.obj ⟨⟨𝟙 A.U⟩⟩⟩ t)
  · have h1 := StacksBridge.str_eq_of_hom X (T := B.U)
      ((eB.hom.as.app ⟨Opposite.op B.U⟩).toNatTrans.app ⟨⟨𝟙 B.U⟩⟩)
    have h2 := StacksBridge.str_atlasMap X A B.U π₀
    exact h1.trans h2



set_option backward.isDefEq.respectTransparency false in
/-- Local copy of `HodgeAtoms.Stack.pullbackCommFunctor` (whose equation lemmas are not
available across modules), with its computation lemmas below. -/
private def pullbackCommFunctorLocal {C U S : Scheme.{u}} {G₁ G₂ : StackInGroupoids.{u}}
    (c : C ⟶ U)
    (m : (schemeStack C).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (a : (schemeStack U).toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (j : G₁.toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (e : m ≫ j ≅
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map c) ≫ a)
    (s : (schemeStack S).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ) :
    Limits.CategoricalPullback (m.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor ⥤
      Limits.CategoricalPullback (a.app ⟨b⟩).toFunctor ((s ≫ j).app ⟨b⟩).toFunctor :=
  let cStrong : (schemeStack C).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map c)
  let eApp : (m ≫ j).app ⟨b⟩ ≅ (cStrong ≫ a).app ⟨b⟩ :=
    ⟨e.hom.as.app ⟨b⟩, e.inv.as.app ⟨b⟩,
      congrArg (fun k => k.as.app ⟨b⟩) e.hom_inv_id,
      congrArg (fun k => k.as.app ⟨b⟩) e.inv_hom_id⟩
  { obj := fun x =>
      { fst := (cStrong.app ⟨b⟩).toFunctor.obj x.fst
        snd := x.snd
        iso := ((Cat.Hom.toNatIso eApp).app x.fst).symm ≪≫
          (j.app ⟨b⟩).toFunctor.mapIso x.iso }
    map := fun {x y} φ =>
      { fst := (cStrong.app ⟨b⟩).toFunctor.map φ.fst
        snd := φ.snd
        w := by
          have hnat := (Cat.Hom.toNatIso eApp).inv.naturality φ.fst
          have hw := congrArg (j.app ⟨b⟩).toFunctor.map φ.w
          dsimp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
          rw [← Category.assoc]
          erw [hnat]
          rw [Category.assoc, Category.assoc]
          erw [← (j.app ⟨b⟩).toFunctor.map_comp, hw, (j.app ⟨b⟩).toFunctor.map_comp]
          rfl }
    map_id := fun x => by
      apply Limits.CategoricalPullback.hom_ext
      · let x' : ULift.{u + 1} (Discrete (b.unop ⟶ U)) := (cStrong.app ⟨b⟩).toFunctor.obj x.fst
        exact Subsingleton.elim (α := x'.down ⟶ x'.down) _ _
      · rfl
    map_comp := fun {x y z} φ ψ => by
      apply Limits.CategoricalPullback.hom_ext
      · let x' : ULift.{u + 1} (Discrete (b.unop ⟶ U)) := (cStrong.app ⟨b⟩).toFunctor.obj x.fst
        let z' : ULift.{u + 1} (Discrete (b.unop ⟶ U)) := (cStrong.app ⟨b⟩).toFunctor.obj z.fst
        exact Subsingleton.elim (α := x'.down ⟶ z'.down) _ _
      · rfl }


private theorem pullbackCommFunctorLocal_obj_fst {C U S : Scheme.{u}} {G₁ G₂ : StackInGroupoids.{u}}
    (c : C ⟶ U)
    (m : (schemeStack C).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (a : (schemeStack U).toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (j : G₁.toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (e : m ≫ j ≅ HodgeAtoms.Stack.ofPresheafHom (yoneda.map c) ≫ a)
    (s : (schemeStack S).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ)
    (w : Limits.CategoricalPullback (m.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor) :
    ((pullbackCommFunctorLocal c m a j e s b).obj w).fst =
      ((ofPresheafHom (yoneda.map c)).app ⟨b⟩).toFunctor.obj w.fst :=
  rfl


private theorem pullbackCommFunctorLocal_obj_snd {C U S : Scheme.{u}} {G₁ G₂ : StackInGroupoids.{u}}
    (c : C ⟶ U)
    (m : (schemeStack C).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (a : (schemeStack U).toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (j : G₁.toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (e : m ≫ j ≅ HodgeAtoms.Stack.ofPresheafHom (yoneda.map c) ≫ a)
    (s : (schemeStack S).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ)
    (w : Limits.CategoricalPullback (m.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor) :
    ((pullbackCommFunctorLocal c m a j e s b).obj w).snd = w.snd :=
  rfl


private theorem pullbackCommFunctorLocal_obj_iso_hom {C U S : Scheme.{u}} {G₁ G₂ : StackInGroupoids.{u}}
    (c : C ⟶ U)
    (m : (schemeStack C).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (a : (schemeStack U).toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (j : G₁.toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (e : m ≫ j ≅ HodgeAtoms.Stack.ofPresheafHom (yoneda.map c) ≫ a)
    (s : (schemeStack S).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ)
    (w : Limits.CategoricalPullback (m.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor) :
    ((pullbackCommFunctorLocal c m a j e s b).obj w).iso.hom =
      eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
        (rfl : ((pullbackCommFunctorLocal c m a j e s b).obj w).fst =
          ((ofPresheafHom (yoneda.map c)).app ⟨b⟩).toFunctor.obj w.fst)) ≫
      (e.inv.as.app ⟨b⟩).toNatTrans.app w.fst ≫
        (j.app ⟨b⟩).toFunctor.map w.iso.hom ≫
        eqToHom (congrArg (fun z => (j.app ⟨b⟩).toFunctor.obj ((s.app ⟨b⟩).toFunctor.obj z))
          (rfl : w.snd = ((pullbackCommFunctorLocal c m a j e s b).obj w).snd)) := by
  have h1 : ((pullbackCommFunctorLocal c m a j e s b).obj w).iso.hom =
      (e.inv.as.app ⟨b⟩).toNatTrans.app w.fst ≫ (j.app ⟨b⟩).toFunctor.map w.iso.hom := rfl
  rw [h1]
  simp only [eqToHom_refl, Category.id_comp]
  erw [Category.comp_id]
  rfl


private theorem pullbackCommFunctorLocal_obj_iso_symm_hom {C U S : Scheme.{u}} {G₁ G₂ : StackInGroupoids.{u}}
    (c : C ⟶ U)
    (m : (schemeStack C).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (a : (schemeStack U).toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (j : G₁.toSchPseudofunctor ⟶ G₂.toSchPseudofunctor)
    (e : m ≫ j ≅ HodgeAtoms.Stack.ofPresheafHom (yoneda.map c) ≫ a)
    (s : (schemeStack S).toSchPseudofunctor ⟶ G₁.toSchPseudofunctor)
    (b : Scheme.{u}ᵒᵖ)
    (w : Limits.CategoricalPullback (m.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor) :
    ((pullbackCommFunctorLocal c m a j e s b).obj w).iso.symm.hom =
      eqToHom (congrArg (fun z => (j.app ⟨b⟩).toFunctor.obj ((s.app ⟨b⟩).toFunctor.obj z))
        (rfl : ((pullbackCommFunctorLocal c m a j e s b).obj w).snd = w.snd)) ≫
      (j.app ⟨b⟩).toFunctor.map w.iso.symm.hom ≫
        (e.hom.as.app ⟨b⟩).toNatTrans.app w.fst ≫
        eqToHom (congrArg (a.app ⟨b⟩).toFunctor.obj
          (rfl : ((ofPresheafHom (yoneda.map c)).app ⟨b⟩).toFunctor.obj w.fst =
            ((pullbackCommFunctorLocal c m a j e s b).obj w).fst)) := by
  have h1 : ((pullbackCommFunctorLocal c m a j e s b).obj w).iso.symm.hom =
      (j.app ⟨b⟩).toFunctor.map w.iso.symm.hom ≫
        (e.hom.as.app ⟨b⟩).toNatTrans.app w.fst := rfl
  rw [h1]
  simp only [eqToHom_refl, Category.id_comp]
  erw [Category.comp_id]
  rfl


/-- The pullback-commutation functor for a bundle atlas over a base atlas is an equivalence
on every fibre over a geometric point of the total stack: fully faithful by the discreteness
of the scheme fibres and the bundle representation, essentially surjective by lifting along
the bundle representation. -/
private lemma pullbackCommEquiv_bundle {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} {r : ℕ}
    (hX : IsDeligneMumford X.X) (M : StackFiniteLocallyFreeModule X.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r M)
    (A : SmoothAtlas X.X.toSchPseudofunctor)
    (B : SmoothAtlas V.total.toSchPseudofunctor) (π : B.U ⟶ A.U)
    (RB : SpaceRep V.proj A.map) (hSpace : RB.space = yoneda.obj B.U)
    (hto : eqToHom hSpace.symm ≫ RB.toBase = yoneda.map π)
    (hBmap : B.map = ofPresheafHom (eqToHom hSpace.symm) ≫
      (RB.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj A.map))
    (eB : (B.map ≫ V.proj : (schemeStack B.U).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
      ofPresheafHom (yoneda.map π) ≫ A.map)
    (hecompB : ∀ (b : Scheme.{u}ᵒᵖ) (h : b.unop ⟶ B.U),
      (eB.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨h⟩⟩ =
        eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj
          ((congrArg (fun μ => (μ.app ⟨b⟩).toFunctor.obj ⟨⟨h⟩⟩) hBmap).trans
            (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩))) ≫
        ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π hSpace hto b h)))
    (y : GeometricPoint V.total) (b : Scheme.{u}ᵒᵖ) :
    (pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).IsEquivalence := by
  haveI : (RB.equiv b).IsEquivalence := RB.isEquivalence b
  -- homs in a scheme fibre are unique
  have thinScheme : ∀ {T : Scheme.{u}} {p q : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩}
      (k l : p ⟶ q), k = l := by
    intro T p q k l
    exact Subsingleton.elim (α := p.down ⟶ q.down) k l
  -- for a point `w` of the `B`-fibre, the comparison iso in the `(V, A)`-fibre product
  -- between `RB.equiv` at `w` and the triple of `J w`
  have keyIso : ∀ w : Limits.CategoricalPullback (B.map.app ⟨b⟩).toFunctor
        (y.point.app ⟨b⟩).toFunctor,
      ∃ Φ : (RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b w.fst.down.as⟩⟩ ≅
        { fst := (y.point.app ⟨b⟩).toFunctor.obj w.snd
          snd := ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w).fst
          iso := eqToIso (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj
                ((y.point.app ⟨b⟩).toFunctor.obj z))
              (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b w).symm) ≪≫
            ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w).iso.symm },
      Φ.hom.fst = eqToHom ((congrArg (fun μ => (μ.app ⟨b⟩).toFunctor.obj w.fst) hBmap).trans
          (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b w.fst.down.as⟩⟩)).symm ≫
        w.iso.hom := by
    intro w
    have hchain : (B.map.app ⟨b⟩).toFunctor.obj w.fst =
        ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b w.fst.down.as⟩⟩).fst :=
      (congrArg (fun μ => (μ.app ⟨b⟩).toFunctor.obj w.fst) hBmap).trans
        (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b w.fst.down.as⟩⟩)
    have hecompB' : (eB.hom.as.app ⟨b⟩).toNatTrans.app w.fst =
        eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain) ≫
          (((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b w.fst.down.as⟩⟩).iso.hom ≫
            eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
              (bundleSndEq RB π hSpace hto b w.fst.down.as))) :=
      hecompB b w.fst.down.as
    have hcV : ∀ {Z}
        (t : (V.proj.app ⟨b⟩).toFunctor.obj
          (((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b w.fst.down.as⟩⟩).fst) ⟶ Z),
        eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain.symm) ≫
          eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain) ≫ t = t := by
      intro Z t
      rw [← Category.assoc, eqToHom_trans]
      have h1 : eqToHom ((congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain.symm).trans
          (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain)) = 𝟙 _ :=
        eqToHom_refl _ _
      rw [h1, Category.id_comp]
    have hcSnd : ∀ (h₁ h₂ : ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w).snd =
        w.snd) {Z}
        (t : (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj w.snd) ⟶ Z),
        eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj
            ((y.point.app ⟨b⟩).toFunctor.obj z)) h₁.symm) ≫
          eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj
            ((y.point.app ⟨b⟩).toFunctor.obj z)) h₂) ≫ t = t := by
      intro h₁ h₂ Z t
      rw [← Category.assoc, eqToHom_trans]
      have h1 : eqToHom ((congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj
            ((y.point.app ⟨b⟩).toFunctor.obj z)) h₁.symm).trans
          (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj
            ((y.point.app ⟨b⟩).toFunctor.obj z)) h₂)) = 𝟙 _ :=
        eqToHom_refl _ _
      rw [h1, Category.id_comp]
    have hcHomInv : ∀ {Z}
        (t : (V.proj.app ⟨b⟩).toFunctor.obj ((B.map.app ⟨b⟩).toFunctor.obj w.fst) ⟶ Z),
        (V.proj.app ⟨b⟩).toFunctor.map w.iso.hom ≫
          (V.proj.app ⟨b⟩).toFunctor.map w.iso.symm.hom ≫ t = t := by
      intro Z t
      rw [← Category.assoc, ← Functor.map_comp, Iso.symm_hom, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    have hw : (V.proj.app ⟨b⟩).toFunctor.map
          (eqToHom hchain.symm ≫ w.iso.hom) ≫
          (eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj
                ((y.point.app ⟨b⟩).toFunctor.obj z))
              (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b w).symm) ≫
            ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w).iso.symm.hom) =
        ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b w.fst.down.as⟩⟩).iso.hom ≫
          (A.map.app ⟨b⟩).toFunctor.map
            (eqToHom ((bundleSndEq RB π hSpace hto b w.fst.down.as).trans
              (pullbackCommFunctorLocal_obj_fst π B.map A.map V.proj eB y.point b w).symm)) := by
      calc (V.proj.app ⟨b⟩).toFunctor.map (eqToHom hchain.symm ≫ w.iso.hom) ≫
            (eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj
                ((y.point.app ⟨b⟩).toFunctor.obj z))
              (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b w).symm) ≫
              ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w).iso.symm.hom)
          = eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain.symm) ≫
              eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain) ≫
              ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b w.fst.down.as⟩⟩).iso.hom ≫
                eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
                  (bundleSndEq RB π hSpace hto b w.fst.down.as)) ≫
              eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
                (pullbackCommFunctorLocal_obj_fst π B.map A.map V.proj eB y.point b w)).symm := by
            rw [pullbackCommFunctorLocal_obj_iso_symm_hom, hecompB', Functor.map_comp,
              eqToHom_map]
            erw [show eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj
                    ((y.point.app ⟨b⟩).toFunctor.obj z))
                  (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b w).symm) ≫
                eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj
                    ((y.point.app ⟨b⟩).toFunctor.obj z))
                  (rfl : ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w).snd =
                    w.snd)) ≫
                ((V.proj.app ⟨b⟩).toFunctor.map w.iso.symm.hom ≫
                  ((eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain) ≫
                      (((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b w.fst.down.as⟩⟩).iso.hom ≫
                        eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
                          (bundleSndEq RB π hSpace hto b w.fst.down.as)))) ≫
                    eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
                      (pullbackCommFunctorLocal_obj_fst π B.map A.map V.proj eB y.point b w)).symm)) =
              (V.proj.app ⟨b⟩).toFunctor.map w.iso.symm.hom ≫
                ((eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain) ≫
                    (((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b w.fst.down.as⟩⟩).iso.hom ≫
                      eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
                        (bundleSndEq RB π hSpace hto b w.fst.down.as)))) ≫
                  eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
                    (pullbackCommFunctorLocal_obj_fst π B.map A.map V.proj eB y.point b w)).symm) from
              hcSnd (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b w) rfl _]
            erw [Category.assoc]
            erw [show (V.proj.app ⟨b⟩).toFunctor.map w.iso.hom ≫
                (V.proj.app ⟨b⟩).toFunctor.map w.iso.symm.hom ≫
                ((eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain) ≫
                    (((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b w.fst.down.as⟩⟩).iso.hom ≫
                      eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
                        (bundleSndEq RB π hSpace hto b w.fst.down.as)))) ≫
                  eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
                    (pullbackCommFunctorLocal_obj_fst π B.map A.map V.proj eB y.point b w)).symm) =
              (eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain) ≫
                  (((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b w.fst.down.as⟩⟩).iso.hom ≫
                    eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
                      (bundleSndEq RB π hSpace hto b w.fst.down.as)))) ≫
                eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
                  (pullbackCommFunctorLocal_obj_fst π B.map A.map V.proj eB y.point b w)).symm from
              hcHomInv _]
            simp only [Category.assoc]
        _ = ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b w.fst.down.as⟩⟩).iso.hom ≫
              eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
                (bundleSndEq RB π hSpace hto b w.fst.down.as)) ≫
              eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
                (pullbackCommFunctorLocal_obj_fst π B.map A.map V.proj eB y.point b w)).symm :=
            hcV _
        _ = ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b w.fst.down.as⟩⟩).iso.hom ≫
              (A.map.app ⟨b⟩).toFunctor.map
                (eqToHom ((bundleSndEq RB π hSpace hto b w.fst.down.as).trans
                  (pullbackCommFunctorLocal_obj_fst π B.map A.map V.proj eB y.point b w).symm)) := by
            erw [eqToHom_trans, eqToHom_map]
    refine ⟨Limits.CategoricalPullback.mkIso ((eqToIso hchain).symm ≪≫ w.iso)
      (eqToIso ((bundleSndEq RB π hSpace hto b w.fst.down.as).trans
        (pullbackCommFunctorLocal_obj_fst π B.map A.map V.proj eB y.point b w).symm)) hw, ?_⟩
    rfl
  refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro X Y φ ψ h
    apply Limits.CategoricalPullback.hom_ext
    · exact thinScheme _ _
    · exact thinScheme _ _
  · intro W₁ W₂ α
    obtain ⟨ΦX, hΦXfst⟩ := keyIso W₁
    obtain ⟨ΦY, hΦYfst⟩ := keyIso W₂
    -- the triple isomorphism induced by `α`
    have hαfst : α.fst = eqToHom
        (eq_of_hom_schemeFibre α.fst) := thinScheme _ _
    have hαsnd : α.snd = eqToHom
        (eq_of_hom_schemeFibre α.snd) := thinScheme _ _
    have hXYsnd : W₁.snd = W₂.snd :=
      (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₁).symm.trans
        ((eq_of_hom_schemeFibre α.snd).trans
          (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₂))
    have heBhomInv : ∀ p, (eB.hom.as.app ⟨b⟩).toNatTrans.app p ≫
        (eB.inv.as.app ⟨b⟩).toNatTrans.app p = 𝟙 _ := by
      intro p
      have h := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eB ⟨b⟩)).app p).hom_inv_id
      simp only [Iso.app_hom, Iso.app_inv, Pseudofunctor.StrongTrans.isoApp_hom,
        Pseudofunctor.StrongTrans.isoApp_inv, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv] at h
      exact h
    have heBinvhom : ∀ p, (eB.inv.as.app ⟨b⟩).toNatTrans.app p ≫
        (eB.hom.as.app ⟨b⟩).toNatTrans.app p = 𝟙 _ := by
      intro p
      have h := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eB ⟨b⟩)).app p).inv_hom_id
      simp only [Iso.app_hom, Iso.app_inv, Pseudofunctor.StrongTrans.isoApp_hom,
        Pseudofunctor.StrongTrans.isoApp_inv, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv] at h
      exact h
    have heBhomInvT : ∀ (p : (schemeStack B.U).toSchPseudofunctor.obj ⟨b⟩)
        {Z}
        (t : (V.proj.app ⟨b⟩).toFunctor.obj ((B.map.app ⟨b⟩).toFunctor.obj p) ⟶ Z),
        (eB.hom.as.app ⟨b⟩).toNatTrans.app p ≫ (eB.inv.as.app ⟨b⟩).toNatTrans.app p ≫ t = t := by
      intro p Z t
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ t) (heBhomInv p)).trans (Category.id_comp t))
    have heBinvhomT : ∀ (p : (schemeStack B.U).toSchPseudofunctor.obj ⟨b⟩)
        {Z}
        (t : ((ofPresheafHom (yoneda.map π) ≫ A.map).app ⟨b⟩).toFunctor.obj p ⟶ Z),
        (eB.inv.as.app ⟨b⟩).toNatTrans.app p ≫ (eB.hom.as.app ⟨b⟩).toNatTrans.app p ≫ t = t := by
      intro p Z t
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ t) (heBinvhom p)).trans (Category.id_comp t))
    have hcHomInvY : ∀ {Z}
        (t : (V.proj.app ⟨b⟩).toFunctor.obj ((B.map.app ⟨b⟩).toFunctor.obj W₂.fst) ⟶ Z),
        (V.proj.app ⟨b⟩).toFunctor.map W₂.iso.hom ≫
          (V.proj.app ⟨b⟩).toFunctor.map W₂.iso.symm.hom ≫ t = t := by
      intro Z t
      rw [← Category.assoc, ← Functor.map_comp, Iso.symm_hom, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    have hcInvHomX : ∀ {Z}
        (t : (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj W₁.snd) ⟶ Z),
        (V.proj.app ⟨b⟩).toFunctor.map W₁.iso.symm.hom ≫
          (V.proj.app ⟨b⟩).toFunctor.map W₁.iso.hom ≫ t = t := by
      intro Z t
      rw [← Category.assoc, ← Functor.map_comp, Iso.symm_hom, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
    have hcancelF : ∀ (w₁ : Limits.CategoricalPullback (B.map.app ⟨b⟩).toFunctor
          (y.point.app ⟨b⟩).toFunctor)
        (h₁ : ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w₁).fst =
          ((ofPresheafHom (yoneda.map π)).app ⟨b⟩).toFunctor.obj w₁.fst)
        (h₂ : ((ofPresheafHom (yoneda.map π)).app ⟨b⟩).toFunctor.obj w₁.fst =
          ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w₁).fst),
        eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj h₁) ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj h₂) = 𝟙 _ := by
      intro w₁ h₁ h₂
      rw [eqToHom_trans]
      exact eqToHom_refl _ _
    have hcancelSnd : ∀ (w₁ : Limits.CategoricalPullback (B.map.app ⟨b⟩).toFunctor
          (y.point.app ⟨b⟩).toFunctor)
        (h₁ : w₁.snd = ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w₁).snd)
        (h₂ : ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w₁).snd = w₁.snd),
        eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj z)) h₁) ≫
          eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj z)) h₂) = 𝟙 _ := by
      intro w₁ h₁ h₂
      rw [eqToHom_trans]
      exact eqToHom_refl _ _
    have hcancelFT : ∀ (w₁ : Limits.CategoricalPullback (B.map.app ⟨b⟩).toFunctor
          (y.point.app ⟨b⟩).toFunctor)
        (h₁ : ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w₁).fst =
          ((ofPresheafHom (yoneda.map π)).app ⟨b⟩).toFunctor.obj w₁.fst)
        (h₂ : ((ofPresheafHom (yoneda.map π)).app ⟨b⟩).toFunctor.obj w₁.fst =
          ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w₁).fst)
        {Z}
        (t : (A.map.app ⟨b⟩).toFunctor.obj
          ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w₁).fst ⟶ Z),
        eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj h₁) ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj h₂) ≫ t = t := by
      intro w₁ h₁ h₂ Z t
      rw [← Category.assoc, hcancelF w₁ h₁ h₂, Category.id_comp]
    have hcancelSndT : ∀ (w₁ : Limits.CategoricalPullback (B.map.app ⟨b⟩).toFunctor
          (y.point.app ⟨b⟩).toFunctor)
        (h₁ : w₁.snd = ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w₁).snd)
        (h₂ : ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w₁).snd = w₁.snd)
        {Z}
        (t : (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj w₁.snd) ⟶ Z),
        eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj z)) h₁) ≫
          eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj z)) h₂) ≫ t = t := by
      intro w₁ h₁ h₂ Z t
      rw [← Category.assoc, hcancelSnd w₁ h₁ h₂, Category.id_comp]
    have hcFrev : ∀ (w₁ : Limits.CategoricalPullback (B.map.app ⟨b⟩).toFunctor
          (y.point.app ⟨b⟩).toFunctor)
        (h₁ : ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w₁).fst =
          ((ofPresheafHom (yoneda.map π)).app ⟨b⟩).toFunctor.obj w₁.fst)
        (h₂ : ((ofPresheafHom (yoneda.map π)).app ⟨b⟩).toFunctor.obj w₁.fst =
          ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w₁).fst)
        {Z}
        (t : (A.map.app ⟨b⟩).toFunctor.obj
          (((ofPresheafHom (yoneda.map π)).app ⟨b⟩).toFunctor.obj w₁.fst) ⟶ Z),
        eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj h₂) ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj h₁) ≫ t = t := by
      intro w₁ h₁ h₂ Z t
      rw [← Category.assoc, eqToHom_trans]
      have h1 : eqToHom ((congrArg (A.map.app ⟨b⟩).toFunctor.obj h₂).trans
          (congrArg (A.map.app ⟨b⟩).toFunctor.obj h₁)) = 𝟙 _ :=
        eqToHom_refl _ _
      rw [h1, Category.id_comp]
    have hAα : (A.map.app ⟨b⟩).toFunctor.map α.fst =
        eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj (eq_of_hom_schemeFibre α.fst)) := by
      rw [hαfst, eqToHom_map]
    have hmid : eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj z))
          (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₁).symm) ≫
        (V.proj.app ⟨b⟩).toFunctor.map ((y.point.app ⟨b⟩).toFunctor.map α.snd) ≫
        eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj z))
          (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₂)) =
        (V.proj.app ⟨b⟩).toFunctor.map
          ((y.point.app ⟨b⟩).toFunctor.map (eqToHom hXYsnd)) := by
      rw [show α.snd = eqToHom (eq_of_hom_schemeFibre α.snd) from thinScheme _ _,
        eqToHom_map, eqToHom_map, eqToHom_map, eqToHom_map]
      erw [eqToHom_trans, eqToHom_trans]
    have hαw := α.w
    rw [pullbackCommFunctorLocal_obj_iso_hom, pullbackCommFunctorLocal_obj_iso_hom, hAα] at hαw
    have step1 : eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
          (eq_of_hom_schemeFibre α.fst)) =
        eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
          (pullbackCommFunctorLocal_obj_fst π B.map A.map V.proj eB y.point b W₁)) ≫
        (eB.inv.as.app ⟨b⟩).toNatTrans.app W₁.fst ≫
        (V.proj.app ⟨b⟩).toFunctor.map W₁.iso.hom ≫
        eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj z))
            (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₁).symm) ≫
          (V.proj.app ⟨b⟩).toFunctor.map ((y.point.app ⟨b⟩).toFunctor.map α.snd) ≫
          eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj z))
            (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₂)) ≫
        (V.proj.app ⟨b⟩).toFunctor.map W₂.iso.symm.hom ≫
        (eB.hom.as.app ⟨b⟩).toNatTrans.app W₂.fst ≫
        eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
          (pullbackCommFunctorLocal_obj_fst π B.map A.map V.proj eB y.point b W₂)).symm := by
      have h := congrArg (· ≫ (eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj z))
            (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₂)) ≫
          (V.proj.app ⟨b⟩).toFunctor.map W₂.iso.symm.hom ≫
          (eB.hom.as.app ⟨b⟩).toNatTrans.app W₂.fst ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (pullbackCommFunctorLocal_obj_fst π B.map A.map V.proj eB y.point b W₂)).symm)) hαw
      repeat erw [Category.assoc] at h
      erw [hcancelSndT W₂ rfl
        (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₂)] at h
      erw [hcHomInvY] at h
      erw [heBinvhomT W₂.fst] at h
      erw [hcancelF W₂ rfl
        (pullbackCommFunctorLocal_obj_fst π B.map A.map V.proj eB y.point b W₂).symm] at h
      erw [Category.comp_id] at h
      exact h
    have hmidT : ∀ {Z}
        (t : (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj W₂.snd) ⟶ Z),
        eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj z))
            (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₁).symm) ≫
          (V.proj.app ⟨b⟩).toFunctor.map ((y.point.app ⟨b⟩).toFunctor.map α.snd) ≫
          eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj z))
            (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₂)) ≫ t =
          eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj
            (congrArg (y.point.app ⟨b⟩).toFunctor.obj hXYsnd)) ≫ t :=
      fun t => by simp only [← Category.assoc, hmid, eqToHom_map]
    have hΘw : (V.proj.app ⟨b⟩).toFunctor.map
          ((y.point.app ⟨b⟩).toFunctor.map (eqToHom hXYsnd)) ≫
          (eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj z))
              (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₂).symm) ≫
            ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj W₂).iso.symm.hom) =
        (eqToHom (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj z))
              (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₁).symm) ≫
            ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj W₁).iso.symm.hom) ≫
          (A.map.app ⟨b⟩).toFunctor.map (eqToHom (eq_of_hom_schemeFibre α.fst)) := by
      rw [pullbackCommFunctorLocal_obj_iso_symm_hom, pullbackCommFunctorLocal_obj_iso_symm_hom,
        eqToHom_map, eqToHom_map, eqToHom_map, step1]
      repeat erw [Category.assoc]
      erw [hcancelSndT W₂
        (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₂).symm rfl]
      erw [hcancelSndT W₁
        (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₁).symm rfl]
      erw [hcFrev W₁ (pullbackCommFunctorLocal_obj_fst π B.map A.map V.proj eB y.point b W₁) rfl]
      erw [heBhomInvT W₁.fst]
      erw [hcInvHomX]
      erw [hmidT]
      rfl
    let tripleX : Limits.CategoricalPullback (V.proj.app ⟨b⟩).toFunctor
        (A.map.app ⟨b⟩).toFunctor :=
      ⟨(y.point.app ⟨b⟩).toFunctor.obj W₁.snd,
        ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj W₁).fst,
        eqToIso (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj z))
            (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₁).symm) ≪≫
          ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj W₁).iso.symm⟩
    let tripleY : Limits.CategoricalPullback (V.proj.app ⟨b⟩).toFunctor
        (A.map.app ⟨b⟩).toFunctor :=
      ⟨(y.point.app ⟨b⟩).toFunctor.obj W₂.snd,
        ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj W₂).fst,
        eqToIso (congrArg (fun z => (V.proj.app ⟨b⟩).toFunctor.obj ((y.point.app ⟨b⟩).toFunctor.obj z))
            (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₂).symm) ≪≫
          ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj W₂).iso.symm⟩
    let Θ : tripleX ≅ tripleY :=
      Limits.CategoricalPullback.mkIso
        ((y.point.app ⟨b⟩).toFunctor.mapIso (eqToIso hXYsnd))
        (eqToIso (eq_of_hom_schemeFibre α.fst)) hΘw
    have heq' : (⟨⟨(eqToHom hSpace.symm).app b W₁.fst.down.as⟩⟩ :
        ULift.{u + 1} (Discrete (RB.space.obj b))) =
        ⟨⟨(eqToHom hSpace.symm).app b W₂.fst.down.as⟩⟩ := by
      have hΨ : (RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b W₁.fst.down.as⟩⟩ ≅
          (RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b W₂.fst.down.as⟩⟩ :=
        ΦX ≪≫ Θ ≪≫ ΦY.symm
      obtain ⟨g, hg⟩ := (RB.equiv b).map_surjective hΨ.hom
      apply ULift.ext
      apply Discrete.ext
      exact Discrete.eq_of_hom g
    have hmorXY : W₁.fst.down.as = W₂.fst.down.as := by
      have h2 : (eqToHom hSpace.symm).app b W₁.fst.down.as =
          (eqToHom hSpace.symm).app b W₂.fst.down.as :=
        congrArg (fun z => z.down.as) heq'
      have hcomp : ∀ z : (yoneda.obj B.U).obj b,
          (eqToHom hSpace).app b ((eqToHom hSpace.symm).app b z) = z := by
        intro z
        have hcc : eqToHom hSpace.symm ≫ eqToHom hSpace = 𝟙 _ := by
          simp [eqToHom_trans]
        have h3 := congrArg (fun f => f.app b z) hcc
        exact h3
      have h4 := congrArg ((eqToHom hSpace).app b) h2
      rw [hcomp, hcomp] at h4
      exact h4
    have hfstXY : W₁.fst = W₂.fst := by
      apply ULift.ext
      apply Discrete.ext
      exact hmorXY
    -- the composite comparison iso is in the image of `RB.equiv`, hence its first
    -- component gives the `w`-equation for the preimage hom
    have hΨfst : ΦX.hom.fst ≫ Θ.hom.fst ≫ ΦY.inv.fst =
        eqToHom (congrArg (fun w => w.fst) (congrArg (RB.equiv b).obj heq')) := by
      have hhom : (ΦX ≪≫ Θ ≪≫ ΦY.symm).hom =
          eqToHom (congrArg (RB.equiv b).obj heq') := by
        obtain ⟨g, hg⟩ := (RB.equiv b).map_surjective (ΦX ≪≫ Θ ≪≫ ΦY.symm).hom
        have hg' : g = eqToHom heq' := by
          let x' : ULift.{u + 1} (Discrete (RB.space.obj b)) :=
            ⟨⟨(eqToHom hSpace.symm).app b W₁.fst.down.as⟩⟩
          let y' : ULift.{u + 1} (Discrete (RB.space.obj b)) :=
            ⟨⟨(eqToHom hSpace.symm).app b W₂.fst.down.as⟩⟩
          exact Subsingleton.elim (α := x'.down ⟶ y'.down) g
            (eqToHom (congrArg ULift.down heq'))
        rw [← hg, hg']
        erw [eqToHom_map]
      have hfstcomp : ∀ {a b' : ULift.{u + 1} (Discrete (RB.space.obj b))} (h : a = b'),
          (eqToHom (congrArg (RB.equiv b).obj h)).fst =
            eqToHom (congrArg (fun w => w.fst) (congrArg (RB.equiv b).obj h)) := by
        intro a b' h
        cases h
        rfl
      rw [← hfstcomp heq', ← hhom]
      rfl
    have hΦYinvfst : ΦY.inv.fst =
        W₂.iso.symm.hom ≫
          eqToHom ((congrArg (fun μ => (μ.app ⟨b⟩).toFunctor.obj W₂.fst) hBmap).trans
            (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b W₂.fst.down.as⟩⟩)) := by
      apply (cancel_mono ΦY.hom.fst).mp
      have hinv : ΦY.inv.fst ≫ ΦY.hom.fst = 𝟙 _ :=
        congrArg Limits.CategoricalPullback.Hom.fst ΦY.inv_hom_id
      have hrid : ∀ {Z} (t : (B.map.app ⟨b⟩).toFunctor.obj W₂.fst ⟶ Z),
          eqToHom ((congrArg (fun μ => (μ.app ⟨b⟩).toFunctor.obj W₂.fst) hBmap).trans
            (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b W₂.fst.down.as⟩⟩)) ≫
          eqToHom (((congrArg (fun μ => (μ.app ⟨b⟩).toFunctor.obj W₂.fst) hBmap).trans
            (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b W₂.fst.down.as⟩⟩)).symm) ≫
            t = t := by
        intro Z t
        have h1 : eqToHom ((congrArg (fun μ => (μ.app ⟨b⟩).toFunctor.obj W₂.fst) hBmap).trans
              (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b W₂.fst.down.as⟩⟩)) ≫
            eqToHom (((congrArg (fun μ => (μ.app ⟨b⟩).toFunctor.obj W₂.fst) hBmap).trans
              (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b W₂.fst.down.as⟩⟩)).symm) =
            𝟙 _ := by
          rw [eqToHom_trans]
          exact eqToHom_refl _ _
        rw [← Category.assoc, h1, Category.id_comp]
      rw [hinv, hΦYfst]
      simp only [Category.assoc, hrid, Iso.symm_hom, Iso.inv_hom_id]
    have hwφ : (B.map.app ⟨b⟩).toFunctor.map (eqToHom hfstXY) ≫ W₂.iso.hom =
        W₁.iso.hom ≫ (y.point.app ⟨b⟩).toFunctor.map
          (eqToHom (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₁).symm ≫
            α.snd ≫
            eqToHom (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₂)) := by
      have hφsnd : (eqToHom (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₁).symm ≫
            α.snd ≫
            eqToHom (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₂)) =
          eqToHom hXYsnd := thinScheme _ _
      rw [hφsnd]
      have hΘfst : Θ.hom.fst =
          (y.point.app ⟨b⟩).toFunctor.map (eqToHom hXYsnd) := rfl
      have hchainX : (B.map.app ⟨b⟩).toFunctor.obj W₁.fst =
          ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b W₁.fst.down.as⟩⟩).fst :=
        (congrArg (fun μ => (μ.app ⟨b⟩).toFunctor.obj W₁.fst) hBmap).trans
          (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b W₁.fst.down.as⟩⟩)
      have hchainY : (B.map.app ⟨b⟩).toFunctor.obj W₂.fst =
          ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b W₂.fst.down.as⟩⟩).fst :=
        (congrArg (fun μ => (μ.app ⟨b⟩).toFunctor.obj W₂.fst) hBmap).trans
          (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b W₂.fst.down.as⟩⟩)
      have hcancelX : eqToHom hchainX ≫ eqToHom hchainX.symm = 𝟙 _ := by
        rw [eqToHom_trans]
        exact eqToHom_refl _ _
      have hcancelY : eqToHom hchainY ≫ eqToHom hchainY.symm = 𝟙 _ := by
        rw [eqToHom_trans]
        exact eqToHom_refl _ _
      have hcX : ∀ {Z}
          (t : (B.map.app ⟨b⟩).toFunctor.obj W₁.fst ⟶ Z),
          eqToHom hchainX ≫ eqToHom hchainX.symm ≫ t = t := by
        intro Z t
        rw [← Category.assoc, hcancelX, Category.id_comp]
      have hcY : ∀ {Z}
          (t : (B.map.app ⟨b⟩).toFunctor.obj W₂.fst ⟶ Z),
          eqToHom hchainY ≫ eqToHom hchainY.symm ≫ t = t := by
        intro Z t
        rw [← Category.assoc, hcancelY, Category.id_comp]
      have step : W₁.iso.hom ≫ (y.point.app ⟨b⟩).toFunctor.map (eqToHom hXYsnd) ≫
            W₂.iso.symm.hom =
          (B.map.app ⟨b⟩).toFunctor.map (eqToHom hfstXY) := by
        have h := congrArg (fun φ => eqToHom hchainX ≫ φ ≫
          eqToHom hchainY.symm) hΨfst
        rw [hΦXfst, hΘfst, hΦYinvfst] at h
        have hmid : eqToHom hchainX ≫
              eqToHom (congrArg (fun w => w.fst) (congrArg (RB.equiv b).obj heq')) ≫
              eqToHom hchainY.symm =
            (B.map.app ⟨b⟩).toFunctor.map (eqToHom hfstXY) := by
          rw [eqToHom_trans, eqToHom_trans, eqToHom_map]
        simp only [Category.assoc, hcancelX, hcancelY, hcX, hcY, Category.id_comp,
          Category.comp_id, hmid] at h
        exact h
      have h := congrArg (· ≫ W₂.iso.hom) step
      simp only [Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id] at h
      exact h.symm
    refine ⟨⟨eqToHom hfstXY,
      eqToHom (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₁).symm ≫
        α.snd ≫
        eqToHom (pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b W₂), hwφ⟩, ?_⟩
    apply Limits.CategoricalPullback.hom_ext
    · exact thinScheme _ _
    · exact thinScheme _ _
  · intro z
    let z' : Limits.CategoricalPullback (V.proj.app ⟨b⟩).toFunctor
        (A.map.app ⟨b⟩).toFunctor :=
      ⟨(y.point.app ⟨b⟩).toFunctor.obj z.snd, z.fst, z.iso.symm⟩
    let q := (RB.equiv b).objPreimage z'
    let η := (RB.equiv b).objObjPreimageIso z'
    let h_k : b.unop ⟶ B.U := (eqToHom hSpace).app b q.down.as
    have hcomp : ∀ t : RB.space.obj b,
        (eqToHom hSpace.symm).app b ((eqToHom hSpace).app b t) = t := by
      intro t
      have hcc : eqToHom hSpace ≫ eqToHom hSpace.symm = 𝟙 _ := by
        rw [eqToHom_trans]
        exact eqToHom_refl _ _
      have h3 := congrArg (fun f => f.app b t) hcc
      exact h3
    have hqeq : (⟨⟨(eqToHom hSpace.symm).app b h_k⟩⟩ :
        ULift.{u + 1} (Discrete (RB.space.obj b))) = q := by
      apply ULift.ext
      apply Discrete.ext
      exact hcomp q.down.as
    let Φq : (RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h_k⟩⟩ ≅
        (RB.equiv b).obj q := eqToIso (congrArg (RB.equiv b).obj hqeq)
    let η' : (RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h_k⟩⟩ ≅ z' := Φq ≪≫ η
    have hchain₀ : (B.map.app ⟨b⟩).toFunctor.obj ⟨⟨h_k⟩⟩ =
        ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h_k⟩⟩).fst :=
      (congrArg (fun μ => (μ.app ⟨b⟩).toFunctor.obj ⟨⟨h_k⟩⟩) hBmap).trans
        (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b h_k⟩⟩)
    have hecompB' : (eB.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨h_k⟩⟩ =
        eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain₀) ≫
          (((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h_k⟩⟩).iso.hom ≫
            eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
              (bundleSndEq RB π hSpace hto b h_k))) := hecompB b h_k
    have hsndEq : ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h_k⟩⟩).snd = z.fst :=
      (congrArg (fun w => w.snd) (congrArg (RB.equiv b).obj hqeq)).trans
        (eq_of_hom_schemeFibre η.hom.snd)
    have hobj : (⟨⟨h_k ≫ π⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj ⟨b⟩) = z.fst :=
      (bundleSndEq RB π hSpace hto b h_k).symm.trans hsndEq
    let wiso : (B.map.app ⟨b⟩).toFunctor.obj ⟨⟨h_k⟩⟩ ≅
        (y.point.app ⟨b⟩).toFunctor.obj z.snd := eqToIso hchain₀ ≪≫ asIso η'.hom.fst
    let w : Limits.CategoricalPullback (B.map.app ⟨b⟩).toFunctor
        (y.point.app ⟨b⟩).toFunctor := ⟨⟨⟨h_k⟩⟩, z.snd, wiso⟩
    have hfstEq : ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w).fst =
        z.fst :=
      (pullbackCommFunctorLocal_obj_fst π B.map A.map V.proj eB y.point b w).trans
        ((bundleSndEq RB π hSpace hto b h_k).symm.trans hsndEq)
    have heBhomInvAll : ∀ p : (schemeStack B.U).toSchPseudofunctor.obj ⟨b⟩,
        (eB.hom.as.app ⟨b⟩).toNatTrans.app p ≫
          (eB.inv.as.app ⟨b⟩).toNatTrans.app p = 𝟙 _ := by
      intro p
      have h := ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eB ⟨b⟩)).app p).hom_inv_id
      simp only [Iso.app_hom, Iso.app_inv, Pseudofunctor.StrongTrans.isoApp_hom,
        Pseudofunctor.StrongTrans.isoApp_inv, Cat.Hom.toNatIso_hom,
        Cat.Hom.toNatIso_inv] at h
      exact h
    have heBhomInvPt : (eB.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨h_k⟩⟩ ≫
        (eB.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨h_k⟩⟩ = 𝟙 _ := heBhomInvAll ⟨⟨h_k⟩⟩
    have hcEqA : ∀ {Z} (t : (A.map.app ⟨b⟩).toFunctor.obj
          (((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h_k⟩⟩).snd) ⟶ Z),
        eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π hSpace hto b h_k)) ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π hSpace hto b h_k).symm) ≫ t = t := by
      intro Z t
      rw [← Category.assoc, eqToHom_trans]
      have h1 : eqToHom ((congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π hSpace hto b h_k)).trans
          (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π hSpace hto b h_k).symm)) = 𝟙 _ := eqToHom_refl _ _
      rw [h1, Category.id_comp]
    have hcEqA' : ∀ {Z} (t : (A.map.app ⟨b⟩).toFunctor.obj
          (⟨⟨h_k ≫ π⟩⟩ : (schemeStack A.U).toSchPseudofunctor.obj ⟨b⟩) ⟶ Z),
        eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π hSpace hto b h_k).symm) ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π hSpace hto b h_k)) ≫ t = t := by
      intro Z t
      rw [← Category.assoc, eqToHom_trans]
      have h1 : eqToHom ((congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π hSpace hto b h_k).symm).trans
          (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π hSpace hto b h_k))) = 𝟙 _ := eqToHom_refl _ _
      rw [h1, Category.id_comp]
    have hcEqV' : ∀ {Z} (t : (V.proj.app ⟨b⟩).toFunctor.obj
          (((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h_k⟩⟩).fst) ⟶ Z),
        eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain₀.symm) ≫
          eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain₀) ≫ t = t := by
      intro Z t
      rw [← Category.assoc, eqToHom_trans]
      have h1 : eqToHom ((congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain₀.symm).trans
          (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain₀)) = 𝟙 _ := eqToHom_refl _ _
      rw [h1, Category.id_comp]
    have hinv : (eB.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨h_k⟩⟩ =
        eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π hSpace hto b h_k).symm) ≫
          ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h_k⟩⟩).iso.inv ≫
          eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain₀.symm) := by
      have h1 : (eB.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨h_k⟩⟩ ≫
          (eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
              (bundleSndEq RB π hSpace hto b h_k).symm) ≫
            ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h_k⟩⟩).iso.inv ≫
            eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain₀.symm)) =
          𝟙 ((V.proj.app ⟨b⟩).toFunctor.obj ((B.map.app ⟨b⟩).toFunctor.obj ⟨⟨h_k⟩⟩)) := by
        rw [hecompB']
        repeat erw [Category.assoc]
        erw [hcEqA]
        erw [show ∀ {Z} (t : (V.proj.app ⟨b⟩).toFunctor.obj
            (((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h_k⟩⟩).fst) ⟶ Z),
          ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h_k⟩⟩).iso.hom ≫
            ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h_k⟩⟩).iso.inv ≫ t = t from
          fun t => by rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]]
        erw [show eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain₀) ≫
            eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj hchain₀.symm) = 𝟙 _ from
          by rw [eqToHom_trans]; exact eqToHom_refl _ _]
      apply (cancel_epi ((eB.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨h_k⟩⟩)).mp
      exact heBhomInvPt.trans h1.symm
    have hηw : (V.proj.app ⟨b⟩).toFunctor.map η'.hom.fst ≫ z.iso.inv =
        ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h_k⟩⟩).iso.hom ≫
          (A.map.app ⟨b⟩).toFunctor.map η'.hom.snd := η'.hom.w
    have hcancel : ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h_k⟩⟩).iso.inv ≫
        (V.proj.app ⟨b⟩).toFunctor.map η'.hom.fst =
        (A.map.app ⟨b⟩).toFunctor.map η'.hom.snd ≫ z.iso.hom := by
      apply (cancel_epi
        (((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h_k⟩⟩).iso.hom)).mp
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      erw [← Category.assoc]
      rw [← hηw]
      erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hAsnd : (A.map.app ⟨b⟩).toFunctor.map η'.hom.snd =
        eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π hSpace hto b h_k)) ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj hobj) := by
      rw [show η'.hom.snd = eqToHom (eq_of_hom_schemeFibre η'.hom.snd) from thinScheme _ _,
        eqToHom_map, eqToHom_trans]
    have hJiso : ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w).iso.hom =
        eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj hobj) ≫ z.iso.hom := by
      have h1 : ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w).iso.hom =
          (eB.inv.as.app ⟨b⟩).toNatTrans.app ⟨⟨h_k⟩⟩ ≫
            (V.proj.app ⟨b⟩).toFunctor.map wiso.hom := rfl
      have hwiso : wiso.hom = eqToHom hchain₀ ≫ η'.hom.fst := rfl
      rw [h1, hinv, hwiso]
      erw [Functor.map_comp]
      erw [eqToHom_map]
      repeat erw [Category.assoc]
      erw [hcEqV']
      erw [hcancel]
      erw [hAsnd]
      repeat erw [Category.assoc]
      erw [hcEqA']
    refine ⟨w, ⟨Limits.CategoricalPullback.mkIso (eqToIso hfstEq) (Iso.refl _) ?_⟩⟩
    rw [hJiso, show (eqToIso hfstEq).hom = eqToHom hfstEq from rfl, eqToHom_map]
    simp only [Iso.refl_hom]
    erw [show ((y.point ≫ V.proj : (schemeStack (Spec (CommRingCat.of y.K))).toSchPseudofunctor ⟶
        X.X.toSchPseudofunctor).app ⟨b⟩).toFunctor.map
      (𝟙 ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj w).snd) =
      𝟙 _ from CategoryTheory.Functor.map_id _ _, Category.comp_id] <;> rfl


set_option backward.isDefEq.respectTransparency false in
/-- The pullback-commutation functor for a bundle atlas is natural in the test scheme. -/
private noncomputable def pullbackCommNat_bundle {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} {r : ℕ}
    (hX : IsDeligneMumford X.X) (M : StackFiniteLocallyFreeModule X.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r M)
    (A : SmoothAtlas X.X.toSchPseudofunctor)
    (B : SmoothAtlas V.total.toSchPseudofunctor) (π : B.U ⟶ A.U)
    (eB : (B.map ≫ V.proj : (schemeStack B.U).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
      ofPresheafHom (yoneda.map π) ≫ A.map)
    (y : GeometricPoint V.total) {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') :
    TauCeti.Stack.twoFiberProduct.map.{u + 1, u} B.map y.point v ⋙
        pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b' ≅
      pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map (y.point ≫ V.proj) v := by
  have thinScheme : ∀ {T : Scheme.{u}} {p q : (schemeStack T).toSchPseudofunctor.obj ⟨b'⟩}
      (k l : p ⟶ q), k = l := by
    intro T p q k l
    exact Subsingleton.elim (α := p.down ⟶ q.down) k l
  let cStrong : (schemeStack B.U).toSchPseudofunctor ⟶
      (schemeStack A.U).toSchPseudofunctor :=
    ofPresheafHom (yoneda.map π)
  let js : (schemeStack (Spec (CommRingCat.of y.K))).toSchPseudofunctor ⟶
      X.X.toSchPseudofunctor := y.point ≫ V.proj
  refine NatIso.ofComponents (fun x => Limits.CategoricalPullback.mkIso
    ((Cat.Hom.toNatIso (cStrong.naturality v.toLoc)).app x.fst)
    (Iso.refl _)
    (by
      have hmap_iso : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
          (z : Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor),
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (F := F) (H := G) (G := H)
              f g v).obj z).iso.hom =
            (f.naturality v.toLoc).hom.toNatTrans.app z.fst ≫
              (G.map v.toLoc).toFunctor.map z.iso.hom ≫
                (g.naturality v.toLoc).inv.toNatTrans.app z.snd := by
        intro F G H f g z
        rfl
      have he_nat := congrArg (fun t => t.toNatTrans.app x.fst)
        (eB.inv.as.naturality v.toLoc)
      have hj_nat := (Cat.Hom.toNatIso (V.proj.naturality v.toLoc)).hom.naturality x.iso.hom
      have hjs_inv : (js.naturality v.toLoc).inv.toNatTrans.app x.snd =
          (V.proj.naturality v.toLoc).inv.toNatTrans.app
              ((y.point.app ⟨b⟩).toFunctor.obj x.snd) ≫
            (V.proj.app ⟨b'⟩).toFunctor.map
              ((y.point.naturality v.toLoc).inv.toNatTrans.app x.snd) := by
        change ((y.point ≫ V.proj : (schemeStack (Spec (CommRingCat.of y.K))).toSchPseudofunctor ⟶
            X.X.toSchPseudofunctor).naturality v.toLoc).inv.toNatTrans.app x.snd = _
        simp [Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
      have hjj : (V.proj.naturality v.toLoc).hom.toNatTrans.app
            ((y.point.app ⟨b⟩).toFunctor.obj x.snd) ≫
          (V.proj.naturality v.toLoc).inv.toNatTrans.app
            ((y.point.app ⟨b⟩).toFunctor.obj x.snd) = 𝟙 _ :=
        Cat.Hom.hom_inv_id_toNatTrans_app (V.proj.naturality v.toLoc) _
      dsimp only [Functor.comp_obj, pullbackCommFunctorLocal, Iso.refl_hom, Iso.trans_hom,
        Iso.symm_hom, Functor.mapIso_hom]
      erw [(js.app ⟨b'⟩).toFunctor.map_id, Category.comp_id,
        hmap_iso A.map js
          ((pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).obj x),
        hmap_iso B.map y.point x]
      dsimp only [pullbackCommFunctorLocal, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      erw [(X.X.toSchPseudofunctor.map v.toLoc).toFunctor.map_comp,
        (V.proj.app ⟨b'⟩).toFunctor.map_comp, (V.proj.app ⟨b'⟩).toFunctor.map_comp]
      repeat erw [Category.assoc]
      have he_nat' :
          (A.map.app ⟨b'⟩).toFunctor.map ((cStrong.naturality v.toLoc).hom.toNatTrans.app x.fst) ≫
            (A.map.naturality v.toLoc).hom.toNatTrans.app
              ((cStrong.app ⟨b⟩).toFunctor.obj x.fst) ≫
            (X.X.toSchPseudofunctor.map v.toLoc).toFunctor.map
              ((eB.inv.as.app ⟨b⟩).toNatTrans.app x.fst) =
          (eB.inv.as.app ⟨b'⟩).toNatTrans.app
              (((schemeStack B.U).toSchPseudofunctor.map v.toLoc).toFunctor.obj x.fst) ≫
            (V.proj.app ⟨b'⟩).toFunctor.map
              ((B.map.naturality v.toLoc).hom.toNatTrans.app x.fst) ≫
            (V.proj.naturality v.toLoc).hom.toNatTrans.app
              ((B.map.app ⟨b⟩).toFunctor.obj x.fst) := by
        have h := he_nat.symm
        simpa [cStrong, Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
          Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
          Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax, Category.assoc] using h
      calc
        (A.map.app ⟨b'⟩).toFunctor.map ((cStrong.naturality v.toLoc).hom.toNatTrans.app x.fst) ≫
            (A.map.naturality v.toLoc).hom.toNatTrans.app
              ((cStrong.app ⟨b⟩).toFunctor.obj x.fst) ≫
            (X.X.toSchPseudofunctor.map v.toLoc).toFunctor.map
              ((eB.inv.as.app ⟨b⟩).toNatTrans.app x.fst) ≫
            (X.X.toSchPseudofunctor.map v.toLoc).toFunctor.map
              ((V.proj.app ⟨b⟩).toFunctor.map x.iso.hom) ≫
            (js.naturality v.toLoc).inv.toNatTrans.app x.snd
          = ((eB.inv.as.app ⟨b'⟩).toNatTrans.app
                (((schemeStack B.U).toSchPseudofunctor.map v.toLoc).toFunctor.obj x.fst) ≫
              (V.proj.app ⟨b'⟩).toFunctor.map
                ((B.map.naturality v.toLoc).hom.toNatTrans.app x.fst) ≫
              (V.proj.naturality v.toLoc).hom.toNatTrans.app
                ((B.map.app ⟨b⟩).toFunctor.obj x.fst)) ≫
            (X.X.toSchPseudofunctor.map v.toLoc).toFunctor.map
              ((V.proj.app ⟨b⟩).toFunctor.map x.iso.hom) ≫
            (js.naturality v.toLoc).inv.toNatTrans.app x.snd := by
              have h := congrArg
                (fun k => k ≫
                  (X.X.toSchPseudofunctor.map v.toLoc).toFunctor.map
                    ((V.proj.app ⟨b⟩).toFunctor.map x.iso.hom) ≫
                  (js.naturality v.toLoc).inv.toNatTrans.app x.snd) he_nat'
              simpa only [Category.assoc] using h
        _ = (eB.inv.as.app ⟨b'⟩).toNatTrans.app
              (((schemeStack B.U).toSchPseudofunctor.map v.toLoc).toFunctor.obj x.fst) ≫
            (V.proj.app ⟨b'⟩).toFunctor.map
              ((B.map.naturality v.toLoc).hom.toNatTrans.app x.fst) ≫
            (V.proj.app ⟨b'⟩).toFunctor.map
              ((V.total.toSchPseudofunctor.map v.toLoc).toFunctor.map x.iso.hom) ≫
            ((V.proj.naturality v.toLoc).hom.toNatTrans.app
                ((y.point.app ⟨b⟩).toFunctor.obj x.snd) ≫
              (V.proj.naturality v.toLoc).inv.toNatTrans.app
                ((y.point.app ⟨b⟩).toFunctor.obj x.snd)) ≫
            (V.proj.app ⟨b'⟩).toFunctor.map
              ((y.point.naturality v.toLoc).inv.toNatTrans.app x.snd) := by
              simp only [Category.assoc]
              rw [← Category.assoc ((V.proj.naturality v.toLoc).hom.toNatTrans.app _)]
              erw [← hj_nat]
              rw [Category.assoc, hjs_inv]
              erw [← Category.assoc ((V.proj.naturality v.toLoc).hom.toNatTrans.app _)]
              rfl
        _ = _ := by
              erw [hjj, Category.id_comp]
              rfl))
    (fun {x y} φ => by
      apply Limits.CategoricalPullback.hom_ext
      · exact thinScheme _ _
      · exact thinScheme _ _)


/-- The pullback-commutation equivalence for a bundle atlas over a base atlas, as an
equivalence of categorical pullback fibres. -/
noncomputable def bundlePullbackEquiv {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} {r : ℕ}
    (hX : IsDeligneMumford X.X) (M : StackFiniteLocallyFreeModule X.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r M)
    (A : SmoothAtlas X.X.toSchPseudofunctor)
    (B : SmoothAtlas V.total.toSchPseudofunctor) (π : B.U ⟶ A.U)
    (RB : SpaceRep V.proj A.map) (hSpace : RB.space = yoneda.obj B.U)
    (hto : eqToHom hSpace.symm ≫ RB.toBase = yoneda.map π)
    (hBmap : B.map = ofPresheafHom (eqToHom hSpace.symm) ≫
      (RB.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj A.map))
    (eB : (B.map ≫ V.proj : (schemeStack B.U).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
      ofPresheafHom (yoneda.map π) ≫ A.map)
    (hecompB : ∀ (b : Scheme.{u}ᵒᵖ) (h : b.unop ⟶ B.U),
      (eB.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨h⟩⟩ =
        eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj
          ((congrArg (fun μ => (μ.app ⟨b⟩).toFunctor.obj ⟨⟨h⟩⟩) hBmap).trans
            (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩))) ≫
        ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π hSpace hto b h)))
    (y : GeometricPoint V.total) (b : Scheme.{u}ᵒᵖ) :=
  letI := pullbackCommEquiv_bundle hX M V A B π RB hSpace hto hBmap eB hecompB y b
  (pullbackCommFunctorLocal π B.map A.map V.proj eB y.point b).asEquivalence

/-- The second component of an object transported by `bundlePullbackEquiv` is the
second component of the original object. -/
theorem bundlePullbackEquiv_functor_obj_snd {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} {r : ℕ}
    (hX : IsDeligneMumford X.X) (M : StackFiniteLocallyFreeModule X.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r M)
    (A : SmoothAtlas X.X.toSchPseudofunctor)
    (B : SmoothAtlas V.total.toSchPseudofunctor) (π : B.U ⟶ A.U)
    (RB : SpaceRep V.proj A.map) (hSpace : RB.space = yoneda.obj B.U)
    (hto : eqToHom hSpace.symm ≫ RB.toBase = yoneda.map π)
    (hBmap : B.map = ofPresheafHom (eqToHom hSpace.symm) ≫
      (RB.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj A.map))
    (eB : (B.map ≫ V.proj : (schemeStack B.U).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
      ofPresheafHom (yoneda.map π) ≫ A.map)
    (hecompB : ∀ (b : Scheme.{u}ᵒᵖ) (h : b.unop ⟶ B.U),
      (eB.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨h⟩⟩ =
        eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj
          ((congrArg (fun μ => (μ.app ⟨b⟩).toFunctor.obj ⟨⟨h⟩⟩) hBmap).trans
            (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩))) ≫
        ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π hSpace hto b h)))
    (y : GeometricPoint V.total) (b : Scheme.{u}ᵒᵖ)
    (w : Limits.CategoricalPullback (B.map.app ⟨b⟩).toFunctor (y.point.app ⟨b⟩).toFunctor) :
    ((bundlePullbackEquiv hX M V A B π RB hSpace hto hBmap eB hecompB y b).functor.obj w).snd =
      w.snd :=
  pullbackCommFunctorLocal_obj_snd π B.map A.map V.proj eB y.point b w

/-- Naturality of the bundle pullback-commutation equivalence in the test scheme. -/
noncomputable def bundlePullbackNat {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} {r : ℕ}
    (hX : IsDeligneMumford X.X) (M : StackFiniteLocallyFreeModule X.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r M)
    (A : SmoothAtlas X.X.toSchPseudofunctor)
    (B : SmoothAtlas V.total.toSchPseudofunctor) (π : B.U ⟶ A.U)
    (RB : SpaceRep V.proj A.map) (hSpace : RB.space = yoneda.obj B.U)
    (hto : eqToHom hSpace.symm ≫ RB.toBase = yoneda.map π)
    (hBmap : B.map = ofPresheafHom (eqToHom hSpace.symm) ≫
      (RB.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj A.map))
    (eB : (B.map ≫ V.proj : (schemeStack B.U).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
      ofPresheafHom (yoneda.map π) ≫ A.map)
    (hecompB : ∀ (b : Scheme.{u}ᵒᵖ) (h : b.unop ⟶ B.U),
      (eB.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨h⟩⟩ =
        eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj
          ((congrArg (fun μ => (μ.app ⟨b⟩).toFunctor.obj ⟨⟨h⟩⟩) hBmap).trans
            (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩))) ≫
        ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π hSpace hto b h)))
    (y : GeometricPoint V.total) {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') :
    TauCeti.Stack.twoFiberProduct.map.{u + 1, u} B.map y.point v ⋙
        (bundlePullbackEquiv hX M V A B π RB hSpace hto hBmap eB hecompB y b').functor ≅
      (bundlePullbackEquiv hX M V A B π RB hSpace hto hBmap eB hecompB y b).functor ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map (y.point ≫ V.proj) v :=
  pullbackCommNat_bundle hX M V A B π eB y v

/-- The first component of an object transported by `bundlePullbackEquiv` is the scheme
point obtained by composing the first component with the scheme projection. -/
theorem bundlePullbackEquiv_functor_obj_fst {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} {r : ℕ}
    (hX : IsDeligneMumford X.X) (M : StackFiniteLocallyFreeModule X.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r M)
    (A : SmoothAtlas X.X.toSchPseudofunctor)
    (B : SmoothAtlas V.total.toSchPseudofunctor) (π : B.U ⟶ A.U)
    (RB : SpaceRep V.proj A.map) (hSpace : RB.space = yoneda.obj B.U)
    (hto : eqToHom hSpace.symm ≫ RB.toBase = yoneda.map π)
    (hBmap : B.map = ofPresheafHom (eqToHom hSpace.symm) ≫
      (RB.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} V.proj A.map))
    (eB : (B.map ≫ V.proj : (schemeStack B.U).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
      ofPresheafHom (yoneda.map π) ≫ A.map)
    (hecompB : ∀ (b : Scheme.{u}ᵒᵖ) (h : b.unop ⟶ B.U),
      (eB.hom.as.app ⟨b⟩).toNatTrans.app ⟨⟨h⟩⟩ =
        eqToHom (congrArg (V.proj.app ⟨b⟩).toFunctor.obj
          ((congrArg (fun μ => (μ.app ⟨b⟩).toFunctor.obj ⟨⟨h⟩⟩) hBmap).trans
            (bicatEq_fst_app_obj RB b ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩))) ≫
        ((RB.equiv b).obj ⟨⟨(eqToHom hSpace.symm).app b h⟩⟩).iso.hom ≫
          eqToHom (congrArg (A.map.app ⟨b⟩).toFunctor.obj
            (bundleSndEq RB π hSpace hto b h)))
    (y : GeometricPoint V.total) (b : Scheme.{u}ᵒᵖ)
    (w : Limits.CategoricalPullback (B.map.app ⟨b⟩).toFunctor (y.point.app ⟨b⟩).toFunctor) :
    ((bundlePullbackEquiv hX M V A B π RB hSpace hto hBmap eB hecompB y b).functor.obj w).fst =
      ((ofPresheafHom (yoneda.map π)).app ⟨b⟩).toFunctor.obj w.fst :=
  pullbackCommFunctorLocal_obj_fst π B.map A.map V.proj eB y.point b w


end HodgeAtoms.Stack
