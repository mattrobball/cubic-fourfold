module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.iso_transport
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.points_map_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Comparison of scheme base changes induced by an invertible 2-cell. -/
@[blueprint "dmStacks_twoFiberProductLiftOfIso"]
private noncomputable def twoFiberProductLiftOfIso {X Y : SchPseudofunctor.{u}}
    {f g : X.StrongTrans Y}
    (i : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      f g)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans Y) :
    (TauCeti.Stack.twoFiberProduct.{u + 1, u} g t).StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t) :=
  TauCeti.Stack.twoFiberProduct.lift f t
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g t)
    (Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t) i ≪≫
      TauCeti.Stack.twoFiberProduct.iso g t)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison induced by an invertible 2-cell is an equivalence on every test scheme. -/
@[blueprint "dmStacks_twoFiberProduct_lift_app_isEquivalence_of_iso"]
theorem twoFiberProduct_lift_app_isEquivalence_of_iso
    {W X Z : SchPseudofunctor.{u}}
    {s t : W.StrongTrans Z} {f' g' : X.StrongTrans Z}
    (i₁ : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      f' g')
    (i₂ : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      s t)
    (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f' s
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g' t)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g' t)
      (Bicategory.whiskerLeftIso
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g' t) i₁ ≪≫
        TauCeti.Stack.twoFiberProduct.iso g' t ≪≫
        Bicategory.whiskerLeftIso
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g' t) i₂.symm)).app
      b).toFunctor.IsEquivalence := by
  have hcomp : ∀ {W' X' Z' : SchPseudofunctor.{u}}
      {s' t' : W'.StrongTrans Z'} {f'' g'' : X'.StrongTrans Z'}
      (j₁ : @CategoryTheory.Iso _
        CategoryTheory.Pseudofunctor.StrongTrans.homCategory f'' g'')
      (j₂ : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
        s' t') (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g'' t').obj b),
      ((CategoryTheory.Functor.comp
          ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f'' s'
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g'' t')
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g'' t')
            (Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g'' t') j₁ ≪≫
              TauCeti.Stack.twoFiberProduct.iso g'' t' ≪≫
              Bicategory.whiskerLeftIso
                (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g'' t') j₂.symm)).app
            b).toFunctor
          ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g'' t'
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f'' s')
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f'' s')
            (Bicategory.whiskerLeftIso
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f'' s') j₁.symm ≪≫
              TauCeti.Stack.twoFiberProduct.iso f'' s' ≪≫
              Bicategory.whiskerLeftIso
                (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f'' s') j₂)).app
            b).toFunctor).obj x).iso.hom = x.iso.hom := by
    intro W' X' Z' s' t' f'' g'' j₁ j₂ x
    have h₁ : (j₁.inv.as.app b).toNatTrans.app x.fst ≫
        (j₁.hom.as.app b).toNatTrans.app x.fst = 𝟙 _ :=
      congrArg (fun m => (m.as.app b).toNatTrans.app x.fst) j₁.inv_hom_id
    have h₂ : (j₂.inv.as.app b).toNatTrans.app x.snd ≫
        (j₂.hom.as.app b).toNatTrans.app x.snd = 𝟙 _ :=
      congrArg (fun m => (m.as.app b).toNatTrans.app x.snd) j₂.inv_hom_id
    change (j₁.inv.as.app b).toNatTrans.app x.fst ≫
        ((j₁.hom.as.app b).toNatTrans.app x.fst ≫ x.iso.hom ≫
          (j₂.inv.as.app b).toNatTrans.app x.snd) ≫
        (j₂.hom.as.app b).toNatTrans.app x.snd = x.iso.hom
    calc (j₁.inv.as.app b).toNatTrans.app x.fst ≫
          ((j₁.hom.as.app b).toNatTrans.app x.fst ≫ x.iso.hom ≫
            (j₂.inv.as.app b).toNatTrans.app x.snd) ≫
          (j₂.hom.as.app b).toNatTrans.app x.snd
        = ((j₁.inv.as.app b).toNatTrans.app x.fst ≫
            (j₁.hom.as.app b).toNatTrans.app x.fst) ≫ x.iso.hom ≫
            ((j₂.inv.as.app b).toNatTrans.app x.snd ≫
              (j₂.hom.as.app b).toNatTrans.app x.snd) := by
          simp only [Category.assoc]
      _ = x.iso.hom := by
          rw [h₁, h₂, Category.id_comp, Category.comp_id]
  apply Functor.IsEquivalence.mk'
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g' t
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' s)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' s)
      (Bicategory.whiskerLeftIso
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' s) i₁.symm ≪≫
        TauCeti.Stack.twoFiberProduct.iso f' s ≪≫
        Bicategory.whiskerLeftIso
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' s) i₂)).app
      b).toFunctor
  · exact NatIso.ofComponents
      (fun x => CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        rw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        exact hcomp i₁ i₂ x))
      (fun {x y} φ => by
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext
        · change φ.fst ≫ 𝟙 _ = 𝟙 _ ≫ φ.fst
          rw [Category.id_comp, Category.comp_id]
        · change φ.snd ≫ 𝟙 _ = 𝟙 _ ≫ φ.snd
          rw [Category.id_comp, Category.comp_id])
  · exact NatIso.ofComponents
      (fun y => CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        rw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        have h := hcomp i₁.symm i₂.symm y
        exact h.symm))
      (fun {x y} φ => by
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext
        · change φ.fst ≫ 𝟙 _ = 𝟙 _ ≫ φ.fst
          rw [Category.id_comp, Category.comp_id]
        · change φ.snd ≫ 𝟙 _ = 𝟙 _ ≫ φ.snd
          rw [Category.id_comp, Category.comp_id])

/-- The comparison of scheme base changes induced by an invertible 2-cell is an equivalence. -/
@[blueprint "dmStacks_twoFiberProductEquivalenceOfIso"]
private theorem twoFiberProductEquivalenceOfIso {X Y : SchPseudofunctor.{u}}
    {f g : X.StrongTrans Y}
    (i : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      f g)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans Y) :
    ∃ e : Bicategory.Equivalence
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} g t)
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t),
      e.hom = twoFiberProductLiftOfIso i T t := by
  have hw : Bicategory.whiskerLeftIso
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g t)
        (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory t).symm =
      @Iso.refl _ _ _ := by
    apply Iso.ext
    simp [Bicategory.whiskerLeftIso_hom]
  have hrw : twoFiberProductLiftOfIso i T t =
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f t
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g t)
        (Bicategory.whiskerLeftIso
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t) i ≪≫
          TauCeti.Stack.twoFiberProduct.iso g t ≪≫
          Bicategory.whiskerLeftIso
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g t)
            (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory t).symm) := by
    simp only [twoFiberProductLiftOfIso, hw, Iso.trans_refl]
  haveI : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((twoFiberProductLiftOfIso i T t).app b).toFunctor.IsEquivalence := by
    intro b
    rw [hrw]
    exact twoFiberProduct_lift_app_isEquivalence_of_iso i
      (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory t) b
  exact ⟨Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _,
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom _⟩

/-- The base-change comparison preserves representable étaleness and surjectivity. -/
@[blueprint "dmStacks_isRep_twoFiberProductLiftOfIso"]
private theorem isRep_twoFiberProductLiftOfIso {X Y : SchPseudofunctor.{u}}
    {f g : X.StrongTrans Y}
    (i : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      f g)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans Y)
    {U : Scheme.{u}}
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g t)) :
    (IsRepresentableWith (HoldsViaSome @Etale) p ↔
        IsRepresentableWith (HoldsViaSome @Etale)
          (p.vcomp (twoFiberProductLiftOfIso i T t))) ∧
      (IsRepresentableWith (HoldsViaSome @Surjective) p ↔
        IsRepresentableWith (HoldsViaSome @Surjective)
          (p.vcomp (twoFiberProductLiftOfIso i T t))) := by
  obtain ⟨e, he⟩ := twoFiberProductEquivalenceOfIso i T t
  rw [← he]
  exact ⟨isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale) e p,
    isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Surjective) e p⟩

set_option backward.isDefEq.respectTransparency false in
/-- The base-change comparison preserves scheme maps to the test scheme. -/
@[blueprint "dmStacks_schemeMap_twoFiberProductLiftOfIso_snd"]
private theorem schemeMap_twoFiberProductLiftOfIso_snd {X Y : SchPseudofunctor.{u}}
    {f g : X.StrongTrans Y}
    (i : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      f g)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans Y)
    {U : Scheme.{u}}
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g t)) :
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      ((p.vcomp (twoFiberProductLiftOfIso i T t)).vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))) =
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g t))) := by
  have e : twoFiberProductLiftOfIso i T t ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g t :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f t
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g t)
      (Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g t) i ≪≫
        TauCeti.Stack.twoFiberProduct.iso g t)
  have h2 : homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        ((p.vcomp (twoFiberProductLiftOfIso i T t)).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) =
      homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g t)) := by
    ext c x
    exact Pseudofunctor.ofPresheaf.eq_of_hom
      ((e.hom.as.app ⟨c⟩).toNatTrans.app ((p.app ⟨c⟩).toFunctor.obj ⟨⟨x⟩⟩))
  rw [h2]

/-- The homeomorphism on base-change points intertwines the projections to the test scheme. -/
@[blueprint "dmStacks_points_twoFiberProductLiftOfIso_intertwining"]
private theorem points_twoFiberProductLiftOfIso_intertwining
    {B : Scheme.{u}} {X Y : StackOver B} {f g : StackOver.Hom X Y}
    (i : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      f.left g.left)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X) :
    ∃ (Φp : dmFiniteTypeProperStacks.points (twoFibreProductStack g.left t) →
        dmFiniteTypeProperStacks.points (twoFibreProductStack f.left t))
      (Ψp : dmFiniteTypeProperStacks.points (twoFibreProductStack f.left t) →
        dmFiniteTypeProperStacks.points (twoFibreProductStack g.left t)),
      @Continuous _ _
          (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack g.left t))
          (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack f.left t)) Φp ∧
        @Continuous _ _
          (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack f.left t))
          (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack g.left t)) Ψp ∧
        (∀ x, Ψp (Φp x) = x) ∧ (∀ y, Φp (Ψp y) = y) ∧
        ∀ x, Classical.choose (points_map_continuous
            (X := twoFibreProductStack g.left t) (Y := schemeStack T)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t)) x =
          Classical.choose (points_map_continuous
            (X := twoFibreProductStack f.left t) (Y := schemeStack T)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t)) (Φp x) := by
  obtain ⟨e, he⟩ := twoFiberProductEquivalenceOfIso i T t
  have hsnd : e.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t := by
    rw [he]
    exact TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f.left t
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left t)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t)
      (Bicategory.whiskerLeftIso
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left t) i ≪≫
        TauCeti.Stack.twoFiberProduct.iso g.left t)
  obtain ⟨Φp, hΦc, hΦs⟩ := points_map_continuous
    (X := twoFibreProductStack g.left t) (Y := twoFibreProductStack f.left t)
    (show StackInGroupoids.Hom _ _ from e.hom)
  obtain ⟨Ψp, hΨc, hΨs⟩ := points_map_continuous
    (X := twoFibreProductStack f.left t) (Y := twoFibreProductStack g.left t)
    (show StackInGroupoids.Hom _ _ from e.inv)
  refine ⟨Φp, Ψp, hΦc, hΨc, ?_, ?_, ?_⟩
  · -- Ψ ∘ Φ = id, by uniqueness for the identity morphism
    have hcomp : Ψp ∘ Φp = id := by
      apply points_map_unique (show StackInGroupoids.Hom
        (twoFibreProductStack g.left t) (twoFibreProductStack g.left t) from
        (𝟙 (twoFibreProductStack g.left t).toSchPseudofunctor))
      · intro S t₀ s
        show Ψp (Φp (dmFiniteTypeProperStacks.pointOfScheme _ S t₀ s)) = _
        rw [hΦs S t₀ s, hΨs,
          dmFiniteTypeProperStacks_pointOfScheme,
          dmFiniteTypeProperStacks_pointOfScheme]
        exact StackPoints.ofScheme_eq_of_modification
          ((Pseudofunctor.StrongTrans.associator t₀ e.hom e.inv) ≪≫
            Bicategory.whiskerLeftIso t₀ e.unit.symm).hom.as s
      · intro S t₀ s
        show dmFiniteTypeProperStacks.pointOfScheme _ S t₀ s = _
        rw [dmFiniteTypeProperStacks_pointOfScheme,
          dmFiniteTypeProperStacks_pointOfScheme]
        exact StackPoints.ofScheme_eq_of_modification
          (Pseudofunctor.StrongTrans.rightUnitor t₀).inv.as s
    intro x
    exact congrFun hcomp x
  · -- Φ ∘ Ψ = id, by uniqueness for the identity morphism
    have hcomp : Φp ∘ Ψp = id := by
      apply points_map_unique (show StackInGroupoids.Hom
        (twoFibreProductStack f.left t) (twoFibreProductStack f.left t) from
        (𝟙 (twoFibreProductStack f.left t).toSchPseudofunctor))
      · intro S t₀ s
        show Φp (Ψp (dmFiniteTypeProperStacks.pointOfScheme _ S t₀ s)) = _
        rw [hΨs S t₀ s, hΦs,
          dmFiniteTypeProperStacks_pointOfScheme,
          dmFiniteTypeProperStacks_pointOfScheme]
        exact StackPoints.ofScheme_eq_of_modification
          ((Pseudofunctor.StrongTrans.associator t₀ e.inv e.hom) ≪≫
            Bicategory.whiskerLeftIso t₀ e.counit).hom.as s
      · intro S t₀ s
        show dmFiniteTypeProperStacks.pointOfScheme _ S t₀ s = _
        rw [dmFiniteTypeProperStacks_pointOfScheme,
          dmFiniteTypeProperStacks_pointOfScheme]
        exact StackPoints.ofScheme_eq_of_modification
          (Pseudofunctor.StrongTrans.rightUnitor t₀).inv.as s
    intro y
    exact congrFun hcomp y
  · -- intertwining with the second projections, by uniqueness for `snd g`
    intro x
    obtain ⟨Sg, _, hSg⟩ := points_map_continuous
      (X := twoFibreProductStack g.left t) (Y := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t)
    obtain ⟨Sf, _, hSf⟩ := points_map_continuous
      (X := twoFibreProductStack f.left t) (Y := schemeStack T)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t)
    have hunique : Sg = Sf ∘ Φp := by
      apply points_map_unique
      · exact hSg
      · intro S t₀ s
        show Sf (Φp (dmFiniteTypeProperStacks.pointOfScheme _ S t₀ s)) = _
        rw [hΦs S t₀ s, hSf,
          dmFiniteTypeProperStacks_pointOfScheme,
          dmFiniteTypeProperStacks_pointOfScheme]
        exact StackPoints.ofScheme_eq_of_modification
          ((Pseudofunctor.StrongTrans.associator t₀ e.hom
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t)) ≪≫
            Bicategory.whiskerLeftIso t₀ hsnd).hom.as s
    have hSg_eq : Classical.choose (points_map_continuous
          (X := twoFibreProductStack g.left t) (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t)) = Sg :=
      points_map_unique _ (Classical.choose_spec (points_map_continuous
          (X := twoFibreProductStack g.left t) (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t))).2 hSg
    have hSf_eq : Classical.choose (points_map_continuous
          (X := twoFibreProductStack f.left t) (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t)) = Sf :=
      points_map_unique _ (Classical.choose_spec (points_map_continuous
          (X := twoFibreProductStack f.left t) (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t))).2 hSf
    rw [hSg_eq, hSf_eq]
    exact congrFun hunique x

/-- Quasi-compactness in the properness criterion is preserved by an invertible 2-cell. -/
@[blueprint "dmStacks_iso_transfer_proper_qc"]
theorem dmStacks_iso_transfer_proper_qc {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {f g : StackOver.Hom X Y}
    (i : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      f.left g.left)
    (hf : IsProperMorphismDMStacks hX hY f) :
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X)
      (V : Set (dmFiniteTypeProperStacks.points (schemeStack T))),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology _) V →
      @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) V →
      @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _)
        ((Classical.choose (points_map_continuous
          (X := twoFibreProductStack g.left t)
          (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t))) ⁻¹' V) := by
  intro T t V hVopen hVcompact
  obtain ⟨Φp, Ψp, hΦcont, hΨcont, hΨΦ, hΦΨ, hinter⟩ :=
    points_twoFiberProductLiftOfIso_intertwining i T t
  have hfqc := hf.1 T t V hVopen hVcompact
  have hset : (Classical.choose (points_map_continuous
        (X := twoFibreProductStack g.left t) (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t))) ⁻¹' V =
      Ψp '' ((Classical.choose (points_map_continuous
        (X := twoFibreProductStack f.left t) (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t))) ⁻¹' V) := by
    ext x
    constructor
    · intro hx
      refine ⟨Φp x, ?_, hΨΦ x⟩
      show Classical.choose (points_map_continuous
          (X := twoFibreProductStack f.left t) (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t)) (Φp x) ∈ V
      rw [← hinter x]
      exact hx
    · rintro ⟨y, hy, rfl⟩
      show Classical.choose (points_map_continuous
          (X := twoFibreProductStack g.left t) (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t)) (Ψp y) ∈ V
      rw [hinter (Ψp y), hΦΨ y]
      exact hy
  rw [hset]
  letI : TopologicalSpace
      (dmFiniteTypeProperStacks.points (twoFibreProductStack f.left t)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace
      (dmFiniteTypeProperStacks.points (twoFibreProductStack g.left t)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  exact hfqc.image hΨcont

/-- The local finite-type clause is preserved by an invertible 2-cell. -/
@[blueprint "dmStacks_iso_transfer_proper_lft"]
theorem dmStacks_iso_transfer_proper_lft {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {f g : StackOver.Hom X Y}
    (i : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      f.left g.left)
    (hf : IsProperMorphismDMStacks hX hY f) :
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X)
      (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left t)),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
        (Y := yoneda.obj T) (A.map.vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t)))) := by
  intro T t A
  obtain ⟨e, he⟩ := twoFiberProductEquivalenceOfIso i T t
  have hT := representability_for_artin_clauses_transport e A.U A.map
  let A' : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left t) :=
    { U := A.U
      map := A.map.vcomp (twoFiberProductLiftOfIso i T t)
      isSmooth := by
        have h := hT.2.1.1 A.isSmooth
        rwa [he] at h
      isSurjective := by
        have h := hT.2.2.1 A.isSurjective
        rwa [he] at h }
  have h := hf.2.1 T t A'
  rw [show A'.map = A.map.vcomp (twoFiberProductLiftOfIso i T t) from rfl] at h
  rwa [schemeMap_twoFiberProductLiftOfIso_snd i T t A.map] at h

/-- Universal closedness is preserved by an invertible 2-cell. -/
@[blueprint "dmStacks_iso_transfer_proper_closed"]
theorem dmStacks_iso_transfer_proper_closed {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {f g : StackOver.Hom X Y}
    (i : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      f.left g.left)
    (hf : IsProperMorphismDMStacks hX hY f) :
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
      @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
        (dmFiniteTypeProperStacks.pointsTopology _)
        (Classical.choose (points_map_continuous
          (X := twoFibreProductStack g.left t)
          (Y := schemeStack T)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t))) := by
  intro T t
  obtain ⟨Φp, Ψp, hΦcont, hΨcont, hΨΦ, hΦΨ, hinter⟩ :=
    points_twoFiberProductLiftOfIso_intertwining i T t
  have hfclosed := hf.2.2.2 T t
  intro C hC
  have hfun : Classical.choose (points_map_continuous
        (X := twoFibreProductStack g.left t) (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t)) =
      (Classical.choose (points_map_continuous
        (X := twoFibreProductStack f.left t) (Y := schemeStack T)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left t))) ∘ Φp :=
    funext hinter
  rw [hfun, Set.image_comp]
  apply hfclosed
  have himage : Φp '' C = Ψp ⁻¹' C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show Ψp (Φp x) ∈ C
      rw [hΨΦ x]
      exact hx
    · intro hy
      exact ⟨Ψp y, hy, hΦΨ y⟩
  rw [himage]
  letI : TopologicalSpace
      (dmFiniteTypeProperStacks.points (twoFibreProductStack f.left t)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace
      (dmFiniteTypeProperStacks.points (twoFibreProductStack g.left t)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  exact hC.preimage hΨcont

/-- Properness of a Deligne–Mumford stack morphism is preserved by an invertible 2-cell. -/
@[blueprint "dmStacks_iso_transfer_proper"]
theorem dmStacks_iso_transfer_proper {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {f g : StackOver.Hom X Y}
    (i : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      f.left g.left) :
    IsProperMorphismDMStacks hX hY f → IsProperMorphismDMStacks hX hY g := by
  intro hf
  exact ⟨dmStacks_iso_transfer_proper_qc hX hY i hf,
    dmStacks_iso_transfer_proper_lft hX hY i hf,
    properDiagonal_of_iso i.symm hf.2.2.1,
    dmStacks_iso_transfer_proper_closed hX hY i hf⟩

/-- Flatness in the scheme-test definition is preserved by an invertible 2-cell. -/
@[blueprint "dmStacks_iso_transfer_flat"]
theorem dmStacks_iso_transfer_flat {X Y : SchPseudofunctor.{u}}
    {f g : X.StrongTrans Y}
    (i : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      f g) :
    IsFlatMorphismDMStacks f → IsFlatMorphismDMStacks g := by
  intro hf T t U p hpE hpS
  have h := hf T t U (p.vcomp (twoFiberProductLiftOfIso i T t))
    ((isRep_twoFiberProductLiftOfIso i T t p).1.mp hpE)
    ((isRep_twoFiberProductLiftOfIso i T t p).2.mp hpS)
  rwa [schemeMap_twoFiberProductLiftOfIso_snd i T t p] at h

/-- Pure relative dimension is preserved by an invertible 2-cell. -/
@[blueprint "dmStacks_iso_transfer_pure"]
theorem dmStacks_iso_transfer_pure {X Y : SchPseudofunctor.{u}}
    {f g : X.StrongTrans Y} {n : ℕ}
    (i : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      f g) :
    IsPureRelativeDimensionDMStacks f n → IsPureRelativeDimensionDMStacks g n := by
  intro h T t
  obtain ⟨⟨U, p, hpE, hpS⟩, hall⟩ := h T t
  refine ⟨⟨U, p.vcomp (twoFiberProductLiftOfIso i.symm T t), ?_, ?_⟩,
    fun U' p' hpE' hpS' => ?_⟩
  · exact (isRep_twoFiberProductLiftOfIso i.symm T t p).1.mp hpE
  · exact (isRep_twoFiberProductLiftOfIso i.symm T t p).2.mp hpS
  · have h2 := hall U' (p'.vcomp (twoFiberProductLiftOfIso i T t))
      ((isRep_twoFiberProductLiftOfIso i T t p').1.mp hpE')
      ((isRep_twoFiberProductLiftOfIso i T t p').2.mp hpS')
    rwa [schemeMap_twoFiberProductLiftOfIso_snd i T t p'] at h2

end HodgeAtoms.Stack
