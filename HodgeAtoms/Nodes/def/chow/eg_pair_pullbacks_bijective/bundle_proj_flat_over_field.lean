module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.fiberwise_equiv_flat_zero
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat.etale_factor_of_space_rep_scheme
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Over any base scheme `B` in universe `u`, the projection of a rank-`r` algebraic vector
bundle over a separated finite-type Deligne–Mumford stack is flat of pure relative dimension `r`. -/
@[blueprint "eg_pair_bundle_proj_flat_over_field"]
theorem bundleProjection_flatPureRelativeDimension_overBase
    {B : Scheme.{u}} (X : StackOver B)
    (hX : IsSeparatedDMFiniteType X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    IsFlatMorphismDMStacks (bundleProj hX.1 bundle).left ∧
      IsPureRelativeDimensionDMStacks (bundleProj hX.1 bundle).left r := by
  classical
  have hSmAll : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor)
      (U : Scheme.{u})
      (p : (schemeStack U).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} bundle.proj t)),
      IsRepresentableWith (HoldsViaSome @Etale) p →
      SmoothOfRelativeDimension r
        (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} bundle.proj t)))) := by
    intro T t U p hpEt
    let x : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
      ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
    let YObj := (MorphismProperty.Over.forget _ _ T).obj
      ((totalSpaceScheme T).obj (E.pullback x))
    obtain ⟨R, hSpace, hBase⟩ := bundle_spaceRep bundle.toBundleTotalGeography T t
    have hR : R.toBase = (eqToIso hSpace).hom ≫ yoneda.map YObj.hom := by
      change R.toBase = eqToHom hSpace ≫ yoneda.map YObj.hom
      erw [← hBase, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    obtain ⟨q, hqEt, hfac⟩ :=
      etale_factor_of_spaceRep_scheme R (eqToIso hSpace) YObj.hom hR p hpEt
    have : Etale q := hqEt
    have : SmoothOfRelativeDimension 0 q := inferInstance
    have : SmoothOfRelativeDimension r YObj.hom :=
      totalSpaceScheme_smoothOfRelativeDimension (E.pullback x) (bundle.rank_eq x)
    rw [hfac]
    have h0r : SmoothOfRelativeDimension (0 + r) (q ≫ YObj.hom) := inferInstance
    simpa [Nat.zero_add] using h0r
  constructor
  · intro T t U p hpEt _hpSurj
    have hSm : SmoothOfRelativeDimension r
        (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} bundle.proj t)))) :=
      hSmAll T t U p hpEt
    have : Smooth (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (bundleProj hX.1 bundle).left t)))) :=
      ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hSm).1
    exact inferInstance
  · intro T t
    constructor
    · let x : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
        ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
      let YObj := (MorphismProperty.Over.forget _ _ T).obj
        ((totalSpaceScheme T).obj (E.pullback x))
      obtain ⟨R, hSpace, _hBase⟩ := bundle_spaceRep bundle.toBundleTotalGeography T t
      let e := eqToIso hSpace
      let eInv : (schemeStack YObj.left).toSchPseudofunctor.StrongTrans
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
        HodgeAtoms.Stack.ofPresheafHom e.inv
      let p : (schemeStack YObj.left).toSchPseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} bundle.proj t) :=
        eInv.vcomp R.bicategoricalEquivalence.hom
      have hFP_grpd : IsGroupoidValued
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} bundle.proj t) := by
        intro b
        let _ : IsGroupoid (bundle.total.toSchPseudofunctor.obj ⟨op b⟩) :=
          bundle.total.isGroupoid b
        let _ : IsGroupoid ((schemeStack T).toSchPseudofunctor.obj ⟨op b⟩) :=
          (schemeStack T).isGroupoid b
        refine ⟨fun {c₁ c₂} φ => ?_⟩
        have : IsIso φ.fst := IsGroupoid.all_isIso φ.fst
        have : IsIso φ.snd := IsGroupoid.all_isIso φ.snd
        refine ⟨⟨{ fst := (asIso φ.fst).inv
                   snd := (asIso φ.snd).inv
                   w := by
                     have hw := φ.w
                     calc (bundle.proj.app ⟨op b⟩).toFunctor.map (asIso φ.fst).inv ≫ c₁.iso.hom
                         = (bundle.proj.app ⟨op b⟩).toFunctor.map (asIso φ.fst).inv ≫
                             ((bundle.proj.app ⟨op b⟩).toFunctor.map φ.fst ≫ c₂.iso.hom) ≫
                             (t.app ⟨op b⟩).toFunctor.map (asIso φ.snd).inv := by
                           erw [hw, Category.assoc, ← CategoryTheory.Functor.map_comp]
                           simp only [asIso_inv, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
                             Category.comp_id]
                       _ = c₂.iso.hom ≫ (t.app ⟨op b⟩).toFunctor.map (asIso φ.snd).inv := by
                           erw [← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
                           simp only [asIso_inv, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
                             Category.id_comp] },
                ?_, ?_⟩⟩
        · apply CategoricalPullback.hom_ext
          · exact IsIso.hom_inv_id φ.fst
          · exact IsIso.hom_inv_id φ.snd
        · apply CategoricalPullback.hom_ext
          · exact IsIso.inv_hom_id φ.fst
          · exact IsIso.inv_hom_id φ.snd
      have hp_equiv : ∀ b : Scheme.{u}ᵒᵖ, (p.app ⟨b⟩).toFunctor.IsEquivalence := by
        intro b
        have h1 : (eInv.app ⟨b⟩).toFunctor.IsEquivalence := by
          let eHom : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).StrongTrans
              (schemeStack YObj.left).toSchPseudofunctor :=
            HodgeAtoms.Stack.ofPresheafHom e.hom
          refine Functor.IsEquivalence.mk' (eHom.app ⟨b⟩).toFunctor
            (NatIso.ofComponents (fun z => eqToIso (by
              rcases z with ⟨⟨z⟩⟩
              apply ULift.ext; apply Discrete.ext
              exact (congrFun (congrArg (fun m => m.app b) e.inv_hom_id) z).symm))
              (fun {z₁ z₂} _ => Subsingleton.elim (α := z₁.down ⟶
                (((eInv.app ⟨b⟩).toFunctor ⋙ (eHom.app ⟨b⟩).toFunctor).obj z₂).down) _ _))
            (NatIso.ofComponents (fun z => eqToIso (by
              rcases z with ⟨⟨z⟩⟩
              apply ULift.ext; apply Discrete.ext
              exact congrFun (congrArg (fun m => m.app b) e.hom_inv_id) z))
              (fun {z₁ z₂} _ => Subsingleton.elim (α :=
                (((eHom.app ⟨b⟩).toFunctor ⋙ (eInv.app ⟨b⟩).toFunctor).obj z₁).down ⟶ z₂.down) _ _))
        have h2 : (R.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor.IsEquivalence :=
          R.isEquivalence b
        exact Functor.isEquivalence_trans (eInv.app ⟨b⟩).toFunctor
          (R.bicategoricalEquivalence.hom.app ⟨b⟩).toFunctor
      have hrep_of_id := (fiberwiseEquiv_spaceRep_and_flatZero (schemeStack YObj.left).isGroupoid
        hFP_grpd p hp_equiv).2.1
      refine ⟨YObj.left, p, hrep_of_id (HoldsViaSome @Etale) fun S => ?_,
        hrep_of_id (HoldsViaSome @Surjective) fun S => ?_⟩
      · refine ⟨⟨S, 𝟙 (yoneda.obj S), Spaces.EtaleAtlas.of_isIso (𝟙 (yoneda.obj S))⟩, ?_⟩
        change Etale (yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)))
        simp only [Category.comp_id, Functor.preimage_id]
        infer_instance
      · refine ⟨⟨S, 𝟙 (yoneda.obj S), Spaces.EtaleAtlas.of_isIso (𝟙 (yoneda.obj S))⟩, ?_⟩
        change Surjective (yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)))
        simp only [Category.comp_id, Functor.preimage_id]
        infer_instance
    · intro U p hpEt _hpSurj
      have hSm : SmoothOfRelativeDimension r
          (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
            (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} bundle.proj t)))) :=
        hSmAll T t U p hpEt
      exact ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hSm).2

end HodgeAtoms.Stack
