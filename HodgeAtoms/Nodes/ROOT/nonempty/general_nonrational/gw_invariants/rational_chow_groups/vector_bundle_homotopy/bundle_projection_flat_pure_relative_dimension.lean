module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RingTheory.Nagata
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Triangulated.Functor
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat.etale_factor_of_space_rep_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

local notation "B" => Spec (CommRingCat.of ℂ)

/-- The projection of a rank-`r` total space with zero section over a separated finite-type
Deligne–Mumford base over `Spec ℂ` is flat of pure relative dimension `r` as a morphism of
stacks. -/
@[blueprint "bundle_projection_flat_pure_relative_dimension"]
theorem bundleProjection_flatPureRelativeDimension (X : StackOver B)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    IsFlatMorphismDMStacks (bundleProj hX.1 bundle).left ∧
      IsPureRelativeDimensionDMStacks (bundleProj hX.1 bundle).left r := by
  classical
  have hSmAll : ∀ (T : Scheme.{0})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor)
      (U : Scheme.{0})
      (p : (schemeStack U).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{1, 0} bundle.proj t)),
      IsRepresentableWith (HoldsViaSome @Etale) p →
      SmoothOfRelativeDimension r
        (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} bundle.proj t)))) := by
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
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} bundle.proj t)))) :=
      hSmAll T t U p hpEt
    have : Smooth (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (bundleProj hX.1 bundle).left t)))) :=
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
          (CategoryTheory.Pseudofunctor.ofPresheaf.{1} R.space) :=
        HodgeAtoms.Stack.ofPresheafHom e.inv
      let p : (schemeStack YObj.left).toSchPseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{1, 0} bundle.proj t) :=
        eInv.vcomp R.bicategoricalEquivalence.hom
      have hFP_grpd : IsGroupoidValued
          (TauCeti.Stack.twoFiberProduct.{1, 0} bundle.proj t) := by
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
      have hp_equiv : ∀ b : Scheme.{0}ᵒᵖ, (p.app ⟨b⟩).toFunctor.IsEquivalence := by
        intro b
        have h1 : (eInv.app ⟨b⟩).toFunctor.IsEquivalence := by
          let eHom : (CategoryTheory.Pseudofunctor.ofPresheaf.{1} R.space).StrongTrans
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
      have hrep_of_id : ∀ (P : BaseHomProperty.{0}),
          (∀ S : Scheme.{0}, P (𝟙 (yoneda.obj S))) → IsRepresentableWith P p := by
        intro P hP
        refine ⟨(schemeStack YObj.left).isGroupoid, hFP_grpd, fun S s => ?_⟩
        let Eqv : ∀ b : Scheme.{0}ᵒᵖ,
            CategoryTheory.Equivalence
              ((schemeStack YObj.left).toSchPseudofunctor.obj ⟨b⟩)
              ((TauCeti.Stack.twoFiberProduct.{1, 0} bundle.proj t).obj ⟨b⟩) := fun b =>
          haveI := hp_equiv b
          (p.app ⟨b⟩).toFunctor.asEquivalence
        let equivF : ∀ b : Scheme.{0}ᵒᵖ,
            (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).obj ⟨b⟩ ⥤
              CategoricalPullback (p.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor := fun b =>
          { obj := fun z =>
              { fst := (Eqv b).inverse.obj ((s.app ⟨b⟩).toFunctor.obj z)
                snd := z
                iso := (Eqv b).counitIso.app ((s.app ⟨b⟩).toFunctor.obj z) }
            map := fun {z₁ z₂} φ =>
              { fst := (Eqv b).inverse.map ((s.app ⟨b⟩).toFunctor.map φ)
                snd := φ
                w := (Eqv b).counitIso.hom.naturality ((s.app ⟨b⟩).toFunctor.map φ) }
            map_id := fun z => by
              apply CategoricalPullback.hom_ext
              · change (Eqv b).inverse.map ((s.app ⟨b⟩).toFunctor.map (𝟙 z)) = 𝟙 _
                erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
              · rfl
            map_comp := fun φ ψ => by
              apply CategoricalPullback.hom_ext
              · change (Eqv b).inverse.map ((s.app ⟨b⟩).toFunctor.map (φ ≫ ψ)) =
                  (Eqv b).inverse.map ((s.app ⟨b⟩).toFunctor.map φ) ≫
                    (Eqv b).inverse.map ((s.app ⟨b⟩).toFunctor.map ψ)
                erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
              · rfl }
        have hEquiv : ∀ b : Scheme.{0}ᵒᵖ, (equivF b).IsEquivalence := fun b => by
          let invF :
              CategoricalPullback (p.app ⟨b⟩).toFunctor (s.app ⟨b⟩).toFunctor ⥤
              (CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj S)).obj ⟨b⟩ :=
            { obj := fun y => y.snd
              map := fun ψ => ψ.snd }
          refine Functor.IsEquivalence.mk' invF
            (NatIso.ofComponents (fun z => Iso.refl z) (fun φ => by
              change φ ≫ 𝟙 _ = 𝟙 _ ≫ φ
              simp only [Category.comp_id, Category.id_comp]))
            (NatIso.ofComponents
              (fun y => CategoricalPullback.mkIso
                ((Eqv b).inverse.mapIso y.iso.symm ≪≫ (Eqv b).unitIso.symm.app y.fst)
                (Iso.refl y.snd)
                (by
                  change (Eqv b).functor.map ((Eqv b).inverse.map y.iso.inv ≫ (Eqv b).unitIso.inv.app y.fst) ≫
                      y.iso.hom =
                    (Eqv b).counitIso.hom.app ((s.app ⟨b⟩).toFunctor.obj y.snd) ≫
                      (s.app ⟨b⟩).toFunctor.map (𝟙 y.snd)
                  erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
                    Category.comp_id, Category.assoc]
                  have hnat := (Eqv b).counitIso.hom.naturality y.iso.inv
                  have htri : (Eqv b).functor.map ((Eqv b).unitIso.inv.app y.fst) =
                      (Eqv b).counitIso.hom.app ((Eqv b).functor.obj y.fst) := by
                    have h' := (Eqv b).functor_unitIso_comp y.fst
                    calc (Eqv b).functor.map ((Eqv b).unitIso.inv.app y.fst)
                        = (Eqv b).functor.map ((Eqv b).unitIso.inv.app y.fst) ≫
                            ((Eqv b).functor.map ((Eqv b).unitIso.hom.app y.fst) ≫
                              (Eqv b).counitIso.hom.app ((Eqv b).functor.obj y.fst)) := by
                          exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) h'.symm)
                      _ = (Eqv b).functor.map ((Eqv b).unitIso.inv.app y.fst ≫
                            (Eqv b).unitIso.hom.app y.fst) ≫
                            (Eqv b).counitIso.hom.app ((Eqv b).functor.obj y.fst) := by
                          rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
                      _ = (Eqv b).counitIso.hom.app ((Eqv b).functor.obj y.fst) := by
                          rw [Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
                  rw [htri, ← Category.assoc]
                  erw [hnat]
                  dsimp only [CategoryTheory.Functor.id_map]
                  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]))
              (fun {y₁ y₂} ψ => by
                apply CategoricalPullback.hom_ext
                · change (Eqv b).inverse.map ((s.app ⟨b⟩).toFunctor.map ψ.snd) ≫
                      ((Eqv b).inverse.map y₂.iso.inv ≫ (Eqv b).unitIso.inv.app y₂.fst) =
                    ((Eqv b).inverse.map y₁.iso.inv ≫ (Eqv b).unitIso.inv.app y₁.fst) ≫ ψ.fst
                  have hw : (s.app ⟨b⟩).toFunctor.map ψ.snd ≫ y₂.iso.inv =
                      y₁.iso.inv ≫ (Eqv b).functor.map ψ.fst := by
                    calc (s.app ⟨b⟩).toFunctor.map ψ.snd ≫ y₂.iso.inv
                        = y₁.iso.inv ≫ (y₁.iso.hom ≫ (s.app ⟨b⟩).toFunctor.map ψ.snd) ≫ y₂.iso.inv := by
                          simp only [Category.assoc, Iso.inv_hom_id_assoc]
                      _ = y₁.iso.inv ≫ ((Eqv b).functor.map ψ.fst ≫ y₂.iso.hom) ≫ y₂.iso.inv := by
                          rw [← ψ.w]; rfl
                      _ = y₁.iso.inv ≫ (Eqv b).functor.map ψ.fst := by
                          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
                  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, hw,
                    CategoryTheory.Functor.map_comp, Category.assoc]
                  have hnat : (Eqv b).inverse.map ((Eqv b).functor.map ψ.fst) ≫
                        (Eqv b).unitIso.inv.app y₂.fst =
                      (Eqv b).unitIso.inv.app y₁.fst ≫ ψ.fst :=
                    (Eqv b).unitIso.inv.naturality ψ.fst
                  rw [hnat, Category.assoc]
                · change ψ.snd ≫ 𝟙 _ = 𝟙 _ ≫ ψ.snd
                  simp only [Category.comp_id, Category.id_comp]))
        let R' : SpaceRep p s :=
          { space := yoneda.obj S
            isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj S
            equiv := equivF
            isEquivalence := hEquiv
            naturality := fun {b b'} u =>
              NatIso.ofComponents
                (fun z =>
                  let eNat := (Eqv b).counitIso.app ((s.app ⟨b⟩).toFunctor.obj z)
                  let sIso := (Cat.Hom.toNatIso (s.naturality u.toLoc)).app z
                  let pIso := (Cat.Hom.toNatIso (p.naturality u.toLoc)).app
                    ((Eqv b).inverse.obj ((s.app ⟨b⟩).toFunctor.obj z))
                  let φIso := ((Eqv b').counitIso.app _) ≪≫ sIso ≪≫
                    (((TauCeti.Stack.twoFiberProduct.{1, 0} bundle.proj t).map u.toLoc).toFunctor.mapIso eNat.symm) ≪≫
                    pIso.symm
                  let fstIso := (Eqv b').fullyFaithfulFunctor.preimageIso φIso
                  CategoricalPullback.mkIso fstIso (Iso.refl _) (by
                    have hpre : (Eqv b').functor.map fstIso.hom = φIso.hom :=
                      (Eqv b').fullyFaithfulFunctor.map_preimage _
                    have hmap_iso :
                        ((TauCeti.Stack.twoFiberProduct.map.{1, 0} p s u).obj ((equivF b).obj z)).iso.hom =
                          pIso.hom ≫
                            ((TauCeti.Stack.twoFiberProduct.{1, 0} bundle.proj t).map u.toLoc).toFunctor.map eNat.hom ≫
                            sIso.inv := rfl
                    change (Eqv b').functor.map fstIso.hom ≫
                        ((TauCeti.Stack.twoFiberProduct.map.{1, 0} p s u).obj ((equivF b).obj z)).iso.hom =
                      (Eqv b').counitIso.hom.app _ ≫ (s.app ⟨b'⟩).toFunctor.map (𝟙 _)
                    erw [hpre, hmap_iso, CategoryTheory.Functor.map_id, Category.comp_id]
                    dsimp only [φIso, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom]
                    erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
                    erw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
                      CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
                    rfl))
                (fun {z₁ z₂} φ => by
                  rcases z₁ with ⟨⟨z₁⟩⟩
                  rcases z₂ with ⟨⟨z₂⟩⟩
                  have hxy : z₁ = z₂ := Discrete.eq_of_hom φ
                  subst hxy
                  have hφ : φ = 𝟙 _ := Discrete.hom_eq
                  subst hφ
                  exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
                    ((Category.id_comp _).trans
                      ((Category.comp_id _).symm.trans
                        (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm)))) }
        refine ⟨R', ?_⟩
        have htoBase : R'.toBase = 𝟙 (yoneda.obj S) := by
          ext b z
          rfl
        rw [htoBase]
        exact hP S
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
            (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} bundle.proj t)))) :=
        hSmAll T t U p hpEt
      exact ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hSm).2

end HodgeAtoms.Stack
