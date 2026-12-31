module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeCotangentPresentationIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.site_cotangent_acyclicity_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.same_site_cotangent_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_open_cover.open_cover_detects_isIso_helper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  (show IsDeligneMumford (schemeStack T) from
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))
local notation "EtaleRing" T:max => ringCatSheaf (structureSheafCommRing (Rep T))

/-- In a bicategory, whiskering on the left by an invertible 1-morphism is full. -/
private theorem exists_whiskerLeftIso_eq {B : Type*} [Bicategory B] {b c d : B}
    (g' : c ⟶ b) (g : b ⟶ c) (h₁ : 𝟙 b ≅ g ≫ g') (h₂ : g' ≫ g ≅ 𝟙 c)
    {f k : b ⟶ d} (X : g' ≫ f ≅ g' ≫ k) :
    ∃ e : f ≅ k, Bicategory.whiskerLeftIso g' e = X := by
  let E : (b ⟶ d) ≌ (c ⟶ d) := CategoryTheory.Equivalence.mk
    (Bicategory.precomp d g') (Bicategory.precomp d g)
    (NatIso.ofComponents (fun x => (λ_ x).symm ≪≫
        Bicategory.whiskerRightIso h₁ x ≪≫ α_ g g' x) (fun {x y} η => by
      change η ≫ (λ_ y).inv ≫ h₁.hom ▷ y ≫ (α_ g g' y).hom =
        ((λ_ x).inv ≫ h₁.hom ▷ x ≫ (α_ g g' x).hom) ≫ g ◁ g' ◁ η
      simp only [Category.assoc]
      rw [← Bicategory.associator_naturality_right, ← Bicategory.whisker_exchange_assoc,
        ← Bicategory.leftUnitor_inv_naturality_assoc]))
    (NatIso.ofComponents (fun x => (α_ g' g x).symm ≪≫
        Bicategory.whiskerRightIso h₂ x ≪≫ λ_ x) (fun {x y} η => by
      change g' ◁ g ◁ η ≫ (α_ g' g y).inv ≫ h₂.hom ▷ y ≫ (λ_ y).hom =
        ((α_ g' g x).inv ≫ h₂.hom ▷ x ≫ (λ_ x).hom) ≫ η
      simp only [Category.assoc]
      rw [Bicategory.associator_inv_naturality_right_assoc, Bicategory.whisker_exchange_assoc,
        Bicategory.leftUnitor_naturality]))
  refine ⟨E.fullyFaithfulFunctor.preimageIso X, Iso.ext ?_⟩
  exact E.fullyFaithfulFunctor.map_preimage X.hom

/-- A morphism of Deligne–Mumford stacks whose structure map of small étale ringed
topoi is invertible has zero cotangent complex. -/
private theorem isZero_dmEtaleCotangentComplex_of_isIso_structureMap
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    (h : IsIso (inducedEtaleRingedToposMorphism f hS hX).structureMap) :
    IsZero (dmEtaleCotangentComplex f hX hS) := by
  rw [dmEtaleCotangentComplex_eq]
  let φ := (inducedEtaleRingedToposMorphism f hS hX).structureMap
  have : IsIso φ := h
  have hac : (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u + 1, u + 1, u + 1}
      (etaleTopology X.toSchPseudofunctor) φ).Acyclic := by
    refine acyclic_cotangentComplex_of_locally_etale.{u + 1}
      (J := etaleTopology X.toSchPseudofunctor) φ (𝟙 _)
      ((etaleTopology X.toSchPseudofunctor).W.id_mem _) (fun T => ?_)
    refine ⟨⊤, Sieve.generate_top (X := T) ▸ GrothendieckTopology.top_mem _ T, fun W g _ => ?_⟩
    rw [Category.id_comp]
    have : IsIso φ.hom := (sheafToPresheaf _ _).map_isIso φ
    exact RingHom.Etale.of_bijective
      (ConcreteCategory.bijective_of_isIso (φ.hom.app (op W)))
  have hex : (cotangentCochainComplexOfSheafMap.{u + 1} φ).Acyclic := by
    intro i
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    refine isZero_homology_cotangentCochainComplexOfSheafMap_of_stacks.{u + 1} φ i ?_
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hac i)
  have h1 : DerivedCategory.TStructure.t.IsLE
      (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)) (-1) := by
    change (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)).IsLE (-1)
    rw [DerivedCategory.isLE_Q_obj_iff, CochainComplex.isLE_iff]
    exact fun i _ => hex i
  have h2 : DerivedCategory.TStructure.t.IsGE
      (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)) 0 := by
    change (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u + 1} φ)).IsGE 0
    rw [DerivedCategory.isGE_Q_obj_iff, CochainComplex.isGE_iff]
    exact fun i _ => hex i
  exact DerivedCategory.TStructure.t.isZero _ (-1) 0

/-- The vanishing of a descended comparison may be checked after replacing the
morphism between the sources by an equal one, with the 2-cell transported. -/
private theorem descent_val_eq_zero_of_hom_eq
    {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (g g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (hg : g₂ = g)
    (e : g ≫ f ≅ f' ≫ h)
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    (hz : (RelativeDmCotangentDescent hX hX' hS hS' f f' g₂ h
      (Bicategory.whiskerRightIso (eqToIso hg) f ≪≫ e) A A').val = 0) :
    (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val = 0 := by
  subst hg
  have he : Bicategory.whiskerRightIso (eqToIso (rfl : g₂ = g₂)) f ≪≫ e = e := by
    apply Iso.ext
    simp
  rw [he] at hz
  exact hz

/-- Let `i : X → Y` have a retraction `pr`, and let `ι : V → X` be an isomorphism
whose relative cotangent object is zero. Then the comparison of relative cotangent
complexes for the square with identity on `X`, from `f` to `i` over `q ∘ pr`, is zero. -/
private theorem descent_val_eq_zero_of_isZero_cotangentObject
    {X S V Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hV : IsDeligneMumford V)
    (hS : IsAlgebraicStack S) (hXa : IsAlgebraicStack X) (hY : IsAlgebraicStack Y)
    (κ : X.toSchPseudofunctor ⟶ V.toSchPseudofunctor)
    (ι : V.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h1 : κ ≫ ι = 𝟙 X.toSchPseudofunctor) (h2 : ι ≫ κ = 𝟙 V.toSchPseudofunctor)
    (i : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (pr : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h3 : i ≫ pr = 𝟙 X.toSchPseudofunctor)
    (f q : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (e : 𝟙 X.toSchPseudofunctor ≫ f ≅ i ≫ (pr ≫ q))
    (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation ι)
    (D : RelativeDmCotangentPresentation i)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing V.toSchPseudofunctor)))]
    (hzero : IsZero (B.cotangentObject hV hXa)) :
    (RelativeDmCotangentDescent hX hX hS hY f i (𝟙 X.toSchPseudofunctor) (pr ≫ q)
      e A D).val = 0 := by
  refine descent_val_eq_zero_of_hom_eq hX hX hS hY f i (𝟙 _) (κ ≫ ι) (pr ≫ q) h1 e A D ?_
  obtain ⟨e₁, he₁⟩ := exists_whiskerLeftIso_eq κ ι (eqToIso h2.symm) (eqToIso h1)
    ((α_ κ ι f).symm ≪≫ (Bicategory.whiskerRightIso (eqToIso h1) f ≪≫ e) ≪≫
      (α_ i pr q).symm ≪≫ (Bicategory.whiskerRightIso (eqToIso (h1.trans h3.symm)) q).symm ≪≫
      α_ κ ι q)
  have hp := relativeDmCotangent_pasting hX hV hX hS hXa hY
    (f := f) (f' := ι) (f'' := i) ι q κ pr e₁ (eqToIso (h1.trans h3.symm)) A B D
  have hw := hp.2.1
  dsimp only at hw
  have hu : (RelativeDmCotangentDescent hX hV hS hXa f ι ι q e₁ A B).val = 0 :=
    hzero.eq_of_tgt _ _
  have : (dmStackDerivedPullback κ hV hX).PreservesZeroMorphisms := by
    obtain ⟨⟨hc, ht⟩, _⟩ := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures
      (structureSheafCommRing V.toSchPseudofunctor) (structureSheafCommRing X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism κ hV hX)
    rw [dmStackDerivedPullback_eq]
    let : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback
        (structureSheafCommRing V.toSchPseudofunctor)
        (structureSheafCommRing X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism κ hV hX)).CommShift ℤ := hc
    have : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback
        (structureSheafCommRing V.toSchPseudofunctor)
        (structureSheafCommRing X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism κ hV hX)).IsTriangulated := ht
    infer_instance
  rw [hu, Functor.map_zero, zero_comp, comp_zero] at hw
  have hcell : (α_ κ ι f).trans
      ((Bicategory.whiskerLeftIso κ e₁).trans
        ((α_ κ ι q).symm.trans
          ((Bicategory.whiskerRightIso (eqToIso (h1.trans h3.symm)) q).trans (α_ i pr q)))) =
      Bicategory.whiskerRightIso (eqToIso h1) f ≪≫ e := by
    rw [he₁]
    apply Iso.ext
    simp
  exact (congrArg (fun c => (RelativeDmCotangentDescent hX hX hS hY f i (κ ≫ ι) (pr ≫ q)
    c A D).val) hcell.symm).trans hw

/-- Let `pr` be a retraction of `i : T → T'`. For every 2-commutative square with
the identity on `T`, the structure maps `f : T → S` and `i`, and the base map
`q ∘ pr`, the descended comparison of relative cotangent complexes is zero. -/
@[blueprint "relative_cotangent_descent_retraction_zero"]
theorem relativeDmCotangentDescent_retraction_val_eq_zero
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S) {T T' : Scheme.{u}}
    (i : T ⟶ T') (pr : T' ⟶ T) (hpr : i ≫ pr = 𝟙 T)
    (f q : Rep T ⟶ S.toSchPseudofunctor)
    (e : 𝟙 (Rep T) ≫ f ≅ schemeStackMap i ≫ (schemeStackMap pr ≫ q))
    (A : RelativeDmCotangentPresentation (X := schemeStack T) (S := S) f)
    (D : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))] :
    (RelativeDmCotangentDescent (X := schemeStack T) (S := S) (X' := schemeStack T)
      (S' := schemeStack T') (SchemeDM T) (SchemeDM T) hS (SchemeDM T').isAlgebraicStack
      f (schemeStackMap i) (𝟙 (Rep T)) (schemeStackMap pr ≫ q) e A D).val = 0 := by
  let V : Scheme.{u} := (⊤ : T.Opens).toScheme
  let ι : V ⟶ T := (⊤ : T.Opens).ι
  let κ : T ⟶ V := T.topIso.inv
  have hid : ∀ Z : Scheme.{u}, (schemeStackMap (𝟙 Z) : Rep Z ⟶ Rep Z) = 𝟙 (Rep Z) := fun Z =>
    strongTrans_eq_of_pt (P := yoneda.obj Z) (fun _ _ => rfl)
  have h1 : (schemeStackMap κ : Rep T ⟶ Rep V) ≫ (schemeStackMap ι : Rep V ⟶ Rep T) =
      𝟙 (Rep T) := by
    refine (schemeStackMap_comp_eq κ ι).symm.trans ?_
    rw [show κ ≫ ι = 𝟙 T from T.topIso.inv_hom_id]
    exact hid T
  have h2 : (schemeStackMap ι : Rep V ⟶ Rep T) ≫ (schemeStackMap κ : Rep T ⟶ Rep V) =
      𝟙 (Rep V) := by
    refine (schemeStackMap_comp_eq ι κ).symm.trans ?_
    rw [show ι ≫ κ = 𝟙 V from T.topIso.hom_inv_id]
    exact hid V
  have h3 : (schemeStackMap i : Rep T ⟶ Rep T') ≫ (schemeStackMap pr : Rep T' ⟶ Rep T) =
      𝟙 (Rep T) := by
    refine (schemeStackMap_comp_eq i pr).symm.trans ?_
    rw [hpr]
    exact hid T
  have hTa : IsAlgebraicStack (schemeStack T) := (SchemeDM T).isAlgebraicStack
  let B : RelativeDmCotangentPresentation (X := schemeStack V) (S := schemeStack T)
      (schemeStackMap ι) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas (SchemeDM V) hTa hTa.nonempty_smoothAtlas.some
  have hzero : IsZero (B.cotangentObject (SchemeDM V) hTa) := by
    refine IsZero.of_iso ?_ (schemeCotangentPresentationIso ι B).symm
    exact isZero_dmEtaleCotangentComplex_of_isIso_structureMap (schemeStackMap ι)
      (SchemeDM V) (SchemeDM T)
      (OpenCoverDetectsIso.isIso_openInducedEtaleRingedToposMorphism_structureMap
        (⊤ : T.Opens) (SchemeDM T) (SchemeDM V))
  exact descent_val_eq_zero_of_isZero_cotangentObject (X := schemeStack T) (S := S)
    (V := schemeStack V) (Y := schemeStack T') (SchemeDM T) (SchemeDM V) hS hTa
    (SchemeDM T').isAlgebraicStack (schemeStackMap κ) (schemeStackMap ι) h1 h2
    (schemeStackMap i) (schemeStackMap pr) h3 f q e A B D hzero

end HodgeAtoms.Stack
