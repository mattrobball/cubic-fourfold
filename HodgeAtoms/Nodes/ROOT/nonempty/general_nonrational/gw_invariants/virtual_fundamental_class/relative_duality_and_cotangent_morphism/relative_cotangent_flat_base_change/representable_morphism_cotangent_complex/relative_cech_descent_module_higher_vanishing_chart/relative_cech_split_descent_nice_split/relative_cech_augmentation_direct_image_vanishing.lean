module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.ringed_topos_direct_image_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.ext_locally_zero_of_split_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.big_sheaf_of_face_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.etale_covering_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_cohomological_bound_homology

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Sheaf Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.Cohomology.SheafOfSets
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

local notation "SmallRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
set_option quotPrecheck false in
local notation "CechDiagram" X:arg hS:arg f:arg hf:arg a:arg =>
  strictifyRepresentedDiagram
    (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)
set_option quotPrecheck false in
local notation "TotalRing" X:arg hS:arg f:arg hf:arg a:arg =>
  SimplicialSpaceEtaleSite.structureSheaf (CechDiagram X hS f hf a)

/-- An étale covering family of the space of an étale chart of a stack generates a covering sieve
of the chart, whose members factor through members of the family. -/
private theorem exists_coveringSieve_of_etaleSpaceCoverings {X : StackInGroupoids.{u}}
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (R : Presieve W.V)
    (hR : R ∈ etaleSpaceCoverings.{u} W.V) :
    ∃ T ∈ etaleTopology X.toSchPseudofunctor W,
      ∀ ⦃Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor⦄ (k : Z ⟶ W), T k →
        ∃ (V' : AlgSpace.{u}) (t : V' ⟶ W.V) (_ : R t) (h : Z.V ⟶ V'), h ≫ t = k.φ := by
  obtain ⟨hR₁, hR₂⟩ := (mem_etaleSpaceCoverings_iff R).1 hR
  let T : Sieve W :=
    { arrows := fun Z k => ∃ (V' : AlgSpace.{u}) (t : V' ⟶ W.V) (_ : R t) (h : Z.V ⟶ V'),
        h ≫ t = k.φ
      downward_closed := by
        rintro Y Z k ⟨V', t, ht, h, hk⟩ j
        exact ⟨V', t, ht, j.φ ≫ h, (Category.assoc _ _ _).trans (congrArg (j.φ ≫ ·) hk)⟩ }
  refine ⟨T, etaleTopology_sieve_mem_of_pointSurj (fun Z k _ => ?_) (fun x => ?_), fun Z k hk => hk⟩
  · exact isEtaleSpaceHom_of_stackMaps_repEtale k.φ _ _ k.iso Z.isEtale W.isEtale
  · obtain ⟨V', t, ht, y, hy⟩ := hR₂ x
    let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨V', (CategoryTheory.Pseudofunctor.ofPresheafMap t.hom ≫
          (W.v : (ofAlgSpace W.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
            (ofAlgSpace V').toSchPseudofunctor ⟶ X.toSchPseudofunctor),
        compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 (hR₁ t ht)) W.isEtale⟩
    let k : Z ⟶ W := (⟨t, Iso.refl _⟩ : EtaleSiteHom Z W)
    exact ⟨Z, k, ⟨V', t, ht, 𝟙 _, Category.id_comp _⟩, y, hy⟩

/-- Positive-degree classes with values in the pullback of a module along the relative Čech
augmentation, over the inverse image of the sheaf represented by an étale chart, die after a
covering of the chart. -/
private theorem augmentation_ext_locally_zero
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    [HasExt.{u + 2} (Sheaf (SimplicialSpaceEtaleSite.topology (CechDiagram X hS f hf a))
      AddCommGrpCat.{u + 1})]
    (M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (n : ℕ)
    (ξ : Ext.{u + 2} (freeAbelianSheafOn (SimplicialSpaceEtaleSite.topology (CechDiagram X hS f hf a))
        ((inverseImageRepresentable (relativeCotangentAugmentation hS f hf a hX)).obj W))
      ((SheafOfModules.toSheaf (ringCatSheaf (TotalRing X hS f hf a))).obj
        ((modulePullback (SmallRing X) (TotalRing X hS f hf a)
          (relativeCotangentAugmentation hS f hf a hX)).obj M)) (n + 1)) :
    ∃ T ∈ etaleTopology X.toSchPseudofunctor W,
      ∀ ⦃W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor⦄ (g : W' ⟶ W), T g →
        (Ext.mk₀ (freeAbelianSheafOnMap
          (SimplicialSpaceEtaleSite.topology (CechDiagram X hS f hf a))
          ((inverseImageRepresentable (relativeCotangentAugmentation hS f hf a hX)).map g))).comp ξ
            (zero_add _) = 0 := by
  let L := inverseImageRepresentable (relativeCotangentAugmentation hS f hf a hX)
  let e : ∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      (L.obj V).obj ≅ relativeCechEtalePullbackRepresentable hS f hf a V :=
    (relativeCotangentAugmentationData hS f hf a hX).liftIdentification
  have he : ∀ {V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (k : V ⟶ V')
      (C : SimplicialSpaceEtaleSite (CechDiagram X hS f hf a))
      (l : relativeCechEtaleLift hS f hf a C V),
      (e V').hom.app (op C) ((L.map k).hom.app (op C) ((e V).inv.app (op C) l)) =
        relativeCechEtaleLiftPostcompose hS f hf a hX k l := fun k C l =>
    (relativeCotangentAugmentationData hS f hf a hX).postcompose k C l
  -- restriction of classes along composites
  have hcomp : ∀ {W₁ W₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (k : W₂ ⟶ W₁)
      (j : W₁ ⟶ W), (Ext.mk₀ (freeAbelianSheafOnMap _ (L.map (k ≫ j)))).comp ξ (zero_add _) =
        (Ext.mk₀ (freeAbelianSheafOnMap _ (L.map k))).comp
          ((Ext.mk₀ (freeAbelianSheafOnMap _ (L.map j))).comp ξ (zero_add _)) (zero_add _) := by
    intro W₁ W₂ k j
    have h : freeAbelianSheafOnMap _ (L.map (k ≫ j)) =
        freeAbelianSheafOnMap _ (L.map k) ≫ freeAbelianSheafOnMap _ (L.map j) :=
      (congrArg (freeAbelianSheafOnMap (SimplicialSpaceEtaleSite.topology (CechDiagram X hS f hf a)))
        (L.map_comp k j)).trans (Functor.map_comp _ (L.map k).hom (L.map j).hom)
    rw [h, ← Ext.mk₀_comp_mk₀]
    exact Ext.comp_assoc _ _ _ _ _ (by lia)
  obtain ⟨K', θ, hθ, hK'⟩ := exists_bigSheaf_of_simplicialFaceCartesian
    ((modulePullback (SmallRing X) (TotalRing X hS f hf a)
      (relativeCotangentAugmentation hS f hf a hX)).obj M)
    (fun φ => relativeCechAugmentationPullbackFaceCartesian hS f hf a hX M φ)
  obtain ⟨T, hT, hsplit⟩ := relativeCechSplitLifts_vertices hS f hf a hX W
  have key : ∀ ⦃W₁ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor⦄ ⦃j : W₁ ⟶ W⦄, T j →
      ∃ T₁ ∈ etaleTopology X.toSchPseudofunctor W₁,
        ∀ ⦃W₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor⦄ (k : W₂ ⟶ W₁), T₁ k →
          (Ext.mk₀ (freeAbelianSheafOnMap _ (L.map (k ≫ j)))).comp ξ (zero_add _) = 0 := by
    intro W₁ j hj
    obtain ⟨U, E, p, d₀, d₁, σ, hU, hE, hfac, hedge, hpb, hσ, h₀, h₁⟩ := hsplit j hj
    obtain ⟨R, hR, H⟩ := exists_covering_ext_eq_zero_of_split_chart hS f hf a hX _ K' θ hK' W₁ U E
      p d₀ d₁ σ hU hE hfac hedge hpb hσ h₀ h₁ (L.obj W₁) (e W₁) n
      ((Ext.mk₀ (freeAbelianSheafOnMap _ (L.map j))).comp ξ (zero_add _))
    obtain ⟨T₁, hT₁, hfac₁⟩ := exists_coveringSieve_of_etaleSpaceCoverings W₁ R hR
    refine ⟨T₁, hT₁, fun W₂ k hk => ?_⟩
    obtain ⟨V', t, ht, h, hkt⟩ := hfac₁ k hk
    exact (hcomp k j).trans (H t ht W₂ k h hkt (L.obj W₂) (e W₂) (L.map k) (he k))
  choose T₁ hT₁ hzero using key
  refine ⟨Sieve.bind T.arrows T₁, GrothendieckTopology.bind_covering _ hT fun _ _ hj => hT₁ hj, ?_⟩
  rintro W₂ g ⟨W₁, k, j, hj, hk, rfl⟩
  exact hzero hj k hk

/-- Cohomological descent along the relative Čech augmentation in positive degrees: the total
direct image of the pullback of a module on the small étale site of `X`, placed in degree zero, has
no cohomology in positive degrees. -/
theorem relativeCechAugmentation_directImage_homology_isZero
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a)))]
    (M : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X)))
    (q : ℤ) (hq : 0 < q) :
    let ε := relativeCotangentAugmentation hS f hf a hX
    letI := _root_.Child1 ε
    IsZero
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing X))) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage ε).obj
          ((DerivedCategory.singleFunctor
            (SheafOfModules.{u + 1} (ringCatSheaf (TotalRing X hS f hf a))) 0).obj
            ((modulePullback (SmallRing X) (TotalRing X hS f hf a) ε).obj M)))) := by
  intro ε
  let _ := _root_.Child1 ε
  let _ : HasExt.{u + 2} (Sheaf (SimplicialSpaceEtaleSite.topology (CechDiagram X hS f hf a))
      AddCommGrpCat.{u + 1}) := HasExt.standard _
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, q = ((n + 1 : ℕ) : ℤ) := ⟨(q - 1).toNat, by lia⟩
  obtain ⟨i⟩ := homologyUnboundedTotalDirectImageSingle ε
    ((modulePullback (SmallRing X) (TotalRing X hS f hf a) ε).obj M) (n + 1)
  exact IsZero.of_iso (isZero_rightDerived_moduleDirectImage_of_ext_locally_zero ε _
    (fun W m ξ => augmentation_ext_locally_zero hS f hf a hX M W m ξ) n) i

end HodgeAtoms.Stack
