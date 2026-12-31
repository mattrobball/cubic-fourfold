module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.structure_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.normalization_short_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.normalization_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.derived
public import HodgeAtoms.Nodes.Concepts.FiniteLocallyFreeProjectionFormula
import HodgeAtoms.Nodes.Concepts.FiniteLocallyFreeProjectionFormula.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRefinement.native_etale_structure_sheaf_pullback_universe
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.projection_formula_of_exact_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import StacksFrontier.Algebra.Homology.DerivedCategory.TriangulatedFunctorShortExactHomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.right_derived_functor_universal_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import StacksFrontier.AlgebraicGeometry.DeRham.Gysin.GysinTargetExcisionComp
public import Mathlib.CategoryTheory.Adjunction.Unique

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf CategoryTheory.Pretriangulated
open AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
/-- The functions of the source of `f` as a module on the target, and the map to them. -/
local notation "fun(" f "," hS "," hX ")" =>
  (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj (𝟙_ (SheafOfModules.{1}
    (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _)))))
local notation "res(" f "," hS "," hX ")" =>
  Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism f hS hX)
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
/-- Derived pullback along `f` is left adjoint to the derived direct image. -/
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

section UnitMapSection

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- The transpose of the lax monoidal unit of module direct image is the oplax unit
map of module pullback. -/
theorem modulePullback_map_epsilon_counit (φ : Sheaf.RingedToposMorphism R S) :
    (Sheaf.modulePullback R S φ).map
        (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon φ) ≫
        (Sheaf.modulePullbackDirectImageAdjunction R S φ).counit.app
          (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) =
      HodgeAtoms.modulePullbackUnitMap R S φ := by
  set P := Sheaf.modulePullback R S φ with hP
  set adjU := Sheaf.modulePullbackDirectImageAdjunction R S φ with hadjU
  have h := HodgeAtoms.modulePullbackMonoidal_homEquiv_η R S
    φ
    (e := 𝟙 (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))))
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp] at h
  have hε : HodgeAtoms.moduleDirectImageUnitMap R S φ =
        CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon φ := by
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro U
      apply CategoryTheory.ConcreteCategory.hom_ext
      intro s
      exact HodgeAtoms.moduleDirectImageUnitMap_val_app R S φ U s
  rw [hε] at h
  calc P.map (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon
          φ) ≫
        adjU.counit.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))
      = (adjU.homEquiv _ _).symm
          (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon
            φ) :=
        (Adjunction.homEquiv_symm_apply adjU _ _ _).symm
    _ = HodgeAtoms.modulePullbackUnitMap R S
          φ := by
        rw [← h]
        exact (adjU.homEquiv _ _).symm_apply_apply _

end UnitMapSection

/-- The final monoidal computation in KEYL: the unitor, lax unit and counit composite
transposes to the identity, given the unit-map identifications. -/
theorem modulePullback_inn_final {X X' : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    [(Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
      (inducedEtaleRingedToposMorphism g hX hX')).Monoidal]
    [(Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
      (inducedEtaleRingedToposMorphism g hX hX')).Additive]
    (N : SheafOfModules.{1} (Oet[X]))
    (hunit : (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
          (inducedEtaleRingedToposMorphism g hX hX')).map
          (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon
            (inducedEtaleRingedToposMorphism g hX hX')) ≫
        (Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X'])
          (inducedEtaleRingedToposMorphism g hX hX')).counit.app
          (𝟙_ (SheafOfModules.{1} (Oet[X']))) =
      HodgeAtoms.modulePullbackUnitMap (RingEt[X]) (RingEt[X'])
        (inducedEtaleRingedToposMorphism g hX hX'))
    (hη : Functor.OplaxMonoidal.η (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
        (inducedEtaleRingedToposMorphism g hX hX')) =
      HodgeAtoms.modulePullbackUnitMap (RingEt[X]) (RingEt[X'])
        (inducedEtaleRingedToposMorphism g hX hX')) :
    (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
        (inducedEtaleRingedToposMorphism g hX hX')).map ((λ_ N).inv) ≫
      (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
          (inducedEtaleRingedToposMorphism g hX hX')).map
          ((MonoidalCategory.tensorRight N).map
            (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon
              (inducedEtaleRingedToposMorphism g hX hX'))) ≫
        (Functor.Monoidal.μIso (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
            (inducedEtaleRingedToposMorphism g hX hX'))
          ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj
            (𝟙_ (SheafOfModules.{1} (Oet[X'])))) N).inv ≫
        ((Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X'])
            (inducedEtaleRingedToposMorphism g hX hX')).counit.app
          (𝟙_ (SheafOfModules.{1} (Oet[X']))) ⊗ₘ
          𝟙 ((Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
            (inducedEtaleRingedToposMorphism g hX hX')).obj N)) ≫
        (λ_ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
          (inducedEtaleRingedToposMorphism g hX hX')).obj N)).hom = 𝟙 _ := by
  have htmap : ∀ {A B : SheafOfModules.{1} (Oet[X])} (f : A ⟶ B),
        (MonoidalCategory.tensorRight N).map f = f ⊗ₘ 𝟙 N := by
    intro A B f
    simp [MonoidalCategory.tensorRight]
  have hε : (Functor.LaxMonoidal.ε (Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')) ≫ (Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).map (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism g hX hX'))) ≫
        (Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).counit.app (𝟙_ (SheafOfModules.{1} (Oet[X']))) = 𝟙 _ := by
    rw [Category.assoc, hunit, ← hη]
    exact CategoryTheory.Functor.Monoidal.ε_η _
  calc (Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).map ((λ_ N).inv) ≫ (Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).map ((MonoidalCategory.tensorRight N).map (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism g hX hX'))) ≫
        (Functor.Monoidal.μIso (Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')) ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj (𝟙_ (SheafOfModules.{1} (Oet[X'])))) N).inv ≫
        ((Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).counit.app (𝟙_ (SheafOfModules.{1} (Oet[X']))) ⊗ₘ 𝟙 ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N)) ≫ (λ_ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N)).hom
      = (λ_ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N)).inv ≫ Functor.LaxMonoidal.ε (Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')) ▷ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N) ≫
          Functor.LaxMonoidal.μ (Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')) (𝟙_ (SheafOfModules.{1} (Oet[X]))) N ≫ (Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).map ((CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism g hX hX')) ⊗ₘ 𝟙 N) ≫
          (Functor.Monoidal.μIso (Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')) ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj (𝟙_ (SheafOfModules.{1} (Oet[X'])))) N).inv ≫
          ((Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).counit.app (𝟙_ (SheafOfModules.{1} (Oet[X']))) ⊗ₘ 𝟙 ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N)) ≫ (λ_ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N)).hom := by
        rw [Functor.Monoidal.map_leftUnitor_inv, htmap]
        simp only [Category.assoc]
    _ = (λ_ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N)).inv ≫ Functor.LaxMonoidal.ε (Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')) ▷ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N) ≫
          ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).map (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism g hX hX')) ⊗ₘ 𝟙 ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N)) ≫
          Functor.LaxMonoidal.μ (Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')) ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj (𝟙_ (SheafOfModules.{1} (Oet[X'])))) N ≫
          (Functor.Monoidal.μIso (Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')) ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj (𝟙_ (SheafOfModules.{1} (Oet[X'])))) N).inv ≫
          ((Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).counit.app (𝟙_ (SheafOfModules.{1} (Oet[X']))) ⊗ₘ 𝟙 ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N)) ≫ (λ_ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N)).hom := by
        simp only [Category.assoc, ← Functor.LaxMonoidal.μ_natural_assoc]
        simp
    _ = (λ_ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N)).inv ≫ Functor.LaxMonoidal.ε (Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')) ▷ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N) ≫
          ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).map (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism g hX hX')) ⊗ₘ 𝟙 ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N)) ≫
          ((Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).counit.app (𝟙_ (SheafOfModules.{1} (Oet[X']))) ⊗ₘ 𝟙 ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N)) ≫ (λ_ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N)).hom := by
        simp only [Category.assoc, ← Functor.Monoidal.μIso_hom, Iso.hom_inv_id_assoc,
          Category.comp_id]
    _ = 𝟙 ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N) := by
        have hfin : Functor.LaxMonoidal.ε (Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')) ▷ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N) ≫ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).map (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon (inducedEtaleRingedToposMorphism g hX hX')) ⊗ₘ 𝟙 ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N)) ≫ ((Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).counit.app (𝟙_ (SheafOfModules.{1} (Oet[X']))) ⊗ₘ 𝟙 ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N)) = 𝟙 _ := by
          rw [← Category.assoc, MonoidalCategory.whiskerRight_comp_tensorHom,
            MonoidalCategory.tensorHom_comp_tensorHom, hε, Category.comp_id,
            MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight]
        have hfin2 := congrArg (· ≫ (λ_ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX')).obj N)).hom) hfin
        simp only [Category.assoc] at hfin2
        simp only [hfin2, Category.id_comp, Iso.inv_hom_id]


universe u1 u2 v1 v2

/-- The transpose of the inverse projection isomorphism at the unit, over abstract monoidal
categories: the composite defining it transposes to the monoidal comparison and counit. -/
theorem tensorRightProjectionIso_transpose_unit {C : Type u1} {D : Type u2} [Category.{v1} C]
    [Category.{v2} D] [MonoidalCategory C] [MonoidalCategory D] (L : C ⥤ D) [L.Monoidal]
    (R : D ⥤ C) (adj : L ⊣ R) (N N' : C) [ExactPairing N' N] :
    (Functor.Monoidal.μIso L (R.obj (𝟙_ D)) N).inv ≫
        (adj.counit.app (𝟙_ D) ⊗ₘ 𝟙 (L.obj N)) =
      L.map ((Stacks.CategoryTheory.Adjunction.tensorRightProjectionIso adj N N').inv.app (𝟙_ D)) ≫
        adj.counit.app (𝟙_ D ⊗ L.obj N) := by
  letI : ExactPairing (L.obj N') (L.obj N) := Stacks.CategoryTheory.ExactPairing.map L N' N
  have hg : (Stacks.CategoryTheory.Adjunction.tensorRightProjectionIso adj N N').inv.app (𝟙_ D) =
      adj.homEquiv (R.obj (𝟙_ D) ⊗ N) ((𝟙_ D) ⊗ L.obj N)
        ((tensorRightAdjunction (L.obj N') (L.obj N)).homEquiv
          (L.obj (R.obj (𝟙_ D) ⊗ N)) (𝟙_ D)
          ((((tensorRightAdjunction N' N).comp adj).ofNatIsoLeft
            (Stacks.CategoryTheory.Adjunction.tensorRightCompIso L N')).counit.app (𝟙_ D) :
            (tensorRight (L.obj N')).obj (L.obj (R.obj (𝟙_ D) ⊗ N)) ⟶ (𝟙_ D))) := by
    simp only [Stacks.CategoryTheory.Adjunction.tensorRightProjectionIso,
      CategoryTheory.Adjunction.rightAdjointUniq_inv_app,
      Stacks.Duality.rightAdjointUniq_hom_app_eq,
      CategoryTheory.Adjunction.comp_homEquiv, Equiv.trans_apply]
    rfl
  rw [hg, ← Adjunction.homEquiv_symm_apply adj (R.obj (𝟙_ D) ⊗ N) (𝟙_ D ⊗ L.obj N),
    Equiv.symm_apply_apply, Stacks.CategoryTheory.tensorRightAdjunction_homEquiv]
  apply (tensorRightHomEquiv (L.obj (R.obj (𝟙_ D) ⊗ N)) (L.obj N') (L.obj N) (𝟙_ D)).symm.injective
  have hpre : (ρ_ (R.obj (𝟙_ D) ⊗ N)).inv ≫ (α_ (R.obj (𝟙_ D)) N (𝟙_ C)).hom ≫
        R.obj (𝟙_ D) ◁ N ◁ η_ N' N ≫ (α_ (R.obj (𝟙_ D)) N (N' ⊗ N)).inv ≫
        (α_ (R.obj (𝟙_ D) ⊗ N) N' N).inv ≫ ((α_ (R.obj (𝟙_ D)) N N').hom ▷ N) ≫
        (α_ (R.obj (𝟙_ D)) (N ⊗ N') N).hom ≫ R.obj (𝟙_ D) ◁ ε_ N' N ▷ N ≫
        (α_ (R.obj (𝟙_ D)) (𝟙_ C) N).inv ≫ ((ρ_ (R.obj (𝟙_ D))).hom ▷ N) = 𝟙 _ := by
    calc (ρ_ (R.obj (𝟙_ D) ⊗ N)).inv ≫ (α_ (R.obj (𝟙_ D)) N (𝟙_ C)).hom ≫
          R.obj (𝟙_ D) ◁ N ◁ η_ N' N ≫ (α_ (R.obj (𝟙_ D)) N (N' ⊗ N)).inv ≫
          (α_ (R.obj (𝟙_ D) ⊗ N) N' N).inv ≫ ((α_ (R.obj (𝟙_ D)) N N').hom ▷ N) ≫
          (α_ (R.obj (𝟙_ D)) (N ⊗ N') N).hom ≫ R.obj (𝟙_ D) ◁ ε_ N' N ▷ N ≫
          (α_ (R.obj (𝟙_ D)) (𝟙_ C) N).inv ≫ ((ρ_ (R.obj (𝟙_ D))).hom ▷ N)
        = (ρ_ (R.obj (𝟙_ D) ⊗ N)).inv ≫ (α_ (R.obj (𝟙_ D)) N (𝟙_ C)).hom ≫
          R.obj (𝟙_ D) ◁ (N ◁ η_ N' N ≫ (α_ N N' N).inv ≫ ε_ N' N ▷ N) ≫
          (α_ (R.obj (𝟙_ D)) (𝟙_ C) N).inv ≫ ((ρ_ (R.obj (𝟙_ D))).hom ▷ N) := by monoidal
      _ = (ρ_ (R.obj (𝟙_ D) ⊗ N)).inv ≫ (α_ (R.obj (𝟙_ D)) N (𝟙_ C)).hom ≫
          R.obj (𝟙_ D) ◁ ((ρ_ N).hom ≫ (λ_ N).inv) ≫
          (α_ (R.obj (𝟙_ D)) (𝟙_ C) N).inv ≫ ((ρ_ (R.obj (𝟙_ D))).hom ▷ N) := by
          rw [CategoryTheory.ExactPairing.coevaluation_evaluation]
      _ = 𝟙 _ := by monoidal
  have hpre : (ρ_ (R.obj (𝟙_ D) ⊗ N)).inv ≫ (α_ (R.obj (𝟙_ D)) N (𝟙_ C)).hom ≫
        R.obj (𝟙_ D) ◁ N ◁ η_ N' N ≫ (α_ (R.obj (𝟙_ D)) N (N' ⊗ N)).inv ≫
        (α_ (R.obj (𝟙_ D) ⊗ N) N' N).inv ≫ ((α_ (R.obj (𝟙_ D)) N N').hom ▷ N) ≫
        (α_ (R.obj (𝟙_ D)) (N ⊗ N') N).hom ≫ R.obj (𝟙_ D) ◁ ε_ N' N ▷ N ≫
        (α_ (R.obj (𝟙_ D)) (𝟙_ C) N).inv ≫ ((ρ_ (R.obj (𝟙_ D))).hom ▷ N) = 𝟙 _ := by
    calc (ρ_ (R.obj (𝟙_ D) ⊗ N)).inv ≫ (α_ (R.obj (𝟙_ D)) N (𝟙_ C)).hom ≫
          R.obj (𝟙_ D) ◁ N ◁ η_ N' N ≫ (α_ (R.obj (𝟙_ D)) N (N' ⊗ N)).inv ≫
          (α_ (R.obj (𝟙_ D) ⊗ N) N' N).inv ≫ ((α_ (R.obj (𝟙_ D)) N N').hom ▷ N) ≫
          (α_ (R.obj (𝟙_ D)) (N ⊗ N') N).hom ≫ R.obj (𝟙_ D) ◁ ε_ N' N ▷ N ≫
          (α_ (R.obj (𝟙_ D)) (𝟙_ C) N).inv ≫ ((ρ_ (R.obj (𝟙_ D))).hom ▷ N)
        = (ρ_ (R.obj (𝟙_ D) ⊗ N)).inv ≫ (α_ (R.obj (𝟙_ D)) N (𝟙_ C)).hom ≫
          R.obj (𝟙_ D) ◁ (N ◁ η_ N' N ≫ (α_ N N' N).inv ≫ ε_ N' N ▷ N) ≫
          (α_ (R.obj (𝟙_ D)) (𝟙_ C) N).inv ≫ ((ρ_ (R.obj (𝟙_ D))).hom ▷ N) := by monoidal
      _ = (ρ_ (R.obj (𝟙_ D) ⊗ N)).inv ≫ (α_ (R.obj (𝟙_ D)) N (𝟙_ C)).hom ≫
          R.obj (𝟙_ D) ◁ ((ρ_ N).hom ≫ (λ_ N).inv) ≫
          (α_ (R.obj (𝟙_ D)) (𝟙_ C) N).inv ≫ ((ρ_ (R.obj (𝟙_ D))).hom ▷ N) := by
          rw [CategoryTheory.ExactPairing.coevaluation_evaluation]
      _ = 𝟙 _ := by monoidal
  simp only [tensorRightHomEquiv, Equiv.coe_fn_symm_mk,
    Equiv.coe_fn_mk]
  simp [CategoryTheory.Adjunction.ofNatIsoLeft_counit,
    CategoryTheory.Adjunction.comp_counit_app,
    Stacks.CategoryTheory.tensorRightAdjunction_counit_app,
    Stacks.CategoryTheory.Adjunction.tensorRightCompIso,
    Stacks.CategoryTheory.ExactPairing.map_evaluation,
    Stacks.CategoryTheory.ExactPairing.map_coevaluation]
  simp only [← CategoryTheory.Category.assoc,
    ← CategoryTheory.MonoidalCategory.comp_whiskerRight,
    ← CategoryTheory.Functor.map_comp]
  simp only [CategoryTheory.Category.assoc, hpre, CategoryTheory.Functor.map_id,
    CategoryTheory.Category.id_comp]



/-- The transpose computation for the inner morphism, over abstract monoidal categories. -/
theorem mapInnCounit_transpose_abstract {C : Type u1} {D : Type u2} [Category.{v1} C]
    [Category.{v2} D] [MonoidalCategory C] [MonoidalCategory D] (L : C ⥤ D) [L.Monoidal]
    (R : D ⥤ C) (adj : L ⊣ R) (N N' : C) [ExactPairing N' N] (ε₀ : 𝟙_ C ⟶ R.obj (𝟙_ D)) :
    L.map ((λ_ N).inv ≫ (MonoidalCategory.tensorRight N).map ε₀ ≫
        (Stacks.CategoryTheory.Adjunction.tensorRightProjectionIso adj N N').inv.app (𝟙_ D) ≫
          R.map ((λ_ (L.obj N)).hom)) ≫ adj.counit.app (L.obj N) =
      L.map ((λ_ N).inv) ≫ L.map ((MonoidalCategory.tensorRight N).map ε₀) ≫
        (Functor.Monoidal.μIso L (R.obj (𝟙_ D)) N).inv ≫
          (adj.counit.app (𝟙_ D) ⊗ₘ 𝟙 (L.obj N)) ≫ (λ_ (L.obj N)).hom := by
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [CategoryTheory.Adjunction.counit_naturality adj ((λ_ (L.obj N)).hom),
    ← Category.assoc (L.map ((Stacks.CategoryTheory.Adjunction.tensorRightProjectionIso adj N N').inv.app (𝟙_ D)))
      (adj.counit.app (𝟙_ D ⊗ L.obj N)) ((λ_ (L.obj N)).hom),
    ← tensorRightProjectionIso_transpose_unit L R adj N N']
  simp only [Category.assoc]

/-- KEYL: the inner morphism built from the lax unit, the projection formula and the
unitor transposes under module pullback to the identity. -/
theorem modulePullback_map_inn_counit_transpose {X X' : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    [hPmon : (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
      (inducedEtaleRingedToposMorphism g hX hX')).Monoidal]
    [hPadd : (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
      (inducedEtaleRingedToposMorphism g hX hX')).Additive]
    (N N' : SheafOfModules.{1} (Oet[X])) [ExactPairing N' N] :
    (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
        (inducedEtaleRingedToposMorphism g hX hX')).map
        ((λ_ N).inv ≫ (MonoidalCategory.tensorRight N).map
            (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon
              (inducedEtaleRingedToposMorphism g hX hX')) ≫
          (Stacks.CategoryTheory.Adjunction.tensorRightProjectionIso
            (Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X'])
              (inducedEtaleRingedToposMorphism g hX hX')) N N').inv.app
            (𝟙_ (SheafOfModules.{1} (Oet[X']))) ≫
          (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map
            ((λ_ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
              (inducedEtaleRingedToposMorphism g hX hX')).obj N)).hom)) ≫
      (Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X'])
        (inducedEtaleRingedToposMorphism g hX hX')).counit.app
        ((Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
          (inducedEtaleRingedToposMorphism g hX hX')).obj N) =
      (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
          (inducedEtaleRingedToposMorphism g hX hX')).map ((λ_ N).inv) ≫
        (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
            (inducedEtaleRingedToposMorphism g hX hX')).map
            ((MonoidalCategory.tensorRight N).map
              (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon
                (inducedEtaleRingedToposMorphism g hX hX'))) ≫
          (Functor.Monoidal.μIso (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
              (inducedEtaleRingedToposMorphism g hX hX'))
            ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj
              (𝟙_ (SheafOfModules.{1} (Oet[X'])))) N).inv ≫
          ((Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X'])
              (inducedEtaleRingedToposMorphism g hX hX')).counit.app
            (𝟙_ (SheafOfModules.{1} (Oet[X']))) ⊗ₘ
            𝟙 ((Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
              (inducedEtaleRingedToposMorphism g hX hX')).obj N)) ≫
          (λ_ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
            (inducedEtaleRingedToposMorphism g hX hX')).obj N)).hom := by
  exact mapInnCounit_transpose_abstract
    (Sheaf.modulePullback (RingEt[X]) (RingEt[X']) (inducedEtaleRingedToposMorphism g hX hX'))
    (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX'))
    (Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X'])
      (inducedEtaleRingedToposMorphism g hX hX')) N N'
    (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon
      (inducedEtaleRingedToposMorphism g hX hX'))


theorem modulePullback_map_inn_counit {X X' : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    [hPmon : (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
      (inducedEtaleRingedToposMorphism g hX hX')).Monoidal]
    [hPadd : (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
      (inducedEtaleRingedToposMorphism g hX hX')).Additive]
    (N N' : SheafOfModules.{1} (Oet[X])) [ExactPairing N' N]
    (hη : Functor.OplaxMonoidal.η (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
        (inducedEtaleRingedToposMorphism g hX hX')) =
      HodgeAtoms.modulePullbackUnitMap (RingEt[X]) (RingEt[X'])
        (inducedEtaleRingedToposMorphism g hX hX')) :
    (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
        (inducedEtaleRingedToposMorphism g hX hX')).map
        ((λ_ N).inv ≫ (MonoidalCategory.tensorRight N).map
            (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon
              (inducedEtaleRingedToposMorphism g hX hX')) ≫
          (Stacks.CategoryTheory.Adjunction.tensorRightProjectionIso
            (Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X'])
              (inducedEtaleRingedToposMorphism g hX hX')) N N').inv.app
            (𝟙_ (SheafOfModules.{1} (Oet[X']))) ≫
          (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map
            ((λ_ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
              (inducedEtaleRingedToposMorphism g hX hX')).obj N)).hom)) ≫
      (Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X'])
        (inducedEtaleRingedToposMorphism g hX hX')).counit.app
        ((Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
          (inducedEtaleRingedToposMorphism g hX hX')).obj N) = 𝟙 _ := by
  have hunit := modulePullback_map_epsilon_counit (inducedEtaleRingedToposMorphism g hX hX')
  calc (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
          (inducedEtaleRingedToposMorphism g hX hX')).map
          ((λ_ N).inv ≫ (MonoidalCategory.tensorRight N).map
              (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon
                (inducedEtaleRingedToposMorphism g hX hX')) ≫
            (Stacks.CategoryTheory.Adjunction.tensorRightProjectionIso
              (Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X'])
                (inducedEtaleRingedToposMorphism g hX hX')) N N').inv.app
              (𝟙_ (SheafOfModules.{1} (Oet[X']))) ≫
            (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).map
              ((λ_ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
                (inducedEtaleRingedToposMorphism g hX hX')).obj N)).hom)) ≫
        (Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X'])
          (inducedEtaleRingedToposMorphism g hX hX')).counit.app
          ((Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
            (inducedEtaleRingedToposMorphism g hX hX')).obj N)
      = (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
            (inducedEtaleRingedToposMorphism g hX hX')).map ((λ_ N).inv) ≫
          (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
              (inducedEtaleRingedToposMorphism g hX hX')).map
              ((MonoidalCategory.tensorRight N).map
                (CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon
                  (inducedEtaleRingedToposMorphism g hX hX'))) ≫
            (Functor.Monoidal.μIso (Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
                (inducedEtaleRingedToposMorphism g hX hX'))
              ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hX')).obj
                (𝟙_ (SheafOfModules.{1} (Oet[X'])))) N).inv ≫
            ((Sheaf.modulePullbackDirectImageAdjunction (RingEt[X]) (RingEt[X'])
                (inducedEtaleRingedToposMorphism g hX hX')).counit.app
              (𝟙_ (SheafOfModules.{1} (Oet[X']))) ⊗ₘ
              𝟙 ((Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
                (inducedEtaleRingedToposMorphism g hX hX')).obj N)) ≫
            (λ_ ((Sheaf.modulePullback (RingEt[X]) (RingEt[X'])
              (inducedEtaleRingedToposMorphism g hX hX')).obj N)).hom :=
        @modulePullback_map_inn_counit_transpose X X' g hX hX' hPmon hPadd N N' _
    _ = 𝟙 _ := @modulePullback_inn_final X X' g hX hX' hPmon hPadd N hunit hη

end HodgeAtoms
