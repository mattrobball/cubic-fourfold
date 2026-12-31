module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison.formula_universe.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.complexes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.derived_pullback_unit_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.ringedToposUnitSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_pushforward_ring_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedPullbackStructureSheafIso_hom
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SealedSheafification
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.EdgeMapBaseChange
import StacksFrontier.AlgebraicGeometry.DeRham.Gysin.GysinTargetExcisionComp
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CategoryTheory.Sheaf MonoidalCategory
open TopologicalSpace TauCeti.AlgebraicGeometry HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms

universe u w

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance]
  nativeZariskiModuleLift_additive nativeZariskiModuleLift_preservesFiniteLimits
  nativeZariskiModuleLift_preservesFiniteColimits
  _root_.AlgebraicGeometry.Scheme.Modules.instHasLeftDerivedFunctorHomologicalComplexIntUpDerivedCategoryCompMapHomologicalComplexPullbackQQuasiIso_hodgeAtoms

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)

/-- The oplax-monoidal unit comparison of `modulePullback R S φ`, typed explicitly with
`SheafOfModules.unit` endpoints to avoid unfolding the sheaf-of-modules monoidal structure on
concrete schemes. -/
def modulePullbackUnitMap
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    (modulePullback R S φ).obj (SheafOfModules.unit (ringCatSheaf R)) ⟶
      SheafOfModules.unit (ringCatSheaf S) := by
  letI := modulePullbackMonoidal R S φ
  exact Functor.OplaxMonoidal.η (modulePullback R S φ)

/-- `modulePullbackUnitMap` agrees with `Functor.OplaxMonoidal.η` for `modulePullbackMonoidal`. -/
theorem modulePullbackUnitMap_eq
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    letI := modulePullbackMonoidal R S φ
    modulePullbackUnitMap R S φ = Functor.OplaxMonoidal.η (modulePullback R S φ) := by
  delta modulePullbackUnitMap
  rfl

/-- Applying `DerivedCategory.singleFunctor _ 0` to `modulePullbackUnitMap` equals applying it to
`Functor.OplaxMonoidal.η (modulePullback R S φ)`. -/
theorem singleFunctor_map_modulePullbackUnitMap_eq
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (φ : RingedToposMorphism R S) :
    letI := modulePullbackMonoidal R S φ
    (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).map
        (modulePullbackUnitMap R S φ) =
      (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S)) 0).map
        (Functor.OplaxMonoidal.η (modulePullback R S φ)) := by
  delta modulePullbackUnitMap
  rfl

/-- The lax-monoidal unit comparison of `moduleDirectImage φ`, typed explicitly between
`SheafOfModules.unit` endpoints to avoid unfolding the sheaf-of-modules monoidal structure on
concrete schemes. -/
def moduleDirectImageUnitMap
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    SheafOfModules.unit (ringCatSheaf R) ⟶
      (moduleDirectImage φ).obj (SheafOfModules.unit (ringCatSheaf S)) :=
  moduleDirectImageLaxMonoidalEpsilon φ

/-- Evaluating `moduleDirectImageUnitMap` on sections agrees with `moduleDirectImageLaxMonoidalEpsilon`. -/
theorem moduleDirectImageUnitMap_val_app
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) (U : Cᵒᵖ)
    (s : (ringCatSheaf R).obj.obj U) :
    (moduleDirectImageUnitMap R S φ).val.app U s =
      (moduleDirectImageLaxMonoidalEpsilon φ).val.app U s := by
  delta moduleDirectImageUnitMap
  rfl

/-- For any ringed-topos morphism and any morphism `e : M ⟶ SheafOfModules.unit (ringCatSheaf R)`,
the adjunction transpose of `(modulePullback R S φ).map e ≫ modulePullbackUnitMap R S φ` is
`e ≫ moduleDirectImageUnitMap R S φ`. -/
theorem modulePullbackMonoidal_homEquiv_η
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    {M : SheafOfModules.{w} (ringCatSheaf R)}
    (e : M ⟶ SheafOfModules.unit (ringCatSheaf R)) :
    (modulePullbackDirectImageAdjunction R S φ).homEquiv M
      (SheafOfModules.unit (ringCatSheaf S))
      ((modulePullback R S φ).map e ≫ modulePullbackUnitMap R S φ) =
    e ≫ moduleDirectImageUnitMap R S φ := by
  let _ := moduleDirectImageLaxMonoidal R S φ
  let _ := modulePullbackMonoidal R S φ
  rw [(modulePullbackDirectImageAdjunction R S φ).homEquiv_naturality_left]
  have hη : modulePullbackUnitMap R S φ =
      ((modulePullbackDirectImageAdjunction R S φ).homEquiv
        (SheafOfModules.unit (ringCatSheaf R))
        (SheafOfModules.unit (ringCatSheaf S))).symm
        (moduleDirectImageUnitMap R S φ) :=
    Adjunction.leftAdjointOplaxMonoidal_η (modulePullbackDirectImageAdjunction R S φ)
  rw [hη, ((modulePullbackDirectImageAdjunction R S φ).homEquiv _ _).apply_symm_apply]

section RingedToposMonoidalUnitSquare

attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- For a monoidal natural isomorphism `α : L(f) ⋙ L(φ₁) ≅ L(φ₀) ⋙ L(g)` between composite
total left derived pullbacks of small ringed topoi, the degree-zero structure-sheaf pullback
comparisons form a commutative square with `α.inv`. -/
theorem ringedTopos_monoidal_unit_square
    {C₀ C₁ D₀ D₁ : Type w}
    [SmallCategory.{w} C₀] [SmallCategory.{w} C₁] [SmallCategory.{w} D₀] [SmallCategory.{w} D₁]
    {J₀ : GrothendieckTopology C₀} {J₁ : GrothendieckTopology C₁}
    {K₀ : GrothendieckTopology D₀} {K₁ : GrothendieckTopology D₁}
    [J₀.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₀ AddCommGrpCat.{w}] [J₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₁ AddCommGrpCat.{w}] [J₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K₀.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K₀ AddCommGrpCat.{w}] [K₀.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K₁ AddCommGrpCat.{w}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R₀ : Sheaf J₀ CommRingCat.{w}) (R₁ : Sheaf J₁ CommRingCat.{w})
    (S₀ : Sheaf K₀ CommRingCat.{w}) (S₁ : Sheaf K₁ CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₀))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₀))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S₁))]
    (f : RingedToposMorphism R₀ R₁) (g : RingedToposMorphism S₀ S₁)
    (φ₀ : RingedToposMorphism R₀ S₀) (φ₁ : RingedToposMorphism R₁ S₁)
    (α : ringedToposTotalLeftPullback R₀ R₁ f ⋙ ringedToposTotalLeftPullback R₁ S₁ φ₁ ≅
      ringedToposTotalLeftPullback R₀ S₀ φ₀ ⋙ ringedToposTotalLeftPullback S₀ S₁ g)
    (hα :
      letI : (ringedToposTotalLeftPullback R₀ R₁ f).Braided := pullback_symmetric_monoidal R₀ R₁ f
      letI : (ringedToposTotalLeftPullback S₀ S₁ g).Braided := pullback_symmetric_monoidal S₀ S₁ g
      letI : (ringedToposTotalLeftPullback R₀ S₀ φ₀).Braided := pullback_symmetric_monoidal R₀ S₀ φ₀
      letI : (ringedToposTotalLeftPullback R₁ S₁ φ₁).Braided := pullback_symmetric_monoidal R₁ S₁ φ₁
      NatTrans.IsMonoidal α.hom) :
    let ψf := ringedToposSinglePullbackComparison f 0 (SheafOfModules.unit (ringCatSheaf R₀)) ≫
      (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R₁)) 0).map
        (modulePullbackUnitMap R₀ R₁ f)
    let ψg := ringedToposSinglePullbackComparison g 0 (SheafOfModules.unit (ringCatSheaf S₀)) ≫
      (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S₁)) 0).map
        (modulePullbackUnitMap S₀ S₁ g)
    let ψ₀ := ringedToposSinglePullbackComparison φ₀ 0 (SheafOfModules.unit (ringCatSheaf R₀)) ≫
      (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S₀)) 0).map
        (modulePullbackUnitMap R₀ S₀ φ₀)
    let ψ₁ := ringedToposSinglePullbackComparison φ₁ 0 (SheafOfModules.unit (ringCatSheaf R₁)) ≫
      (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S₁)) 0).map
        (modulePullbackUnitMap R₁ S₁ φ₁)
    (ringedToposTotalLeftPullback S₀ S₁ g).map ψ₀ ≫ ψg =
      α.inv.app ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R₀)) 0).obj
          (SheafOfModules.unit (ringCatSheaf R₀))) ≫
        (ringedToposTotalLeftPullback R₁ S₁ φ₁).map ψf ≫ ψ₁ := by
  let _ : (ringedToposTotalLeftPullback R₀ R₁ f).Braided := pullback_symmetric_monoidal R₀ R₁ f
  let _ : (ringedToposTotalLeftPullback S₀ S₁ g).Braided := pullback_symmetric_monoidal S₀ S₁ g
  let _ : (ringedToposTotalLeftPullback R₀ S₀ φ₀).Braided := pullback_symmetric_monoidal R₀ S₀ φ₀
  let _ : (ringedToposTotalLeftPullback R₁ S₁ φ₁).Braided := pullback_symmetric_monoidal R₁ S₁ φ₁
  let Lf := ringedToposTotalLeftPullback R₀ R₁ f
  let Lg := ringedToposTotalLeftPullback S₀ S₁ g
  let L₀ := ringedToposTotalLeftPullback R₀ S₀ φ₀
  let L₁ := ringedToposTotalLeftPullback R₁ S₁ φ₁
  let ψf := ringedToposSinglePullbackComparison f 0 (SheafOfModules.unit (ringCatSheaf R₀)) ≫
    (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R₁)) 0).map
      (modulePullbackUnitMap R₀ R₁ f)
  let ψg := ringedToposSinglePullbackComparison g 0 (SheafOfModules.unit (ringCatSheaf S₀)) ≫
    (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S₁)) 0).map
      (modulePullbackUnitMap S₀ S₁ g)
  let ψ₀ := ringedToposSinglePullbackComparison φ₀ 0 (SheafOfModules.unit (ringCatSheaf R₀)) ≫
    (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S₀)) 0).map
      (modulePullbackUnitMap R₀ S₀ φ₀)
  let ψ₁ := ringedToposSinglePullbackComparison φ₁ 0 (SheafOfModules.unit (ringCatSheaf R₁)) ≫
    (DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf S₁)) 0).map
      (modulePullbackUnitMap R₁ S₁ φ₁)
  have _ : NatTrans.IsMonoidal α.inv :=
    @CategoryTheory.Iso.instIsMonoidalInvFunctor _ _ _ _ _ _ _ _
      (Functor.LaxMonoidal.comp (F := Lf) (G := L₁))
      (Functor.LaxMonoidal.comp (F := L₀) (G := Lg)) α hα
  let θR₀ := (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R₀))).app
    (HomologicalComplex.tensorUnit (SheafOfModules.{w} (ringCatSheaf R₀)) (ComplexShape.up ℤ))
  let θR₁ := (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf R₁))).app
    (HomologicalComplex.tensorUnit (SheafOfModules.{w} (ringCatSheaf R₁)) (ComplexShape.up ℤ))
  let θS₀ := (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf S₀))).app
    (HomologicalComplex.tensorUnit (SheafOfModules.{w} (ringCatSheaf S₀)) (ComplexShape.up ℤ))
  let θS₁ := (DerivedCategory.quotientCompQhIso (SheafOfModules.{w} (ringCatSheaf S₁))).app
    (HomologicalComplex.tensorUnit (SheafOfModules.{w} (ringCatSheaf S₁)) (ComplexShape.up ℤ))
  have hf : Functor.LaxMonoidal.ε Lf ≫ Lf.map θR₀.hom ≫ ψf = θR₁.hom := by
    dsimp only [ψf]; rw [singleFunctor_map_modulePullbackUnitMap_eq]
    exact totalPullback_unit_singleComparison f
  have hg : Functor.LaxMonoidal.ε Lg ≫ Lg.map θS₀.hom ≫ ψg = θS₁.hom := by
    dsimp only [ψg]; rw [singleFunctor_map_modulePullbackUnitMap_eq]
    exact totalPullback_unit_singleComparison g
  have h₀ : Functor.LaxMonoidal.ε L₀ ≫ L₀.map θR₀.hom ≫ ψ₀ = θS₀.hom := by
    dsimp only [ψ₀]; rw [singleFunctor_map_modulePullbackUnitMap_eq]
    exact totalPullback_unit_singleComparison φ₀
  have h₁ : Functor.LaxMonoidal.ε L₁ ≫ L₁.map θR₁.hom ≫ ψ₁ = θS₁.hom := by
    dsimp only [ψ₁]; rw [singleFunctor_map_modulePullbackUnitMap_eq]
    exact totalPullback_unit_singleComparison φ₁
  show Lg.map ψ₀ ≫ ψg =
    α.inv.app ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R₀)) 0).obj
      (SheafOfModules.unit (ringCatSheaf R₀))) ≫ L₁.map ψf ≫ ψ₁
  rw [← cancel_epi (Lg.map (L₀.map θR₀.hom)),
    ← cancel_epi (Lg.map (Functor.LaxMonoidal.ε L₀)),
    ← cancel_epi (Functor.LaxMonoidal.ε Lg)]
  have hL : Functor.LaxMonoidal.ε Lg ≫ Lg.map (Functor.LaxMonoidal.ε L₀) ≫
      Lg.map (L₀.map θR₀.hom) ≫ Lg.map ψ₀ ≫ ψg = θS₁.hom := by
    rw [← Lg.map_comp_assoc, ← Lg.map_comp_assoc, Category.assoc, h₀, hg]
  have hR : Functor.LaxMonoidal.ε Lg ≫ Lg.map (Functor.LaxMonoidal.ε L₀) ≫
      Lg.map (L₀.map θR₀.hom) ≫
      α.inv.app ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R₀)) 0).obj
        (SheafOfModules.unit (ringCatSheaf R₀))) ≫
      L₁.map ψf ≫ ψ₁ = θS₁.hom := by
    have hnat : Lg.map (L₀.map θR₀.hom) ≫
        α.inv.app ((DerivedCategory.singleFunctor (SheafOfModules.{w} (ringCatSheaf R₀)) 0).obj
          (SheafOfModules.unit (ringCatSheaf R₀))) =
        α.inv.app (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R₀)))) ≫
          L₁.map (Lf.map θR₀.hom) :=
      α.inv.naturality θR₀.hom
    have hunit : Functor.LaxMonoidal.ε Lg ≫ Lg.map (Functor.LaxMonoidal.ε L₀) ≫
        α.inv.app (𝟙_ (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R₀)))) =
        Functor.LaxMonoidal.ε (Lf ⋙ L₁) := by
      rw [← Category.assoc]
      exact (congrArg (· ≫ _) (Functor.LaxMonoidal.comp_ε (F := L₀) (G := Lg)).symm).trans
        (NatTrans.IsMonoidal.unit (τ := α.inv))
    rw [reassoc_of% hnat]
    rw [reassoc_of% hunit, Functor.LaxMonoidal.comp_ε]
    simp only [Category.assoc]
    rw [← L₁.map_comp_assoc, ← L₁.map_comp_assoc, Category.assoc, hf, h₁]
  exact hL.trans hR.symm

end RingedToposMonoidalUnitSquare

/-- Lifting a degree-zero unit square across a natural transformation `τ : F ⋙ G ⟶ H ⋙ K`
of additive functors between abelian categories to degree-zero single cochain complexes. -/
theorem cochain_single_unit_square
    {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
    [Abelian C₁] [Abelian C₂] [Abelian D₁] [Abelian D₂]
    (F : C₁ ⥤ D₁) [F.Additive] (G : D₁ ⥤ D₂) [G.Additive]
    (H : C₁ ⥤ C₂) [H.Additive] (K : C₂ ⥤ D₂) [K.Additive]
    (τ : F ⋙ G ⟶ H ⋙ K)
    {u₁ : C₁} {u₂ : C₂} {v₁ : D₁} {v₂ : D₂}
    (e₁ : F.obj u₁ ⟶ v₁) (e₂ : K.obj u₂ ⟶ v₂)
    (ηG : G.obj v₁ ⟶ v₂) (ηH : H.obj u₁ ⟶ u₂)
    (h0 : G.map e₁ ≫ ηG = τ.app u₁ ≫ K.map ηH ≫ e₂) :
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((F.mapCochainComplexSingleFunctor 0).hom.app u₁) ≫
      (HomologicalComplex.singleMapHomologicalComplex G (ComplexShape.up ℤ) 0).hom.app (F.obj u₁) ≫
      (CochainComplex.singleFunctor D₂ 0).map (G.map e₁ ≫ ηG) =
    (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app
        ((CochainComplex.singleFunctor C₁ 0).obj u₁) ≫
      (K.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.up ℤ) 0).app u₁).hom ≫
          (CochainComplex.singleFunctor C₂ 0).map ηH) ≫
      (K.mapCochainComplexSingleFunctor 0).hom.app u₂ ≫
      (CochainComplex.singleFunctor D₂ 0).map e₂ := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i = 0
  · subst hi
    dsimp only [CochainComplex.singleFunctor]
    have hH : (((HomologicalComplex.singleMapHomologicalComplex H (ComplexShape.up ℤ) 0).app u₁).hom).f 0 =
        H.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) u₁).hom ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (H.obj u₁)).inv :=
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self H (ComplexShape.up ℤ) 0 u₁
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      NatTrans.mapHomologicalComplex_app_f, Functor.mapCochainComplexSingleFunctor,
      hH, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.single_map_f_self, Functor.map_comp, Category.assoc,
      Iso.inv_hom_id_assoc]
    rw [← G.map_comp_assoc (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj u₁)).inv,
      Iso.inv_hom_id, G.map_id, Category.id_comp,
      ← K.map_comp_assoc (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (H.obj u₁)).inv,
      Iso.inv_hom_id, K.map_id, Category.id_comp,
      ← K.map_comp_assoc (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 u₂).inv,
      Iso.inv_hom_id, K.map_id, Category.id_comp]
    have hnat := τ.naturality (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) u₁).hom
    simp only [Functor.comp_map] at hnat
    rw [← reassoc_of% hnat, ← Category.assoc (G.map e₁), h0, Category.assoc, Category.assoc]
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 v₂ i hi).eq_of_tgt _ _

/-- Evaluating the sheafification unit isomorphism on the image of a section under the
sheafification unit returns that section. -/
theorem sheafificationUnitIso_hom_unit_apply
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    (B : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (U : Cᵒᵖ) (s : (ringCatSheaf B).obj.obj U) :
    (TauCeti.SheafOfModules.sheafificationUnitIso B).hom.val.app U
      (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).unit.app
        (SheafOfModules.unit (ringCatSheaf B)).val).app U s) = s := by
  rw [TauCeti.SheafOfModules.sheafificationUnitIso_hom]
  have htri := (PresheafOfModules.sheafificationAdjunction
    (𝟙 (ringCatSheaf B).obj)).right_triangle_components (SheafOfModules.unit (ringCatSheaf B))
  exact congrArg (fun f => f.app U s) htri

/-- The sheafification unit isomorphism for the lifted Zariski ring sheaf of `T`, typed
explicitly from `(nativeZariskiModuleLift T).obj (SheafOfModules.unit T.ringCatSheaf)` to
`SheafOfModules.unit (ringCatSheaf BT)`. -/
def nativeZariskiUnitHom (T : Scheme.{u}) :
    (nativeZariskiModuleLift T).obj (SheafOfModules.unit T.ringCatSheaf) ⟶
      SheafOfModules.unit ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) :=
  (TauCeti.SheafOfModules.sheafificationUnitIso
    (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).hom

/-- Evaluating `nativeZariskiUnitHom T` on a section mapped by the sheafification unit returns
that section. -/
theorem nativeZariskiUnitHom_val_app_unit (T : Scheme.{u})
    (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
    (s : ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)).obj.obj U) :
    let BT := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
    let RT := ringCatSheaf BT
    (nativeZariskiUnitHom T).val.app U
      (((PresheafOfModules.sheafificationAdjunction (𝟙 RT.obj)).unit.app
        ((nativeZariskiPresheafLift T).obj (SheafOfModules.unit T.ringCatSheaf))).app U s) = s := by
  delta nativeZariskiUnitHom
  exact sheafificationUnitIso_hom_unit_apply (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 U s

/-- Passing `nativeZariskiUnitHom T` through `modulePullback` and `DerivedCategory.singleFunctor 0`
agrees with passing `(sheafificationUnitIso _).hom`. -/
theorem singleFunctor_map_modulePullback_nativeZariskiUnitHom (T : Scheme.{u}) :
    (DerivedCategory.singleFunctor (Mod[schemeStack T]) 0).map
        ((modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (Oet[schemeStack T])
            (etaleZariskiRingedToposMorphism T)).map (nativeZariskiUnitHom T)) =
      (DerivedCategory.singleFunctor (Mod[schemeStack T]) 0).map
        ((modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (Oet[schemeStack T])
            (etaleZariskiRingedToposMorphism T)).map
          (TauCeti.SheafOfModules.sheafificationUnitIso
            (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).hom) := by
  delta nativeZariskiUnitHom
  rfl

/-- Adjoint (direct-image) form of `nativeZariskiLift_pullback_unit`: checking the equality of
morphisms out of `(nativeZariskiModuleLift T).obj (unit O_T)` into `(moduleDirectImage gZ).obj (unit O_{T'})`
on sections via sheafification. -/
theorem nativeZariskiLift_pullback_unit_adj {T' T : Scheme.{u}} (g : T' ⟶ T) :
    nativeZariskiUnitHom T ≫ moduleDirectImageUnitMap (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g) =
      (nativeZariskiModuleLift T).map (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) ≫
        (nativeZariskiModuleLift_pushforward g).choose.hom.app (SheafOfModules.unit T'.ringCatSheaf) ≫
        (moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map (nativeZariskiUnitHom T') := by
  let uT := SheafOfModules.unit T.ringCatSheaf
  let uT' := SheafOfModules.unit T'.ringCatSheaf
  let eS : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  let eX : T'.Opens ≌ AsSmall.{u + 1} T'.Opens := AsSmall.equiv
  let JS := Opens.grothendieckTopology T
  let JX := Opens.grothendieckTopology T'
  let J := eS.inverse.inducedTopology JS
  let K := eX.inverse.inducedTopology JX
  let G := Opens.map g.base ⋙ eX.functor
  let _ : G.IsContinuous JS K := Functor.isContinuous_comp _ _ JS JX K
  let F := eS.inverse ⋙ G
  let _ : F.IsContinuous J K := Functor.isContinuous_comp _ _ J JS K
  let ηT := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).obj)).unit
  let ηT' := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj)).unit
  let hring : (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 ⟶ (F.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 :=
    ⟨{ app := fun V => CommRingCat.ofHom
          (g.toLRSHom.c.app (eS.inverse.op.obj V)).hom.ulift
       naturality := by
         intro V W a
         ext s
         exact congrArg ULift.up (ConcreteCategory.congr_hom
           (g.toLRSHom.c.naturality (eS.inverse.op.map a)) s.down) }⟩
  let δ := Classical.choose (ringedDirectImage_precomposition F (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric rfl)
  have hδ_spec := Classical.choose_spec (ringedDirectImage_precomposition F (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric rfl) (zariskiLiftedCommRingSheaf.{u, u + 1} T').1
  have hring_app : ∀ (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ) (r : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).obj.obj U),
      ((((RingedToposMorphism.ringedInverseDirectAdjunction (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric).homEquiv (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g).structureMap).hom.app U r :
        ((F.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj.obj U) =
        hring.hom.app U r := by
    intro U r
    have hrm := ConcreteCategory.congr_hom (nativeZariskiPushforward_ring_map g U) r
    have hψ : ((moduleDirectImageRingMap (zariskiLiftedRingedToposMorphism.{u, u + 1} g) ≫
        (sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map (δ.inv.app (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)).hom.app U) r =
        (δ.inv.app (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).hom.app U
          ((((RingedToposMorphism.ringedInverseDirectAdjunction (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric).homEquiv (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} g).structureMap).hom.app U r) := by
      rw [moduleDirectImageRingMap_def]
      rfl
    have hδ_inv : ∀ y, (δ.inv.app (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).hom.app U y = y := by
      intro y
      have hcancel := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (Iso.inv_hom_id_app δ (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)) U) y
      have hspec := ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hδ_spec) U)
        ((δ.inv.app (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).hom.app U y)
      exact hspec.symm.trans hcancel
    exact (hδ_inv _).symm.trans (hψ.symm.trans hrm)
  have heT_unit : ∀ (U : (AsSmall.{u + 1} T.Opens)ᵒᵖ) (s : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).obj.obj U),
      (nativeZariskiUnitHom T).val.app U
        ((ηT.app ((nativeZariskiPresheafLift T).obj uT)).app U s) = s :=
    nativeZariskiUnitHom_val_app_unit T
  have heT'_unit : ∀ (V : (AsSmall.{u + 1} T'.Opens)ᵒᵖ) (t : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj.obj V),
      (nativeZariskiUnitHom T').val.app V
        ((ηT'.app ((nativeZariskiPresheafLift T').obj uT')).app V t) = t :=
    nativeZariskiUnitHom_val_app_unit T'
  apply ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).obj)).homEquiv
    ((nativeZariskiPresheafLift T).obj uT)
    ((moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).obj (SheafOfModules.unit (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)))).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply]
  have hlhs_val : (nativeZariskiUnitHom T ≫ moduleDirectImageUnitMap (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).val.app U
      ((ηT.app ((nativeZariskiPresheafLift T).obj uT)).app U s) =
      hring.hom.app U s := by
    change (moduleDirectImageUnitMap (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).val.app U
      ((nativeZariskiUnitHom T).val.app U
        ((ηT.app ((nativeZariskiPresheafLift T).obj uT)).app U s)) = _
    rw [heT_unit U s]
    have heps : (moduleDirectImageLaxMonoidalEpsilon (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).val.app U s =
        ((((RingedToposMorphism.ringedInverseDirectAdjunction
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric).homEquiv _ _)
          (zariskiLiftedRingedToposMorphism.{u, u + 1} g).structureMap).hom.app U) s := by
      change (moduleDirectImageRingMap (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).hom.app U s = _
      rw [moduleDirectImageRingMap_def]
      rfl
    exact (moduleDirectImageUnitMap_val_app (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} T').1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} g) U s).trans (heps.trans (hring_app U s))
  have hrhs_val : ((nativeZariskiModuleLift T).map
        (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) ≫
      (nativeZariskiModuleLift_pushforward g).choose.hom.app uT' ≫
      (moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map (nativeZariskiUnitHom T')).val.app U
      ((ηT.app ((nativeZariskiPresheafLift T).obj uT)).app U s) =
      hring.hom.app U s := by
    let b := SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom
    have hstep1 : ((nativeZariskiModuleLift T).map b).val.app U
        ((ηT.app ((nativeZariskiPresheafLift T).obj uT)).app U s) =
        (ηT.app ((nativeZariskiPresheafLift T).obj ((Scheme.Modules.pushforward g).obj uT'))).app U
          (((nativeZariskiPresheafLift T).map b).app U s) :=
      Stacks.PresheafOfModules.unit_naturality_apply (R := (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) (α := 𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1).obj)
        ((nativeZariskiPresheafLift T).map b) U s
    let t := ((nativeZariskiPresheafLift T).map b).app U s
    have ht_eq : (t : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1).obj.obj (F.op.obj U)) = hring.hom.app U s :=
      congrArg ULift.up (SheafOfModules.unitToPushforwardObjUnit_val_app_apply
        g.toRingCatSheafHom (X := eS.inverse.op.obj U) s.down)
    have hstep2 := (nativeZariskiModuleLift_pushforward g).choose_spec uT' U t
    have hstep2α := (nativeZariskiPresheafLift_pushforward g).choose_spec uT' U t
    have hstep2' : ((nativeZariskiModuleLift_pushforward g).choose.hom.app uT').val.app U
        ((ηT.app ((nativeZariskiPresheafLift T).obj ((Scheme.Modules.pushforward g).obj uT'))).app U t) =
        (ηT'.app ((nativeZariskiPresheafLift T').obj uT')).app (F.op.obj U) (hring.hom.app U s) := by
      have hαeq : ((nativeZariskiPresheafLift_pushforward g).choose.hom.app uT').app U t =
          hring.hom.app U s := (eq_of_heq hstep2α).trans ht_eq
      exact (eq_of_heq hstep2).trans (congrArg
        (fun z => (ηT'.app ((nativeZariskiPresheafLift T').obj uT')).app (F.op.obj U) z) hαeq)
    change ((moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map (nativeZariskiUnitHom T')).val.app U
      (((nativeZariskiModuleLift_pushforward g).choose.hom.app uT').val.app U
        (((nativeZariskiModuleLift T).map b).val.app U
          ((ηT.app ((nativeZariskiPresheafLift T).obj uT)).app U s))) = _
    rw [hstep1, hstep2']
    exact heT'_unit (F.op.obj U) (hring.hom.app U s)
  exact hlhs_val.trans hrhs_val.symm

/-- On the structure sheaf, the ordinary pullback comparison of the native Zariski module lift
intertwines the sheafification unit isomorphisms with the pullback unit comparisons on both
sides, in any universe `u`. -/
theorem nativeZariskiLift_pullback_unit {T' T : Scheme.{u}} (g : T' ⟶ T) :
    (modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map (nativeZariskiUnitHom T) ≫
        modulePullbackUnitMap (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g) =
      (HodgeAtoms.Stack.nativeZariskiLift_pullback g).app (SheafOfModules.unit T.ringCatSheaf) ≫
        (nativeZariskiModuleLift T').map (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) ≫
        nativeZariskiUnitHom T' := by
  let uT := SheafOfModules.unit T.ringCatSheaf
  let uT' := SheafOfModules.unit T'.ringCatSheaf
  apply ((modulePullbackDirectImageAdjunction (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).homEquiv
    ((nativeZariskiModuleLift T).obj uT) (SheafOfModules.unit (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1))).injective
  have hLHS := modulePullbackMonoidal_homEquiv_η (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (nativeZariskiUnitHom T)
  have hRHS : (modulePullbackDirectImageAdjunction (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).homEquiv
        ((nativeZariskiModuleLift T).obj uT) (SheafOfModules.unit (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1))
      ((HodgeAtoms.Stack.nativeZariskiLift_pullback g).app uT ≫
        (nativeZariskiModuleLift T').map (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) ≫
        nativeZariskiUnitHom T') =
      (nativeZariskiModuleLift T).map (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) ≫
        (nativeZariskiModuleLift_pushforward g).choose.hom.app uT' ≫
        (moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map (nativeZariskiUnitHom T') := by
    rw [← Category.assoc, (modulePullbackDirectImageAdjunction (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).homEquiv_naturality_right]
    have hm := Stacks.CategoryTheory.map_homEquiv_comp_mateEquiv_app
      (Scheme.Modules.pullbackPushforwardAdjunction g)
      (modulePullbackDirectImageAdjunction (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g))
      (TwoSquare.mk (nativeZariskiModuleLift T) (Scheme.Modules.pullback g)
        (modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g)) (nativeZariskiModuleLift T')
        (HodgeAtoms.Stack.nativeZariskiLift_pullback g))
      (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom)
    rw [HodgeAtoms.Stack.nativeZariskiLift_pullback_mateEquiv g] at hm
    have hadj : (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv uT uT'
          (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) =
        SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom :=
      SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit g.toRingCatSheafHom
    rw [← hm, hadj, Category.assoc]
  rw [hLHS, hRHS]
  exact nativeZariskiLift_pullback_unit_adj g

/-- For an exact additive functor `F : A ⥤ B` between abelian categories, pulling a cochain
morphism `hcomp : K ⟶ single 0 u` and a degree-zero target morphism `e : F.obj u ⟶ v` through
`F.mapDerivedCategoryFactors.inv` and `F.mapDerivedCategorySingleFunctor 0` yields `Q.map` of
the corresponding cochain composite. -/
theorem mapDerivedCategoryFactors_inv_comp_single
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {K : CochainComplex A ℤ} {u : A}
    (hcomp : K ⟶ (CochainComplex.singleFunctor A 0).obj u)
    {v : B} (e : F.obj u ⟶ v) :
    F.mapDerivedCategoryFactors.inv.app K ≫
      F.mapDerivedCategory.map (DerivedCategory.Q.map hcomp) ≫
      (F.mapDerivedCategorySingleFunctor 0).hom.app u ≫
      (DerivedCategory.singleFunctor B 0).map e =
    DerivedCategory.Q.map
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map hcomp ≫
        (F.mapCochainComplexSingleFunctor 0).hom.app u ≫
        (CochainComplex.singleFunctor B 0).map e) := by
  have hnat := F.mapDerivedCategoryFactors.inv.naturality hcomp
  simp only [Functor.comp_map] at hnat
  rw [← reassoc_of% hnat]
  have hsingle := F.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app u
  rw [reassoc_of% hsingle, ← DerivedCategory.Q_map_single_map, ← DerivedCategory.Q.map_comp,
    ← DerivedCategory.Q.map_comp]

/-- Cochain-level expansion of the left-hand side of `nativeZariskiDerivedLift_pullback_unit`. -/
theorem nativeZariskiDerivedLift_pullback_unit_lhs {T' T : Scheme.{u}} (g : T' ⟶ T) :
    letI : (modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).choose
    (L((zariskiLiftedRingedToposMorphism.{u, u + 1} g))).map
        (((nativeZariskiModuleLift T).mapDerivedCategorySingleFunctor 0).hom.app
            (SheafOfModules.unit T.ringCatSheaf) ≫
          (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) 0).map
            (nativeZariskiUnitHom T)) ≫
      ringedToposSinglePullbackComparison (zariskiLiftedRingedToposMorphism.{u, u + 1} g) 0 (SheafOfModules.unit (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) ≫
      (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)) 0).map
        (modulePullbackUnitMap (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g)) =
      (L((zariskiLiftedRingedToposMorphism.{u, u + 1} g))).map ((nativeZariskiModuleLift T).mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor T.Modules 0).obj (SheafOfModules.unit T.ringCatSheaf))) ≫
        (ringedToposPullbackCochainComparison (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).app
          (((nativeZariskiModuleLift T).mapHomologicalComplex (ComplexShape.up ℤ)).obj ((CochainComplex.singleFunctor T.Modules 0).obj (SheafOfModules.unit T.ringCatSheaf))) ≫
        DerivedCategory.Q.map
          (((modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).mapHomologicalComplex (ComplexShape.up ℤ)).map
              (((nativeZariskiModuleLift T).mapCochainComplexSingleFunctor 0).hom.app (SheafOfModules.unit T.ringCatSheaf)) ≫
            (HomologicalComplex.singleMapHomologicalComplex (modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g))
                (ComplexShape.up ℤ) 0).hom.app ((nativeZariskiModuleLift T).obj (SheafOfModules.unit T.ringCatSheaf)) ≫
            (CochainComplex.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)) 0).map
              ((modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).map (nativeZariskiUnitHom T) ≫
                modulePullbackUnitMap (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g))) := by
  let uT := SheafOfModules.unit T.ringCatSheaf
  rw [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (ringedToposSinglePullbackComparison_naturality
    (zariskiLiftedRingedToposMorphism.{u, u + 1} g) 0 (nativeZariskiUnitHom T))]
  rw [ringedToposSinglePullbackComparison_eq_comp (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g) 0
    ((nativeZariskiModuleLift T).obj uT)]
  rw [Stacks.Gysin.mapDerivedCategorySingleFunctor_hom_app_eq (nativeZariskiModuleLift T) uT,
    Functor.map_comp, Category.assoc]
  congr 1
  have hnat := (ringedToposPullbackCochainComparison (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).naturality
    (((nativeZariskiModuleLift T).mapCochainComplexSingleFunctor 0).hom.app uT)
  simp only [Functor.comp_map] at hnat
  rw [Category.assoc, reassoc_of% hnat]
  congr 1
  rw [← (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)) 0).map_comp,
    ← DerivedCategory.Q_map_single_map, ← DerivedCategory.Q.map_comp,
    ← DerivedCategory.Q.map_comp]

/-- Push `cochain_single_unit_square` through `DerivedCategory.Q` for abstract additive functors,
splitting the right-hand side into two `DerivedCategory.Q.map` factors. -/
theorem cochain_single_unit_square_Q
    {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Abelian A] [Abelian B] [Abelian C] [Abelian D]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]
    (F₁ : A ⥤ B) (F₂ : B ⥤ D) (G₁ : A ⥤ C) (G₂ : C ⥤ D)
    [F₁.Additive] [F₂.Additive] [G₁.Additive] [G₂.Additive]
    (α : F₁ ⋙ F₂ ⟶ G₁ ⋙ G₂)
    {uA : A} {uB : B} {uC : C} {uD : D}
    (φA : F₁.obj uA ⟶ uB) (φC : G₂.obj uC ⟶ uD)
    (μB : F₂.obj uB ⟶ uD) (μA : G₁.obj uA ⟶ uC)
    (h : F₂.map φA ≫ μB = α.app uA ≫ G₂.map μA ≫ φC) :
    DerivedCategory.Q.map
        ((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((F₁.mapCochainComplexSingleFunctor 0).hom.app uA) ≫
          (HomologicalComplex.singleMapHomologicalComplex F₂ (ComplexShape.up ℤ) 0).hom.app
            (F₁.obj uA) ≫
          (CochainComplex.singleFunctor D 0).map (F₂.map φA ≫ μB)) =
      DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app
            ((CochainComplex.singleFunctor A 0).obj uA)) ≫
        DerivedCategory.Q.map
          ((G₂.mapHomologicalComplex (ComplexShape.up ℤ)).map
              (((HomologicalComplex.singleMapHomologicalComplex G₁ (ComplexShape.up ℤ) 0).app uA).hom ≫
                (CochainComplex.singleFunctor C 0).map μA) ≫
            (G₂.mapCochainComplexSingleFunctor 0).hom.app uC ≫
            (CochainComplex.singleFunctor D 0).map φC) := by
  rw [← DerivedCategory.Q.map_comp]
  exact congrArg DerivedCategory.Q.map (cochain_single_unit_square F₁ F₂ G₁ G₂ α φA φC μB μA h)

/-- On the derived structure sheaf, the native Zariski derived pullback comparison intertwines
the degree-zero structure-sheaf lift comparisons with the derived pullback unit comparisons on
both sides, in any universe `u`. -/
theorem nativeZariskiDerivedLift_pullback_unit {T' T : Scheme.{u}} (g : T' ⟶ T) :
    (L((zariskiLiftedRingedToposMorphism.{u, u + 1} g))).map
        (((nativeZariskiModuleLift T).mapDerivedCategorySingleFunctor 0).hom.app
            (SheafOfModules.unit T.ringCatSheaf) ≫
          (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) 0).map
            (nativeZariskiUnitHom T)) ≫
      ringedToposSinglePullbackComparison (zariskiLiftedRingedToposMorphism.{u, u + 1} g) 0 (SheafOfModules.unit (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) ≫
      (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)) 0).map
        (modulePullbackUnitMap (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g)) =
    (nativeZariskiDerivedPullbackComparison g).app (Scheme.Modules.derivedStructureSheaf T) ≫
      (nativeZariskiDerivedLift T').map (Scheme.Modules.derivedPullbackStructureSheafIso g).hom ≫
      ((nativeZariskiModuleLift T').mapDerivedCategorySingleFunctor 0).hom.app
          (SheafOfModules.unit T'.ringCatSheaf) ≫
      (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)) 0).map
        (nativeZariskiUnitHom T') := by
  let _ : (modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g)).choose
  rw [nativeZariskiDerivedLift_pullback_unit_lhs g]
  rw [cochain_single_unit_square_Q (nativeZariskiModuleLift T)
    (modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g))
    (Scheme.Modules.pullback g) (nativeZariskiModuleLift T')
    (HodgeAtoms.Stack.nativeZariskiLift_pullback g)
    (nativeZariskiUnitHom T) (nativeZariskiUnitHom T')
    (modulePullbackUnitMap (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g))
    (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom)
    (nativeZariskiLift_pullback_unit g)]
  let uT := SheafOfModules.unit T.ringCatSheaf
  let K₀T : CochainComplex T.Modules ℤ := (CochainComplex.singleFunctor T.Modules 0).obj uT
  let hcomp : ((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K₀T ⟶
      (CochainComplex.singleFunctor T'.Modules 0).obj (SheafOfModules.unit T'.ringCatSheaf) :=
    ((HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback g)
        (ComplexShape.up ℤ) 0).app uT).hom ≫
      (CochainComplex.singleFunctor T'.Modules 0).map
        (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom)
  rw [Scheme.Modules.derivedPullbackStructureSheafIso_hom g,
    Scheme.Modules.pullbackObjUnitIso_hom g, (nativeZariskiDerivedLift T').map_comp,
    Category.assoc]
  have hQ := nativeZariskiDerivedPullbackComparison_app_Q g K₀T
  change _ = (nativeZariskiDerivedPullbackComparison g).app (DerivedCategory.Q.obj K₀T) ≫ _
  rw [reassoc_of% hQ]
  dsimp only [nativeZariskiDerivedLift, K₀T, uT]
  congr 1
  congr 1
  congr 1
  exact (mapDerivedCategoryFactors_inv_comp_single (nativeZariskiModuleLift T') hcomp
    (nativeZariskiUnitHom T')).symm

/-- For any scheme morphism `g : T' ⟶ T` in universe `u`, the native-to-étale structure sheaf
comparison commutes with derived pullback along `g`. -/
theorem nativeEtaleStructureSheaf_pullback_universe {T' T : Scheme.{u}} (g : T' ⟶ T) :
    (L(E[schemeStackMap g, DM[T], DM[T']])).map (nativeEtaleStructureSheaf T) ≫
      etaleStructureSheafPullback (schemeStackMap g) (DM[T]) (DM[T']) =
    (nativeEtaleDerivedPullbackComparison g).app (Scheme.Modules.derivedStructureSheaf T) ≫
      (J[T']).map (Scheme.Modules.derivedPullbackStructureSheafIso g).hom ≫
      nativeEtaleStructureSheaf T' := by
  let uT := SheafOfModules.unit T.ringCatSheaf
  let uT' := SheafOfModules.unit T'.ringCatSheaf
  let φT : (nativeZariskiDerivedLift T).obj (Scheme.Modules.derivedStructureSheaf T) ⟶
      (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) 0).obj
        (SheafOfModules.unit (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) :=
    ((nativeZariskiModuleLift T).mapDerivedCategorySingleFunctor 0).hom.app uT ≫
      (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) 0).map (nativeZariskiUnitHom T)
  let φT' : (nativeZariskiDerivedLift T').obj (Scheme.Modules.derivedStructureSheaf T') ⟶
      (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)) 0).obj
        (SheafOfModules.unit (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)) :=
    ((nativeZariskiModuleLift T').mapDerivedCategorySingleFunctor 0).hom.app uT' ≫
      (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)) 0).map (nativeZariskiUnitHom T')
  let ψT : (L(etaleZariskiRingedToposMorphism T)).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) 0).obj
          (SheafOfModules.unit (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1))) ⟶
      (DerivedCategory.singleFunctor (Mod[schemeStack T]) 0).obj
        (SheafOfModules.unit (ringCatSheaf (Oet[schemeStack T]))) :=
    ringedToposSinglePullbackComparison (etaleZariskiRingedToposMorphism T) 0
        (SheafOfModules.unit (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) ≫
      (DerivedCategory.singleFunctor (Mod[schemeStack T]) 0).map
        (modulePullbackUnitMap (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (Oet[schemeStack T]) (etaleZariskiRingedToposMorphism T))
  let ψT' : (L(etaleZariskiRingedToposMorphism T')).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)) 0).obj
          (SheafOfModules.unit (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1))) ⟶
      (DerivedCategory.singleFunctor (Mod[schemeStack T']) 0).obj
        (SheafOfModules.unit (ringCatSheaf (Oet[schemeStack T']))) :=
    ringedToposSinglePullbackComparison (etaleZariskiRingedToposMorphism T') 0
        (SheafOfModules.unit (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)) ≫
      (DerivedCategory.singleFunctor (Mod[schemeStack T']) 0).map
        (modulePullbackUnitMap (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (Oet[schemeStack T']) (etaleZariskiRingedToposMorphism T'))
  let ψgZ : (L((zariskiLiftedRingedToposMorphism.{u, u + 1} g))).obj
        ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) 0).obj
          (SheafOfModules.unit (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1))) ⟶
      (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)) 0).obj
        (SheafOfModules.unit (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)) :=
    ringedToposSinglePullbackComparison (zariskiLiftedRingedToposMorphism.{u, u + 1} g) 0 (SheafOfModules.unit (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) ≫
      (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T').1)) 0).map
        (modulePullbackUnitMap (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (zariskiLiftedRingedToposMorphism.{u, u + 1} g))
  have hNatT : nativeEtaleStructureSheaf T = (L(etaleZariskiRingedToposMorphism T)).map φT ≫ ψT := by
    rw [nativeEtaleStructureSheaf_eq_single_universe T,
      nativeEtaleSingleComparison_eq_comp_universe T 0 uT]
    dsimp only [φT, ψT]
    rw [singleFunctor_map_modulePullbackUnitMap_eq (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (Oet[schemeStack T])
        (etaleZariskiRingedToposMorphism T),
      ← singleFunctor_map_modulePullback_nativeZariskiUnitHom T,
      Functor.map_comp, Category.assoc, Category.assoc]
    congr 1
    rw [← Category.assoc, ← ringedToposSinglePullbackComparison_naturality
        (etaleZariskiRingedToposMorphism T) 0 (nativeZariskiUnitHom T),
      Category.assoc]
  have hNatT' : nativeEtaleStructureSheaf T' =
      (L(etaleZariskiRingedToposMorphism T')).map φT' ≫ ψT' := by
    rw [nativeEtaleStructureSheaf_eq_single_universe T',
      nativeEtaleSingleComparison_eq_comp_universe T' 0 uT']
    dsimp only [φT', ψT']
    rw [singleFunctor_map_modulePullbackUnitMap_eq (zariskiLiftedCommRingSheaf.{u, u + 1} T').1 (Oet[schemeStack T'])
        (etaleZariskiRingedToposMorphism T'),
      ← singleFunctor_map_modulePullback_nativeZariskiUnitHom T',
      Functor.map_comp, Category.assoc, Category.assoc]
    congr 1
    rw [← Category.assoc, ← ringedToposSinglePullbackComparison_naturality
        (etaleZariskiRingedToposMorphism T') 0 (nativeZariskiUnitHom T'),
      Category.assoc]
  -- Square 1: pure ringed-topos monoidal unit coherence across `schemeEtaleZariskiDerivedPullbackComparison g`
  have hSq1 : (L(E[schemeStackMap g, DM[T], DM[T']])).map ψT ≫
        etaleStructureSheafPullback (schemeStackMap g) (DM[T]) (DM[T']) =
      (schemeEtaleZariskiDerivedPullbackComparison g).inv.app
          ((DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1)) 0).obj
            (SheafOfModules.unit (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1))) ≫
        (L(etaleZariskiRingedToposMorphism T')).map ψgZ ≫ ψT' := by
    have hsq := ringedTopos_monoidal_unit_square (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (zariskiLiftedCommRingSheaf.{u, u + 1} T').1
      (Oet[schemeStack T]) (Oet[schemeStack T'])
      (zariskiLiftedRingedToposMorphism.{u, u + 1} g) E[schemeStackMap g, DM[T], DM[T']]
      (etaleZariskiRingedToposMorphism T) (etaleZariskiRingedToposMorphism T')
      (schemeEtaleZariskiDerivedPullbackComparison g)
      (schemeEtaleZariskiDerivedPullback_monoidal g)
    rw [etaleStructureSheafPullback_def,
      ← singleFunctor_map_modulePullbackUnitMap_eq (Oet[schemeStack T]) (Oet[schemeStack T'])
        E[schemeStackMap g, DM[T], DM[T']]]
    exact hsq
  -- Square 2: native Zariski derived pullback comparison on the unit
  have hSq2 : (L((zariskiLiftedRingedToposMorphism.{u, u + 1} g))).map φT ≫ ψgZ =
      (nativeZariskiDerivedPullbackComparison g).app (Scheme.Modules.derivedStructureSheaf T) ≫
        (nativeZariskiDerivedLift T').map (Scheme.Modules.derivedPullbackStructureSheafIso g).hom ≫
        φT' := by
    simpa only [φT, φT', ψgZ, Category.assoc] using nativeZariskiDerivedLift_pullback_unit g
  -- Stack Square 1 and Square 2
  rw [hNatT, hNatT', nativeEtaleDerivedPullbackComparison_app g, Functor.map_comp, Category.assoc,
    hSq1]
  have hnatS := (schemeEtaleZariskiDerivedPullbackComparison g).inv.naturality φT
  simp only [Functor.comp_map] at hnatS
  rw [← Category.assoc ((L(E[schemeStackMap g, DM[T], DM[T']])).map _), hnatS, Category.assoc,
    Category.assoc]
  congr 1
  simp only [Functor.comp_map]
  rw [← (L(etaleZariskiRingedToposMorphism T')).map_comp_assoc, hSq2,
    (L(etaleZariskiRingedToposMorphism T')).map_comp,
    (L(etaleZariskiRingedToposMorphism T')).map_comp, Category.assoc, Category.assoc]

end HodgeAtoms
