module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fiber_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_detect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_kernel_sequences

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- A low-degree comparison of shifted domain complexes is an
isomorphism when the target dimension is the sum of the two source
dimensions and the source is an extension of the two domain terms. -/
theorem bigJFixed_domain_iso
    {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (hS : IsAlgebraicStack (schemeStack S)) {a b : ℤ}
    {X₁ : StackInGroupoids.{0}} {B₁ : StackOver S}
    (hX₁ : IsDeligneMumford X₁) (hB₁ : SmoothAlgebraicStackOfDimension B₁ a)
    {g₁ : StackInGroupoids.Hom X₁ B₁.X} {P₁ : RelativeDmCotangentPresentation g₁}
    {F₁ : RelativeDmCotangentPresentation (g₁.vcomp B₁.toBase)}
    (T₁ : StackCotangentTransitivityForComposite g₁ B₁.toBase hX₁ hB₁.1 hS P₁ F₁)
    (hf₁ : F₁.base = schemeStackSmoothAtlas S)
    (τ₁ : StackInGroupoids.Hom Y X₁)
    {X₂ : StackInGroupoids.{0}} {B₂ : StackOver S}
    (hX₂ : IsDeligneMumford X₂) (hB₂ : SmoothAlgebraicStackOfDimension B₂ b)
    {g₂ : StackInGroupoids.Hom X₂ B₂.X} {P₂ : RelativeDmCotangentPresentation g₂}
    {F₂ : RelativeDmCotangentPresentation (g₂.vcomp B₂.toBase)}
    (T₂ : StackCotangentTransitivityForComposite g₂ B₂.toBase hX₂ hB₂.1 hS P₂ F₂)
    (hf₂ : F₂.base = schemeStackSmoothAtlas S)
    (τ₂ : StackInGroupoids.Hom Y X₂)
    {B₃ : StackOver S}
    (hB₃ : SmoothAlgebraicStackOfDimension B₃ (a+b))
    {g₃ : StackInGroupoids.Hom Y B₃.X} {P₃ : RelativeDmCotangentPresentation g₃}
    {F₃ : RelativeDmCotangentPresentation (g₃.vcomp B₃.toBase)}
    (T₃ : StackCotangentTransitivityForComposite g₃ B₃.toBase hY hB₃.1 hS P₃ F₃)
    (hf₃ : F₃.base = schemeStackSmoothAtlas S)
    {M : D[Y]} (hm : PerfectAmplitudeComplex Y hY M) :
    let L₁ := (dmStackDerivedPullback τ₁ hX₁ hY).obj (T₁.pullback⟦(1 : ℤ)⟧)
    let L₂ := (dmStackDerivedPullback τ₂ hX₂ hY).obj (T₂.pullback⟦(1 : ℤ)⟧)
    let L₃ := T₃.pullback⟦(1 : ℤ)⟧
    ∀ {i : L₁ ⟶ M} {j : M ⟶ L₂} {v : L₂ ⟶ L₁⟦(1 : ℤ)⟧},
      Triangle.mk i j v ∈ distTriang _ → ∀ u : M ⟶ L₃,
      IsIso ((DerivedCategory.homologyFunctor _ 0).map u) →
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map u) → IsIso u := by
  intro L₁ L₂ L₃ i j v t u h₀ h₁
  have hL : PerfectAmplitudeComplex Y hY L₁ :=
    perfectAmplitudeComplex_dmPullback τ₁ hX₁ hY
      (bigJFixed_domain_amplitude hX₁ hB₁.1 hS g₁ B₁.toBase P₁ F₁ T₁ hB₁.2.1)
  have hV : PerfectAmplitudeComplex Y hY L₃ :=
    bigJFixed_domain_amplitude hY hB₃.1 hS g₃ B₃.toBase P₃ F₃ T₃ hB₃.2.1
  obtain ⟨K,l,w,t'⟩ := distinguished_cocone_triangle₁ u
  obtain ⟨A,ha,⟨e⟩⟩ := bigJFixed_fiber_bundle hY t' hm hV h₀ h₁
  suffices IsZero A from (Triangle.isZero₁_iff_isIso₂ _ t').mp
    (((DerivedCategory.singleFunctor _ (-1)).map_isZero this).of_iso e.symm)
  apply bigJFixed_bundle_detect hY A ha
  intro x n hn
  let Z := schemeStack (Spec (CommRingCat.of x.K))
  let hZ := schemeStack_isDeligneMumford (Spec (CommRingCat.of x.K))
  let H := dmStackDerivedPullback x.point hY hZ
  let B := (dmModulePullback x.point hY hZ).obj A
  obtain ⟨hs,_⟩ := (dmStackDerivedPullback_isTriangulated_isLE x.point hY hZ).1
  refine bigJFixed_point_kernel hY x hS hX₁ hB₁ T₁ hf₁ τ₁ hX₂ hB₂ T₂ hf₂ τ₂
    hB₃ T₃ hf₃ hm hL t t' B n (dmModulePullback_isFiniteLocallyFree x.point hY hZ A ha) hn ?_
  let : H.CommShift ℤ := hs
  let η := inducedEtaleRingedToposMorphism x.point hY hZ
  have hc := singlePullbackIsIsoOfFiniteLocallyFree _ _ η A ha
  let c : H.obj ((DerivedCategory.singleFunctor _ 0).obj A) ≅
      (DerivedCategory.singleFunctor _ 0).obj B := by
    unfold B
    rw [dmModulePullback]
    exact asIso (ringedToposSinglePullbackComparison η 0 A)
  exact (((DerivedCategory.singleFunctors (DifferentialStackModules Z)).shiftIso 1 (-1) 0
    (by decide)).app B).symm ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso c.symm ≪≫
    ((H.commShiftIso (1 : ℤ)).app _).symm ≪≫
    H.mapIso (((DerivedCategory.singleFunctors (DifferentialStackModules Y)).shiftIso 1 (-1) 0
      (by decide)).app A ≪≫ e)

end HodgeAtoms.Stack
