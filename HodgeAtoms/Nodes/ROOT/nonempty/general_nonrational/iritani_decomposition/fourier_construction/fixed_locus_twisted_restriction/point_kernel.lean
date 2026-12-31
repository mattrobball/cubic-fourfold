module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_kernel_rank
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

/-- The kernel bundle of the comparison for the product of smooth
domains has rank zero at each geometric point. -/
theorem bigJFixed_point_kernel
    {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (x : GeometricPoint Y)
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
    {K M : D[Y]} (hm : PerfectAmplitudeComplex Y hY M) :
    let L₁ := (dmStackDerivedPullback τ₁ hX₁ hY).obj (T₁.pullback⟦(1 : ℤ)⟧)
    let L₂ := (dmStackDerivedPullback τ₂ hX₂ hY).obj (T₂.pullback⟦(1 : ℤ)⟧)
    let L₃ := T₃.pullback⟦(1 : ℤ)⟧
    let Z := schemeStack (Spec (CommRingCat.of x.K))
    let hZ := schemeStack_isDeligneMumford (Spec (CommRingCat.of x.K))
    ∀ (_ht : PerfectAmplitudeComplex Y hY L₁)
      {i : L₁ ⟶ M} {j : M ⟶ L₂} {v : L₂ ⟶ L₁⟦(1 : ℤ)⟧}
      {l : K ⟶ M} {u : M ⟶ L₃} {w : L₃ ⟶ K⟦(1 : ℤ)⟧},
      Triangle.mk i j v ∈ distTriang _ → Triangle.mk l u w ∈ distTriang _ →
      ∀ (A : DifferentialStackModules Z) (r : ℕ),
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) A →
        EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Z).inv).obj A) r →
        ((DerivedCategory.singleFunctor _ (-1)).obj A ≅ (dmStackDerivedPullback x.point hY hZ).obj K) →
        r = 0 := by
  intro L₁ L₂ L₃ Z hZ ht i j v l u w t t' A r hf hr k
  obtain ⟨E,r₁,r₀,hE,⟨e⟩⟩ := bigJFixed_point_presentation hY L₁ ht x
  obtain ⟨G,s₁,s₀,hG,⟨m⟩⟩ := bigJFixed_point_presentation hY M hm x
  let H := dmStackDerivedPullback x.point hY hZ
  obtain ⟨hs,hd⟩ := (dmStackDerivedPullback_isTriangulated_isLE x.point hY hZ).1
  let : H.CommShift ℤ := hs
  let : H.IsTriangulated := hd
  let e₁ := (dmDerivedPullbackCompIso τ₁ x.point hX₁ hY hZ).app (T₁.pullback⟦(1 : ℤ)⟧)
  let e₂ := (dmDerivedPullbackCompIso τ₂ x.point hX₂ hY hZ).app (T₂.pullback⟦(1 : ℤ)⟧)
  let y : GeometricPoint Z := { K := x.K, point := 𝟙 Z.toSchPseudofunctor }
  refine bigJFixed_domain_kernel_rank hZ y hS hX₁ hB₁ T₁ hf₁ (x.point.vcomp τ₁)
    hX₂ hB₂ T₂ hf₂ (x.point.vcomp τ₂) hY hB₃ T₃ hf₃ x.point A r hf hr k
    E G r₁ r₀ s₁ s₀ hE hG m (e ≪≫ e₁.symm)
    (i := e₁.hom ≫ H.map i) (j := H.map j ≫ e₂.inv)
    (v := e₂.hom ≫ H.map v ≫ (H.commShiftIso (1 : ℤ)).hom.app _ ≫ e₁.inv⟦(1 : ℤ)⟧')
    (l := H.map l) (u := H.map u) (w := H.map w ≫ (H.commShiftIso (1 : ℤ)).hom.app _) ?_
    (H.map_distinguished _ t')
  refine isomorphic_distinguished _ (H.map_distinguished _ t) _
    (Triangle.isoMk _ _ e₁ (Iso.refl _) e₂ ?_ ?_ ?_)
  all_goals simp [Functor.mapTriangle, ← Functor.map_comp]

end HodgeAtoms.Stack
