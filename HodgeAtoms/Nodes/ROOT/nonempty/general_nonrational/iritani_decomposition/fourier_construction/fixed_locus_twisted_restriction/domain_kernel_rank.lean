module
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.triangle_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_rank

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

/-- A comparison from an extension of two shifted domain terms to the
shifted domain of the product has kernel of rank zero if the homotopy
fibre is a bundle in degree minus one. -/
theorem bigJFixed_domain_kernel_rank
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
    {X₃ : StackInGroupoids.{0}} {B₃ : StackOver S}
    (hX₃ : IsDeligneMumford X₃) (hB₃ : SmoothAlgebraicStackOfDimension B₃ (a+b))
    {g₃ : StackInGroupoids.Hom X₃ B₃.X} {P₃ : RelativeDmCotangentPresentation g₃}
    {F₃ : RelativeDmCotangentPresentation (g₃.vcomp B₃.toBase)}
    (T₃ : StackCotangentTransitivityForComposite g₃ B₃.toBase hX₃ hB₃.1 hS P₃ F₃)
    (hf₃ : F₃.base = schemeStackSmoothAtlas S)
    (τ₃ : StackInGroupoids.Hom Y X₃)
    {K M : D[Y]} (A : DifferentialStackModules Y) (r : ℕ)
    (hf : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) A)
    (hr : EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison Y).inv).obj A) r)
    (k : (DerivedCategory.singleFunctor _ (-1)).obj A ≅ K)
    (E G : CochainComplex (DifferentialStackModules Y) ℤ) (r₁ r₀ s₁ s₀ : ℕ)
    (hE : E.IsStrictlyGE (-1) ∧ E.IsStrictlyLE 0 ∧
      SheafOfModules.isFiniteLocallyFree _ (E.X (-1)) ∧
      SheafOfModules.isFiniteLocallyFree _ (E.X 0) ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Y).inv).obj (E.X (-1))) r₁ ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Y).inv).obj (E.X 0)) r₀)
    (hG : G.IsStrictlyGE (-1) ∧ G.IsStrictlyLE 0 ∧
      SheafOfModules.isFiniteLocallyFree _ (G.X (-1)) ∧
      SheafOfModules.isFiniteLocallyFree _ (G.X 0) ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Y).inv).obj (G.X (-1))) s₁ ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Y).inv).obj (G.X 0)) s₀)
    (m : DerivedCategory.Q.obj G ≅ M) :
    let L₁ := (dmStackDerivedPullback τ₁ hX₁ hY).obj (T₁.pullback⟦(1 : ℤ)⟧)
    let L₂ := (dmStackDerivedPullback τ₂ hX₂ hY).obj (T₂.pullback⟦(1 : ℤ)⟧)
    let L₃ := (dmStackDerivedPullback τ₃ hX₃ hY).obj (T₃.pullback⟦(1 : ℤ)⟧)
    ∀ (_e : DerivedCategory.Q.obj E ≅ L₁)
      {i : L₁ ⟶ M} {j : M ⟶ L₂} {v : L₂ ⟶ L₁⟦(1 : ℤ)⟧}
      {l : K ⟶ M} {u : M ⟶ L₃} {w : L₃ ⟶ K⟦(1 : ℤ)⟧},
      Triangle.mk i j v ∈ distTriang _ → Triangle.mk l u w ∈ distTriang _ → r = 0 := by
  intro L₁ L₂ L₃ e i j v l u w t t'
  obtain ⟨R,Z,hR,hZ,⟨p⟩,hz⟩ := bigJFixed_single_rank hY A r hf hr
  obtain ⟨N,d,f,tn⟩ := distinguished_cocone_triangle₁ e.hom
  have hn : IsZero N := Triangle.isZero₁_of_isIso₂ _ tn (inferInstanceAs (IsIso e.hom))
  have h₁ := bigJFixed_domain_rank hB₁ g₁ hX₁ hB₁.1 hS P₁ F₁ T₁ hf₁ hY τ₁ x
    Z E e.hom ⟨N,d,f,tn⟩ ⟨hz.iso hn⟩ 0 0 r₁ r₀ hZ hE
  have t₂ : Triangle.mk (i ≫ m.inv) (m.hom ≫ j) v ∈ distTriang _ :=
    isomorphic_distinguished _ t _ (Triangle.isoMk _ _ (Iso.refl _) m (Iso.refl _)
      (by simp) (by simp) (by simp))
  have h₂ := bigJFixed_domain_rank hB₂ g₂ hX₂ hB₂.1 hS P₂ F₂ T₂ hf₂ hY τ₂ x
    E G _ ⟨_,_,_,t₂⟩ ⟨e⟩ r₁ r₀ s₁ s₀ hE hG
  have t₃ : Triangle.mk (l ≫ m.inv) (m.hom ≫ u) w ∈ distTriang _ :=
    isomorphic_distinguished _ t' _ (Triangle.isoMk _ _ (Iso.refl _) m (Iso.refl _)
      (by simp) (by simp) (by simp))
  have h₃ := bigJFixed_domain_rank hB₃ g₃ hX₃ hB₃.1 hS P₃ F₃ T₃ hf₃ hY τ₃ x
    R G _ ⟨_,_,_,t₃⟩ ⟨p ≪≫ k⟩ r 0 s₁ s₀ hR hG
  omega

end HodgeAtoms.Stack
