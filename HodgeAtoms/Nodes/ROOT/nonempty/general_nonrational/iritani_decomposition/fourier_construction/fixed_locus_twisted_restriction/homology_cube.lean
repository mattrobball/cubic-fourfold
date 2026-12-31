module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.homology_transport
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers
public section
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X

/-- The cotangent maps on the four sides of a compatible cube commute
on ordinary top cohomology via the prescribed two-cell comparison. -/
theorem bigJFixed_homology_cube
    {M₁ M₂ B₁ B₂ C₁ C₂ U₁ U₂ : StackInGroupoids.{0}}
    (hM₁ : IsDeligneMumford M₁) (hM₂ : IsDeligneMumford M₂)
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (hB₁ : IsAlgebraicStack B₁) (hB₂ : IsAlgebraicStack B₂)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (p₁ : St M₁ ⟶ St B₁) (p₂ : St M₂ ⟶ St B₂)
    (q₁ : St C₁ ⟶ St B₁) (q₂ : St C₂ ⟶ St B₂)
    (π₁ : St U₁ ⟶ St M₁) (ρ₁ : St U₁ ⟶ St C₁) (π₂ : St U₂ ⟶ St M₂) (ρ₂ : St U₂ ⟶ St C₂)
    (e₁ : π₁ ≫ p₁ ≅ ρ₁ ≫ q₁) (e₂ : π₂ ≫ p₂ ≅ ρ₂ ≫ q₂)
    (τ : St M₂ ⟶ St M₁) (i : St B₂ ⟶ St B₁) (iC : St C₂ ⟶ St C₁) (θ : St U₂ ⟶ St U₁)
    (c : τ ≫ p₁ ≅ p₂ ≫ i) (eC : iC ≫ q₁ ≅ q₂ ≫ i)
    (cell : θ ≫ π₁ ≅ π₂ ≫ τ) (eρ : θ ≫ ρ₁ ≅ ρ₂ ≫ iC)
    (hpt : ∀ T x,
      (p₁.app T).toFunctor.map ((cell.hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (P₁ : RelativeDmCotangentPresentation p₁) (P₂ : RelativeDmCotangentPresentation p₂)
    (R₁ : RelativeDmCotangentPresentation ρ₁) (R₂ : RelativeDmCotangentPresentation ρ₂)
    (n : ℤ) (hL : (P₁.cotangentObject hM₁ hB₁).IsLE n)
    (hJ : (P₂.cotangentObject hM₂ hB₂).IsLE n)
    (hK : (R₁.cotangentObject hU₁ hC₁).IsLE n) :
    let t := inducedEtaleRingedToposMorphism τ hM₁ hM₂
    let a := inducedEtaleRingedToposMorphism π₂ hM₂ hU₂
    let m := inducedEtaleRingedToposMorphism π₁ hM₁ hU₁
    let s := inducedEtaleRingedToposMorphism θ hU₁ hU₂
    let b := (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i c P₁ P₂).val
    let d := (RelativeDmCotangentDescent hM₁ hU₁ hB₁ hC₁ p₁ ρ₁ π₁ q₁ e₁ P₁ R₁).val
    let v := (RelativeDmCotangentDescent hM₂ hU₂ hB₂ hC₂ p₂ ρ₂ π₂ q₂ e₂ P₂ R₂).val
    let w := (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ iC eρ R₁ R₂).val
    let κ := (etaleModuleCompIso τ π₂ hM₁ hM₂ hU₂).symm ≪≫
      (etaleModuleTwoIso cell hM₁ hU₂).symm ≪≫ etaleModuleCompIso π₁ θ hM₁ hU₁ hU₂
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules U₂) n
    (modulePullback.{1} _ _ a).map ((derivedPullbackTopHomologyIso t _ n hL).inv ≫
        (DerivedCategory.homologyFunctor _ n).map b) ≫
        (derivedPullbackTopHomologyIso a _ n hJ).inv ≫ H.map v =
      κ.hom.app ((DerivedCategory.homologyFunctor _ n).obj (P₁.cotangentObject hM₁ hB₁)) ≫
        (modulePullback.{1} _ _ s).map ((derivedPullbackTopHomologyIso m _ n hL).inv ≫
          (DerivedCategory.homologyFunctor _ n).map d) ≫
          (derivedPullbackTopHomologyIso s _ n hK).inv ≫ H.map w := by
  intro t a m s b d v w κ H
  exact bigJFixed_homology_transport hM₁ hM₂ hU₁ hU₂ τ π₂ π₁ θ cell n hL hJ hK b v d w
    (relativeDmCotangentDescent_cube_pullback hM₁ hM₂ hU₁ hU₂ hB₁ hB₂ hC₁ hC₂
      p₁ p₂ q₁ q₂ π₁ ρ₁ π₂ ρ₂ e₁ e₂ τ i iC θ c eC cell eρ hpt P₁ P₂ R₁ R₂)
end HodgeAtoms.Stack
