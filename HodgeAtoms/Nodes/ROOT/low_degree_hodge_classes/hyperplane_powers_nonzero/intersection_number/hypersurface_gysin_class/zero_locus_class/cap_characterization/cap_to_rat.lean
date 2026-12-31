module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic

public section

open CategoryTheory MonoidalCategory

attribute [local instance high] ModuleCat.instLinear

namespace HodgeAtoms

/-- The Tau Ceti cap product on the same integral chains commutes with changing the
coefficient module from `ℤ` to `ℚ`: capping with the coefficient-changed class equals
the coefficient change of the integral cap product. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.cap_characterization.cap_to_rat"]
theorem capToRatTC (X : TopCat.{0}) (p q : ℕ)
    (α : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ ℤ) p)
    (z : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (p + q)).obj
      (𝟙_ (ModuleCat.{0} ℤ))).obj X) :
    (X.singularCap ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (ρ_ (ModuleCat.of ℤ ℚ)).hom
        p q (p + q) rfl
        ((HomologicalComplex.homologyMap
          (((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{0} ℤ))).linearYonedaObjMap ℤ
            (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℚ (1 : ℚ)))) p).hom α)).hom z =
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).map
        (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℚ (1 : ℚ)))).app X).hom
          ((X.singularCap ℤ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (ρ_ (ModuleCat.of ℤ ℤ)).hom
            p q (p + q) rfl α).hom z) := by
  have hu : (𝟙 (𝟙_ (ModuleCat.{0} ℤ))) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv =
      (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv ≫
        (𝟙 (𝟙_ (ModuleCat.{0} ℤ)) ⊗ₘ 𝟙 (𝟙_ (ModuleCat.{0} ℤ))) := by
    simp
  have hμ : ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℚ (1 : ℚ))) ▷
        (𝟙_ (ModuleCat.{0} ℤ))) ≫ (ρ_ (ModuleCat.of ℤ ℚ)).hom =
      ((ModuleCat.of ℤ ℤ) ◁ (𝟙 (𝟙_ (ModuleCat.{0} ℤ)))) ≫
        (ρ_ (ModuleCat.of ℤ ℤ)).hom ≫
          (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℚ (1 : ℚ))) := by
    simp
  have h := TopCat.singularCap_coefficient_naturality X ℤ
    (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv
    (ρ_ (ModuleCat.of ℤ ℤ)).hom (ρ_ (ModuleCat.of ℤ ℚ)).hom
    (𝟙 _) (𝟙 _) (𝟙 _)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℚ (1 : ℚ)))
    (ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ ℚ (1 : ℚ)))
    hu hμ p q (p + q) rfl α
  rw [TopCat.singularCohomologyChainCoefficientMap_id] at h
  have hz := ConcreteCategory.congr_hom h z
  simpa using hz

end HodgeAtoms
