module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_class
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
public import SymplecticGeometry.AlgebraicTopology.Cohomology.PairChangeOfCoefficients
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.cap_coefficients

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- The relative cap product over the integers does not depend on the choice of the linear
structure of the category of abelian groups. -/
private theorem singularCap_linearCongr {L L' : Linear ℤ (ModuleCat.{0} ℤ)} (hL : L = L')
    (ML : @MonoidalLinear ℤ _ (ModuleCat.{0} ℤ) _ _ L _ _)
    (ML' : @MonoidalLinear ℤ _ (ModuleCat.{0} ℤ) _ _ L' _ _) (P : TopPair.{0})
    (p q n : ℕ) (h : p + q = n)
    (α : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ P
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instRing L (ModuleCat.of ℤ (ULift.{0} ℤ)) p)
    (z : ↥(P.singularHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) n)) :
    (@TopPair.singularCap (ModuleCat.{0} ℤ) _ _ _ _ _
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) _ P ℤ Int.instRing L' ML'
        (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom
        p q n h (TopPair.singularCohomologyLinearCongr hL P
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) p α)).hom z =
      (@TopPair.singularCap (ModuleCat.{0} ℤ) _ _ _ _ _
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) _ P ℤ Int.instRing L ML
        (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom
        p q n h α).hom z := by
  cases hL
  rw [TopPair.singularCohomologyLinearCongr_def, LinearEquiv.cast_apply]
  rfl

/-- **Pushforward of a relative cap product over the complex numbers.** For a pair `P` and a map
`p₀` from its ambient space to `Y`, the pushforward along `p₀` of the cap product of the complex
images of an integral relative class `α` and an integral relative homology class `z` is the
complex image of the pushforward of the integral cap product. -/
theorem map_singularCap_complex (P : TopPair.{0}) {Y : TopCat.{0}} (p₀ : P.fst ⟶ Y)
    (ML : @MonoidalLinear ℤ _ (ModuleCat.{0} ℤ) _ _ Linear.preadditiveIntLinear _ _)
    (p q n : ℕ) (h : p + q = n)
    (α : @TopPair.singularCohomology (ModuleCat.{0} ℤ) _ _ _ P
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ Int.instRing Linear.preadditiveIntLinear
      (ModuleCat.of ℤ (ULift.{0} ℤ)) p)
    (z : ↥(P.singularHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) n)) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) q).obj
        (𝟙_ (ModuleCat.{0} ℂ))).map p₀
        (P.singularCap ℂ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom p q n h
          (((singularRelativeCoefficientChange (Int.castRingHom ℂ) P).1.2 p).hom
            (TopPair.singularCohomologyLinearCongr
              (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear)
              _ _ _ _ α))
          (SSetPair.restrictScalarsHomologyMap (Int.castRingHom ℂ)
            (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ))
            (TopPair.toSSetPair.obj P) n z)) =
      TopCat.restrictScalarsHomologyMap Y (Int.castRingHom ℂ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) q
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map p₀
          ((@TopPair.singularCap (ModuleCat.{0} ℤ) _ _ _ _ _
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (𝟙_ (ModuleCat.{0} ℤ))
            (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ))
            (ModuleCat.of ℤ (ULift.{0} ℤ)) _ P ℤ Int.instRing Linear.preadditiveIntLinear ML
            (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom
            p q n h α).hom z)) := by
  have hML' : @MonoidalLinear ℤ _ (ModuleCat.{0} ℤ) _ _ ModuleCat.instLinear _ _ := by
    let : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear
    infer_instance
  rw [← singularCap_linearCongr
    (Subsingleton.elim _ _ : Linear.preadditiveIntLinear = ModuleCat.instLinear) ML hML' P p q n h
    α z, unitors_inv_equal, unitors_equal]
  refine (congrArg (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℂ) q).obj
    (𝟙_ (ModuleCat.{0} ℂ))).map p₀) (singularCap_restrictScalarsHomologyMap P p q n h _ z)).trans ?_
  exact (ConcreteCategory.congr_hom (TopCat.restrictScalarsHomologyMap_naturality
    (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) p₀ q) _).symm

end HodgeAtoms
