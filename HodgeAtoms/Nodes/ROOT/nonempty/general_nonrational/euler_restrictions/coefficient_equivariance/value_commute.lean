module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.dual_product_commute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.correlator_series_constr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product_value_public.restrictedProductValue

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- If a linear automorphism `g` of total complex cohomology preserves the pairing and the
restricted correlator series, and `g ⊗ id` fixes `ε`, then every scalar coefficient of the
restricted product `ε ⋆_x -` commutes with `g`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.value_commute"]
theorem restrictedProductValue_coefficient_commute
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1) (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))
    (PB : Σ' B : LinearMap.BilinForm ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n), B.Nondegenerate)
    (g : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) ≃ₗ[ℂ]
      ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
    (hBg : ∀ x y, PB.1 (g x) (g y) = PB.1 x y)
    (hc : ∀ x y z, restrictedCorrelatorSeries Y A hA s m φ (g x) (g y) (g z) =
      restrictedCorrelatorSeries Y A hA s m φ x y z)
    (ε : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) ⊗[ℂ]
      TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap A))
    (hε : ∀ G : ((⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) ⊗[ℂ]
          TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y.structureMap))
            (energyOnEffectiveNumericalClasses Y.structureMap A)) →
          ((⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) ⊗[ℂ]
          TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            (↥(effectiveNumericalCurveClasses Y.structureMap))
            (energyOnEffectiveNumericalClasses Y.structureMap A)),
        (∀ x r, G (x ⊗ₜ[ℂ] r) = g x ⊗ₜ[ℂ] r) → (∀ a b, G (a + b) = G a + G b) → G ε = ε)
    (f : TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
        (↥(effectiveNumericalCurveClasses Y.structureMap))
        (energyOnEffectiveNumericalClasses Y.structureMap A) →ₗ[ℂ] ℂ)
    (v : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :
    g (TensorProduct.rid ℂ _ (TensorProduct.map LinearMap.id f
        (restrictedProductValue Y A hA s m φ L e PB ε (v ⊗ₜ[ℂ] 1)))) =
      TensorProduct.rid ℂ _ (TensorProduct.map LinearMap.id f
        (restrictedProductValue Y A hA s m φ L e PB ε (g v ⊗ₜ[ℂ] 1))) := by
  unfold restrictedProductValue
  refine restrictedFiniteDualProduct_coefficient_commute e PB.1 PB.2 _ g hBg ?_ ε hε f
    (fun t => TensorProduct.rid ℂ _ (TensorProduct.map LinearMap.id f t)) ?_ ?_ v
  rotate_left
  · intro x r
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul]
  · intro a b
    simp only [map_add]
  intro x y z
  refine (restrictedCorrelatorSeries_eq_of_basis Y A hA s m φ L e _ ?_ (g x) (g y) (g z)).trans
    ((hc x y z).trans (restrictedCorrelatorSeries_eq_of_basis Y A hA s m φ L e _ ?_ x y z).symm)
  · intro a b k
    simp only [Module.Basis.constr_basis]
  · intro a b k
    simp only [Module.Basis.constr_basis]

end HodgeAtoms
