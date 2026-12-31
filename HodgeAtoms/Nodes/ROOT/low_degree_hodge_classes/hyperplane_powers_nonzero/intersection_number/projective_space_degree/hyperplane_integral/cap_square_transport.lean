module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic

public section

open AlgebraicTopology CategoryTheory MonoidalCategory TauCeti

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

local notation "R" => ModuleCat.of ℚ ℚ

/-- In a commutative square `X₀ --jX→ X`, `q₀ ↓   ↓ q`, `Y₀ --jY→ Y`, let `α` be a
cohomology class on `Y` and `β` one on `X` with `q* α = β`. If the cap identity for `β` and a
class on `X` holds along `jX`, and the homology classes are related by `q`, `q₀`, then the cap
identity for `α` and its pushed-forward homology class holds along `jY`. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.cap_square_transport"]
theorem singularCapSquareTransport {X X₀ Y Y₀ : TopCat.{0}}
    (q : X ⟶ Y) (q₀ : X₀ ⟶ Y₀) (jX : X₀ ⟶ X) (jY : Y₀ ⟶ Y)
    (hsq : jX ≫ q = q₀ ≫ jY)
    (p r s : ℕ) (h : p + r = s)
    (α : Y.singularCohomology R ℚ R p) (β : X.singularCohomology R ℚ R p)
    (z : ((singularHomologyFunctor (ModuleCat.{0} ℚ) s).obj R).obj X)
    (z₀ : ((singularHomologyFunctor (ModuleCat.{0} ℚ) r).obj R).obj X₀)
    (zY : ((singularHomologyFunctor (ModuleCat.{0} ℚ) s).obj R).obj Y)
    (z₀Y : ((singularHomologyFunctor (ModuleCat.{0} ℚ) r).obj R).obj Y₀)
    (hpb : (TopCat.singularCohomologyMap q p).hom α = β)
    (hcap : (X.singularCap ℚ (λ_ R).inv (λ_ R).hom p r s h β).hom z =
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) r).obj R).map jX).hom z₀)
    (hq : (((singularHomologyFunctor (ModuleCat.{0} ℚ) s).obj R).map q).hom z = zY)
    (hq₀ : (((singularHomologyFunctor (ModuleCat.{0} ℚ) r).obj R).map q₀).hom z₀ = z₀Y) :
    (Y.singularCap ℚ (λ_ R).inv (λ_ R).hom p r s h α).hom zY =
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) r).obj R).map jY).hom z₀Y := by
  have hnat := TopCat.singularCapAddHom_naturality (R₀ := ℚ) (k := ℚ)
    (u := (λ_ R).inv) (μ := (λ_ R).hom) q h z α
  simp only [TopCat.singularCapAddHom_apply] at hnat
  have hnat2 : ((((singularHomologyFunctor (ModuleCat.{0} ℚ) r).obj R).map q).hom
      ((X.singularCap ℚ (λ_ R).inv (λ_ R).hom p r s h β).hom z)) =
      ((Y.singularCap ℚ (λ_ R).inv (λ_ R).hom p r s h α).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℚ) s).obj R).map q).hom z)) := by
    rw [← hpb]
    exact hnat
  rw [hcap, hq] at hnat2
  have e1 : ((((singularHomologyFunctor (ModuleCat.{0} ℚ) r).obj R).map (jX ≫ q)).hom z₀) =
      ((((singularHomologyFunctor (ModuleCat.{0} ℚ) r).obj R).map q).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℚ) r).obj R).map jX).hom z₀)) := by
    simp [CategoryTheory.Functor.map_comp]
  have e2 : ((((singularHomologyFunctor (ModuleCat.{0} ℚ) r).obj R).map (q₀ ≫ jY)).hom z₀) =
      ((((singularHomologyFunctor (ModuleCat.{0} ℚ) r).obj R).map jY).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℚ) r).obj R).map q₀).hom z₀)) := by
    simp [CategoryTheory.Functor.map_comp]
  rw [← e1, hsq, e2, hq₀] at hnat2
  exact hnat2.symm

end HodgeAtoms
