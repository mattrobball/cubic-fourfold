module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.exceptional_hodge_morphism.decomposition_hodge_map.cup_by_hodge_class_power.tate_morphism_of_complex_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct DirectSum

namespace HodgeAtoms

/-- Given the rational Hodge structures in degrees `k` and `2l+k` whose pieces are the
comaps of the de Rham components, the coefficient compatibility of `cup` and the type
preservation of `cupC` imply the Tate-twisted morphism inequality. -/
@[blueprint "cup_by_hodge_class_power_tate_assembly"]
theorem cupByHodgeClassPowerTateAssembly
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (hY : «def.projective_variety» Y.left Y.hom)
    (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint Y)]
    [CompactSpace (ComplexPoint Y)] :
    let X := TopCat.of (ComplexPoint Y)
    let BQ := ModuleCat.of ℚ ℚ
    let BC := ModuleCat.of ℂ ℂ
    let HQ : ℕ → ModuleCat ℚ := fun n => X.singularCohomology BQ ℚ BQ n
    let HC : ℕ → ModuleCat ℂ := fun n => X.singularCohomology BC ℂ BC n
    let hodge := (deRhamClass (E := Fin d → ℂ) (ComplexPoint Y)).2
    let RQ := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
    let j : ∀ n : ℕ, HQ n ⟶ RQ.obj (HC n) := fun n =>
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
          (singularCochainULiftIso ℚ X).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) X).1.2 n ≫
          RQ.map ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ)
            n).mapIso (singularCochainULiftIso ℂ X).1).hom
    ∀ (φ : ∀ n : ℕ, (ℂ ⊗[ℚ] HQ n) →ₗ[ℂ] HC n)
      (hφform : ∀ n (z : ℂ) (x : HQ n),
        φ n (z ⊗ₜ[ℚ] x) = z • ((j n).hom x : HC n))
      (l k : ℕ)
      (cup : HQ k →ₗ[ℚ] HQ (2 * l + k))
      (cupC : HC k →ₗ[ℂ] HC (2 * l + k))
      (hCup : ∀ x : HQ k,
        ((j (2 * l + k)).hom (cup x) : HC (2 * l + k)) = cupC ((j k).hom x : HC k))
      (hType : ∀ (a b : ℕ) (hab : a + b = k),
        Submodule.map cupC (hab ▸ hodge a b) ≤
          ((by omega : (a + l) + (b + l) = 2 * l + k) ▸ hodge (a + l) (b + l)))
      (hfin : FiniteDimensional ℚ (HQ k))
      (hfin' : FiniteDimensional ℚ (HQ (2 * l + k)))
      (Dn : @RationalHodgeStructure (HQ k) _ _ hfin)
      (Dt : @RationalHodgeStructure (HQ (2 * l + k)) _ _ hfin')
      (hDn : ∀ (a b : ℕ) (hab : a + b = k),
        Dn.piece ((a : ℤ), (b : ℤ)) = Submodule.comap (φ k) (hab ▸ hodge a b))
      (hDn_zero : ∀ pq : ℤ × ℤ,
        pq.1 < 0 ∨ pq.2 < 0 ∨ pq.1 + pq.2 ≠ (k : ℤ) → Dn.piece pq = ⊥)
      (hDt : ∀ (p q : ℕ) (hpq : p + q = 2 * l + k),
        Dt.piece ((p : ℤ), (q : ℤ)) = Submodule.comap (φ (2 * l + k)) (hpq ▸ hodge p q))
      (hDt_zero : ∀ pq : ℤ × ℤ,
        pq.1 < 0 ∨ pq.2 < 0 ∨ pq.1 + pq.2 ≠ ((2 * l + k : ℕ) : ℤ) → Dt.piece pq = ⊥),
      ∀ pq : ℤ × ℤ,
        ((TwistInvariance.tateTwist Dn (-(l : ℤ))).piece pq).map (cup.baseChange ℂ) ≤
          Dt.piece pq := by
  intro X BQ BC HQ HC hodge RQ j φ hφform l k cup cupC hCup hType hfin hfin' Dn Dt hDn hDn_zero hDt hDt_zero
  let : FiniteDimensional ℚ (HQ k) := hfin
  let : FiniteDimensional ℚ (HQ (2 * l + k)) := hfin'
  exact tateMorphismOfComplexComparison k l Dn Dt cup cupC (φ k) (φ (2 * l + k))
    (fun x => ((j k).hom x : HC k)) (fun x => ((j (2 * l + k)).hom x : HC (2 * l + k)))
    (hφform k) (hφform (2 * l + k)) hCup
    (fun a b hab => hab ▸ hodge a b) (fun a b hab => hab ▸ hodge a b)
    hDn hDn_zero hDt hType

end HodgeAtoms
