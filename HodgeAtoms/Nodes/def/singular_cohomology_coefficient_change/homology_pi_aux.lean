module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Coefficient change at a cycle

For a chain map `p` between a cochain complex over `k` and the restriction of scalars of a
cochain complex over `k'` along a ring homomorphism `φ : k →+* k'`, a cycle `z` in degree `n`
has a corresponding cycle `w` in the target, compatible with the inclusions of cycles into
cochains and with the quotient maps to homology.
-/

@[expose] public section

open CategoryTheory

universe u

namespace HodgeAtoms

/-- Cycle under a coefficient-change chain map: for a ring homomorphism `φ : k →+* k'`, a
cochain complex `D` over `k`, a cochain complex `D'` over `k'`, and a chain map `p` from `D`
to the restriction of scalars of `D'` along `φ`, every cycle `z` of `D` in degree `n` has a
cycle `w` of `D'` in degree `n` whose underlying cochain is `p` applied to the underlying
cochain of `z`, and whose homology class agrees with that of `z` under the homology map of
`p` and the map of homology isomorphisms. -/
@[blueprint "def.singular_cohomology_coefficient_change.homology_pi_aux"]
theorem coefficientChange_homologyπ_aux {k k' : Type} [Ring k] [Ring k']
    (φ : k →+* k') {α : Type*} [AddRightCancelSemigroup α] [One α]
    (D : CochainComplex (ModuleCat.{u} k) α) (D' : CochainComplex (ModuleCat.{u} k') α)
    (p : D ⟶ ((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex
      (ComplexShape.up α)).obj D') (n : α) (z : (D.sc n).cycles) :
    ∃ w : (D'.sc n).cycles, (D'.sc n).iCycles.hom w = (p.f n).hom ((D.sc n).iCycles.hom z) ∧
      (HomologicalComplex.homologyMap p n ≫
        ((D'.sc n).mapHomologyIso (ModuleCat.restrictScalars.{u} φ)).hom).hom
          ((D.sc n).homologyπ.hom z) = (D'.sc n).homologyπ.hom w := by
  let R := ModuleCat.restrictScalars.{u} φ
  refine ⟨((D'.sc n).mapCyclesIso R).hom.hom
    ((HomologicalComplex.cyclesMap p n).hom z), ?_, ?_⟩
  · have h1 : HomologicalComplex.cyclesMap p n ≫ ((D'.sc n).mapCyclesIso R).hom ≫
        R.map (D'.sc n).iCycles = (D.sc n).iCycles ≫ p.f n :=
      (congrArg (fun g => HomologicalComplex.cyclesMap p n ≫ g)
        ((D'.sc n).mapCyclesIso_hom_iCycles R)).trans
        (HomologicalComplex.cyclesMap_i p n)
    exact congrArg (fun g => g.hom z) h1
  · have h2 : (D.sc n).homologyπ ≫ HomologicalComplex.homologyMap p n ≫
        ((D'.sc n).mapHomologyIso R).hom =
      HomologicalComplex.cyclesMap p n ≫ ((D'.sc n).mapCyclesIso R).hom ≫
        R.map (D'.sc n).homologyπ :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (fun g => g ≫ ((D'.sc n).mapHomologyIso R).hom)
          (HomologicalComplex.homologyπ_naturality p n)).trans
          ((Category.assoc _ _ _).trans
            (congrArg (fun g => HomologicalComplex.cyclesMap p n ≫ g)
              (ShortComplex.homologyπ_mapHomologyIso_hom (D'.sc n) R))))
    exact congrArg (fun g => g.hom z) h2

end HodgeAtoms
