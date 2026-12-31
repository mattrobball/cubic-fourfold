module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Cohomology.Basic

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

universe u

namespace HodgeAtoms

/-- If pullback along `f` is injective on Tau Ceti's singular cohomology over a field, it is
injective on the HodgeConjecture model of singular cohomology. -/
theorem cohomologyMap_injective_of_tauCeti {K : Type u} [Field K] {X Y : TopCat.{u}}
    (f : X ⟶ Y) (n : ℕ)
    (h : Function.Injective
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K) n).map f.op).hom) :
    Function.Injective (cohomologyMap K n f) := by
  obtain ⟨c, -, hnat, -⟩ := betti_hc_cochain_comparison K
  let F := HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) n
  let eX := F.mapIso (c X)
  let eY := F.mapIso (c Y)
  have hsq : F.map (TopCat.singularCochainComplexMap
      (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) f) ≫ eX.hom =
      eY.hom ≫ F.map (singularCochainComplexMap K f) := by
    simp only [eX, eY, Functor.mapIso_hom, ← F.map_comp, hnat f]
  have hsq' : ∀ u, eX.hom.hom
      (((TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K (ModuleCat.of K K) n).map f.op).hom u) =
      cohomologyMap K n f (eY.hom.hom u) := fun u =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hsq) u
  intro x x' hx
  have hinvY : ∀ z, eY.hom.hom (eY.inv.hom z) = z := fun z =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom eY.inv_hom_id) z
  have hinvX : ∀ z, eX.inv.hom (eX.hom.hom z) = z := fun z =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom eX.hom_inv_id) z
  have key : eY.inv.hom x = eY.inv.hom x' := by
    apply h
    have e := (hsq' (eY.inv.hom x)).trans
      ((congrArg _ (hinvY x)).trans (hx.trans (congrArg _ (hinvY x')).symm))
    have e' := e.trans (hsq' (eY.inv.hom x')).symm
    exact (hinvX _).symm.trans ((congrArg eX.inv.hom e').trans (hinvX _))
  exact (hinvY x).symm.trans ((congrArg eY.hom.hom key).trans (hinvY x'))

end HodgeAtoms
