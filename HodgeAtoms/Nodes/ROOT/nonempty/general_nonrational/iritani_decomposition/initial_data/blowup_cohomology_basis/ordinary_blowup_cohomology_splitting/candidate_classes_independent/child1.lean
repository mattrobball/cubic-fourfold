module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ComplexOrientedGysinPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- Transport the general oriented Gysin pushforward to Tau Ceti's Betti cohomology via
the cochain comparison at each end. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1"]
def bettiOrientedGysinPushforward
    (K : Type) [CommRing K] (d x : ℕ) (D X : Type) [TopologicalSpace D] [T2Space D]
    [ChartedSpace (Fin d → ℝ) D] [CompactSpace D]
    [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin x → ℝ) X] [CompactSpace X]
    (oD : TauCeti.HomologicalOrientation D (Fin d → ℝ) d)
    (oX : TauCeti.HomologicalOrientation X (Fin x → ℝ) x)
    (j : TopCat.of D ⟶ TopCat.of X) (m t : ℕ) (hshift : m + x = t + d) :
    (TopCat.of D).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) m →ₗ[K]
      (TopCat.of X).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) t :=
  let c := bettiHcCochainIso K
  let eD := ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ)
    m).mapIso (c (TopCat.of D))).toLinearEquiv
  let eX := ((HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ)
    t).mapIso (c (TopCat.of X))).toLinearEquiv
  let ht : 0 ≤ (m : ℤ) - ((d : ℤ) - (x : ℤ)) := by omega
  let hdegree : ((m : ℤ) - ((d : ℤ) - (x : ℤ))).toNat = t := by omega
  let hm : 0 ≤ (m : ℤ) := by omega
  let sourceEq :
      (if _hm : 0 ≤ (m : ℤ) then
        AlgebraicTopology.Singular.Cohomology K (TopCat.of D) (m : ℤ).toNat
      else ModuleCat.of K PUnit) =
      AlgebraicTopology.Singular.Cohomology K (TopCat.of D) m := by
    simp [hm]
  let sourceCast : AlgebraicTopology.Singular.Cohomology K (TopCat.of D) m →ₗ[K]
      ((if hm : 0 ≤ (m : ℤ) then
          AlgebraicTopology.Singular.Cohomology K (TopCat.of D) (m : ℤ).toNat
        else ModuleCat.of K PUnit : ModuleCat K) : Type) :=
    (@eqToHom (ModuleCat K) inferInstance
      (if hm : 0 ≤ (m : ℤ) then
        AlgebraicTopology.Singular.Cohomology K (TopCat.of D) (m : ℤ).toNat
      else ModuleCat.of K PUnit)
      (AlgebraicTopology.Singular.Cohomology K (TopCat.of D) m)
      sourceEq.symm).hom
  let targetCast :
      ((if ht : 0 ≤ (m : ℤ) - ((d : ℤ) - (x : ℤ)) then
          AlgebraicTopology.Singular.Cohomology K (TopCat.of X)
            ((m : ℤ) - ((d : ℤ) - (x : ℤ))).toNat
        else ModuleCat.of K PUnit : ModuleCat K) : Type) →ₗ[K]
      AlgebraicTopology.Singular.Cohomology K (TopCat.of X)
        ((m : ℤ) - ((d : ℤ) - (x : ℤ))).toNat :=
    (@eqToHom (ModuleCat K) inferInstance
      (if ht : 0 ≤ (m : ℤ) - ((d : ℤ) - (x : ℤ)) then
        AlgebraicTopology.Singular.Cohomology K (TopCat.of X)
          ((m : ℤ) - ((d : ℤ) - (x : ℤ))).toNat
      else ModuleCat.of K PUnit)
      (AlgebraicTopology.Singular.Cohomology K (TopCat.of X)
        ((m : ℤ) - ((d : ℤ) - (x : ℤ))).toNat)
      (dite_eq_left ht)).hom
  eX.symm.toLinearMap.comp
    ((@eqToHom (ModuleCat K) _ _ _
      (congrArg (fun n => AlgebraicTopology.Singular.Cohomology K (TopCat.of X) n) hdegree)).hom.comp
      (targetCast.comp ((complexOrientedGysinPushforward K d x D X oD oX j (m : ℤ)).comp
        (sourceCast.comp eD.toLinearMap))))

end HodgeAtoms
