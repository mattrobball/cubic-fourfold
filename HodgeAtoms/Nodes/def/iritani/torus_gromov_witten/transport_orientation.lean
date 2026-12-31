module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2
import HodgeAtoms.Nodes.«def».concept.poincare_dual.child2.api.coefficient_fundamental_class_value
import TauCeti.Geometry.Manifold.PullbackGroupoid

public noncomputable section

open CategoryTheory AlgebraicTopology.Singular TauCeti

namespace HodgeAtoms

/-- Equip a finite approximation presented by a homeomorphism from an oriented
compact manifold with the transported orientation, simultaneously for all coefficients. -/
theorem exists_borelOrientation_of_homeomorph (n : ℕ)
    (M N : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Fin n → ℝ) M] [TopologicalSpace N]
    (o : HomologicalOrientation M (Fin n → ℝ) n) (e : M ≃ₜ N) :
    ∃ (h : T2Space N) (c : CompactSpace N) (a : ChartedSpace (Fin n → ℝ) N)
      (o' : @HomologicalOrientation N (Fin n → ℝ) _ h _ _ _ a n),
      ∀ (R : Type) [CommRing R],
        homologyMap R n (TopCat.ofHom e.toContinuousMap) (coefficientFundamentalClass R n M o) =
          @coefficientFundamentalClass R _ n N _ h a c o' := by
  let : T2Space N := e.symm.isEmbedding.t2Space
  let : CompactSpace N := ⟨by
    rw [← e.range_eq_univ]
    exact isCompact_range e.continuous⟩
  let : ChartedSpace (Fin n → ℝ) N := e.symm.pullbackChartedSpace
  let o' := o.comap e.symm.isOpenEmbedding
  refine ⟨inferInstance, inferInstance, inferInstance, o', ?_⟩
  intro R _
  rw [coefficientFundamentalClass_value, coefficientFundamentalClass_value]
  refine ((generalChainCoefficientChange.2.1 (Int.castRingHom R)).2.2.2.2.2.2.2.2.2.2.2.2.1
      (TopCat.of M) (TopCat.of N) (TopCat.ofHom e.toContinuousMap) n
      ((uliftIntHomologyIso (TopCat.of M) n).hom (o.fundamentalClass (Module.finrank_fin_fun ℝ)))).symm.trans ?_
  apply congrArg ((generalChainCoefficientChange.1 (Int.castRingHom R)).2.2.2.1 (TopCat.of N) n)
  have hnat := ConcreteCategory.congr_hom
    (homologyMap_comp_uliftIntHomologyIso_hom (TopCat.ofHom e.toContinuousMap) n)
    (o.fundamentalClass (Module.finrank_fin_fun ℝ))
  refine hnat.symm.trans ?_
  apply congrArg (uliftIntHomologyIso (TopCat.of N) n).hom
  refine (HomologicalOrientation.mapFundamentalClass_def o (Module.finrank_fin_fun ℝ) e.toContinuousMap).symm.trans ?_
  rw [← HomologicalOrientation.mapFundamentalClass_comap_comp o (Module.finrank_fin_fun ℝ)
      e.symm e.toContinuousMap]
  have he : e.toContinuousMap.comp e.symm.toContinuousMap = ContinuousMap.id N := by
    ext x
    exact e.apply_symm_apply x
  rw [he, HomologicalOrientation.mapFundamentalClass_id]

end HodgeAtoms
