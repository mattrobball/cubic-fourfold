module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Manifold
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Extension

public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Topology

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HodgeAtoms

/-- For an open embedding `j : U ⟶ M` into a compact oriented manifold `M`, every homology class
`x` of `U` is represented by a compactly supported class of `U` which extends to a cohomology
class `ξ` of `M` whose cap product with the fundamental class of `M` is the pushforward of `x`,
and which is represented by a relative class supported on a compact subset of `U`. -/
theorem exists_compactSupport_lift_duality
    {M E : Type} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    [CompactSpace M] {n : ℕ} (o : TauCeti.HomologicalOrientation M E n)
    (hn : Module.finrank ℝ E = n)
    {U : Type} [TopologicalSpace U] [T2Space U] [ChartedSpace E U]
    (j : C(U, M)) (hj : IsOpenEmbedding j)
    (q : ℕ) (hq : q ≤ n)
    (x : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj
      ((ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (ModuleCat.of ℂ ℂ))).obj
        (TopCat.of U)) :
    let L : ModuleCat.{0} ℤ :=
      (ModuleCat.restrictScalars (Int.castRingHom ℂ)).obj (ModuleCat.of ℂ ℂ)
    let T : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
    let p : ℕ := n - q
    let h : p + q = n := Nat.sub_add_cancel hq
    ∃ (K : Compacts (TopCat.of U))
      (α : (TopPair.ofSubset ((K : Set (TopCat.of U))ᶜ)).singularCohomology T ℤ L p)
      (ξ : (TopCat.of M).singularCohomology T ℤ L p),
      (o.comap hj).dualityMap hn L p q h
          (TopCat.compactSupportCohomologyι (R := T) (k := ℤ) (M := L) p K α) = x ∧
        ((TopCat.of M).singularCap ℤ (ρ_ _).inv (ρ_ L).hom p q n h ξ).hom
            (o.fundamentalClass hn) =
          ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
            (TopCat.ofHom j) x ∧
        ξ = (TopCat.compactSupportCohomologyIsoOfCompactSpace (R := T) (k := ℤ) (M := L)
          (X := TopCat.of M) p).hom
          (TopCat.compactSupportCohomologyExtend (R := T) (k := ℤ) (M := L)
            (f := TopCat.ofHom j) hj p
            (TopCat.compactSupportCohomologyι (R := T) (k := ℤ) (M := L) p K α)) := by
  intro L T p h
  have hbij := (o.comap hj).bijective_dualityMap hn L p q h
  obtain ⟨z, hz⟩ := hbij.2 x
  obtain ⟨K, hK, α, hα⟩ :=
    TopCat.exists_compactSupportCohomologyι_eq (R := T) (k := ℤ) (M := L) z ⊥
  let y : (TopCat.of M).compactSupportCohomology T ℤ L p :=
    TopCat.compactSupportCohomologyExtend (R := T) (k := ℤ) (M := L)
      (f := TopCat.ofHom j) hj p z
  let ξ : (TopCat.of M).singularCohomology T ℤ L p :=
    (TopCat.compactSupportCohomologyIsoOfCompactSpace (R := T) (k := ℤ) (M := L)
      (X := TopCat.of M) p).hom y
  refine ⟨K, α, ξ, ?_, ?_, ?_⟩
  · rw [hα]
    exact hz
  · have hy : (TopCat.compactSupportCohomologyIsoOfCompactSpace (R := T) (k := ℤ) (M := L)
        (X := TopCat.of M) p).inv ξ = y := by
      simp [ξ]
    refine (o.dualityMap_compactSupportCohomologyIsoOfCompactSpace_inv hn L p q h ξ).symm.trans ?_
    rw [hy]
    have hnat := ConcreteCategory.congr_hom
      (o.compactSupportCohomologyExtend_dualityMap hn L hj p q h) z
    have hnat' : o.dualityMap hn L p q h
        (TopCat.compactSupportCohomologyExtend (R := T) (k := ℤ) (M := L)
          (f := TopCat.ofHom j) hj p z) =
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
          (TopCat.ofHom j) ((o.comap hj).dualityMap hn L p q h z) := by
      simpa [ModuleCat.hom_comp] using hnat
    rw [hnat', hz]
  · dsimp only [ξ, y]
    rw [hα]

end HodgeAtoms

