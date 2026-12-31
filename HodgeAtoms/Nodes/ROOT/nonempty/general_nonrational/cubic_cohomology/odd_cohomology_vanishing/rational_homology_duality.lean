module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.AlgebraicTopology.Cohomology.IntegralComparison
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HodgeAtoms

/-- On a compact oriented topological `n`-manifold `M`, if singular homology with
coefficients in a field `K` vanishes in degree `p`, then it vanishes in the
complementary degree `q`, where `p + q = n`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_cohomology.odd_cohomology_vanishing.rational_homology_duality"]
theorem homology_isZero_of_complementary
    {K : Type} [Field K] {M E : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (_o : TauCeti.HomologicalOrientation M E n) (_hn : Module.finrank ℝ E = n)
    (p q : ℕ) (_hpq : p + q = n)
    (_h : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat K) p).obj
      (ModuleCat.of K K)).obj (TopCat.of M))) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat K) q).obj
      (ModuleCat.of K K)).obj (TopCat.of M)) := by
  have h_iso := poincareCapIsomorphism _o _hn K p q _hpq
  haveI hsub_p : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat K) p).obj
      (ModuleCat.of K K)).obj (TopCat.of M) : ModuleCat K) :=
    ModuleCat.subsingleton_of_isZero _h
  haveI hdual : Subsingleton (Module.Dual K (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat K) p).obj (ModuleCat.of K K)).obj (TopCat.of M) : ModuleCat K)) :=
    ⟨fun f g => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  haveI hcohSub := (TopCat.singularCohomologyDualEquiv (k := K)
      (TopCat.of M) p).toEquiv.subsingleton
  have hcohK : IsZero ((TopCat.of M).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) p) :=
    ModuleCat.isZero_of_subsingleton _
  have hcohLeft : IsZero ((TopCat.of M).singularCohomology (ModuleCat.of K K) ℤ
      (ModuleCat.of K K) p) := by
    rw [← HomologicalComplex.exactAt_iff_isZero_homology
      ((TopCat.of M).singularCochainComplex (ModuleCat.of K K) ℤ (ModuleCat.of K K)) p]
    rw [← HomologicalComplex.exactAt_iff_isZero_homology
      ((TopCat.of M).singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)) p] at hcohK
    cases p with
    | zero =>
      have hiff0 : ((TopCat.of M).singularCochainComplex (ModuleCat.of K K) ℤ
          (ModuleCat.of K K)).ExactAt 0 ↔
        ((TopCat.of M).singularCochainComplex (ModuleCat.of K K) K
          (ModuleCat.of K K)).ExactAt 0 :=
        (ChainComplex.exactAt_linearYonedaObj_zero_iff ℤ _ _).trans
          (ChainComplex.exactAt_linearYonedaObj_zero_iff K _ _).symm
      exact hiff0.mpr hcohK
    | succ n =>
      have hiffS : ((TopCat.of M).singularCochainComplex (ModuleCat.of K K) ℤ
          (ModuleCat.of K K)).ExactAt (n + 1) ↔
        ((TopCat.of M).singularCochainComplex (ModuleCat.of K K) K
          (ModuleCat.of K K)).ExactAt (n + 1) :=
        (ChainComplex.exactAt_linearYonedaObj_succ_iff ℤ _ _ n).trans
          (ChainComplex.exactAt_linearYonedaObj_succ_iff K _ _ n).symm
      exact hiffS.mpr hcohK
  have hcohInt : IsZero ((TopCat.of M).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
      (ModuleCat.of ℤ ((ModuleCat.of K K : ModuleCat K))) p) :=
    (TauCeti.singularCohomologyIntegralIso K (ModuleCat.of K K) (TopCat.of M)
      p).isZero_iff.mp hcohLeft
  have hPdom : IsZero ((TopCat.of M).singularCohomology (𝟙_ (ModuleCat ℤ)) ℤ
      (ModuleCat.of ℤ K) p) := hcohInt
  haveI hsubPdom := ModuleCat.subsingleton_of_isZero hPdom
  haveI hsubPcod := @Equiv.subsingleton.symm _ _ (Equiv.ofBijective _ h_iso) hsubPdom
  have hPcod : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) q).obj
      (ModuleCat.of ℤ K)).obj (TopCat.of M)) :=
    ModuleCat.isZero_of_subsingleton _
  have hcoeff : (ModuleCat.of ℤ K) =
      ((ModuleCat.restrictScalars (Int.castRingHom K)).obj (ModuleCat.of K K)) := by
    congr
    exact Subsingleton.elim _ _
  rw [hcoeff] at hPcod
  exact (CategoryTheory.Functor.isZero_singularHomologyFunctor_iff
    (ModuleCat.restrictScalars (Int.castRingHom K)) (ModuleCat.of K K) q
    (TopCat.of M)).mp hPcod

end HodgeAtoms
