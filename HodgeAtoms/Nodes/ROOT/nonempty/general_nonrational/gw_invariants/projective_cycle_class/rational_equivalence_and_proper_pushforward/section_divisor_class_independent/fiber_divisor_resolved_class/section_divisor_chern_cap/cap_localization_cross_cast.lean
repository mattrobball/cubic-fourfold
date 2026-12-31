module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.Shuffle
public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import SymplecticGeometry.AlgebraicTopology.Singular.RelativeClass
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
import SymplecticGeometry.Algebra.Homology.Additive

public section

open CategoryTheory AlgebraicTopology Limits MonoidalCategory HomologicalComplex
open scoped Simplicial MonoidalCategory

namespace HodgeAtoms

private theorem shuffleChain_step {p' q' a b n : ℕ}
    (g : (Δ[p'] : SSet.{0}) ⊗ Δ[q'] ⟶ (Δ[a] : SSet.{0}) ⊗ Δ[b])
    (c : ((Δ[p'] : SSet.{0}) ⊗ Δ[q']) _⦋n⦌ →₀ ℤ) {K : Type} [CommRing K] (T : ModuleCat.{0} K) :
    Finsupp.linearCombination ℤ
          (fun ρ => ((Δ[p'] : SSet.{0}) ⊗ Δ[q']).ιChainComplex (R := T) ρ) c ≫
        (SSet.chainComplexMap g T).f n ≫ SSet.stdSimplex.prodConeChain a b T n =
      Finsupp.linearCombination ℤ
        (fun ρ => ((Δ[a] : SSet.{0}) ⊗ Δ[b]).ιChainComplex (R := T) ρ)
        (c.mapDomain fun ρ => SSet.stdSimplex.prodCone (g.app _ ρ)) := by
  rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, Preadditive.sum_comp, Preadditive.zsmul_comp,
    SSet.ι_chainComplexMap_f_assoc, SSet.stdSimplex.ιChainComplex_prodConeChain, Function.comp]

private theorem shuffleChain_expansion (n p q : ℕ) (h : p + q = n) :
    ∃ c : ((Δ[p] : SSet.{0}) ⊗ Δ[q]) _⦋n⦌ →₀ ℤ,
      ∀ (K : Type) [CommRing K] (T : ModuleCat.{0} K),
        SSet.shuffleChain T p q n h = Finsupp.linearCombination ℤ
          (fun ρ => ((Δ[p] : SSet.{0}) ⊗ Δ[q]).ιChainComplex (R := T) ρ) c := by
  induction n generalizing p q with
  | zero =>
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    let x : ((Δ[0] : SSet.{0}) ⊗ Δ[0]) _⦋0⦌ :=
      (SSet.stdSimplex.obj₀Equiv.symm 0, SSet.stdSimplex.obj₀Equiv.symm 0)
    refine ⟨Finsupp.single x 1, fun K _ T => ?_⟩
    rw [Finsupp.linearCombination_single, one_smul]
    exact SSet.shuffleChain_zero_zero T h x
  | succ n ih =>
    match p, q, h with
    | 0, 0, h => exact absurd h (by omega)
    | p + 1, 0, h =>
      obtain ⟨c, hc⟩ := ih p 0 (by omega)
      refine ⟨c.mapDomain fun ρ => SSet.stdSimplex.prodCone
        ((SSet.stdSimplex.δ 0 ▷ (Δ[0] : SSet.{0})).app _ ρ), fun K _ T => ?_⟩
      rw [SSet.shuffleChain_succ_zero, hc K T, shuffleChain_step]
    | 0, q + 1, h =>
      obtain ⟨c, hc⟩ := ih 0 q (by omega)
      refine ⟨c.mapDomain fun ρ => SSet.stdSimplex.prodCone
        (((Δ[0] : SSet.{0}) ◁ SSet.stdSimplex.δ 0).app _ ρ), fun K _ T => ?_⟩
      rw [SSet.shuffleChain_zero_succ, hc K T, shuffleChain_step]
    | p + 1, q + 1, h =>
      obtain ⟨c, hc⟩ := ih p (q + 1) (by omega)
      obtain ⟨d, hd⟩ := ih (p + 1) q (by omega)
      refine ⟨(c.mapDomain fun ρ => SSet.stdSimplex.prodCone
          ((SSet.stdSimplex.δ 0 ▷ (Δ[q + 1] : SSet.{0})).app _ ρ)) +
        (-1 : ℤ) ^ (p + 1) • (d.mapDomain fun ρ => SSet.stdSimplex.prodCone
          (((Δ[p + 1] : SSet.{0}) ◁ SSet.stdSimplex.δ 0).app _ ρ)), fun K _ T => ?_⟩
      rw [SSet.shuffleChain_succ_succ, hc K T, hd K T, shuffleChain_step, shuffleChain_step,
        map_add, map_smul]

private theorem relClass_tmul_cross {K : Type} [CommRing K] (T : ModuleCat.{0} K) (μ : T ⊗ T ≅ T)
    {X Y : TopCat.{0}} (A : Set X) (B : Set Y) (p q n : ℕ) (h : (p + 1) + (q + 1) = n)
    (σ : (TopCat.toSSet.obj X) _⦋p + 1⦌)
    (hσ : ∀ i, Set.range (X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i σ)) ⊆
      Set.range (TopPair.ofSubset A).map)
    (τ : (TopCat.toSSet.obj Y) _⦋q + 1⦌)
    (hτ : ∀ i, Set.range (Y.toSSetObjEquiv _ ((TopCat.toSSet.obj Y).δ i τ)) ⊆
      Set.range (TopPair.ofSubset B).map) :
    ∃ z : T ⟶ ((TopPair.ofSubset (SemiCartesianMonoidalCategory.fst X Y ⁻¹' A ∪
        SemiCartesianMonoidalCategory.snd X Y ⁻¹' B)).singularChainComplex T).cycles n,
      z ≫ HomologicalComplex.iCycles _ n =
          SSet.shuffleChain T (p + 1) (q + 1) n h ≫
            (SSet.chainComplexMap ((SSet.yonedaEquiv.symm σ ⊗ₘ SSet.yonedaEquiv.symm τ) ≫
              Functor.LaxMonoidal.μ TopCat.toSSet X Y) T).f n ≫
            (TopPair.singularChainComplexπOfSubset T _).f n ∧
        ((TopPair.ofSubset A).relClass T σ hσ ⊗ₘ (TopPair.ofSubset B).relClass T τ hτ) ≫
            X.singularHomologyCrossRelPair Y A B T T (p + 1) (q + 1) n h ≫
            TopPair.singularHomologyCoefficientMap μ.hom _ n =
          μ.hom ≫ z ≫ HomologicalComplex.homologyπ _ n := by
  have hrel : ∀ {Z : TopCat.{0}} (C : Set Z) (m : ℕ) (ρ : (TopCat.toSSet.obj Z) _⦋m + 1⦌)
      (hρ : ∀ i, Set.range (Z.toSSetObjEquiv _ ((TopCat.toSSet.obj Z).δ i ρ)) ⊆
        Set.range (TopPair.ofSubset C).map),
      ∃ y : T ⟶ ((TopPair.ofSubset C).singularChainComplex T).cycles (m + 1),
        y ≫ HomologicalComplex.iCycles _ (m + 1) =
            (TopCat.toSSet.obj Z).ιChainComplex ρ ≫
              (TopPair.singularChainComplexπOfSubset T C).f (m + 1) ∧
          (TopPair.ofSubset C).relClass T ρ hρ = y ≫ HomologicalComplex.homologyπ _ (m + 1) := by
    intro Z C m ρ hρ
    erw [TopPair.relClass_def, SSetPair.relClass_def]
    exact ⟨_, HomologicalComplex.liftCycles_i _ _ _ _ _, rfl⟩
  obtain ⟨y, hy, hy'⟩ := hrel A p σ hσ
  obtain ⟨w, hw, hw'⟩ := hrel B q τ hτ
  refine ⟨μ.inv ≫ (y ⊗ₘ w) ≫
    HomologicalComplex.cyclesCross _ _ (p + 1) (q + 1) n h ≫
    HomologicalComplex.cyclesMap (X.shufflePair Y A B T T) n ≫
    HomologicalComplex.cyclesMap (((SSetPair.chainComplexFunctor (ModuleCat.{0} K)).map μ.hom).app
      (TopPair.toSSetPair.obj _)) n, ?_, ?_⟩
  · have hnat : (TopPair.singularChainComplexπOfSubset (T ⊗ T)
          (SemiCartesianMonoidalCategory.fst X Y ⁻¹' A ∪
            SemiCartesianMonoidalCategory.snd X Y ⁻¹' B)).f n ≫
          (((SSetPair.chainComplexFunctor (ModuleCat.{0} K)).map μ.hom).app
            (TopPair.toSSetPair.obj _)).f n =
        (((SSet.chainComplexFunctor (ModuleCat.{0} K)).map μ.hom).app _).f n ≫
          (TopPair.singularChainComplexπOfSubset T _).f n := by
      have hπ := TopPair.singularChainComplexπ_coefficient_naturality (TopPair.ofSubset
        (SemiCartesianMonoidalCategory.fst X Y ⁻¹' A ∪
          SemiCartesianMonoidalCategory.snd X Y ⁻¹' B)) μ.hom
      rw [TauCeti.singularChainComplexFunctor_map_app] at hπ
      exact (congrArg (fun φ => φ.f n) hπ).symm
    have hshuffle := congrArg (fun φ => φ.f n)
      (TopCat.singularChainComplexπOfSubset_tensorHom_singularChainComplexπOfSubset_shufflePair
        X Y A B T T)
    simp only [HomologicalComplex.comp_f] at hshuffle
    have hι : (y ⊗ₘ w) ≫ HomologicalComplex.cyclesCross _ _ (p + 1) (q + 1) n h ≫
          HomologicalComplex.iCycles _ n =
        ((TopCat.toSSet.obj X).ιChainComplex σ ⊗ₘ (TopCat.toSSet.obj Y).ιChainComplex τ) ≫
          HomologicalComplex.ιTensorObj _ _ (p + 1) (q + 1) n h ≫
          (HomologicalComplex.tensorHom (TopPair.singularChainComplexπOfSubset T A)
            (TopPair.singularChainComplexπOfSubset T B)).f n := by
      rw [HomologicalComplex.cyclesCross_iCycles, tensorHom_comp_tensorHom_assoc, hy, hw,
        ← tensorHom_comp_tensorHom_assoc]
      congr 1
      exact (HomologicalComplex.ι_tensorHom _ _ _ _ _ _).symm
    have hcoeff : ∀ {K₁ K₂ : SSet.{0}} (g : K₁ ⟶ K₂),
        (SSet.chainComplexMap g (T ⊗ T)).f n ≫
            (((SSet.chainComplexFunctor (ModuleCat.{0} K)).map μ.hom).app K₂).f n =
          (((SSet.chainComplexFunctor (ModuleCat.{0} K)).map μ.hom).app K₁).f n ≫
            (SSet.chainComplexMap g T).f n := fun g =>
      congrArg (fun φ => φ.f n)
        (((SSet.chainComplexFunctor (ModuleCat.{0} K)).map μ.hom).naturality g)
    simp only [Category.assoc, HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i_assoc]
    erw [reassoc_of% hι]
    erw [reassoc_of% hshuffle]
    rw [hnat,
      TopCat.ιChainComplex_tensorHom_ιChainComplex_shuffle_f_assoc, reassoc_of% (hcoeff _),
      SSet.shuffleChain_chainComplexFunctor_map_app_f_assoc, Iso.inv_hom_id_assoc]
  · rw [hy', hw', ← tensorHom_comp_tensorHom_assoc, TopCat.singularHomologyCrossRelPair_def,
      Category.assoc, HomologicalComplex.homologyπ_tensorHom_homologyCross_assoc]
    simp only [Category.assoc, Iso.hom_inv_id_assoc,
      TopPair.singularHomologyCoefficientMap, HomologicalComplex.homologyπ_naturality,
      HomologicalComplex.homologyπ_naturality_assoc]

/-- The product of the relative classes of two simplices, with integral coefficients, maps to the
product of the classes of the same simplices with rational coefficients. -/
@[blueprint "HodgeAtoms.intCast_relClass_cross"]
theorem intCast_relClass_cross {X Y : TopCat.{0}} (A : Set X) (B : Set Y) (p q n : ℕ)
    (h : (p + 1) + (q + 1) = n) (σ : (TopCat.toSSet.obj X) _⦋p + 1⦌)
    (hσ : ∀ i, Set.range (X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i σ)) ⊆
      Set.range (TopPair.ofSubset A).map)
    (τ : (TopCat.toSSet.obj Y) _⦋q + 1⦌)
    (hτ : ∀ i, Set.range (Y.toSSetObjEquiv _ ((TopCat.toSSet.obj Y).δ i τ)) ⊆
      Set.range (TopPair.ofSubset B).map) :
    (SSetPair.intCastHomologyMap ℚ (TopPair.toSSetPair.obj (TopPair.ofSubset
          (SemiCartesianMonoidalCategory.fst X Y ⁻¹' A ∪
            SemiCartesianMonoidalCategory.snd X Y ⁻¹' B))) n).hom
        ((TopPair.singularHomologyCoefficientMap (ModuleCat.uliftTensorSelfIso ℤ).hom _ n).hom
          ((X.singularHomologyCrossRelPair Y A B (ModuleCat.of ℤ (ULift.{0} ℤ))
              (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + 1) (q + 1) n h).hom
            (((TopPair.ofSubset A).relClass (ModuleCat.of ℤ (ULift.{0} ℤ)) σ hσ).hom
                (ULift.up 1) ⊗ₜ
              ((TopPair.ofSubset B).relClass (ModuleCat.of ℤ (ULift.{0} ℤ)) τ hτ).hom
                (ULift.up 1)))) =
      (TopPair.singularHomologyCoefficientMap (λ_ (ModuleCat.of ℚ ℚ)).hom _ n).hom
        ((X.singularHomologyCrossRelPair Y A B (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ)
            (p + 1) (q + 1) n h).hom
          (((TopPair.ofSubset A).relClass (ModuleCat.of ℚ ℚ) σ hσ).hom (1 : ℚ) ⊗ₜ
            ((TopPair.ofSubset B).relClass (ModuleCat.of ℚ ℚ) τ hτ).hom (1 : ℚ))) := by
  obtain ⟨c, hc⟩ := shuffleChain_expansion n (p + 1) (q + 1) h
  obtain ⟨z, hz, hz'⟩ := relClass_tmul_cross (ModuleCat.of ℤ (ULift.{0} ℤ))
    (ModuleCat.uliftTensorSelfIso ℤ) A B p q n h σ hσ τ hτ
  obtain ⟨w, hw, hw'⟩ := relClass_tmul_cross (ModuleCat.of ℚ ℚ)
    (λ_ (ModuleCat.of ℚ ℚ)) A B p q n h σ hσ τ hτ
  have u1 : (ModuleCat.uliftTensorSelfIso ℤ).hom (ULift.up 1 ⊗ₜ ULift.up 1) = ULift.up 1 := by
    rw [ModuleCat.uliftTensorSelfIso_hom_tmul, ULift.down_up, mul_one]
  have u2 : (λ_ (ModuleCat.of ℚ ℚ)).hom ((1 : ℚ) ⊗ₜ (1 : ℚ)) = (1 : ℚ) := by
    erw [ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
    exact one_smul ℚ (1 : ℚ)
  have e1 : (TopPair.singularHomologyCoefficientMap (ModuleCat.uliftTensorSelfIso ℤ).hom _ n).hom
      ((X.singularHomologyCrossRelPair Y A B (ModuleCat.of ℤ (ULift.{0} ℤ))
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (p + 1) (q + 1) n h).hom
        (((TopPair.ofSubset A).relClass (ModuleCat.of ℤ (ULift.{0} ℤ)) σ hσ).hom (ULift.up 1) ⊗ₜ
          ((TopPair.ofSubset B).relClass (ModuleCat.of ℤ (ULift.{0} ℤ)) τ hτ).hom
            (ULift.up 1))) =
      (z ≫ HomologicalComplex.homologyπ _ n).hom (ULift.up 1) :=
    (ConcreteCategory.congr_hom hz' (ULift.up 1 ⊗ₜ ULift.up 1)).trans
      (congrArg (z ≫ HomologicalComplex.homologyπ _ n).hom u1)
  have e2 : (TopPair.singularHomologyCoefficientMap (λ_ (ModuleCat.of ℚ ℚ)).hom _ n).hom
      ((X.singularHomologyCrossRelPair Y A B (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ)
          (p + 1) (q + 1) n h).hom
        (((TopPair.ofSubset A).relClass (ModuleCat.of ℚ ℚ) σ hσ).hom (1 : ℚ) ⊗ₜ
          ((TopPair.ofSubset B).relClass (ModuleCat.of ℚ ℚ) τ hτ).hom (1 : ℚ))) =
      (w ≫ HomologicalComplex.homologyπ _ n).hom (1 : ℚ) :=
    (ConcreteCategory.congr_hom hw' ((1 : ℚ) ⊗ₜ (1 : ℚ))).trans
      (congrArg (w ≫ HomologicalComplex.homologyπ _ n).hom u2)
  rw [e1, e2]
  -- The two cycles are the same combination of simplices.
  have hchain : z ≫ HomologicalComplex.iCycles _ n ≫
        (SSetPair.intCastChainMap ℚ (TopPair.toSSetPair.obj (TopPair.ofSubset
          (SemiCartesianMonoidalCategory.fst X Y ⁻¹' A ∪
            SemiCartesianMonoidalCategory.snd X Y ⁻¹' B)))).f n =
      ModuleCat.uliftUnitToRestrictScalars (algebraMap ℤ ℚ) ≫
        (ModuleCat.restrictScalars (algebraMap ℤ ℚ)).map
          (w ≫ HomologicalComplex.iCycles _ n) := by
    rw [reassoc_of% hz, hw, hc ℤ, hc ℚ]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Preadditive.sum_comp, Preadditive.zsmul_comp,
      SSet.ι_chainComplexMap_f_assoc, Functor.map_sum, Functor.map_zsmul, Preadditive.comp_sum,
      Preadditive.comp_zsmul]
    refine Finset.sum_congr rfl fun ρ _ => congrArg _ ?_
    erw [SSetPair.chainComplexπ_f_intCastChainMap_f]
    rw [SSet.intCastChainMap_def]
    erw [SSet.ιChainComplex_restrictScalarsChainMap_f_assoc]
    rw [Functor.map_comp]
    rfl
  have hπ := SSetPair.homologyπ_intCastHomologyMap (k := ℚ) (TopPair.toSSetPair.obj
    (TopPair.ofSubset (SemiCartesianMonoidalCategory.fst X Y ⁻¹' A ∪
      SemiCartesianMonoidalCategory.snd X Y ⁻¹' B))) n
  have hfinal : z ≫ HomologicalComplex.homologyπ _ n ≫
        SSetPair.intCastHomologyMap ℚ (TopPair.toSSetPair.obj (TopPair.ofSubset
          (SemiCartesianMonoidalCategory.fst X Y ⁻¹' A ∪
            SemiCartesianMonoidalCategory.snd X Y ⁻¹' B))) n =
      ModuleCat.uliftUnitToRestrictScalars (algebraMap ℤ ℚ) ≫
        (ModuleCat.restrictScalars (algebraMap ℤ ℚ)).map
          (w ≫ HomologicalComplex.homologyπ _ n) := by
    rw [hπ, Functor.map_comp, ← Category.assoc (ModuleCat.uliftUnitToRestrictScalars _),
      ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← cancel_mono ((ModuleCat.restrictScalars (algebraMap ℤ ℚ)).map
      (HomologicalComplex.iCycles _ n)), Category.assoc, Category.assoc, Category.assoc,
      HomologicalComplex.cyclesMap_comp_mapCyclesIso_hom_comp_map_iCycles, ← Functor.map_comp]
    exact hchain
  have u3 : ModuleCat.uliftUnitToRestrictScalars (algebraMap ℤ ℚ) (ULift.up 1) = (1 : ℚ) := by
    rw [ModuleCat.uliftUnitToRestrictScalars_apply, ULift.down_up, map_one]
  exact (ConcreteCategory.congr_hom hfinal (ULift.up 1)).trans
    (congrArg (w ≫ HomologicalComplex.homologyπ _ n).hom u3)

end HodgeAtoms
