module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import Other.AlgebraicTopology.Singular.Cap.Naturality
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicTopology.Singular

universe u

namespace HodgeAtoms

/-- The cohomology comparison intertwines the two Alexander–Whitney cap products. -/
@[blueprint "singular_cap_cohomology_model_comparison"]
theorem singularCapCohomologyModelComparison (K : Type u) [Field K] (Y : TopCat.{u})
    (p q : ℕ) (α : Y.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) p)
    (z : Homology K Y (p + q)) :
    let c := Classical.choose (betti_hc_cochain_comparison K) Y
    let e := (HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) p).mapIso c
    (Y.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
        p q (p + q) rfl α).hom z =
      standardCapCohomologyLinear K Y p q (e.hom.hom α) z := by
  classical
  intro c e
  -- Cycle representatives for `α` and `z` (via `homologyπ` surjectivity).
  obtain ⟨Φ, hΦ⟩ :=
    HomologicalComplex.moduleCat_homologyπ_surjective
      (Y.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)) p α
  obtain ⟨Ξ, hΞ⟩ :=
    HomologicalComplex.moduleCat_homologyπ_surjective
      ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of K K)) (p + q) z
  -- Both caps equal the homology class of the same chain-level cap cycle.
  have hTau : (Y.singularCap K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
        p q (p + q) rfl α).hom z =
      (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of K K)).homologyπ q).hom
        (((TauCeti.ChainComplex.capCycles K
          (Y.alexanderWhitneyDiagonal (λ_ (ModuleCat.of K K)).inv)
          ((TopCat.toSSet.obj Y).chainComplexPairing (λ_ (ModuleCat.of K K)).hom)
          p q (p + q) rfl Φ).hom Ξ)) := by
    have hM := TopCat.singularCap_homologyπ (R := ModuleCat.of K K) (S := ModuleCat.of K K)
      (T := ModuleCat.of K K) (M := ModuleCat.of K K) (P := ModuleCat.of K K) Y K
      (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom p q (p + q) rfl Φ
    have hΞe := ConcreteCategory.congr_hom hM Ξ
    rw [← hΦ, ← hΞ]
    exact hΞe
  have hStd : standardCapCohomologyLinear K Y p q (e.hom.hom α) z =
      (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of K K)).homologyπ q).hom
        (((TauCeti.ChainComplex.capCycles K
          (Y.alexanderWhitneyDiagonal (λ_ (ModuleCat.of K K)).inv)
          ((TopCat.toSSet.obj Y).chainComplexPairing (λ_ (ModuleCat.of K K)).hom)
          p q (p + q) rfl Φ).hom Ξ)) := by
    -- Kernel representative for `α` obtained from `Φ`.
    set φ₀ := (((Y.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).sc p).moduleCatCyclesIso).hom Φ
    have hφ₀ : (((Y.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).sc p).moduleCatHomologyClass φ₀) = α := by
      have h := ShortComplex.π_moduleCatCyclesIso_hom_apply
        (S := (Y.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).sc p) Φ
      have hclass : (((Y.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).sc p).moduleCatHomologyClass φ₀) =
          (((Y.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).sc p).moduleCatHomologyIso.inv).hom (Submodule.Quotient.mk φ₀) := rfl
      rw [hclass, ← h]
      have hcan := ConcreteCategory.congr_hom
        (CategoryTheory.Iso.hom_inv_id
          ((Y.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).sc p).moduleCatHomologyIso)
        ((Y.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).homologyπ p Φ)
      exact hcan.trans hΦ
    -- Transfer along `c`: `e α` as an explicit HodgeConjecture class.
    set φ₁ := ShortComplex.moduleCatKerMap ((HomologicalComplex.shortComplexFunctor (ModuleCat K) (ComplexShape.up ℕ) p).map c.hom) φ₀
    have heα : e.hom.hom α = ((AlgebraicTopology.Singular.SingularCochainComplex K Y).sc p).moduleCatHomologyClass φ₁ := by
      have hB := (Classical.choose_spec (betti_hc_cochain_comparison K)).2.2.2.2 p
      have h1 := hB.2.1 Y φ₀ 0 (by simp)
      rw [← hφ₀]
      exact h1.1
    -- Transfer along the dual iso: `equiv.symm (e α)` as an explicit dual class.
    set φ₂ := ShortComplex.moduleCatKerMap (HomologicalComplex.linearDualCochainComplexScIso (AlgebraicTopology.Singular.SingularChainComplex K Y) p).hom φ₁
    have ha : (AlgebraicTopology.Singular.cochainCohomologyEquiv K Y p).symm (e.hom.hom α) =
        ((((AlgebraicTopology.Singular.SingularChainComplex K Y).sc p).linearDual).moduleCatHomologyClass φ₂) := by
      have hIso : (AlgebraicTopology.Singular.cochainCohomologyEquiv K Y p).symm (e.hom.hom α) =
          (CategoryTheory.ShortComplex.homologyMap (HomologicalComplex.linearDualCochainComplexScIso (AlgebraicTopology.Singular.SingularChainComplex K Y) p).hom).hom (e.hom.hom α) := by
        simp [AlgebraicTopology.Singular.cochainCohomologyEquiv, CategoryTheory.ShortComplex.homologyMapIso_hom]
      rw [hIso, heα]
      exact ShortComplex.moduleCatHomologyClass_naturality _ _
    -- The cap of that representative.
    set coc := AlgebraicTopology.Simplicial.cohomologyCycleToCocycle K p φ₂
    set F := AlgebraicTopology.Simplicial.capShortComplexHom K p q coc.1 coc.2
    have hCap : AlgebraicTopology.Singular.capCohomologyLinear K Y p q
        ((((AlgebraicTopology.Singular.SingularChainComplex K Y).sc p).linearDual).moduleCatHomologyClass φ₂) z =
        AlgebraicTopology.Simplicial.cohomologyCycleCapLinear K p q φ₂ z := by
      have hclass2 : ((((AlgebraicTopology.Singular.SingularChainComplex K Y).sc p).linearDual).moduleCatHomologyClass φ₂) =
          ((AlgebraicTopology.Singular.SingularChainComplex K Y).sc p).linearDual.moduleCatHomologyIso.inv (Submodule.Quotient.mk φ₂) := rfl
      rw [hclass2]
      have hOC := AlgebraicTopology.Simplicial.capCohomologyLinear_on_cycle (R := K) (X := TopCat.toSSet.obj Y) p q φ₂
      have hOCe := LinearMap.congr_fun hOC z
      exact hOCe
    have hCH : AlgebraicTopology.Simplicial.cohomologyCycleCapLinear K p q φ₂ z =
        (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of K K)).homologyπ q).hom
          ((CategoryTheory.ShortComplex.cyclesMap F).hom Ξ) := by
      change AlgebraicTopology.Simplicial.capHomologyMap K p q coc.1 coc.2 z = _
      have hM2 := AlgebraicTopology.Simplicial.capHomologyMap_on_cycles (R := K) (X := TopCat.toSSet.obj Y) p q coc.1 coc.2
      have hΞe2 := ConcreteCategory.congr_hom hM2 Ξ
      rw [← hΞ]
      exact hΞe2
    have hCycles : CategoryTheory.ShortComplex.cyclesMap F =
        (TauCeti.ChainComplex.capCycles K
          (Y.alexanderWhitneyDiagonal (λ_ (ModuleCat.of K K)).inv)
          ((TopCat.toSSet.obj Y).chainComplexPairing (λ_ (ModuleCat.of K K)).hom)
          p q (p + q) rfl Φ) := by
      apply (cancel_mono (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of K K)).sc q).iCycles).mp
      have h1 := AlgebraicTopology.Simplicial.capCyclesMap_i (R := K) (X := TopCat.toSSet.obj Y) p q coc.1 coc.2
      rw [show F = AlgebraicTopology.Simplicial.capShortComplexHom K p q coc.1 coc.2 from rfl, h1]
      change ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of K K)).iCycles (p + q) ≫
          AlgebraicTopology.Simplicial.capHom K p q coc.1 =
        (TauCeti.ChainComplex.capCycles K
          (Y.alexanderWhitneyDiagonal (λ_ (ModuleCat.of K K)).inv)
          ((TopCat.toSSet.obj Y).chainComplexPairing (λ_ (ModuleCat.of K K)).hom)
          p q (p + q) rfl Φ) ≫
          ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of K K)).iCycles q
      have h2 := TauCeti.ChainComplex.capCycles_i (D :=
        Y.alexanderWhitneyDiagonal (λ_ (ModuleCat.of K K)).inv) (a :=
        (TopCat.toSSet.obj Y).chainComplexPairing (λ_ (ModuleCat.of K K)).hom) p q (p + q) rfl Φ
      rw [h2]
      congr 1
      -- Functional identity: the standard cocycle is `Φ`'s cochain.
      have hBeti1 := (Classical.choose_spec (betti_hc_cochain_comparison K)).1 Y p φ₀.1
      have hIso : (HomologicalComplex.linearDualCochainComplexScIso (AlgebraicTopology.Singular.SingularChainComplex K Y) p).hom.τ₂ = 𝟙 _ := by
        cat_disch
      have hFun : coc.1 = ((Y.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles p Φ).hom := by
        have hA : coc.1 = φ₂.1 := rfl
        have hB : φ₂.1 = φ₁.1 := by
          show (ShortComplex.moduleCatKerMap (HomologicalComplex.linearDualCochainComplexScIso (AlgebraicTopology.Singular.SingularChainComplex K Y) p).hom φ₁).1 = _
          simp [ShortComplex.moduleCatKerMap, hIso]
          rfl
        have hC : φ₁.1 = (c.hom).f p φ₀.1 := by
          show (ShortComplex.moduleCatKerMap ((HomologicalComplex.shortComplexFunctor (ModuleCat K) (ComplexShape.up ℕ) p).map c.hom) φ₀).1 = _
          simp [ShortComplex.moduleCatKerMap, HomologicalComplex.shortComplexFunctor_map_τ₂]
        have hD : φ₀.1 = ((Y.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles p Φ) := by
          show (((Y.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).sc p).moduleCatCyclesIso.hom Φ).1 = _
          have h := ShortComplex.moduleCatCyclesIso_hom_i_apply
            (S := (Y.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).sc p) Φ
          exact h
        rw [hA, hB, hC, hD]
        rw [hD] at hBeti1
        exact hBeti1
      -- Chain-level cap identity.
      rw [hFun]
      have hCapChain (φ : ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of K K)).X p ⟶
            ModuleCat.of K K) :
          AlgebraicTopology.Simplicial.capHom K p q φ.hom =
            TauCeti.ChainComplex.capChain K
              (Y.alexanderWhitneyDiagonal (λ_ (ModuleCat.of K K)).inv)
              ((TopCat.toSSet.obj Y).chainComplexPairing (λ_ (ModuleCat.of K K)).hom)
              p q (p + q) rfl φ := by
        apply SSet.chainComplex_hom_ext
        intro σ
        rw [TopCat.ιChainComplex_capChain_alexanderWhitneyDiagonal,
          AlgebraicTopology.Simplicial.iota_capHom]
        have hfront : SimplexCategory.subinterval (n := p + q) 0 p (by omega) =
            AlgebraicTopology.Simplicial.frontInclusion p q := by
          ext i
          simp [SimplexCategory.subinterval, AlgebraicTopology.Simplicial.frontInclusion]
        have hback : SimplexCategory.subinterval (n := p + q) p q (by omega) =
            AlgebraicTopology.Simplicial.backInclusion p q := by
          ext i
          simp [SimplexCategory.subinterval, AlgebraicTopology.Simplicial.backInclusion, Nat.add_comm]
        rw [hfront, hback]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        have apply_eq {M : ModuleCat K} (f : (ModuleCat.of K K) ⟶ M) (y : K) :
            f.hom y = y • f.hom 1 := by
          rw [← map_smul, smul_eq_mul, mul_one]
        let a : (ModuleCat.of K K) ⟶ (ModuleCat.of K K) :=
          (TopCat.toSSet.obj Y).ιChainComplex
            (AlgebraicTopology.Simplicial.frontFace (TopCat.toSSet.obj Y) σ) ≫ φ
        let b : (ModuleCat.of K K) ⟶
            ((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of K K)).X q :=
          (TopCat.toSSet.obj Y).ιChainComplex
            (AlgebraicTopology.Simplicial.backFace (TopCat.toSSet.obj Y) σ)
        change x • (φ.hom (AlgebraicTopology.Simplicial.chainOfSimplex K
            (AlgebraicTopology.Simplicial.frontFace (TopCat.toSSet.obj Y) σ)) •
            AlgebraicTopology.Simplicial.chainOfSimplex K
            (AlgebraicTopology.Simplicial.backFace (TopCat.toSSet.obj Y) σ)) =
          b.hom ((λ_ (ModuleCat.of K K)).hom.hom ((a ▷ (ModuleCat.of K K)).hom
            ((λ_ (ModuleCat.of K K)).inv.hom x)))
        rw [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
          ModuleCat.MonoidalCategory.whiskerRight_apply,
          ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
        rw [apply_eq b, smul_eq_mul, mul_comm, mul_smul]
        rfl
      exact hCapChain ((Y.singularCochainComplex (ModuleCat.of K K) K (ModuleCat.of K K)).iCycles p Φ)
    change AlgebraicTopology.Singular.capCohomologyLinear K Y p q
        ((AlgebraicTopology.Singular.cochainCohomologyEquiv K Y p).symm (e.hom.hom α)) z =
      (((TopCat.toSSet.obj Y).chainComplex (ModuleCat.of K K)).homologyπ q).hom
        ((TauCeti.ChainComplex.capCycles K
          (Y.alexanderWhitneyDiagonal (λ_ (ModuleCat.of K K)).inv)
          ((TopCat.toSSet.obj Y).chainComplexPairing (λ_ (ModuleCat.of K K)).hom)
          p q (p + q) rfl Φ).hom Ξ)
    rw [ha, hCap, hCH, hCycles]
  rw [hTau, hStd]

end HodgeAtoms
