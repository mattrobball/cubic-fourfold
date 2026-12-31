module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cap.AbsoluteRelative
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Associativity
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative

public section

open CategoryTheory Limits MonoidalCategory

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

namespace HodgeAtoms

/-- Relative cap-cup associativity for a topological pair.

Let `P = (X, A)` be a topological pair, with rational coefficients (chain
coefficients and value coefficients both the tensor unit of `ℚ`-modules).
For an absolute class `α ∈ H^p(X; ℚ)`, a relative class
`β ∈ H^q(X, A; ℚ)`, and degrees with `p + m = n` and `q + r = m`: capping a
relative homology class first by `α` (the absolute cap product landing in
relative homology) and then by `β` (the relative cap product landing in
absolute homology) is capping by the pair cup product `α ∪ β`. This is the
pair analogue of `TopCat.singularCap_assoc`. -/
@[blueprint "codim_two_relative_cap_cup"]
theorem codim_two_relative_cap_cup
    {P : TopPair.{0}} {p q r m n : ℕ} (hp : p + m = n) (hq : q + r = m)
    (α : P.fst.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) p)
    (β : P.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) q) :
    P.absoluteSingularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
        (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p m n hp α ≫
      P.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
        (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom q r m hq β =
    P.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
      (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom (p + q) r n (by omega)
      (P.singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
        (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q (p + q) rfl α β) := by
  have hchain : ∀ (φ : ((TopCat.toSSet.obj P.fst).chainComplex
        (𝟙_ (ModuleCat.{0} ℚ))).X p ⟶ 𝟙_ (ModuleCat.{0} ℚ))
      (ψ : (P.singularChainComplex (𝟙_ (ModuleCat.{0} ℚ))).X q ⟶
        𝟙_ (ModuleCat.{0} ℚ)),
      TauCeti.ChainComplex.capChain ℚ
          (P.rightAlexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          ((TopPair.toSSetPair.obj P).chainComplexPairing
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) p m n hp φ ≫
        TauCeti.ChainComplex.capChain ℚ
          (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) q r m hq ψ =
      TauCeti.ChainComplex.capChain ℚ
          (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) (p + q) r n (by omega)
          (TauCeti.ChainComplex.cupCochain ℚ
            (P.rightAlexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q (p + q) rfl φ ψ) := by
    intro φ ψ
    refine (cancel_epi ((P.singularChainComplexπ (𝟙_ (ModuleCat.{0} ℚ))).f n)).1 ?_
    have hright := (TauCeti.ChainComplex.capChain_naturality (k := ℚ)
      (P.rightAlexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
      ((TopPair.toSSetPair.obj P).chainComplexPairing (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom)
      (P.fst.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
      ((TopCat.toSSet.obj P.fst).chainComplexPairing
        (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom)
      (P.singularChainComplexπ (𝟙_ (ModuleCat.{0} ℚ))) (𝟙 _)
      (P.singularChainComplexπ (𝟙_ (ModuleCat.{0} ℚ)))
      (P.singularChainComplexπ (𝟙_ (ModuleCat.{0} ℚ)))
      (TopPair.singularChainComplexπ_rightAlexanderWhitneyDiagonal P _)
      (SSetPair.chainComplexπ_chainComplexPairing (TopPair.toSSetPair.obj P) _).symm
      p m n hp φ).symm
    simp only [HomologicalComplex.id_f, Category.id_comp] at hright
    have hψ := TopPair.singularChainComplexπ_capChain_alexanderWhitneyDiagonal P ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom q r m hq ψ
    have hcup1 := TopPair.singularChainComplexπ_capChain_alexanderWhitneyDiagonal P ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom
      (p + q) r n (by omega)
      (TauCeti.ChainComplex.cupCochain ℚ
        (P.rightAlexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
        (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q (p + q) rfl φ ψ)
    have hcup2 := TopPair.singularChainComplexπ_f_cupCochain_rightAlexanderWhitneyDiagonal (k := ℚ)
      P (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q (p + q) rfl φ ψ
    have hcup := hcup1.trans (congrArg _ hcup2)
    refine (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) hright).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) hψ).trans <|
      (TopCat.capChain_alexanderWhitneyDiagonal_assoc P.fst ℚ hp hq φ _).trans hcup.symm
  have hcyc : ∀ (φ : (P.fst.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
        (𝟙_ (ModuleCat.{0} ℚ))).cycles p)
      (ψ : (P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
        (𝟙_ (ModuleCat.{0} ℚ))).cycles q),
      TauCeti.ChainComplex.capCycles ℚ
          (P.rightAlexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          ((TopPair.toSSetPair.obj P).chainComplexPairing
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) p m n hp φ ≫
        TauCeti.ChainComplex.capCycles ℚ
          (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) q r m hq ψ =
      TauCeti.ChainComplex.capCycles ℚ
          (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) (p + q) r n (by omega)
          (TauCeti.ChainComplex.cupCycles ℚ
            (P.rightAlexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q (p + q) rfl φ ψ) := by
    intro φ ψ
    apply (cancel_mono (((TopCat.toSSet.obj P.fst).chainComplex
      (𝟙_ (ModuleCat.{0} ℚ))).iCycles r)).1
    simp only [Category.assoc, TauCeti.ChainComplex.capCycles_i]
    rw [← Category.assoc, TauCeti.ChainComplex.capCycles_i]
    simp only [Category.assoc]
    apply congrArg ((P.singularChainComplex (𝟙_ (ModuleCat.{0} ℚ))).iCycles n ≫ ·)
    simpa only [TauCeti.ChainComplex.iCycles_cupCycles] using hchain _ _
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p α
  obtain ⟨ψ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q β
  have : Epi ((P.singularChainComplex (𝟙_ (ModuleCat.{0} ℚ))).homologyπ n) :=
    (ModuleCat.epi_iff_surjective _).2
      (HomologicalComplex.moduleCat_homologyπ_surjective _ n)
  refine (cancel_epi ((P.singularChainComplex (𝟙_ (ModuleCat.{0} ℚ))).homologyπ n)).1 ?_
  have h1 := TopPair.absoluteSingularCap_homologyπ P ℚ
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p m n hp φ
  have h2 := TopPair.singularCap_homologyπ P ℚ
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom q r m hq ψ
  have h3 := TopPair.singularCap_homologyπ P ℚ
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom (p + q) r n (by omega)
    (TauCeti.ChainComplex.cupCycles ℚ
      (P.rightAlexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
      (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q (p + q) rfl φ ψ)
  rw [TopPair.singularCup_homologyπ]
  refine (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) h1).trans <| (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) h2).trans <| (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) (hcyc φ ψ)).trans h3.symm

end HodgeAtoms
