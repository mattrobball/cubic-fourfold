module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.exceptional_gysin_self_intersection.codim_two_relative_cap_cup
public import TauCeti.AlgebraicTopology.Cohomology.Cap.AbsoluteRelative
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Associativity
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

public section

open CategoryTheory Limits MonoidalCategory

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

namespace HodgeAtoms

/-- Cap products with an absolute class and a relative class commute when the relative
class has even degree.

Let `P = (X, A)` be a topological pair, with rational coefficients. For an absolute class
`α ∈ H^a(X; ℚ)`, a relative class `τ ∈ H^c(X, A; ℚ)` with `c` even, and a relative homology
class `μ ∈ H_N(X, A; ℚ)`: first capping `μ` by `α` (landing in relative homology) and then
by `τ`, or first by `τ` (landing in absolute homology) and then by `α`, gives the same class
in `H_(N-a-c)(X; ℚ)`. The first order is `codim_two_relative_cap_cup`; the second order is
the mirror associativity along the (left) relative Alexander–Whitney diagonal, and the two
cup products agree by graded commutativity since `c` is even. -/
@[blueprint "codim_two_cap_commute"]
theorem codim_two_cap_commute {P : TopPair.{0}} {a c r m s N : ℕ} (hc : Even c)
    (h1 : a + m = N) (h2 : c + r = m) (h3 : c + s = N) (h4 : a + r = s)
    (α : P.fst.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) a)
    (τ : P.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) c)
    (μ : @TopPair.singularHomology (ModuleCat.{0} ℚ) _ _ _ P (𝟙_ (ModuleCat.{0} ℚ)) _ N) :
    P.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
        (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c r m h2 τ
        (P.absoluteSingularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom a m N h1 α μ)
      = P.fst.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom a r s h4 α
          (P.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c s N h3 τ μ) := by
  obtain rfl : m = N - a := by omega
  obtain rfl : r = N - a - c := by omega
  obtain rfl : s = N - c := by omega
  have hN : a + c ≤ N := by omega
  have hchain : ∀ (φ : (P.singularChainComplex (𝟙_ (ModuleCat.{0} ℚ))).X c ⟶
        𝟙_ (ModuleCat.{0} ℚ))
      (ψ : ((TopCat.toSSet.obj P.fst).chainComplex (𝟙_ (ModuleCat.{0} ℚ))).X a ⟶
        𝟙_ (ModuleCat.{0} ℚ)),
      TauCeti.ChainComplex.capChain ℚ
          (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) c (N - c) N (by omega) φ ≫
        TauCeti.ChainComplex.capChain ℚ
          (P.fst.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) a (N - a - c) (N - c) (by omega) ψ =
      TauCeti.ChainComplex.capChain ℚ
          (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) (c + a) (N - a - c) N (by omega)
          (TauCeti.ChainComplex.cupCochain ℚ
            (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c a (c + a) rfl φ ψ) := by
    intro φ ψ
    refine (cancel_epi ((P.singularChainComplexπ (𝟙_ (ModuleCat.{0} ℚ))).f N)).1 ?_
    have hφ := TopPair.singularChainComplexπ_capChain_alexanderWhitneyDiagonal P ℚ
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c (N - c) N (by omega) φ
    have hcupπ : (P.singularChainComplexπ (𝟙_ (ModuleCat.{0} ℚ))).f (c + a) ≫
        TauCeti.ChainComplex.cupCochain ℚ
          (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c a (c + a) rfl φ ψ =
        TauCeti.ChainComplex.cupCochain ℚ
          (P.fst.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c a (c + a) rfl
          ((P.singularChainComplexπ (𝟙_ (ModuleCat.{0} ℚ))).f c ≫ φ) ψ :=
      (TauCeti.ChainComplex.cupCochain_naturality (k := ℚ)
        (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
        (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom
        (P.fst.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
        (P.singularChainComplexπ (𝟙_ (ModuleCat.{0} ℚ)))
        (P.singularChainComplexπ (𝟙_ (ModuleCat.{0} ℚ))) (𝟙 _)
        (TopPair.singularChainComplexπ_alexanderWhitneyDiagonal P
          (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv) c a (c + a) rfl φ ψ).symm
    have hcup := (TopPair.singularChainComplexπ_capChain_alexanderWhitneyDiagonal P ℚ
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom (c + a) (N - a - c) N
      (by omega) (TauCeti.ChainComplex.cupCochain ℚ
        (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
        (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c a (c + a) rfl φ ψ)).trans (congrArg _ hcupπ)
    refine (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) hφ).trans <|
      (TopCat.capChain_alexanderWhitneyDiagonal_assoc P.fst ℚ (by omega : c + (N - c) = N)
        (by omega : a + (N - a - c) = N - c)
        ((P.singularChainComplexπ (𝟙_ (ModuleCat.{0} ℚ))).f c ≫ φ) ψ).trans hcup.symm
  have hcyc : ∀ (φ : (P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
        (𝟙_ (ModuleCat.{0} ℚ))).cycles c)
      (ψ : (P.fst.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
        (𝟙_ (ModuleCat.{0} ℚ))).cycles a),
      TauCeti.ChainComplex.capCycles ℚ
          (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) c (N - c) N (by omega) φ ≫
        TauCeti.ChainComplex.capCycles ℚ
          (P.fst.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) a (N - a - c) (N - c) (by omega) ψ =
      TauCeti.ChainComplex.capCycles ℚ
          (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) (c + a) (N - a - c) N (by omega)
          (TauCeti.ChainComplex.cupCycles ℚ
            (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c a (c + a) rfl φ ψ) := by
    intro φ ψ
    apply (cancel_mono (((TopCat.toSSet.obj P.fst).chainComplex
      (𝟙_ (ModuleCat.{0} ℚ))).iCycles (N - a - c))).1
    simp only [Category.assoc, TauCeti.ChainComplex.capCycles_i]
    rw [← Category.assoc, TauCeti.ChainComplex.capCycles_i]
    simp only [Category.assoc]
    apply congrArg ((P.singularChainComplex (𝟙_ (ModuleCat.{0} ℚ))).iCycles N ≫ ·)
    simpa only [TauCeti.ChainComplex.iCycles_cupCycles] using hchain _ _
  have hassoc :
      P.fst.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom a (N - a - c) (N - c) (by omega) α
          (P.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c (N - c) N (by omega) τ μ)
        = P.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom (c + a) (N - a - c) N (by omega)
            (TauCeti.ChainComplex.cup ℚ
              (P.alexanderWhitneyDiagonal (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
              (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c a (c + a) (by omega) τ α) μ := by
    obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ c τ
    obtain ⟨ψ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ a α
    have h1 := TopPair.singularCap_homologyπ P ℚ
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c (N - c) N (by omega) φ
    have h2 := TopCat.singularCap_homologyπ P.fst ℚ
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom a (N - a - c) (N - c)
      (by omega) ψ
    have h3 := TopPair.singularCap_homologyπ P ℚ
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom (c + a) (N - a - c) N
      (by omega) (TauCeti.ChainComplex.cupCycles ℚ
        (P.alexanderWhitneyDiagonal (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
        (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c a (c + a) rfl φ ψ)
    have hcupπ : TauCeti.ChainComplex.cup ℚ
          (P.alexanderWhitneyDiagonal (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c a (c + a) (by omega)
          ((P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
            (𝟙_ (ModuleCat.{0} ℚ))).homologyπ c φ)
          ((P.fst.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
            (𝟙_ (ModuleCat.{0} ℚ))).homologyπ a ψ)
        = (P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
            (𝟙_ (ModuleCat.{0} ℚ))).homologyπ (c + a)
            (TauCeti.ChainComplex.cupCycles ℚ
              (P.alexanderWhitneyDiagonal (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
              (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c a (c + a) rfl φ ψ) :=
      TauCeti.ChainComplex.cup_homologyπ _ _ _ _ _ _ φ ψ
    have huiso : (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv = (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv :=
      congrArg Iso.inv (Iso.ext unitors_equal)
    have hcupdiag : TauCeti.ChainComplex.cupCycles ℚ
          (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c a (c + a) rfl φ ψ =
        TauCeti.ChainComplex.cupCycles ℚ
          (P.alexanderWhitneyDiagonal (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c a (c + a) rfl φ ψ := by
      rw [huiso]
    have hmorph : (P.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c (N - c) N (by omega)
          ((P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
            (𝟙_ (ModuleCat.{0} ℚ))).homologyπ c φ)) ≫
        (P.fst.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom a (N - a - c) (N - c) (by omega)
          ((P.fst.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
            (𝟙_ (ModuleCat.{0} ℚ))).homologyπ a ψ))
        = P.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom (c + a) (N - a - c) N (by omega)
            (TauCeti.ChainComplex.cup ℚ
              (P.alexanderWhitneyDiagonal (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
              (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c a (c + a) (by omega)
              ((P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
                (𝟙_ (ModuleCat.{0} ℚ))).homologyπ c φ)
              ((P.fst.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
                (𝟙_ (ModuleCat.{0} ℚ))).homologyπ a ψ)) := by
      refine (cancel_epi ((P.singularChainComplex (𝟙_ (ModuleCat.{0} ℚ))).homologyπ N)).1 ?_
      rw [hcupπ]
      refine (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) h1).trans <|
        (Category.assoc _ _ _).trans <|
        (congrArg (_ ≫ ·) h2).trans <|
        (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) (hcyc φ ψ)).trans <|
        (congrArg (fun x => TauCeti.ChainComplex.capCycles ℚ
            (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
            ((TopCat.toSSet.obj TopPair.fst).chainComplexPairing
              (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) (c + a) (N - a - c) N (by omega) x ≫
          HomologicalComplex.homologyπ ((TopCat.toSSet.obj TopPair.fst).chainComplex
            (𝟙_ (ModuleCat.{0} ℚ))) (N - a - c)) hcupdiag).trans
        h3.symm
    have hcongr := ConcreteCategory.congr_hom hmorph μ
    simpa only [ConcreteCategory.comp_apply] using hcongr
  have hμ : (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom ≫
      (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom = (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom := by
    have h := braiding_leftUnitor (𝟙_ (ModuleCat.{0} ℚ))
    rwa [unitors_equal] at h
  have hβ : (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom = 𝟙 _ :=
    (cancel_mono (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom).1 (hμ.trans (Category.id_comp _).symm)
  have hu : (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫
      (β_ (𝟙_ (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ))).hom =
      (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv := by
    rw [hβ, Category.comp_id]
    exact congrArg Iso.inv (Iso.ext unitors_equal)
  have hgrad : TauCeti.ChainComplex.cup ℚ
        (P.alexanderWhitneyDiagonal (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
        (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom c a (c + a) (by omega) τ α
      = P.singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom a c (c + a) (by omega) α τ := by
    have h := TopPair.singularCup_gradedComm (k := ℚ) P hu hμ (show a + c = c + a by omega) α τ
    rw [Even.neg_one_pow (hc.mul_left a), one_smul] at h
    exact h
  have hrel :=
    ConcreteCategory.congr_hom (codim_two_relative_cap_cup (P := P)
      (p := a) (q := c) (r := N - a - c) (m := N - a) (n := N) (by omega) (by omega) α τ) μ
  simp only [ConcreteCategory.comp_apply] at hrel
  rw [hrel, hassoc, hgrad]
  have hdeg : ∀ (n : ℕ) (e1 : a + c = n) (e2 : n + (N - a - c) = N),
      P.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom n (N - a - c) N e2
          (P.singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom a c n e1 α τ)
        = P.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom (a + c) (N - a - c) N (by omega)
            (P.singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
              (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom a c (a + c) rfl α τ) := by
    intro n e1 e2
    subst e1
    rfl
  exact ConcreteCategory.congr_hom (hdeg (c + a) (by omega) (by omega)).symm μ

end HodgeAtoms
