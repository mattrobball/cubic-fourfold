module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Associativity
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicTopology

universe u

namespace HodgeAtoms.Nodes

/-- Representative (chain-level) form of the class-level cap/cup evaluation identity: for a
space `X`, a commutative ring `k` and singular cochains `φ` of degree `p` and `ψ` of degree `q`
with values in `k`, evaluating `ψ` on the cap product `x ⌢ φ` of a singular `n`-chain
(`p + q = n`) is evaluating the Alexander--Whitney cup product `φ ⌣ ψ` on `x`:
`⟨ψ, x ⌢ φ⟩ = ⟨φ ⌣ ψ, x⟩`. Cap and cup are Tau Ceti's, along the Alexander--Whitney diagonal
with the unit coefficient pairing. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.singular_cap_product.aw_evaluation.class_identity.class_level_cap_cup_identity"]
theorem classLevelCapCupIdentity (X : TopCat.{u}) (k : Type u) [CommRing k] {p q n : ℕ}
    (h : p + q = n)
    (φ : ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{u} k))).X p ⟶ 𝟙_ (ModuleCat.{u} k))
    (ψ : ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{u} k))).X q ⟶ 𝟙_ (ModuleCat.{u} k)) :
    TauCeti.ChainComplex.capChain k
        (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{u} k))).inv)
        ((TopCat.toSSet.obj X).chainComplexPairing (ρ_ (𝟙_ (ModuleCat.{u} k))).hom)
        p q n h φ ≫ ψ =
      TauCeti.ChainComplex.cupCochain k
        (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{u} k))).inv)
        (ρ_ (𝟙_ (ModuleCat.{u} k))).hom p q n h φ ψ := by
  subst h
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, TopCat.ιChainComplex_capChain_alexanderWhitneyDiagonal,
    TopCat.ιChainComplex_cupCochain_alexanderWhitneyDiagonal]
  apply ConcreteCategory.hom_ext
  intro x
  let a : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) :=
    (TopCat.toSSet.obj X).ιChainComplex
      ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op σ) ≫ φ
  let b : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k) :=
    (TopCat.toSSet.obj X).ιChainComplex
      ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op σ) ≫ ψ
  have apply_eq {M : ModuleCat.{u} k} (f : 𝟙_ (ModuleCat.{u} k) ⟶ M) (y : k) :
      f y = y • f 1 := by
    rw [← map_smul]
    simp
  change b ((ModuleCat.Hom.hom (ρ_ (𝟙_ (ModuleCat.{u} k))).hom)
      ((ModuleCat.Hom.hom (a ▷ 𝟙_ (ModuleCat.{u} k)))
        ((ModuleCat.Hom.hom (λ_ (𝟙_ (ModuleCat.{u} k))).inv) x))) =
    (ModuleCat.Hom.hom (ρ_ (𝟙_ (ModuleCat.{u} k))).hom)
      ((ModuleCat.Hom.hom (a ⊗ₘ b))
        ((ModuleCat.Hom.hom (λ_ (𝟙_ (ModuleCat.{u} k))).inv) x))
  simp only [ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]
  rw [apply_eq a 1, apply_eq b, apply_eq b x]
  simp only [smul_eq_mul, one_mul]
  ring

/-- **Cap/cup/Kronecker evaluation identity** (Alexander--Whitney): for a space `X`, a
commutative ring `k`, singular cohomology classes `α ∈ Hᵖ(X; k)`, `β ∈ H^q(X; k)` and
`p + q = n`, evaluating `β` on the cap product `x ⌢ α` of a homology class `x ∈ Hₙ(X; k)` is
evaluating the cup product `α ⌣ β` on `x`: `⟨β, x ⌢ α⟩ = ⟨α ⌣ β, x⟩`. Stated with Tau Ceti's
`TopCat.singularCap`, `TopCat.singularCup` and `TopCat.singularKronecker`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.singular_cap_product.aw_evaluation.class_identity"]
theorem singularCapCupClassIdentity (X : TopCat.{u}) (k : Type u) [CommRing k] {p q n : ℕ}
    (h : p + q = n)
    (α : X.singularCohomology (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) p)
    (β : X.singularCohomology (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k)) q) :
    X.singularCap k (λ_ (𝟙_ (ModuleCat.{u} k))).inv (ρ_ (𝟙_ (ModuleCat.{u} k))).hom
        p q n h α ≫ X.singularKronecker k q β =
      X.singularKronecker k n
        (X.singularCup k (λ_ (𝟙_ (ModuleCat.{u} k))).inv (ρ_ (𝟙_ (ModuleCat.{u} k))).hom
          p q n h α β) := by
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p α
  obtain ⟨ψ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q β
  let πn := ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{u} k))).homologyπ n
  let πq := ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{u} k))).homologyπ q
  let _ : Epi πn := (ModuleCat.epi_iff_surjective πn).2 <| by
    dsimp only [πn]
    exact HomologicalComplex.moduleCat_homologyπ_surjective _ n
  apply (cancel_epi πn).1
  have hφ : πn ≫
      X.singularCap k (λ_ (𝟙_ (ModuleCat.{u} k))).inv (ρ_ (𝟙_ (ModuleCat.{u} k))).hom p q n h
        ((X.singularCochainComplex (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k))).homologyπ p φ) =
      TauCeti.ChainComplex.capCycles k (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{u} k))).inv)
          ((TopCat.toSSet.obj X).chainComplexPairing (ρ_ (𝟙_ (ModuleCat.{u} k))).hom) p q n h φ ≫ πq := by
    dsimp only [πn, πq]
    exact TopCat.singularCap_homologyπ X k _ _ p q n h φ
  have hψ : πq ≫ X.singularKronecker k q
        ((X.singularCochainComplex (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k))).homologyπ q ψ) =
      ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{u} k))).iCycles q ≫
        (X.singularCochainComplex (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k))).iCycles q ψ := by
    dsimp only [πq]
    exact TopCat.singularKronecker_homologyπ X k q ψ
  let χ := TauCeti.ChainComplex.cupCycles k (X.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{u} k))).inv)
    (ρ_ (𝟙_ (ModuleCat.{u} k))).hom p q n h φ ψ
  have hcup : X.singularCup k (λ_ (𝟙_ (ModuleCat.{u} k))).inv (ρ_ (𝟙_ (ModuleCat.{u} k))).hom p q n h
        ((X.singularCochainComplex (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k))).homologyπ p φ)
        ((X.singularCochainComplex (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k))).homologyπ q ψ) =
      (X.singularCochainComplex (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k))).homologyπ n χ := by
    dsimp only [χ]
    exact TopCat.singularCup_homologyπ X k _ _ p q n h φ ψ
  have hχ : πn ≫ X.singularKronecker k n
        ((X.singularCochainComplex (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k))).homologyπ n χ) =
      ((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{u} k))).iCycles n ≫
        (X.singularCochainComplex (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k))).iCycles n χ := by
    dsimp only [πn]
    exact TopCat.singularKronecker_homologyπ X k n χ
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  erw [hφ]
  erw [Category.assoc, hψ]
  erw [hcup, hχ, ← Category.assoc, TauCeti.ChainComplex.capCycles_i, Category.assoc]
  apply congrArg (((TopCat.toSSet.obj X).chainComplex (𝟙_ (ModuleCat.{u} k))).iCycles n ≫ ·)
  dsimp only [χ]
  simpa only [TauCeti.ChainComplex.iCycles_cupCycles] using
    classLevelCapCupIdentity X k h
      (((X.singularCochainComplex (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k))).iCycles p).hom φ)
      (((X.singularCochainComplex (𝟙_ (ModuleCat.{u} k)) k (𝟙_ (ModuleCat.{u} k))).iCycles q).hom ψ)

end HodgeAtoms.Nodes
