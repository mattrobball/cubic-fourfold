module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.singular_cap_product.aw_evaluation.class_identity

/-!
# Evaluation, cup and cap on Tau Ceti singular (co)homology with field coefficients

For a field `K` and a space `T`, singular cohomology `Hⁿ(T; K)` and homology `Hₙ(T; K)` are those
of Tau Ceti (`TopCat.singularCohomology`, `AlgebraicTopology.singularHomologyFunctor`), with
chains and values in `K` itself (`ModuleCat.of K K`, the monoidal unit). The evaluation of a class
on a homology class is the Kronecker map `TopCat.singularKronecker`, the cup product is
`TopCat.singularCup` and the cap product is `TopCat.singularCap`, both along the
Alexander–Whitney diagonal (front `p`-face first, back `q`-face second) with the multiplication of
`K` as pairing. The identity `⟨α ⌣ β, z⟩ = ⟨β, α ⌢ z⟩` has no sign in this convention.

The identity `⟨α ⌣ β, z⟩ = ⟨β, α ⌢ z⟩` itself is `singularCapCupClassIdentity` (stated there with
the right unitor as pairing, which equals the left unitor on the unit object).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicTopology

universe u

/-- **Evaluation and cup/cap compatibility.** For a field `K` and a space `T`:
the Kronecker evaluation of the class of a singular cocycle `φ` on the class of a singular cycle
is `φ` evaluated on that cycle; the cup product of the classes of two cocycles is the class of
their Alexander–Whitney cup cocycle; and `⟨α ⌣ β, z⟩ = ⟨β, α ⌢ z⟩` for all classes
(from `singularCapCupClassIdentity`). -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.canonical_evaluation_and_cup_compatibility"]
theorem canonical_evaluation_and_cup_compatibility (K : Type u) [Field K] (T : TopCat.{u}) :
    let B := ModuleCat.of K K
    let A := T.singularCochainComplex B K B
    let C := (TopCat.toSSet.obj T).chainComplex B
    (∀ (n : ℕ) (φ : A.cycles n),
      C.homologyπ n ≫ T.singularKronecker K n (A.homologyπ n φ) =
        C.iCycles n ≫ A.iCycles n φ) ∧
    (∀ (p q : ℕ) (φ : A.cycles p) (ψ : A.cycles q),
      T.singularCup K (R := B) (S := B) (T := B) (M := B) (N := B) (P := B)
          (λ_ _).inv (λ_ _).hom p q (p + q) rfl (A.homologyπ p φ) (A.homologyπ q ψ) =
        A.homologyπ (p + q)
          (TauCeti.ChainComplex.cupCycles K (T.alexanderWhitneyDiagonal (λ_ B).inv)
            (λ_ B).hom p q (p + q) rfl φ ψ)) ∧
    (∀ (p q : ℕ) (α : T.singularCohomology B K B p) (β : T.singularCohomology B K B q)
      (z : ((singularHomologyFunctor (ModuleCat.{u} K) (p + q)).obj B).obj T),
      (T.singularKronecker K (p + q)
          (T.singularCup K (R := B) (S := B) (T := B) (M := B) (N := B) (P := B)
            (λ_ _).inv (λ_ _).hom p q (p + q) rfl α β)).hom z =
        (T.singularKronecker K q β).hom
          ((T.singularCap K (R := B) (S := B) (T := B) (M := B) (P := B)
            (λ_ _).inv (λ_ _).hom p q (p + q) rfl α).hom z)) := by
  intro B A C
  exact ⟨fun n φ => TopCat.singularKronecker_homologyπ T K n φ,
    fun p q φ ψ => TopCat.singularCup_homologyπ T K _ _ p q (p + q) rfl φ ψ,
    fun p q α β z => by
      have h := HodgeAtoms.Nodes.singularCapCupClassIdentity T K (p := p) (q := q) rfl α β
      rw [← unitors_equal] at h
      exact (congrArg (fun f => f.hom z) h).symm⟩

/-- **Canonical cohomology, evaluation and cup/cap comparison.** For a field `K` and spaces in
`TopCat.{u}`, on Tau Ceti singular cohomology and homology with coefficients in `K`: the Kronecker
evaluation of a cocycle class on a cycle class is the cocycle evaluated on the cycle; evaluation is
natural (`⟨f^*α, x⟩ = ⟨α, f_*x⟩`); the cup product of cocycle classes is the class of the
Alexander–Whitney cup cocycle and is natural under pullback; and `⟨α ⌣ β, z⟩ = ⟨β, α ⌢ z⟩`
(front face first, no sign), for all degrees and all spaces. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison"]
theorem canonical_cohomology_cap_evaluation_comparison (K : Type u) [Field K] (T : TopCat.{u}) :
    let B := ModuleCat.of K K
    let A := T.singularCochainComplex B K B
    let C := (TopCat.toSSet.obj T).chainComplex B
    (∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (α : Y.singularCohomology B K B n),
      X.singularKronecker K n (TopCat.singularCohomologyMap f n α) =
        ((singularHomologyFunctor (ModuleCat.{u} K) n).obj B).map f ≫
          Y.singularKronecker K n α) ∧
    (∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (p q : ℕ) (α : Y.singularCohomology B K B p)
      (β : Y.singularCohomology B K B q),
      X.singularCup K (R := B) (S := B) (T := B) (M := B) (N := B) (P := B)
          (λ_ _).inv (λ_ _).hom p q (p + q) rfl
          (TopCat.singularCohomologyMap f p α) (TopCat.singularCohomologyMap f q β) =
        TopCat.singularCohomologyMap f (p + q)
          (Y.singularCup K (R := B) (S := B) (T := B) (M := B) (N := B) (P := B)
            (λ_ _).inv (λ_ _).hom p q (p + q) rfl α β)) ∧
    (∀ (n : ℕ) (φ : A.cycles n),
      C.homologyπ n ≫ T.singularKronecker K n (A.homologyπ n φ) =
        C.iCycles n ≫ A.iCycles n φ) ∧
    (∀ (p q : ℕ) (φ : A.cycles p) (ψ : A.cycles q),
      T.singularCup K (R := B) (S := B) (T := B) (M := B) (N := B) (P := B)
          (λ_ _).inv (λ_ _).hom p q (p + q) rfl (A.homologyπ p φ) (A.homologyπ q ψ) =
        A.homologyπ (p + q)
          (TauCeti.ChainComplex.cupCycles K (T.alexanderWhitneyDiagonal (λ_ B).inv)
            (λ_ B).hom p q (p + q) rfl φ ψ)) ∧
    (∀ (p q : ℕ) (α : T.singularCohomology B K B p) (β : T.singularCohomology B K B q)
      (z : ((singularHomologyFunctor (ModuleCat.{u} K) (p + q)).obj B).obj T),
      (T.singularKronecker K (p + q)
          (T.singularCup K (R := B) (S := B) (T := B) (M := B) (N := B) (P := B)
            (λ_ _).inv (λ_ _).hom p q (p + q) rfl α β)).hom z =
        (T.singularKronecker K q β).hom
          ((T.singularCap K (R := B) (S := B) (T := B) (M := B) (P := B)
            (λ_ _).inv (λ_ _).hom p q (p + q) rfl α).hom z)) := by
  intro B A C
  exact ⟨fun f n α => TopCat.singularKronecker_naturality f K n α,
    fun f p q α β => TopCat.singularCup_naturality f K _ _ p q (p + q) rfl α β,
    canonical_evaluation_and_cup_compatibility K T⟩
