module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_glue
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.uniqueness_and_point

public noncomputable section

open AlgebraicTopology.Singular CategoryTheory

namespace HodgeAtoms

/-- For a family of rank-two finite Borel descendant stages with constant virtual dimensions
`v₀ c` and primary insertions (`k = 0`) coming from rank-two torus Borel cohomology classes,
there is a uniform degree bound `N` above which every stage's descendant coefficient vanishes. -/
theorem rankTwo_finiteBorelDescendantCoefficient_degree_bound
    {D β : Type*} [Zero D] {n : ℕ} (d : D) (classes : Finset β)
    (numerical : β → D) (represented : β → Prop)
    (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y : Type} [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y]
    (v₀ : classes → ℤ)
    (stages : ∀ s : ℕ, FiniteBorelDescendantStage classes n (2 * s) (4 * s)
      (torusBorelApproximation Bool Y s) (torusBorelApproximation Bool PUnit.{1} s))
    (hv : ∀ s c, (stages s).v c = v₀ c)
    (v : Fin n → torusBorelCohomology Bool Y) :
    ∃ N : ℕ, ∀ s q : ℕ, N < q →
      finiteBorelDescendantCoefficient d classes numerical represented support
        (stages s) (fun i => (v i).val s) (fun _ => 0) q = 0 := by
  classical
  have hbound : ∀ i : Fin n, ∃ M : ℕ, ∀ s k : ℕ, M < k → ((v i).val s) k = 0 :=
    fun i => ((mem_torusBorelCohomology_iff (v i).val).mp (v i).property).2
  choose M hM using hbound
  let K : ℕ := classes.attach.sup fun c => (-(v₀ c)).toNat
  let N : ℕ := (∑ i : Fin n, M i) + 2 * K
  refine ⟨N, fun s q hq => ?_⟩
  apply finiteBorelDescendantCoefficient_component_eq_zero
  intro c e he heq
  have he_le : ∀ i : Fin n, e i ≤ M i := by
    intro i
    by_contra hlt
    exact he i (hM i s (e i) (Nat.lt_of_not_ge hlt))
  have hsum : (∑ i : Fin n, (e i : ℤ)) ≤ ∑ i : Fin n, (M i : ℤ) :=
    Finset.sum_le_sum fun i _ => Int.ofNat_le.mpr (he_le i)
  have hv_le : -(v₀ c) ≤ (K : ℤ) := by
    have h1 : (-(v₀ c)).toNat ≤ K :=
      Finset.le_sup (f := fun c' : classes => (-(v₀ c')).toNat) (Finset.mem_attach classes c)
    have h2 : -(v₀ c) ≤ ((-(v₀ c)).toNat : ℤ) := Int.self_le_toNat (-(v₀ c))
    exact h2.trans (Int.ofNat_le.mpr h1)
  have hcalc : (q : ℤ) = (∑ i : Fin n, (e i : ℤ)) - 2 * v₀ c := by
    rw [hv s c] at heq
    have hsum0 : (∑ i : Fin n, ((e i : ℤ) + 2 * ((0 : ℕ) : ℤ))) = ∑ i : Fin n, (e i : ℤ) := by
      simp
    rw [hsum0] at heq
    omega
  have hq_le : (q : ℤ) ≤ (N : ℤ) := by
    rw [hcalc]
    have hN : (N : ℤ) = (∑ i : Fin n, (M i : ℤ)) + 2 * (K : ℤ) := by
      dsimp [N]
      push_cast
      rfl
    rw [hN]
    linarith
  omega

/-- Compatible rank-two finite Borel descendant stages with constant virtual dimensions and
primary insertions (`k = 0`) glue uniquely to a two-variable complex polynomial `p` whose
parameter-homomorphism image agrees with every stage's coefficient in degrees `q ≤ 2 * s`. -/
theorem existsUnique_rankTwo_polynomial_of_compatible_stages
    {D β : Type*} [Zero D] {n : ℕ} (d : D) (classes : Finset β)
    (numerical : β → D) (represented : β → Prop)
    (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y : Type} [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y]
    (v₀ : classes → ℤ)
    (stages : ∀ s : ℕ, FiniteBorelDescendantStage classes n (2 * s) (4 * s)
      (torusBorelApproximation Bool Y s) (torusBorelApproximation Bool PUnit.{1} s))
    (hv : ∀ s c, (stages s).v c = v₀ c)
    (v : Fin n → torusBorelCohomology Bool Y)
    (hcompat : ∀ s t q (hst : s ≤ t), q ≤ 2 * s →
      cohomologyMap ℂ q (torusBorelInclusion Bool PUnit.{1} hst)
        (finiteBorelDescendantCoefficient d classes numerical represented support
          (stages t) (fun i => (v i).val t) (fun _ => 0) q) =
      finiteBorelDescendantCoefficient d classes numerical represented support
        (stages s) (fun i => (v i).val s) (fun _ => 0) q) :
    let comp := (betti_hc_cochain_comparison ℂ).choose
    ∃! p : MvPolynomial Bool ℂ, ∀ s q : ℕ, q ≤ 2 * s →
      ((torusBorelParameterHom Bool PUnit.{1} p).val.val s) q =
        (HomologicalComplex.homologyMap
          (comp (torusBorelApproximation Bool PUnit.{1} s)).inv q).hom
          (finiteBorelDescendantCoefficient d classes numerical represented support
            (stages s) (fun i => (v i).val s) (fun _ => 0) q) := by
  intro comp
  obtain ⟨N, hN⟩ :=
    rankTwo_finiteBorelDescendantCoefficient_degree_bound d classes numerical represented support
      v₀ stages hv v
  let γ : ∀ s q : ℕ,
      ↥((torusBorelApproximation Bool PUnit.{1} s).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) := fun s q =>
    (HomologicalComplex.homologyMap
      (comp (torusBorelApproximation Bool PUnit.{1} s)).inv q).hom
      (finiteBorelDescendantCoefficient d classes numerical represented support
        (stages s) (fun i => (v i).val s) (fun _ => 0) q)
  have hγ_compat : ∀ {s t : ℕ} (h : s ≤ t) (q : ℕ), q ≤ 2 * s →
      (TopCat.singularCohomologyMap (torusBorelInclusion Bool PUnit.{1} h) q).hom (γ t q) =
        γ s q := by
    intro s t h q hq
    let cSpec := (betti_hc_cochain_comparison ℂ).choose_spec
    let e : ∀ T : TopCat.{0},
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q).obj (Opposite.op T) ≅
          Cohomology ℂ T q :=
      fun T =>
        (Iso.refl _).trans
          ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) q).mapIso (comp T))
    have hnat := (cSpec.2.2.2.2 q).1 (torusBorelInclusion Bool PUnit.{1} h)
    let x := finiteBorelDescendantCoefficient d classes numerical represented support
      (stages t) (fun i => (v i).val t) (fun _ => 0) q
    have h1 := LinearMap.congr_fun hnat ((e (torusBorelApproximation Bool PUnit.{1} t)).inv.hom x)
    change cohomologyMap ℂ q (torusBorelInclusion Bool PUnit.{1} h)
        ((e (torusBorelApproximation Bool PUnit.{1} t)).hom.hom
          ((e (torusBorelApproximation Bool PUnit.{1} t)).inv.hom x)) =
      (e (torusBorelApproximation Bool PUnit.{1} s)).hom.hom
        ((TopCat.singularCohomologyMap (torusBorelInclusion Bool PUnit.{1} h) q).hom
          ((e (torusBorelApproximation Bool PUnit.{1} t)).inv.hom x)) at h1
    have hcancel : (e (torusBorelApproximation Bool PUnit.{1} t)).hom.hom
        ((e (torusBorelApproximation Bool PUnit.{1} t)).inv.hom x) = x :=
      ConcreteCategory.congr_hom (e (torusBorelApproximation Bool PUnit.{1} t)).inv_hom_id x
    rw [hcancel] at h1
    have h2 := congrArg (e (torusBorelApproximation Bool PUnit.{1} s)).inv.hom h1
    have hcancel2 : (e (torusBorelApproximation Bool PUnit.{1} s)).inv.hom
        ((e (torusBorelApproximation Bool PUnit.{1} s)).hom.hom
          ((TopCat.singularCohomologyMap (torusBorelInclusion Bool PUnit.{1} h) q).hom
            ((e (torusBorelApproximation Bool PUnit.{1} t)).inv.hom x))) =
        (TopCat.singularCohomologyMap (torusBorelInclusion Bool PUnit.{1} h) q).hom
          ((e (torusBorelApproximation Bool PUnit.{1} t)).inv.hom x) :=
      ConcreteCategory.congr_hom (e (torusBorelApproximation Bool PUnit.{1} s)).hom_inv_id _
    rw [hcancel2] at h2
    have heinv : ∀ T : TopCat.{0},
        (e T).inv.hom = (HomologicalComplex.homologyMap (comp T).inv q).hom := by
      intro T
      change (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) q).map
        (comp T).inv) ≫ 𝟙 _).hom = _
      rw [Category.comp_id]
      rfl
    have hfinal :
        (TopCat.singularCohomologyMap (torusBorelInclusion Bool PUnit.{1} h) q).hom
          ((e (torusBorelApproximation Bool PUnit.{1} t)).inv.hom x) =
        (e (torusBorelApproximation Bool PUnit.{1} s)).inv.hom
          (finiteBorelDescendantCoefficient d classes numerical represented support
            (stages s) (fun i => (v i).val s) (fun _ => 0) q) :=
      h2.symm.trans (congrArg (e (torusBorelApproximation Bool PUnit.{1} s)).inv.hom (hcompat s t q h hq))
    rw [heinv, heinv] at hfinal
    exact hfinal
  have hγ_zero : ∀ s q : ℕ, q ≤ 2 * s → N < q → γ s q = 0 := by
    intro s q _ hqN
    dsimp [γ]
    rw [hN s q hqN, map_zero]
  obtain ⟨I₂, hI₂⟩ := torusBorelCohomology_exists_of_le N γ hγ_compat hγ_zero
  obtain ⟨p, hp⟩ := torusBorelParameterHom_punit_bijective.surjective I₂
  dsimp only at hp
  refine ⟨p, fun s q hq => by rw [hp]; exact hI₂ s q hq, fun p' hp' => ?_⟩
  apply torusBorelParameterHom_punit_bijective.injective
  dsimp only
  rw [hp]
  exact torusBorelCohomology_ext_of_le fun s q hq => (hp' s q hq).trans (hI₂ s q hq).symm

end HodgeAtoms
