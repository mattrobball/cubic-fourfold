module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.borel_stage_trivialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.borel_stage_trivialization.api
public import HodgeAtoms.Nodes.«def».iritani.borel_stage_gysin
import HodgeAtoms.Nodes.«def».iritani.borel_stage_gysin.api
import HodgeAtoms.Nodes.«def».iritani.borel_stage_res_stage_component
import HodgeAtoms.Nodes.«def».iritani.borel_stage_res_surjective
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_lambda.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.last.api
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.tensor_component
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.stage_kunneth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.weight_power_ne_zero
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.FiniteCover
public import TauCeti.Topology.Category.TopCat.Trivialization
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false

local notation "HX(" X "," q ")" => ((TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
  (ModuleCat.of ℂ ℂ) X q : ModuleCat ℂ) : Type)
/-- Pullback of degree `q` classes from projective space to a finite Borel model. -/
local notation "pr(" Z "," s "," q ")" => ModuleCat.Hom.hom (TopCat.singularCohomologyMap
  (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
  (TopCat.ofHom (finiteModelProjectiveProjection Z s)) q)

/-- On every fibre of a finite Borel model over projective space, a class restricts to the same
class of the space. -/
theorem borelStageTrivialization_fibre_restriction (Z : Type) [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (s : ℕ) (hs : 1 ≤ s) (k0 : Fin (s + 1))
    (x : TauCeti.ComplexProjectiveSpace s)
    (hx : x ∈ (borelStageTrivialization Z s k0).baseSet) (d : ℕ) (c : HX(borelApproximation Z s, d)) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (Bundle.Trivialization.fiberInclusion
        (p := TopCat.ofHom (finiteModelProjectiveProjection Z s))
        (borelStageTrivialization Z s k0) hx) d).hom c = borelStageRes Z s d c := by
  have hx' : x ∈ TauCeti.ComplexProjectiveSpace.affineOpen k0 :=
    borelStageTrivialization_baseSet Z s k0 ▸ hx
  haveI : PathConnectedSpace (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) := by
    have hdim : 1 < Module.finrank ℝ (Fin (s + 1) → ℂ) := by
      rw [Module.finrank_pi_fintype ℝ (M := fun _ : Fin (s + 1) => ℂ)]
      simp [Complex.finrank_real_complex]
      omega
    exact isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_compl_singleton_of_one_lt_rank
        (Module.one_lt_rank_of_one_lt_finrank hdim) 0)
  let e0unit : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) :=
    ⟨Pi.single 0 1, by intro h; have h0 := congrFun h 0; simp at h0⟩
  let γ := PathConnectedSpace.somePath e0unit (borelStageRatioUnit s k0 x)
  let f0 : C(Z, borelApproximation Z s) := (borelFibreInclusion Z s).hom
  let f1 : C(Z, borelApproximation Z s) :=
    ⟨fun z => TauCeti.BalancedProduct.mk ℂˣ (borelStageRatioUnit s k0 x) z,
      isOpenQuotientMap_balancedProductMk.continuous.comp
        (continuous_const.prodMk continuous_id)⟩
  have hH : ContinuousMap.Homotopy f0 f1 :=
    { toFun := fun q => TauCeti.BalancedProduct.mk ℂˣ (γ q.1) q.2
      continuous_toFun :=
        isOpenQuotientMap_balancedProductMk.continuous.comp
          ((γ.continuous.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun z => by
        show TauCeti.BalancedProduct.mk ℂˣ (γ 0) z = f0 z
        rw [γ.source]
        exact (borelFibreInclusion_apply s z).symm
      map_one_left := fun z => by
        show TauCeti.BalancedProduct.mk ℂˣ (γ 1) z =
          TauCeti.BalancedProduct.mk ℂˣ (borelStageRatioUnit s k0 x) z
        rw [γ.target] }
  have hfibeq : Bundle.Trivialization.fiberInclusion
      (p := TopCat.ofHom (finiteModelProjectiveProjection Z s))
      (borelStageTrivialization Z s k0) hx = TopCat.ofHom f1 := by
    ext z
    rw [borelStageTrivialization_fiberInclusion_apply]
    rfl
  have hof0 : TopCat.ofHom f0 = borelFibreInclusion Z s := by
    ext z
    rfl
  calc (TopCat.singularCohomologyMap
          (Bundle.Trivialization.fiberInclusion
            (p := TopCat.ofHom (finiteModelProjectiveProjection Z s))
            (borelStageTrivialization Z s k0) hx) d).hom c
      = (TopCat.singularCohomologyMap (TopCat.ofHom f1) d).hom c := by
        rw [hfibeq]
    _ = (TopCat.singularCohomologyMap (borelFibreInclusion Z s) d).hom c :=
        LinearMap.ext_iff.mp (congrArg ModuleCat.Hom.hom
          (TopCat.Homotopy.congr_singularCohomologyMap hH (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) d).symm) c
    _ = borelStageRes Z s d c := (borelStageRes_apply Z s d c).symm

/-- Every class pulled back from projective space to a finite Borel model is the restriction of a
polynomial in the equivariant parameter. -/
theorem exists_borelStageRestriction_projective (Z : Type) [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (s q : ℕ)
    (α : HX(TopCat.of (TauCeti.ComplexProjectiveSpace s), q)) :
    ∃ y : BorelCohomologyRing Z ℂ, borelStageRestriction Z s y =
      DirectSum.of (borelStageFamily Z s) q (pr(Z, s, q) α) := by
  by_cases h0 : α = 0
  · subst h0
    exact ⟨0, (map_zero _).trans ((congrArg (DirectSum.of (borelStageFamily Z s) q)
      (map_zero (pr(Z, s, q)))).trans (map_zero (DirectSum.of (borelStageFamily Z s) q))).symm⟩
  have heven : Even q := by
    by_contra hodd
    have : Subsingleton (HX(TopCat.of (TauCeti.ComplexProjectiveSpace s), q)) :=
      ModuleCat.subsingleton_of_isZero
        (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd (n := s)
          (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) (Nat.not_even_iff_odd.mp hodd))
    exact h0 (Subsingleton.elim _ _)
  obtain ⟨m, rfl⟩ : ∃ m, q = 2 * m := by
    obtain ⟨m, hm⟩ := heven
    exact ⟨m, by omega⟩
  have hm : m ≤ s := by
    by_contra hlt
    have : Subsingleton (HX(TopCat.of (TauCeti.ComplexProjectiveSpace s), 2 * m)) :=
      ModuleCat.subsingleton_of_isZero
        (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := s)
          (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) (by omega))
    exact h0 (Subsingleton.elim _ _)
  let φ := TauCeti.ComplexProjectiveSpace.singularCohomologyEquivSelf ℂ
    (ModuleCat.of ℂ ℂ) (n := s) (i := m) hm
  let wp : HX(TopCat.of (TauCeti.ComplexProjectiveSpace s), 2 * m) := (singularCohomologyCupPower
    (TopCat.of (TauCeti.ComplexProjectiveSpace s)) (K := ℂ) (weightOneChernClass s)).1 m
  have hwp : wp ≠ 0 := weightOneChernClass_cupPower_ne_zero s m hm
  have hφ : φ wp ≠ 0 := fun h => hwp (φ.map_eq_zero_iff.mp h)
  let c : ℂ := (φ α : ℂ) / φ wp
  have hα : α = c • wp := by
    apply φ.injective
    refine Eq.trans ?_ (map_smul φ c wp).symm
    exact (div_mul_cancel₀ (φ α : ℂ) hφ).symm
  have hone : borelStageRestriction Z s 1 = 1 :=
    congrFun (borelStageRestriction_cons_unit Z s (Fin.elim0 : Fin 0 → BorelCohomologyRing Z ℂ)) 0
  have hpow : ∀ k : ℕ, borelStageRestriction Z s (borelLambda Z ℂ ^ k) =
      (borelStageRestriction Z s (borelLambda Z ℂ)) ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact hone
    | succ k ih => rw [pow_succ, borelStageRestriction_mul, ih, ← pow_succ]
  have hw : borelStageRestriction Z s (borelLambda Z ℂ ^ m) =
      DirectSum.of (borelStageFamily Z s) (2 * m) (pr(Z, s, 2 * m) wp) := by
    rw [hpow, borelStageRestriction_borelLambda]
    refine (pow_of_two_cupPower (X := borelApproximation Z s) (pr(Z, s, 2) (weightOneChernClass s))
      m).trans ?_
    exact congrArg (DirectSum.of (borelStageFamily Z s) (2 * m))
      (cupPower_map (TopCat.ofHom (finiteModelProjectiveProjection Z s)) (weightOneChernClass s)
        m).symm
  refine ⟨c • borelLambda Z ℂ ^ m, (map_smul (borelStageRestriction Z s) c _).trans ?_⟩
  rw [hw, hα]
  refine Eq.trans ?_ (congrArg (DirectSum.of (borelStageFamily Z s) (2 * m))
    (map_smul (pr(Z, s, 2 * m)) c wp)).symm
  exact (map_smul (DirectSum.lof ℂ ℕ (borelStageFamily Z s) (2 * m)) c _).symm

/-- If multiplication by the equivariant parameter is injective and the homology of the space is
finite in every degree, every class of a finite Borel model is the restriction of an equivariant
class. -/
theorem borelStageRestriction_surjective_of_lambda_injective (Z : Type) [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (s : ℕ) (hs : 1 ≤ s)
    (hinj : Function.Injective (fun v : BorelCohomologyRing Z ℂ => borelLambda Z ℂ * v))
    (hfin : ∀ d, Module.Finite ℂ (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat ℂ) d).obj (ModuleCat.of ℂ ℂ)).obj (TopCat.of Z))) :
    Function.Surjective (borelStageRestriction Z s) := by
  classical
  let κ : ∀ d, Module.Basis _ ℂ (HX(TopCat.of Z, d)) := fun d =>
    Module.Basis.ofVectorSpace ℂ (HX(TopCat.of Z, d))
  let ι : ℕ → Type := fun d => Module.Basis.ofVectorSpaceIndex ℂ (HX(TopCat.of Z, d))
  have lift : ∀ d (i : ι d), ∃ u : borelRingFamily Z d, borelStageRes Z d d u = κ d i := fun d i =>
    borelStageRes_surjective_of_lambda_injective Z hinj d (κ d i)
  choose u hu using lift
  let e : ∀ d, ι d → HX(borelApproximation Z s, d) := fun d i => borelStageComponent Z s d (u d i)
  have hproj : ∀ d, CategoryTheory.Projective
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℂ) d).obj
        (ModuleCat.of ℂ ℂ)).obj (TopCat.of Z)) := fun d => inferInstance
  have hfib : ∀ (k0 : Fin (s + 1)) (x : TauCeti.ComplexProjectiveSpace s)
      (hx : x ∈ (borelStageTrivialization Z s k0).baseSet) (d : ℕ),
      (fun i : ι d => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (Bundle.Trivialization.fiberInclusion
          (p := TopCat.ofHom (finiteModelProjectiveProjection Z s))
          (borelStageTrivialization Z s k0) hx) d).hom (e d i)) = κ d := by
    intro k0 x hx d
    funext i
    exact (borelStageTrivialization_fibre_restriction Z s hs k0 x hx d (e d i)).trans
      ((borelStageRes_stageComponent Z s d (u d i)).trans (hu d i))
  have hLH : ∀ n, Function.Bijective
      (TopCat.lerayHirsch (TopCat.ofHom (finiteModelProjectiveProjection Z s)) n e) := by
    intro n
    refine TopCat.lerayHirsch_bijective_of_trivializations
      (p := TopCat.ofHom (finiteModelProjectiveProjection Z s)) e
      Finset.univ (fun k0 => borelStageTrivialization Z s k0) ?_ n (fun d _ => hfin d) ?_ n le_rfl
    · apply Set.eq_univ_of_forall
      intro p
      obtain ⟨k0, hk0⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen p
      exact Set.mem_biUnion (Finset.mem_univ k0) (borelStageTrivialization_baseSet Z s k0 ▸ hk0)
    · intro k0 _ x hx d _
      have h := (⟨(κ d).linearIndependent, (κ d).span_eq.ge⟩ :
        LinearIndependent ℂ (κ d) ∧ ⊤ ≤ Submodule.span ℂ (Set.range (κ d)))
      rw [← hfib k0 x hx d] at h
      exact h
  have term : ∀ (n q d : ℕ) (h : q + d = n)
      (α : HX(TopCat.of (TauCeti.ComplexProjectiveSpace s), q)) (i : ι d),
      ∃ y : BorelCohomologyRing Z ℂ, borelStageRestriction Z s y =
        DirectSum.of (borelStageFamily Z s) n
          ((borelApproximation Z s).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
            (λ_ (ModuleCat.of ℂ ℂ)).hom q d n h (pr(Z, s, q) α) (e d i)) := by
    intro n q d h α i
    obtain ⟨y, hy⟩ := exists_borelStageRestriction_projective Z s q α
    refine ⟨y * DirectSum.of (borelRingFamily Z) d (u d i), ?_⟩
    have h2 : borelStageRestriction Z s (DirectSum.of (borelRingFamily Z) d (u d i)) =
        DirectSum.of (borelStageFamily Z s) d (e d i) := borelStageRestriction_of Z s d (u d i)
    rw [borelStageRestriction_mul, hy, h2]
    exact ordinaryCohomologyRing_of_mul_of (borelApproximation Z s) h (pr(Z, s, q) α) (e d i)
  have hom : ∀ (n : ℕ) (a : borelStageFamily Z s n), ∃ y : BorelCohomologyRing Z ℂ,
      borelStageRestriction Z s y = DirectSum.of (borelStageFamily Z s) n a := by
    intro n a
    obtain ⟨x, rfl⟩ := (hLH n).2 a
    induction x using DirectSum.induction_on with
    | zero =>
      exact ⟨0, (map_zero _).trans ((congrArg (DirectSum.of (borelStageFamily Z s) n)
        (map_zero (TopCat.lerayHirsch (TopCat.ofHom (finiteModelProjectiveProjection Z s)) n
          e))).trans (map_zero (DirectSum.of (borelStageFamily Z s) n))).symm⟩
    | add a b ha hb =>
      obtain ⟨y, hy⟩ := ha
      obtain ⟨z, hz⟩ := hb
      refine ⟨y + z, (map_add _ y z).trans ?_⟩
      rw [hy, hz]
      exact ((congrArg (DirectSum.of (borelStageFamily Z s) n)
        (map_add (TopCat.lerayHirsch (TopCat.ofHom (finiteModelProjectiveProjection Z s)) n e)
          a b)).trans (map_add (DirectSum.of (borelStageFamily Z s) n) _ _)).symm
    | of t α =>
      obtain ⟨⟨⟨d, q⟩, hpq⟩, i⟩ := t
      obtain ⟨y, hy⟩ := term n q d ((add_comm q d).trans hpq) α i
      refine ⟨y, hy.trans (congrArg (DirectSum.of (borelStageFamily Z s) n) ?_)⟩
      exact Eq.symm (by apply TopCat.lerayHirsch_lof)
  intro z
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨y, hy⟩ := ha
    obtain ⟨z, hz⟩ := hb
    exact ⟨y + z, (map_add _ y z).trans (congrArg₂ (· + ·) hy hz)⟩
  | of n a => exact hom n a

end HodgeAtoms
