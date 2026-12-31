module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_convergent_value
import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.convergent_value_def.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.extend_exponents
import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
import Mathlib.Topology.Algebra.InfiniteSum.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Classical DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- The ramification slope `𝔰 / (r - 1)` is `1` for even `r` and `2` for odd `r`. -/
theorem ramificationSlope_eq (r : ℕ) (hr : 2 ≤ r) :
    (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) =
      if Even (r : ℤ) then 1 else 2 := by
  have hcast := ramificationIndex_natCast (r : ℤ) (by exact_mod_cast hr)
  rw [hcast]
  have hpos : (r : ℤ) - 1 ≠ 0 := by omega
  by_cases he : Even (r : ℤ)
  · simp [he, Int.ediv_self hpos]
  · simp [he, Int.mul_ediv_cancel 2 hpos]

/-- The ramification slope `𝔰 / (r - 1)` is nonzero for `r ≥ 2`. -/
theorem ramificationSlope_ne_zero (r : ℕ) (hr : 2 ≤ r) :
    (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) ≠ 0 := by
  rw [ramificationSlope_eq r hr]
  split_ifs <;> norm_num

/-- Ramified reindexing of a convergent ordinary Fourier solution value along `(l, k) ↦ (l, sl * k)`
with a shift on the positive input `v` and output `out`. -/
theorem ordinaryFourierSolutionConvergentValue_reindex
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (bulkDegree : J → ℤ)
    (r : ℕ) (hr : 2 ≤ r) (shift : ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L × ℤ)
    {τ : L × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    {v : L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)}
    {out : L × ℤ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
    (h : OrdinaryFourierSolutionConvergentValue Y bulkDegree exponent τ v out) :
    OrdinaryFourierSolutionConvergentValue Y bulkDegree
      (fun d => ((exponent d).1,
        (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) * (exponent d).2))
      (centerRamifiedReindex r hr 0 τ)
      (centerRamifiedReindex r hr shift v)
      (centerRamifiedReindex r hr shift out) := by
  let sl : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1)
  have hsl : sl ≠ 0 := ramificationSlope_ne_zero r hr
  let E : (L × ℤ) →+ (L × ℤ) :=
    { toFun := fun x => (x.1, sl * x.2)
      map_zero' := Prod.ext rfl (mul_zero sl)
      map_add' := fun x y => Prod.ext rfl (mul_add sl x.2 y.2) }
  have hE : Function.Injective E := by
    rintro ⟨l₁, k₁⟩ ⟨l₂, k₂⟩ hEq
    simp only [E, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at hEq
    exact Prod.ext hEq.1 (mul_left_cancel₀ hsl hEq.2)
  let fShift : L × ℤ → L × ℤ := fun x => (x.1, shift + sl * x.2)
  have hfShift : Function.Injective fShift := by
    rintro ⟨l₁, k₁⟩ ⟨l₂, k₂⟩ hEq
    simp only [fShift, Prod.mk.injEq] at hEq
    exact Prod.ext hEq.1 (mul_left_cancel₀ hsl (add_left_cancel hEq.2))
  have hfShift_sub : ∀ x y : L × ℤ, x - ((0 : L), shift) = E y ↔ fShift y = x := by
    rintro ⟨l₁, k₁⟩ ⟨l₂, k₂⟩
    simp only [fShift, E, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_sub_mk, sub_zero,
      Prod.mk.injEq]
    constructor
    · rintro ⟨hl, hk⟩
      exact ⟨hl.symm, by omega⟩
    · rintro ⟨hl, hk⟩
      exact ⟨hl.symm, by omega⟩
  let Enat : ((L × ℤ) × ℕ) →+ ((L × ℤ) × ℕ) :=
    { toFun := fun p => (E p.1, p.2)
      map_zero' := Prod.ext E.map_zero rfl
      map_add' := fun p q => Prod.ext (E.map_add p.1 q.1) rfl }
  have hEnat : Function.Injective Enat := by
    rintro ⟨x₁, n₁⟩ ⟨x₂, n₂⟩ hEq
    simp only [Enat, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at hEq
    exact Prod.ext (hE hEq.1) hEq.2
  let ι : ((L × ℤ) × ℕ) →+ ((L × ℤ) × ℤ) :=
    { toFun := fun p => (p.1, (p.2 : ℤ))
      map_zero' := Prod.ext rfl rfl
      map_add' := fun p q => Prod.ext rfl (Int.natCast_add p.2 q.2) }
  have hι : Function.Injective ι := by
    rintro ⟨x₁, n₁⟩ ⟨x₂, n₂⟩ hEq
    simp only [ι, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at hEq
    exact Prod.ext hEq.1 (Int.ofNat.inj hEq.2)
  obtain ⟨parts, hval, hsum⟩ :=
    (ordinaryFourierSolutionConvergentValue_iff Y bulkDegree exponent τ v out).mp h
  have hval1 := ordinaryFourierSolutionValue_extend Y bulkDegree
    (fun d => (exponent d, (0 : ℕ))) (fun _ => 1) Enat hEnat hval
  have hval2 := ordinaryFourierSolutionValue_extend Y bulkDegree
    (fun d => Enat (exponent d, (0 : ℕ))) (fun _ => 1) ι hι hval1
  let δ : (L × ℤ) × ℤ := ((0, shift), (0 : ℤ))
  have hval3 := ordinaryFourierSolutionValue_shift Y bulkDegree
    (fun d => ι (Enat (exponent d, (0 : ℕ)))) (fun _ => 1) _ δ hval2
  have hext : ∀ {g : (L × ℤ) × ℕ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ}
      {p : (L × ℤ) × ℤ}, p ∉ Set.range ι → Function.extend ι g 0 p = 0 :=
    fun hp => Function.extend_apply' _ _ _ (show ¬∃ a, ι a = _ from hp)
  have hvext : ∀ {g : (L × ℤ) × ℕ → (J →₀ ℕ) →
        Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)} {p : (L × ℤ) × ℤ},
      p ∉ Set.range ι → Function.extend ι g 0 (p - δ) = 0 := by
    intro g p hp
    have hnp : ¬∃ a : (L × ℤ) × ℕ, ι a = p - δ := by
      rintro ⟨⟨x, n⟩, hx⟩
      apply hp
      refine ⟨(x + (0, shift), n), ?_⟩
      rcases p with ⟨px, pk⟩
      simp only [ι, δ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_sub_mk, sub_zero,
        Prod.mk.injEq] at hx ⊢
      exact ⟨by rw [hx.1, sub_add_cancel], hx.2⟩
    rw [Function.extend_apply' _ _ (p - δ) hnp]
    rfl
  have hval4 := ordinaryFourierSolutionValue_restrict Y bulkDegree
    (fun d => Enat (exponent d, (0 : ℕ))) (fun _ => 1) ι hι
    (fun _ hp => hext hp) (fun _ hp => hvext hp) hval3
  have hv_eq :
      (fun l : (L × ℤ) × ℕ =>
        Function.extend (ι : (L × ℤ) × ℕ → (L × ℤ) × ℤ)
          (Function.extend (Enat : (L × ℤ) × ℕ → (L × ℤ) × ℕ)
            (fun l m => if l.2 = 0 then v l.1 m else 0) 0) 0 (ι l - δ)) =
      (fun l m => if l.2 = 0 then centerRamifiedReindex r hr shift v l.1 m else 0) := by
    funext ⟨x, n⟩ m
    have hsub : ι (x, n) - δ = ι (x - (0, shift), n) := Prod.ext rfl (sub_zero _)
    rw [hsub, hι.extend_apply, centerRamifiedReindex_def]
    by_cases hx : x ∈ Set.range fShift
    · obtain ⟨y, rfl⟩ := hx
      have hxy : fShift y - (0, shift) = E y := (hfShift_sub (fShift y) y).mpr rfl
      rw [hxy, show (E y, n) = Enat (y, n) from rfl, hEnat.extend_apply]
      change (if n = 0 then v y m else 0) =
        if n = 0 then Function.extend fShift v 0 (fShift y) m else 0
      rw [hfShift.extend_apply]
    · have hnot : ¬ ∃ q : (L × ℤ) × ℕ, Enat q = (x - (0, shift), n) := by
        rintro ⟨⟨y, n'⟩, hy⟩
        apply hx
        exact ⟨y, (hfShift_sub x y).mp (congrArg Prod.fst hy).symm⟩
      rw [Function.extend_apply' _ _ _ hnot]
      change (0 : Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) =
        if n = 0 then Function.extend fShift v 0 x m else 0
      rw [Function.extend_apply' _ _ _ hx]
      simp
  let parts' : (L × ℤ) × ℕ → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    fun l => Function.extend (ι : (L × ℤ) × ℕ → (L × ℤ) × ℤ)
      (Function.extend (Enat : (L × ℤ) × ℕ → (L × ℤ) × ℕ) parts 0) 0 (ι l - δ)
  rw [ordinaryFourierSolutionConvergentValue_iff]
  refine ⟨parts', ?_, ?_⟩
  · convert hval4 using 1
    · symm
      rw [Function.extend_comp hι]
      funext ⟨x, n⟩ m
      have hre0 : centerRamifiedReindex r hr 0 τ = Function.extend (E : L × ℤ → L × ℤ) τ 0 := by
        rw [centerRamifiedReindex_def]
        congr 1
        funext y
        exact Prod.ext rfl (zero_add _)
      by_cases hx : x ∈ Set.range E
      · obtain ⟨y, rfl⟩ := hx
        have hEy : E y = 0 ↔ y = 0 := map_eq_zero_iff E hE
        rw [show (E y, n) = Enat (y, n) from rfl, hEnat.extend_apply, hre0,
          show (Enat (y, n)).1 = E y from rfl, hE.extend_apply,
          show (Enat (y, n)).2 = n from rfl]
        dsimp only
        by_cases hy : y = 0 ∧ m = 0
        · simp [hy]
        · have hEy' : ¬ (E y = 0 ∧ m = 0) := fun h' => hy ⟨hEy.mp h'.1, h'.2⟩
          simp [hy, hEy']
      · have hnot : ¬ ∃ q : (L × ℤ) × ℕ, Enat q = (x, n) := by
          rintro ⟨⟨y, n'⟩, hy⟩
          apply hx
          exact ⟨y, congrArg Prod.fst hy⟩
        rw [Function.extend_apply' _ _ _ hnot, hre0, Function.extend_apply' _ _ _ hx]
        simp
    · exact hv_eq.symm
    · funext l
      rfl
  · intro x m z coordinate
    have hsub : ∀ n : ℕ, ι (x, n) - δ = ι (x - (0, shift), n) := fun _ => Prod.ext rfl (sub_zero _)
    rw [centerRamifiedReindex_def]
    by_cases hx : x ∈ Set.range fShift
    · obtain ⟨y, rfl⟩ := hx
      have hxy : fShift y - (0, shift) = E y := (hfShift_sub (fShift y) y).mpr rfl
      have hparts : ∀ n : ℕ, parts' (fShift y, n) = parts (y, n) := by
        intro n
        dsimp only [parts']
        rw [hsub n, hι.extend_apply, hxy, show (E y, n) = Enat (y, n) from rfl, hEnat.extend_apply]
      have hout : Function.extend fShift out 0 (fShift y) = out y := hfShift.extend_apply out 0 y
      simp_rw [hparts]
      change HasSum (fun n : ℕ => coordinate (parts (y, n) m z))
        (coordinate (Function.extend fShift out 0 (fShift y) m z))
      rw [hout]
      exact hsum y m z coordinate
    · have hparts0 : ∀ n : ℕ, parts' (x, n) = 0 := by
        intro n
        dsimp only [parts']
        rw [hsub n, hι.extend_apply]
        apply Function.extend_apply'
        rintro ⟨⟨y, n'⟩, hy⟩
        apply hx
        exact ⟨y, (hfShift_sub x y).mp (congrArg Prod.fst hy).symm⟩
      simp_rw [hparts0]
      change HasSum (fun _ : ℕ => coordinate 0) (coordinate (Function.extend fShift out 0 x m z))
      rw [Function.extend_apply' _ _ _ hx]
      simp [hasSum_zero]

/-- The log prefactors `𝔮^(ρ/((r-1)z))` and `𝔮^(-ρ/((r-1)z))` multiply to `1`. -/
theorem masterCenterLogPrefactor_mul_neg
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    masterCenterLogPrefactor X I r hr codimension 1 *
      masterCenterLogPrefactor X I r hr codimension (-1) = 1 := by
  let Z := (masterCenterNormalData X I r hr codimension).1
  let H := OrdinaryCohomologyRing (ComplexPoint Zover[X.over,I]) ℂ
  let rho : H := DirectSum.of _ 2
    (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.2.2.2.2.2.2
  have hrho_nil : IsNilpotent rho := by
    refine ⟨TopologicalSpace.dim Z.over.left + 1, ?_⟩
    apply QRR.cohomology_eq_zero Z (2 * (TopologicalSpace.dim Z.over.left + 1)) (by omega)
    dsimp only [rho]
    rw [DirectSum.ofPow,
      show 2 * (TopologicalSpace.dim Z.over.left + 1) =
        (TopologicalSpace.dim Z.over.left + 1) • 2 by simp [mul_comm]]
    exact DirectSum.of_mem_summand _ _
  have hCrho_nil : IsNilpotent (LaurentPolynomial.C rho) := hrho_nil.map LaurentPolynomial.C
  have hcomm_T : Commute (LaurentPolynomial.C rho) (LaurentPolynomial.T (-1)) :=
    (LaurentPolynomial.T_mul (-1) (LaurentPolynomial.C rho)).symm
  have hLT_nil : IsNilpotent (LaurentPolynomial.C rho * LaurentPolynomial.T (-1)) :=
    hcomm_T.isNilpotent_mul_right hCrho_nil
  have hsmul_nil :
      IsNilpotent (((-1 : ℂ) / ((r : ℂ) - 1)) • (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) :=
    hLT_nil.smul ((-1 : ℂ) / ((r : ℂ) - 1))
  have hpoly_nil :
      IsNilpotent (Polynomial.C (((-1 : ℂ) / ((r : ℂ) - 1)) •
        (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) * Polynomial.X) :=
    (Polynomial.commute_X _).symm.isNilpotent_mul_right (hsmul_nil.map Polynomial.C)
  have hsmul2_nil :
      IsNilpotent ((-(-1 : ℂ) / ((r : ℂ) - 1)) •
          (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) :=
    hLT_nil.smul ((-(-1 : ℂ) / ((r : ℂ) - 1)))
  have hpoly2_nil :
      IsNilpotent (Polynomial.C ((-(-1 : ℂ) / ((r : ℂ) - 1)) •
          (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) * Polynomial.X) :=
    (Polynomial.commute_X _).symm.isNilpotent_mul_right (hsmul2_nil.map Polynomial.C)
  let _ : Module ℚ (LaurentPolynomial H) := Module.compHom _ (algebraMap ℚ ℂ)
  rw [masterCenterLogPrefactor_def, masterCenterLogPrefactor_def]
  change IsNilpotent.exp (Polynomial.C (((-1 : ℂ) / ((r : ℂ) - 1)) •
      (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) * Polynomial.X) *
    IsNilpotent.exp (Polynomial.C ((-(-1 : ℂ) / ((r : ℂ) - 1)) •
      (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) * Polynomial.X) = 1
  have hPQ : Commute (((-1 : ℂ) / ((r : ℂ) - 1)) • (LaurentPolynomial.C rho * LaurentPolynomial.T (-1)))
      ((-(-1 : ℂ) / ((r : ℂ) - 1)) • (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) :=
    Commute.smul_right (Commute.smul_left
      (Commute.refl (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) _) _
  have hPC : Commute (Polynomial.C (((-1 : ℂ) / ((r : ℂ) - 1)) •
        (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))))
      (Polynomial.C ((-(-1 : ℂ) / ((r : ℂ) - 1)) •
        (LaurentPolynomial.C rho * LaurentPolynomial.T (-1)))) := by
    change Polynomial.C (((-1 : ℂ) / ((r : ℂ) - 1)) •
          (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) *
        Polynomial.C ((-(-1 : ℂ) / ((r : ℂ) - 1)) •
          (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) =
      Polynomial.C ((-(-1 : ℂ) / ((r : ℂ) - 1)) •
          (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) *
        Polynomial.C (((-1 : ℂ) / ((r : ℂ) - 1)) •
          (LaurentPolynomial.C rho * LaurentPolynomial.T (-1)))
    rw [← map_mul, ← map_mul, hPQ]
  have hPB' : Commute (Polynomial.C (((-1 : ℂ) / ((r : ℂ) - 1)) •
        (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))))
      (Polynomial.C ((-(-1 : ℂ) / ((r : ℂ) - 1)) •
        (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) * Polynomial.X) :=
    Commute.mul_right hPC (Polynomial.commute_X _).symm
  have hAB : Commute
      (Polynomial.C (((-1 : ℂ) / ((r : ℂ) - 1)) •
        (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) * Polynomial.X)
      (Polynomial.C ((-(-1 : ℂ) / ((r : ℂ) - 1)) •
        (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) * Polynomial.X) :=
    Commute.mul_left hPB' (Polynomial.commute_X _)
  have hA'B' :
      Polynomial.C (((-1 : ℂ) / ((r : ℂ) - 1)) •
          (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) * Polynomial.X +
        Polynomial.C ((-(-1 : ℂ) / ((r : ℂ) - 1)) •
          (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) * Polynomial.X = 0 := by
    rw [← add_mul, ← map_add, ← add_smul,
      show ((-1 : ℂ) / ((r : ℂ) - 1)) + (-(-1 : ℂ) / ((r : ℂ) - 1)) = 0 by ring,
      zero_smul, map_zero, zero_mul]
  rw [← IsNilpotent.exp_add_of_commute hAB hpoly_nil hpoly2_nil, hA'B', IsNilpotent.exp_zero]

/-- Multiplying the full center branch transform by `masterCenterLogPrefactor ... 1` cancels
the logarithmic prefactor and leaves the reindexed coefficients of the scalar-and-exponential
shifted transform in degree `0` of `log S_Z` and `0` in positive degrees. -/
theorem masterCenterLogPrefactor_mul_branchTransform_coeff
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (j : Fin (r - 1)) {L M : Type}
    (out : L × ℤ → M →
      LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Zover[X.over,I]) ℂ))
    (x : L × ℤ) (m : M) (i : ℕ) (z : ℤ) :
    letI : Module ℚ (LaurentPolynomial
        (OrdinaryCohomologyRing (ComplexPoint Zover[X.over,I]) ℂ)) :=
      Module.compHom _ (algebraMap ℚ ℂ)
    ((masterCenterLogPrefactor X I r hr codimension 1 *
      masterCenterBranchTransform X I r hr codimension j out x m).coeff i).coeff z =
    if i = 0 then
      centerRamifiedReindex r hr (centerAmplitudePower r hr)
        (fun y m z => ((Complex.ofReal (qAmplitude r) * qPhase r j.val) •
          (IsNilpotent.exp
            (LaurentPolynomial.C (masterCenterBranchShift X I r hr codimension j) *
              LaurentPolynomial.T (-1)) * out y m)).coeff z) x m z
    else 0 := by
  let _ : Module ℚ (LaurentPolynomial
      (OrdinaryCohomologyRing (ComplexPoint Zover[X.over,I]) ℂ)) :=
    Module.compHom _ (algebraMap ℚ ℂ)
  let sl : ℤ := (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1)
  have hsl : sl ≠ 0 := ramificationSlope_ne_zero r hr
  let fShift : L × ℤ → L × ℤ := fun y => (y.1, centerAmplitudePower r hr + sl * y.2)
  have hfShift : Function.Injective fShift := by
    rintro ⟨l₁, k₁⟩ ⟨l₂, k₂⟩ hEq
    simp only [fShift, Prod.mk.injEq] at hEq
    exact Prod.ext hEq.1 (mul_left_cancel₀ hsl (add_left_cancel hEq.2))
  rw [masterCenterBranchTransform_def, centerRamifiedReindex_def, centerRamifiedReindex_def]
  by_cases hx : x ∈ Set.range fShift
  · obtain ⟨y, rfl⟩ := hx
    have h1 :
        Function.extend fShift
          (fun (x : L × ℤ) (m : M) =>
            masterCenterLogPrefactor X I r hr codimension (-1) *
              Polynomial.C ((Complex.ofReal (qAmplitude r) * qPhase r j.val) • (IsNilpotent.exp
                (LaurentPolynomial.C (masterCenterBranchShift X I r hr codimension j) *
                  LaurentPolynomial.T (-1)) * out x m)))
          0 (fShift y) =
        (fun m : M =>
          masterCenterLogPrefactor X I r hr codimension (-1) *
            Polynomial.C ((Complex.ofReal (qAmplitude r) * qPhase r j.val) • (IsNilpotent.exp
              (LaurentPolynomial.C (masterCenterBranchShift X I r hr codimension j) *
                LaurentPolynomial.T (-1)) * out y m))) :=
      hfShift.extend_apply _ 0 y
    have h2 :
        Function.extend fShift
          (fun y m z => ((Complex.ofReal (qAmplitude r) * qPhase r j.val) •
            (IsNilpotent.exp
              (LaurentPolynomial.C (masterCenterBranchShift X I r hr codimension j) *
                LaurentPolynomial.T (-1)) * out y m)).coeff z)
          0 (fShift y) =
        (fun m z => ((Complex.ofReal (qAmplitude r) * qPhase r j.val) •
          (IsNilpotent.exp
            (LaurentPolynomial.C (masterCenterBranchShift X I r hr codimension j) *
              LaurentPolynomial.T (-1)) * out y m)).coeff z) :=
      hfShift.extend_apply _ 0 y
    change ((masterCenterLogPrefactor X I r hr codimension 1 *
      Function.extend fShift
        (fun (x : L × ℤ) (m : M) =>
          masterCenterLogPrefactor X I r hr codimension (-1) *
            Polynomial.C ((Complex.ofReal (qAmplitude r) * qPhase r j.val) • (IsNilpotent.exp
              (LaurentPolynomial.C (masterCenterBranchShift X I r hr codimension j) *
                LaurentPolynomial.T (-1)) * out x m)))
        0 (fShift y) m).coeff i).coeff z =
      if i = 0 then
        Function.extend fShift
          (fun y m z => ((Complex.ofReal (qAmplitude r) * qPhase r j.val) •
            (IsNilpotent.exp
              (LaurentPolynomial.C (masterCenterBranchShift X I r hr codimension j) *
                LaurentPolynomial.T (-1)) * out y m)).coeff z)
          0 (fShift y) m z
      else 0
    rw [h1, h2, ← mul_assoc, masterCenterLogPrefactor_mul_neg X I r hr codimension, one_mul,
      Polynomial.coeff_C]
    split_ifs <;> simp
  · change ((masterCenterLogPrefactor X I r hr codimension 1 *
      Function.extend fShift
        (fun (x : L × ℤ) (m : M) =>
          masterCenterLogPrefactor X I r hr codimension (-1) *
            Polynomial.C ((Complex.ofReal (qAmplitude r) * qPhase r j.val) • (IsNilpotent.exp
              (LaurentPolynomial.C (masterCenterBranchShift X I r hr codimension j) *
                LaurentPolynomial.T (-1)) * out x m)))
        0 x m).coeff i).coeff z =
      if i = 0 then
        Function.extend fShift
          (fun y m z => ((Complex.ofReal (qAmplitude r) * qPhase r j.val) •
            (IsNilpotent.exp
              (LaurentPolynomial.C (masterCenterBranchShift X I r hr codimension j) *
                LaurentPolynomial.T (-1)) * out y m)).coeff z)
          0 x m z
      else 0
    rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx]
    simp

end HodgeAtoms
