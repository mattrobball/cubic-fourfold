module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.cutoff
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.completion
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.poly_basis.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_germ_stage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cone_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import Mathlib.Tactic

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical Topology

namespace HodgeAtoms.QRR

variable (Z : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom]
    (𝒜 : InvertibleSheaf Z.over.left) (h𝒜 : IsAmple Z.over.left 𝒜)
    {J Lam : Type} [LinearOrder J] [Fintype J] [AddCommGroup Lam] (w : J → ℤ) (pos : J → ℕ)
local notation "D" => (effectiveNumericalCurveClasses Z.over.hom)
local notation "ω" => (energyOnEffectiveNumericalClasses Z.over.hom 𝒜)
local notation "R" => (variableRing Z 𝒜 pos w)


/-- The QRR completion evaluates in signed families. Every output coefficient
is locally zero at zero, reads its matching polynomial coordinate, and
on the Novikov subring is the pushforward under the curve label map. -/
theorem exists_qrrRingFamilyEvaluation (Eff : AddSubmonoid Lam)
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (coord : (ℕ × D) →+ Lam)
    (hcoord : ∀ d, coord d ∈ Eff) (hinj : Function.Injective coord) :
    letI := qrrRingUniformSpace Z 𝒜 pos w
    let K := effMonomialCone (BW := J) Eff
    ∃ Ψ : R →ₐ[ℂ] TwistSeries (familyTwist w K hEff),
      (∀ s, ∀ᶠ x in 𝓝 (0 : R), (Ψ x).coeff s = 0) ∧
      (∀ (r : ↥(novikovRing ℂ Z.over (TopologicalSpace.dim Z.over.left) 𝒜 h𝒜)) s, (Ψ (qrrNovikovExtension Z 𝒜 h𝒜 pos w r)).coeff s =
        ∑ᶠ d : D, r.val.coeff d *
          (novikovSeries w K hEff (fun d : D => coord (0,d)) (fun _ => 1) d).coeff s) ∧
      (∀ (L : ℕ) (d : D) (m : J →₀ ℕ) (a : {u // Even (w u)} →₀ ℕ) (s : Finset {u // Odd (w u)}),
        (∀ u h, a ⟨u,h⟩ = m u) →
        (∀ u h, m u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ s then 1 else 0) →
        ∀ (x : R) (z : ℂ), (∃ N : ℕ, ∀ n ≥ N, ∀ rep : Poly D w,
          Ideal.Quotient.mk (filtration ω w pos n) rep = stageProjection (novikovDegree Z) ω w pos n x →
          (polyBasis D w).repr rep ((L,d),(a,s)) = z) →
        (Ψ x).coeff (coord (L,d),m) = z) := by
  classical
  letI := qrrRingUniformSpace Z 𝒜 pos w
  let K := effMonomialCone (BW := J) Eff
  have hfib (l : Lam) : {a | coord a = l}.Finite :=
    Set.Subsingleton.finite (fun _ ha _ hb => hinj (ha.trans hb.symm))
  obtain ⟨F,hmon,hvar⟩ := exists_polyFamilyEvaluation w Eff hEff coord hcoord hfib
  have hF := polyFamilyEvaluation_basis w Eff hEff coord hcoord F hmon hvar
  obtain ⟨hnn,hfin⟩ := ampleEnergy_nonneg_and_finite Z.over.hom 𝒜 h𝒜
  obtain ⟨Ψ,hΨ⟩ := exists_coefficientRingFamilyEvaluation (novikovDegree Z) ω w pos F
    (polyFamilyEvaluation_cutoff w Eff hEff coord hcoord hinj F hF ω pos
      (fun _ _ => map_add _ _ _) hnn)
  refine ⟨Ψ, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨N,hN⟩ := hΨ s
    filter_upwards [qrrRingFiltration_succ_mem_nhds_zero Z 𝒜 pos w N] with x hx
    have he := (mem_qrrRingFiltration_succ Z 𝒜 pos w (n := N) (a := x)).mp hx
    rw [hN N le_rfl x 0 (by rw [map_zero, he]), map_zero, TwistSeries.coeff_zero]
  · intro r s
    obtain ⟨N,hN⟩ := hΨ s
    let E := novikovSeries w K hEff (fun d : D => coord (0,d)) (fun _ => 1)
    have hf : {d : D | (E d).coeff s ≠ 0}.Finite := by
      apply Set.Subsingleton.finite
      intro d hd e he
      have hd' := novikovSeries_coeff_ne_zero w K hEff (fun d : D => coord (0,d)) (fun _ => 1) d s hd
      have he' := novikovSeries_coeff_ne_zero w K hEff (fun d : D => coord (0,d)) (fun _ => 1) e s he
      exact congrArg Prod.snd (hinj (congrArg Prod.fst (hd'.symm.trans he')))
    obtain ⟨b,hb⟩ := (hf.image ω).bddAbove
    obtain ⟨k,hk⟩ := exists_nat_gt b
    let n := max N k
    let S := (hfin (n + 1)).toFinset
    let f := ∑ d ∈ S, r.val.coeff d • polyMonomial D w 0 d
    have hrep : Ideal.Quotient.mk (filtration ω w pos n) f =
        stageProjection (novikovDegree Z) ω w pos n (qrrNovikovExtension Z 𝒜 h𝒜 pos w r) := by
      rw [stageProjection_qrrNovikovExtension]
      change Ideal.Quotient.mkₐ ℂ (filtration ω w pos n) f = _
      simp only [f, map_sum, map_smul, Ideal.Quotient.mkₐ_eq_mk]
      rfl
    rw [hN n (le_max_left ..) _ f hrep, finsum_eq_sum_of_support_subset _ (s := S) ?_]
    · let C : TwistSeries (familyTwist w K hEff) →+ ℂ :=
        { toFun := fun x => x.coeff s
          map_zero' := TwistSeries.coeff_zero s
          map_add' := fun _ _ => TwistSeries.coeff_add .. }
      change C (F f) = _
      dsimp only [f]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [map_smul, hmon]
      dsimp only [C, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [TwistSeries.coeff_smul, novikovSeries_def]
    · intro d hd
      have hne : (E d).coeff s ≠ 0 := right_ne_zero_of_mul hd
      have hle : ω d ≤ b := hb (Set.mem_image_of_mem _ hne)
      have hkn : (k : ℝ) ≤ n := by exact_mod_cast le_max_right N k
      change d ∈ (hfin (n + 1)).toFinset
      rw [Set.Finite.mem_toFinset]
      change ω d < (n : ℝ) + 1
      linarith
  · intro L d m a s ha hs x z hz
    obtain ⟨N,hN⟩ := hΨ (coord (L,d),m)
    obtain ⟨M,hM⟩ := hz
    obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective
      (stageProjection (novikovDegree Z) ω w pos (max N M) x)
    exact (hN _ (le_max_left ..) _ _ hf).trans
      (((polyFamilyEvaluation_repr w Eff hEff coord hcoord hinj F hF (coord (L,d),m)).1
        ((L,d),(a,s)) rfl ha hs f).trans (hM _ (le_max_right ..) f hf))

end HodgeAtoms.QRR
