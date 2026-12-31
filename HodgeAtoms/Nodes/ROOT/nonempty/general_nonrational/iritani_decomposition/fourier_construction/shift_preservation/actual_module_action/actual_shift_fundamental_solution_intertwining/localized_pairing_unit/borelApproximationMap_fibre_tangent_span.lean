module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.Comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.affine_tangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.affine_tangent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.affine_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.fibre_at_zero.api
import HodgeAtoms.Nodes.def.iritani.finite_borel_complex_gysin.stage_isSmoothEmbedding
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

public section

open CategoryTheory Manifold
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option linter.style.haveILetI false

/-- The map of finite models and the target fibre are transverse. -/
@[blueprint "HodgeAtoms.borelApproximationMap_fibre_tangent_span"]
theorem borelApproximationMap_fibre_tangent_span
    (d e : ℕ) (A B : Type)
    [TopologicalSpace A] [T2Space A] [CompactSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    [TopologicalSpace B] [T2Space B] [CompactSpace B] [MulAction ℂˣ B] [ContinuousSMul ℂˣ B]
    [ChartedSpace (Fin d → ℂ) A] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω A]
    [ChartedSpace (Fin e → ℂ) B] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω B]
    (hA : BorelStageComplexManifolds A d) (hB : BorelStageComplexManifolds B e)
    (f : C(A, B)) (hf : ∀ (t : ℂˣ) x, f (t • x) = t • f x)
    (hfe : IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (s : ℕ) :
    letI := (hA s).choose
    letI := (hA s).choose_spec.choose
    letI := (hA s).choose_spec.choose_spec.choose
    letI := (hA s).choose_spec.choose_spec.choose_spec.1
    letI := (hB s).choose
    letI := (hB s).choose_spec.choose
    letI := (hB s).choose_spec.choose_spec.choose
    letI := (hB s).choose_spec.choose_spec.choose_spec.1
    ∀ (p : A) (v : Fin (e + s) → ℂ), ∃ (u : Fin (d + s) → ℂ) (w : Fin e → ℂ),
      v = @Add.add (Fin (e + s) → ℂ) _ (mfderiv 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin (e + s) → ℂ)
        (borelApproximationMap f hf s) (borelFibreInclusion A s p) u : Fin (e + s) → ℂ)
        (mfderiv 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin (e + s) → ℂ)
          (borelFibreInclusion B s) (f p) w : Fin (e + s) → ℂ) := by
  letI := (hA s).choose
  letI := (hA s).choose_spec.choose
  letI := (hA s).choose_spec.choose_spec.choose
  letI := (hA s).choose_spec.choose_spec.choose_spec.1
  letI := (hB s).choose
  letI := (hB s).choose_spec.choose
  letI := (hB s).choose_spec.choose_spec.choose
  letI := (hB s).choose_spec.choose_spec.choose_spec.1
  intro p v
  obtain ⟨u, w, hv⟩ := affineSection_tangent_span B hB s (f p) v
  let i := fun t : Fin s → ℂ => affineSection A s 0 (t, p)
  let l := fun t : Fin s → ℂ => affineSection B s 0 (t, f p)
  let g := (borelApproximationMap f hf s).hom
  have he : ⇑g ∘ i = l := funext fun t => affineSection_map_equivariant f hf s 0 t p
  have hn : ω ≠ (0 : WithTop ℕ∞) := by simp
  have hloc : IsLocalDiffeomorph
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
      𝓘(ℂ, Fin (d + s) → ℂ) ω (affineSection A s 0) := by
    have heq : affineSection A s 0 = _ := funext (affineSection_apply A s 0)
    rw [heq]
    exact (hA s).choose_spec.choose_spec.choose_spec.2 0
  have hi : MDifferentiableAt 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin (d + s) → ℂ) i 0 :=
    (hloc (0, p)).mdifferentiableAt hn |>.comp (0 : Fin s → ℂ)
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hg := (borelApproximationMap_isSmoothEmbedding_stage f hf hfe hA hB s).contMDiff.mdifferentiable hn
  have hh := congrArg (fun a => (mfderiv 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin (e + s) → ℂ)
    a 0 u : Fin (e + s) → ℂ)) he
  rw [mfderiv_comp _ (hg _) hi] at hh
  refine ⟨mfderiv 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin (d + s) → ℂ) i 0 u, w, ?_⟩
  rw [borelFibreInclusion_eq_affineSection_zero A s, borelFibreInclusion_eq_affineSection_zero B s]
  exact hv.trans (congrArg (fun a : Fin (e + s) → ℂ => @Add.add (Fin (e + s) → ℂ) _ a
    (mfderiv 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin (e + s) → ℂ)
      (fun x : B => affineSection B s 0 (0, x)) (f p) w : Fin (e + s) → ℂ)) hh.symm)

end HodgeAtoms
