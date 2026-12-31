module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.gysin_restriction
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.uniqueness_and_point

public section

namespace HodgeAtoms

/-- Pullback along an equivariant map preserves the equivariant parameters. -/
theorem torusBorelPullback_parameterHom {X Y : Type}
    [TopologicalSpace X] [MulAction (Bool → ℂˣ) X] [ContinuousSMul (Bool → ℂˣ) X]
    [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y] [ContinuousSMul (Bool → ℂˣ) Y]
    (f : C(X, Y)) (hf : ∀ (t : Bool → ℂˣ) x, f (t • x) = t • f x) (p : MvPolynomial Bool ℂ) :
    torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id f hf
      (torusBorelParameterHom Bool Y p).val = (torusBorelParameterHom Bool X p).val := by
  let A := (Subalgebra.center ℂ (torusBorelCohomology Bool Y)).val.comp
    (torusBorelParameterHom Bool Y)
  let B := (Subalgebra.center ℂ (torusBorelCohomology Bool X)).val.comp
    (torusBorelParameterHom Bool X)
  have h : (torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id f hf).comp A = B := by
    apply MvPolynomial.algHom_ext
    intro i
    change torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id f hf
      (torusBorelParameterHom Bool Y (MvPolynomial.X i)).val =
        (torusBorelParameterHom Bool X (MvPolynomial.X i)).val
    rw [torusBorelParameterHom_X, torusBorelParameterHom_X]
    exact torusBorelPullback_characterClass (MonoidHom.id (Bool → ℂˣ)) continuous_id f hf
      (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) i) (continuous_apply i)
  exact DFunLike.congr_fun h p

/-- Every equivariant class of a one-point space is a polynomial in the parameters. -/
theorem torusBorel_parameter_of_subsingleton {Y : Type} [TopologicalSpace Y]
    [MulAction (Bool → ℂˣ) Y] [ContinuousSMul (Bool → ℂˣ) Y] [Subsingleton Y] (y₀ : Y)
    (a : torusBorelCohomology Bool Y) :
    ∃ p : MvPolynomial Bool ℂ, a = (torusBorelParameterHom Bool Y p).val := by
  let i : C(PUnit.{1}, Y) := ContinuousMap.const _ y₀
  let r : C(Y, PUnit.{1}) := ContinuousMap.const _ PUnit.unit
  have hi : ∀ (t : Bool → ℂˣ) x, i (t • x) = t • i x := fun _ _ => Subsingleton.elim _ _
  have hr : ∀ (t : Bool → ℂˣ) y, r (t • y) = t • r y := fun _ _ => rfl
  obtain ⟨p, hp⟩ := torusBorelParameterHom_punit_bijective.2
    (torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id i hi a)
  refine ⟨p, ?_⟩
  have h := (torusBorelPullback_factor r hr i hi (ContinuousMap.id Y) (fun _ _ => rfl)
    (fun _ => Subsingleton.elim _ _) a).symm
  rw [torusBorelPullback_id] at h
  refine (h.trans (congrArg _ hp.symm)).trans ?_
  exact torusBorelPullback_parameterHom r hr p

end HodgeAtoms
