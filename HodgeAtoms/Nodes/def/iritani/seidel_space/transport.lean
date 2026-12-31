module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.Algebra.Category.ModuleCat.Algebra

public noncomputable section

namespace HodgeAtoms



variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]



/-- The transport satisfies `Φ_k(f(λ, z) a) = f(λ - k z, z) Φ_k(a)`. -/
@[blueprint "seidel_transport_semilinear"]
theorem seidelTransport_semilinear (f : MvPolynomial Bool ℂ) (a : SeidelFibreCohomology 0 Y) :
    seidelTransport k Y
        (letI := seidelFibreAction 0 Y
         letI := seidelFibreAction_continuousSMul 0 Y
         (torusBorelParameterHom Bool Y f).val * a) =
      letI := seidelFibreAction k Y
      letI := seidelFibreAction_continuousSMul k Y
      (torusBorelParameterHom Bool Y (seidelParameterShift k f)).val * seidelTransport k Y a := by
  have key : ∀ f : MvPolynomial Bool ℂ,
      seidelTransport k Y
        ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction 0 Y)
          (seidelFibreAction_continuousSMul 0 Y) f).val) =
        (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
          (seidelFibreAction_continuousSMul k Y) (seidelParameterShift k f)).val := by
    intro f
    have hAlg : ((Subalgebra.center ℂ (SeidelFibreCohomology k Y)).val.comp
          (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
            (seidelFibreAction_continuousSMul k Y))).comp (seidelParameterShift k) =
        (seidelTransport k Y).toAlgHom.comp
          ((Subalgebra.center ℂ (SeidelFibreCohomology 0 Y)).val.comp
            (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction 0 Y)
              (seidelFibreAction_continuousSMul 0 Y))) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, AlgEquiv.toAlgHom_apply]
      exact (seidelTransport_parameterHom_X_apply k Y i).symm
    have hf := DFunLike.congr_fun hAlg f
    simpa only [AlgHom.comp_apply, Subalgebra.coe_val, AlgEquiv.toAlgHom_apply] using hf.symm
  have hMulInstT : MulHomClass (SeidelFibreCohomology 0 Y ≃ₐ[ℂ] SeidelFibreCohomology k Y)
      (SeidelFibreCohomology 0 Y) (SeidelFibreCohomology k Y) := by infer_instance
  show seidelTransport k Y
      ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction 0 Y)
          (seidelFibreAction_continuousSMul 0 Y) f).val * a) =
    (@torusBorelParameterHom Bool Y _ _ (seidelFibreAction k Y)
        (seidelFibreAction_continuousSMul k Y) (seidelParameterShift k f)).val *
      seidelTransport k Y a
  have hmulT : seidelTransport k Y
        ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction 0 Y)
            (seidelFibreAction_continuousSMul 0 Y) f).val * a) =
      seidelTransport k Y
          ((@torusBorelParameterHom Bool Y _ _ (seidelFibreAction 0 Y)
            (seidelFibreAction_continuousSMul 0 Y) f).val) *
        seidelTransport k Y a :=
    @map_mul _ _ _ _ _ _ hMulInstT _ _ _
  exact hmulT.trans (congrArg₂ _ (key f) rfl)

end HodgeAtoms
