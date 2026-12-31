module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_triangle

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- The dual spectral summand has the dual projection as inclusion and
the dual inclusion as projection. No local freeness is required here. -/
theorem bigJFixed_spectral_dual {M : StackInGroupoids.{0}} {X A : D[M]}
    (d a : A ⟶ A) (P : Retract X A) (h : bigJFixed_spectral_retract (d - a) P) :
    ∃ R : Retract (complexDual X) (complexDual A),
      R.i = complexDualMap P.r ∧ R.r = complexDualMap P.i ∧
      bigJFixed_spectral_retract (complexDualMap d - complexDualMap a) R := by
  let := derivedSheafMonoidalClosedData Ret[M]
  let F := MonoidalClosed.internalHom.flip.obj (𝟙_ D[M])
  have : F.Additive := (derivedSheaf_dual_triangle Ret[M] (𝟙_ D[M])).1
  have hop : bigJFixed_spectral_retract ((d - a).op) P.op := by
    obtain ⟨hi,hr,hiso⟩ := (bigJFixed_spectral_retract_iff ..).mp h
    refine (bigJFixed_spectral_retract_iff ..).mpr ⟨?_,?_,?_⟩
    · rw [Retract.op_i,← op_comp,hr,op_zero]
    · rw [Retract.op_r,← op_comp,hi,op_zero]
    · rw [Retract.op_i,Retract.op_r,← op_comp,← op_add]
      infer_instance
  have hF := bigJFixed_spectral_map F _ _ hop
  rw [op_sub,F.map_sub] at hF
  exact ⟨P.op.map F,rfl,rfl,hF⟩

end HodgeAtoms.Stack
