module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_representative
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_representative

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The pure tensor power representative has the same dense open as the original
representative. -/
theorem tensorPowerRepresentative_denseOpen
    {X : StackInGroupoids.{u}}
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (k : ℕ) (r : rationalSectionRepresentative X F) :
    (tensorPowerRepresentative F k r).denseOpen = r.denseOpen := by
  rw [tensorPowerRepresentative.eq_def]

/-- The value of the pure tensor power representative at an étale object over the
dense open is the pure tensor of the constant tuple of the original value there. -/
theorem tensorPowerRepresentative_sectionData_val_apply
    {X : StackInGroupoids.{u}}
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (k : ℕ) (r : rationalSectionRepresentative X F)
    (E : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hE : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ E.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) E.v) t ∈ r.denseOpen.val)
    (hE' : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ E.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) E.v) t ∈
          (tensorPowerRepresentative F k r).denseOpen.val) :
    (tensorPowerRepresentative F k r).sectionData.val (op ⟨E, hE'⟩) =
      (TauCeti.SheafOfModules.nFoldSheafTensorPower
        (structureSheafCommRing X.toSchPseudofunctor)
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison X).hom).obj F) k).2
        (op E) (fun _ => r.sectionData.val (op ⟨E, hE⟩)) := by
  revert hE'
  rw [tensorPowerRepresentative.eq_def]
  intro hE'
  rfl

end HodgeAtoms.Stack
