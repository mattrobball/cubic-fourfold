module

public import HodgeAtoms.Nodes.def.stack_finite_locally_free_module
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import StacksFrontier.AlgebraicGeometry.Spaces.ChartSectionsKernel
import StacksFrontier.AlgebraicGeometry.NonvanishingTrivialization.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.IdealSheafSequenceExact
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Injectivity and exactness on all big flat sections identify the sheaf kernel. -/
theorem coneSpecialization_kernelOfSections {W : StackInGroupoids.{0}}
    (U A Q : StackFiniteLocallyFreeModule W)
    (j : U.carrier ⟶ A.carrier) (p : A.carrier ⟶ Q.carrier) (h : j ≫ p = 0)
    (hinj : ∀ x, Function.Injective (j.val.app x))
    (hex : ∀ x, Function.Exact (j.val.app x) (p.val.app x)) :
    Nonempty (IsLimit (KernelFork.ofι j h)) := by
  let f := kernel.lift p j h
  have hf : f ≫ kernel.ι p = j := kernel.lift_ι p j h
  have iso : IsIso f := by
    apply Stacks.SheafOfModules.isIso_of_isIso_val_app
    intro x
    have fac (a : U.carrier.val.obj x) :
        (kernel.ι p).val.app x (f.val.app x a) = j.val.app x a :=
      congrArg (fun l : U.carrier ⟶ A.carrier => l.val.app x a) hf
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    constructor
    · intro a b e
      exact hinj x ((fac a).symm.trans
        ((congrArg ((kernel.ι p).val.app x) e).trans (fac b)))
    · intro b
      have hb := (Stacks.SheafOfModules.exact_kernel_ι_val_app p x _).mpr ⟨b, rfl⟩
      obtain ⟨a, ha⟩ := (hex x _).mp hb
      exact ⟨a, Stacks.SheafOfModules.injective_app_of_mono (kernel.ι p) x ((fac a).trans ha)⟩
  exact ⟨Stacks.CategoryTheory.Limits.isLimit_kernelFork_of_iso j p h (kernel.ι p)
    (kernel.condition p) (kernelIsKernel p) (asIso f) hf⟩

end HodgeAtoms
