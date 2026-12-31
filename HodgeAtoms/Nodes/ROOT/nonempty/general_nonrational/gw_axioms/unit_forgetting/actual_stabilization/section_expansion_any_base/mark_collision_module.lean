module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_dual_zero

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- On the intersection of two Cartier divisors the expansion relation vanishes. -/
theorem expansionSheaf_pullback_collision {X T : Scheme.{u}} (s : T ⟶ X)
    (I J : X.IdealSheafData) (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hi : I ≤ s.ker) (hj : J ≤ s.ker) :
    Nonempty ((Scheme.Modules.pullback s).obj (expansionSheaf X I J) ≅
      (Scheme.Modules.pullback s).obj hI.toInvertibleSheaf.dual.obj ⊞
      (Scheme.Modules.pullback s).obj hJ.toInvertibleSheaf.dual.obj) := by
  rw [expansionSheaf_def, InvertibleSheaf.dual_obj, InvertibleSheaf.dual_obj,
    hI.toInvertibleSheaf_obj, hJ.toInvertibleSheaf_obj]
  let F := Scheme.Modules.pullback s
  have : F.IsLeftAdjoint := ⟨_, ⟨Scheme.Modules.pullbackPushforwardAdjunction s⟩⟩
  have : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  have hz : F.map (expansionSheafMap X I J) = 0 := by
    rw [expansionSheafMap_def, ← biprod.lift_mapBiprod]
    have h₁ : F.map (idealDualSection I) = 0 := idealDualSection_pullback_zero s I hI hi
    have h₂ : F.map (idealDualSection J) = 0 := idealDualSection_pullback_zero s J hJ hj
    have h : biprod.lift (F.map (idealDualSection I)) (F.map (idealDualSection J)) = 0 := by
      apply biprod.hom_ext
      · rw [biprod.lift_fst, zero_comp, h₁]
      · rw [biprod.lift_snd, zero_comp, h₂]
    rw [h, zero_comp]
  refine ⟨PreservesCokernel.iso F (expansionSheafMap X I J) ≪≫ ?_⟩
  exact cokernelIsoOfEq hz ≪≫ cokernelZeroIsoTarget ≪≫
    F.mapBiprod ((ihom (C := X.Modules) I.sheaf).obj (Scheme.Modules.unit X))
      ((ihom (C := X.Modules) J.sheaf).obj (Scheme.Modules.unit X))

end HodgeAtoms.Stack
