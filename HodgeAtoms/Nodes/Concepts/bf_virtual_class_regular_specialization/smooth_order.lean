module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tame_pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.PullbackStalk
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.SmoothSliceSeparablePoint
import StacksFrontier.AlgebraicGeometry.Chow.TameSymbolGeneral.Local
import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.Local.StalkDimension
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ScalarExtensionOrder
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dominant

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (IsNormalScheme)
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms

universe u

variable {X Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- Smooth change of chart preserves order where both points have codimension
one. The extended maximal ideal is prime by regularity of the fibre stalk. -/
theorem regularSpecialization_smoothOrder (p : X ⟶ Y) [Smooth p] [IsDominant p]
    (x : X) (hx : Order.coheight x = 1) (hy : Order.coheight (p x) = 1)
    (g : Y.functionField) :
    X.ord (p.functionFieldMap g) x = Y.ord g (p x) := by
  have hp : ((IsLocalRing.maximalIdeal (Y.presheaf.stalk (p x))).map
      (p.stalkMap x).hom).IsPrime := by
    have hsm : Smooth (p.fiberToSpecResidueField (p x)) :=
      inferInstanceAs (Smooth (Limits.pullback.snd p (Y.fromSpecResidueField (p x))))
    have : IsRegularLocalRing ((p.fiber (p x)).presheaf.stalk (p.asFiber x)) :=
      @Stacks.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth_over_field
        (Y.residueField (p x)) _ (p.fiber (p x)) (p.fiberToSpecResidueField (p x)) hsm (p.asFiber x)
    have : IsDomain ((p.fiber (p x)).presheaf.stalk (p.asFiber x)) :=
      TauCeti.IsRegularLocalRing.isDomain
    have h := RingHom.ker_isPrime ((p.fiberι (p x)).stalkMap (p.asFiber x)).hom
    rw [Stacks.Divisors.ker_stalkMap_fiberι_asFiber, p.fiberι_asFiber] at h
    exact h
  have hd := Stacks.Chow.ringKrullDim_stalk_eq_one_of_coheight_eq_one hy
  have hn : (IsLocalRing.maximalIdeal (Y.presheaf.stalk (p x))).map (p.stalkMap x).hom ≠ ⊥ := by
    intro he
    apply Stacks.Chow.maximalIdeal_ne_bot_of_ringKrullDim_eq_one _ hd
    apply eq_bot_iff.mpr
    intro a ha
    apply (p.stalkMap_injective_of_isDominant x)
    rw [map_zero]
    exact (show (p.stalkMap x).hom a ∈ (⊥ : Ideal (X.presheaf.stalk x)) from
      he ▸ Ideal.mem_map_of_mem (p.stalkMap x).hom ha)
  have : Ring.KrullDimLE 1 (X.presheaf.stalk x) := krullDimLE_of_coheight_le (by simpa using hx.le)
  have hm := IsLocalRing.eq_maximalIdeal (hp.isMaximal_of_ne_bot hn)
  have he : p.functionFieldMap.hom = Stacks.AlgebraicGeometry.dominantFunctionFieldMap p := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Y.presheaf.stalk (p x)))
    ext a
    exact (p.functionFieldMap_algebraMap_stalk x a).trans
      (Stacks.Chow.dominantFunctionFieldMap_algebraMap p x a).symm
  change X.ord (p.functionFieldMap.hom g) x = _
  rw [he]
  exact Stacks.Chow.ord_dominantFunctionFieldMap_of_flat p x hm (hy.trans hx.symm) g

/-- Kresch's common-branch symbol commutes with smooth refinements of
normalized charts at divisors lying over divisors. -/
theorem regularSpecialization_smoothResidue [IsNormalScheme X] [IsNormalScheme Y]
    (p : X ⟶ Y) [Smooth p] [IsDominant p] (x : X) (hx : Order.coheight x = 1)
    (hy : Order.coheight (p x) = 1)
    (q : cycleComponent X x ⟶ cycleComponent Y (p x)) [IsDominant q]
    (hq : q ≫ cycleComponentι Y (p x) = cycleComponentι X x ≫ p)
    (f g : Y.functionFieldˣ) :
    Units.map q.functionFieldMap.hom.toMonoidHom (tameResidue Y (p x) hy f g) =
      tameResidue X x hx (Units.map p.functionFieldMap.hom.toMonoidHom f)
        (Units.map p.functionFieldMap.hom.toMonoidHom g) :=
  regularSpecialization_tamePullback p x hx hy q hq f g
    (regularSpecialization_smoothOrder p x hx hy f.val)
    (regularSpecialization_smoothOrder p x hx hy g.val)

end HodgeAtoms
