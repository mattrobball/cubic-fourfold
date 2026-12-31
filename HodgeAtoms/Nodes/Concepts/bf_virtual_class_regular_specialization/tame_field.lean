module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_order
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (IsNormalScheme)
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms

/-- The restriction of a morphism to the reduced closures of a point
and its image exists and is dominant. -/
theorem regularSpecialization_componentMap {X Y : Scheme.{0}} (p : X ⟶ Y) (x : X) :
    ∃ q : cycleComponent X x ⟶ cycleComponent Y (p x), IsDominant q ∧
      q ≫ cycleComponentι Y (p x) = cycleComponentι X x ≫ p := by
  let i := cycleComponentι X x
  let j := cycleComponentι Y (p x)
  have hr : Set.range (i ≫ p) ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    unfold j
    rw [range_cycleComponentι]
    apply specializes_iff_mem_closure.mp
    apply Specializes.map _ p.continuous
    apply specializes_iff_mem_closure.mpr
    rw [← range_cycleComponentι]
    exact ⟨y, rfl⟩
  have hk := Stacks.AlgebraicGeometry.IsClosedImmersion.ker_le_ker_of_range_subset j (i ≫ p) hr
  let q := IsClosedImmersion.lift j (i ≫ p) hk
  have hq : q ≫ j = i ≫ p := IsClosedImmersion.lift_fac _ _ _
  refine ⟨q, isDominant_iff_genericPoint_eq.mpr ?_, hq⟩
  apply j.isClosedEmbedding.injective
  have hi : i (genericPoint _) = x :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton _
  have hj : j (genericPoint _) = p x :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton _
  change (q ≫ j) (genericPoint _) = _
  rw [hq, Scheme.Hom.comp_apply, hi, hj]

/-- Kresch's tame symbol as a residue-field unit is natural along smooth
refinements at a divisor lying over a divisor. -/
theorem regularSpecialization_tameField {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsNormalScheme X] [IsNormalScheme Y]
    (p : X ⟶ Y) [Smooth p] [IsDominant p] (x : X) (hx : Order.coheight x = 1)
    (hy : Order.coheight (p x) = 1) (f g : Y.functionFieldˣ) :
    p.residueFieldMap x ((cycleComponentFunctionFieldEquiv (p x)).symm
      (tameResidue Y (p x) hy f g).val) =
    (cycleComponentFunctionFieldEquiv x).symm
      (tameResidue X x hx (Units.map p.functionFieldMap.hom.toMonoidHom f)
        (Units.map p.functionFieldMap.hom.toMonoidHom g)).val := by
  obtain ⟨q, hq, hcomm⟩ := regularSpecialization_componentMap p x
  rw [← regularSpecialization_smoothResidue p x hx hy q hcomm f g]
  apply (cycleComponentFunctionFieldEquiv x).injective
  rw [RingEquiv.apply_symm_apply]
  let u := (cycleComponentFunctionFieldEquiv (p x)).symm (tameResidue Y (p x) hy f g).val
  obtain ⟨a, ha⟩ := Y.residue_surjective (p x) u
  have hb : cycleComponentFunctionFieldEquiv (p x) (Y.residue (p x) a) =
      (tameResidue Y (p x) hy f g).val := by
    rw [ha]
    exact RingEquiv.apply_symm_apply _ _
  have he := regularSpecialization_branchFieldMap p x q hcomm a
  rw [hb] at he
  refine Eq.trans ?_ he.symm
  change cycleComponentFunctionFieldEquiv x (p.residueFieldMap x u) = _
  rw [← ha]
  exact congrArg (cycleComponentFunctionFieldEquiv x)
    (ConcreteCategory.congr_hom (Scheme.residue_residueFieldMap p x) a)

end HodgeAtoms
