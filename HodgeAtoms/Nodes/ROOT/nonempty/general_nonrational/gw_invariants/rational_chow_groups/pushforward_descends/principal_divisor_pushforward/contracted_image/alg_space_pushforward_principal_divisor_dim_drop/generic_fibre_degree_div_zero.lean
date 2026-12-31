module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
import HodgeAtoms.Nodes.«def».chow.principal_divisor_degree_zero
import HodgeAtoms.Nodes.«def».chow.generic_fibre_degree_zero
import HodgeAtoms.Nodes.«def».chow.pushforward_div_norm.fibre

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The degree over a field of a principal divisor on a proper integral scheme is zero, in
any dimension: in dimension one this is Stacks Tag 02RU, and in other dimensions every term
of the degree sum vanishes. -/
@[blueprint "contracted_image.generic_fibre_degree_div_zero"]
theorem genericFibre_degree_div_eq_zero {KB : Type u} [Field KB]
    {F : Scheme.{u}} [IsIntegral F]
    (c : F ⟶ Spec (CommRingCat.of KB)) (hc : IsProper c) (s : F.functionFieldˣ) :
    letI : IsProper c := hc
    haveI : IsLocallyNoetherian F := LocallyOfFiniteType.isLocallyNoetherian c
    haveI : CompactSpace F := (quasiCompact_iff_compactSpace c).mp inferInstance
    AlgebraicGeometry.AlgebraicCycle.degree c
      (TauCeti.AlgebraicGeometry.AlgebraicCycle.div s) = 0 := by
  classical
  letI : IsProper c := hc
  haveI : IsLocallyNoetherian F := LocallyOfFiniteType.isLocallyNoetherian c
  haveI : CompactSpace F := (quasiCompact_iff_compactSpace c).mp inferInstance
  letI : F.Over (Spec (CommRingCat.of KB)) := ⟨c⟩
  haveI : LocallyOfFiniteType c := inferInstance
  by_cases hdim : topologicalKrullDim F = 1
  · haveI : IsProper (F ↘ Spec (CommRingCat.of KB)) := hc
    exact HodgeAtoms.AlgebraicCycle.degree_div_eq_zero KB hdim s
  · rw [AlgebraicGeometry.AlgebraicCycle.degree_apply]
    apply finsum_eq_zero_of_forall_eq_zero
    intro x
    by_cases hord : F.ord (s : F.functionField) x = 0
    · simp [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply, hord]
    · have hco : Order.coheight x = 1 := by
        by_contra h
        exact hord (F.ord_eq_zero_of_coheight_neq_one h _)
      by_cases hres : c.residueDegree x = 0
      · simp [hres]
      · exfalso
        letI : (Spec (CommRingCat.of KB)).Over (Spec (CommRingCat.of KB)) := ⟨𝟙 _⟩
        have hIsOver : c.IsOver (Spec (CommRingCat.of KB)) :=
          ⟨Category.comp_id c⟩
        haveI : LocallyOfFiniteType (F ↘ Spec (CommRingCat.of KB)) :=
          inferInstanceAs (LocallyOfFiniteType c)
        have hheight : Order.height (c x) = Order.height x :=
          TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero KB c hres
        have hmin : IsMin (c x) := fun y _ => (Subsingleton.elim (c x) y).le
        rw [Order.height_eq_zero.mpr hmin] at hheight
        have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim KB x
        rw [hco, ← hheight] at hsum
        apply hdim
        rw [← hsum]
        norm_num

end HodgeAtoms.Stack
