module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.residue_divisor

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order
namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry HodgeAtoms.Chow.FirstChernCapCommute

/-- Compare the principal cycle of a common component in two ambients.
Agreement of the two units can be checked in the common residue field. -/
theorem regularSpecialization_commonDivisor {Y T U : Scheme.{0}}
    [IsLocallyNoetherian Y] [IsLocallyNoetherian U]
    (l : T ⟶ Y) [AlgebraicGeometry.IsClosedImmersion l]
    (i : T ⟶ U) [AlgebraicGeometry.IsClosedImmersion i]
    (z : T) (e : cycleComponent Y (l z) ⟶ T) [ce : AlgebraicGeometry.IsClosedImmersion e]
    (he : e ≫ l = cycleComponentι Y (l z)) (s : (Y.residueField (l z))ˣ)
    (u : (U.residueField (i z))ˣ)
    (h : l.residueFieldMap z s.val = i.residueFieldMap z u.val) :
    letI : IsLocallyNoetherian (cycleComponent Y (l z)) :=
      LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι Y _)
    letI : IsLocallyNoetherian (cycleComponent U (i z)) :=
      LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι U _)
    AlgebraicCycle.map (e ≫ i) height height
      (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv (l z)).toMonoidHom s)) =
    AlgebraicCycle.map (cycleComponentι U (i z)) height height
      (AlgebraicCycle.div (Units.map (cycleComponentFunctionFieldEquiv (i z)).toMonoidHom u)) := by
  let _ : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian i
  have hl := @regularSpecialization_residueDivisor Y T T _ _ l _ (𝟙 T) _ z e ce he s
  have hi := regularSpecialization_residueDivisor (𝟙 U) i z
    (cycleComponentι U ((𝟙 U : U ⟶ U) (i z))) (Category.comp_id _) u
  simp only [Scheme.residueFieldMap_id, Category.comp_id] at hl hi
  erw [AlgebraicCycle.map_height_comp_of_isClosedImmersion, hl]
  refine Eq.trans ?_ hi.symm
  rw [AlgebraicCycle.map_height_comp_of_isClosedImmersion]
  congr 3
  apply Units.ext
  exact congrArg (cycleComponentFunctionFieldEquiv z) h

end HodgeAtoms.Stack
