module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import HodgeAtoms.Nodes.«def».chow.generic_fibre_degree_zero

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The function field of an integral scheme `V` is the function field of the generic fibre
`G` of a dominant morphism `f : V_B ⟶ B` from a dense open subscheme `V_B` of `V`, when that
generic fibre is integral: the open immersion identifies the function fields of `V` and `V_B`,
and the generic-fibre inclusion `G ⟶ V_B` is an isomorphism on the stalk at the generic point
of `G`, which is a field, so the generic point of `G` maps to the generic point of `V_B`. -/
@[blueprint "contracted_image.generic_fibre_field_iso.chart_generic_fibre_field_iso.scheme_generic_fibre"]
theorem genericFibre_fieldIso_chartGenericFibreFieldIso_schemeGenericFibre
    {V V_B B G : Scheme.{u}} [IsIntegral V] [IsIntegral V_B] [IsIntegral B] [IsIntegral G]
    (i : V_B ⟶ V) (hi : IsOpenImmersion i)
    (higen : i (genericPoint V_B) = genericPoint V)
    (f : V_B ⟶ B) (hf : IsDominant f) (eG : G ≅ f.fiber (genericPoint B)) :
    Nonempty (V.functionField ≃+* G.functionField) := by
  haveI : IsOpenImmersion i := hi
  haveI : IsDominant f := hf
  haveI : IsDominant i := isDominant_iff_genericPoint_eq.mpr higen
  haveI : IsIntegral (f.fiber (genericPoint B)) := IsIntegral.of_isIso eG.hom
  have hstalk : IsIso ((f.fiberι (genericPoint B)).stalkMap
      (genericPoint (f.fiber (genericPoint B)))) :=
    HodgeAtoms.AlgebraicCycle.isIso_stalkMap_fiberι_genericPoint f _
  haveI := hstalk
  have hfield : IsField ((f.fiber (genericPoint B)).presheaf.stalk
      (genericPoint (f.fiber (genericPoint B)))) :=
    Field.toIsField _
  have hιgen : (f.fiberι (genericPoint B)) (genericPoint (f.fiber (genericPoint B))) =
      genericPoint V_B := by
    apply Scheme.eq_genericPoint_of_isField_stalk
    exact MulEquiv.isField hfield
      (asIso ((f.fiberι (genericPoint B)).stalkMap
        (genericPoint (f.fiber (genericPoint B))))).commRingCatIsoToRingEquiv.toMulEquiv
  haveI : IsDominant (f.fiberι (genericPoint B)) := isDominant_iff_genericPoint_eq.mpr hιgen
  haveI : IsDominant eG.symm.hom := inferInstance
  exact ⟨i.functionFieldEquiv.trans
    ((f.fiberι (genericPoint B)).functionFieldEquiv.trans eG.symm.hom.functionFieldEquiv.symm)⟩

end HodgeAtoms.Stack
