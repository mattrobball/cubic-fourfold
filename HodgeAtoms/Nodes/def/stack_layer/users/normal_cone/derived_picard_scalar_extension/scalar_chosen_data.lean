module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_restriction_comparison
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.local_additivity_braided_part
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardRestriction
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  {O : Sheaf J RingCat.{w}} {M N : SheafOfModules.{w} O}

/-- The braided structure of the scalar endofunctor for the chosen Picard structures on the
fibres of the quotient stack, selected by `pushforward_local_additive_braided_part`. -/
noncomputable abbrev scalarChosenBraided (δ : M ⟶ N) (U : C) (s : O.obj.obj (op U)) :
    letI : MonoidalCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
      Classical.choose (abelianQuotientStack_picardStructure J _ _
        ((SheafOfModules.toSheaf O).map δ)) U
    letI : SymmetricCategory (sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map δ) U) :=
      Classical.choose (Classical.choose_spec
        (abelianQuotientStack_picardStructure J _ _ ((SheafOfModules.toSheaf O).map δ))) U
    (moduleScalar δ U s).Braided :=
  Classical.choose (QuotientObject.pushforward_local_additive_braided_part U
    (_root_.SheafOfModules.sliceSMul M U s) (_root_.SheafOfModules.sliceSMul M U s)
    (_root_.SheafOfModules.sliceSMul N U s) (_root_.SheafOfModules.sliceSMul N U s)
    (sliceSMul_comm δ U s) (sliceSMul_comm δ U s))

/-- The comparison of scalar pushforward with restriction, selected by
`moduleScalar_restriction_comparison`. -/
noncomputable def scalarRestrictionIso (δ : M ⟶ N) {U V : C} (g : V ⟶ U)
    (s : O.obj.obj (op U)) :
    moduleScalar δ U s ⋙
        QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g ≅
      QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map δ) g ⋙
        moduleScalar δ V (O.obj.map g.op s) :=
  Classical.choose (moduleScalar_restriction_comparison δ g s)

end HodgeAtoms.Stack
