module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u


/-- The alternating face complex of the sheafified simplicial cotangent module,
with simplicial degree n placed in cohomological degree -n. -/
def cotangentCochainComplexOfSheafMap
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A B : Sheaf J CommRingCat.{u}} (f : A ⟶ B) :
    CochainComplex (SheafOfModules.{u} (ringCatSheaf B)) ℤ :=
  ((AlgebraicTopology.alternatingFaceMapComplex _).obj
    (cotangentSimplicialModuleOfSheafMap f)).extend ComplexShape.embeddingDownNat

/-- The cotangent complex of a morphism of ringed topoi is the full cotangent complex
of its inverse-image structure map, localized at quasi-isomorphisms. -/
@[blueprint "ringed_topos_cotangent_complex"]
def ringedToposCotangentComplex
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A : Sheaf J CommRingCat.{u}} {B : Sheaf K CommRingCat.{u}}
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf B))]
    (f : Sheaf.RingedToposMorphism A B) : DerivedCategory (SheafOfModules.{u} (ringCatSheaf B)) :=
  DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap f.structureMap)


end HodgeAtoms.Stack
