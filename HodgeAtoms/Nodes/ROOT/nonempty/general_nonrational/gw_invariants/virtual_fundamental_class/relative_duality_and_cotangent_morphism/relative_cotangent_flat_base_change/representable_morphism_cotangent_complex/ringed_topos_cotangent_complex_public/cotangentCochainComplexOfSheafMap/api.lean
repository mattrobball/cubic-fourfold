module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u




/-- The full cotangent complex has no cohomology in positive degrees. -/
theorem ringedToposCotangentComplex_isLE
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A : Sheaf J CommRingCat.{u}} {B : Sheaf K CommRingCat.{u}}
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf B))]
    (f : Sheaf.RingedToposMorphism A B) :
    (ringedToposCotangentComplex f).IsLE 0 := by
  rw [ringedToposCotangentComplex, DerivedCategory.isLE_Q_obj_iff, CochainComplex.isLE_iff]
  intro i hi
  apply HomologicalComplex.ExactAt.of_isZero
  have : (cotangentCochainComplexOfSheafMap f.structureMap).IsStrictlyLE 0 := by
    unfold cotangentCochainComplexOfSheafMap
    infer_instance
  exact (cotangentCochainComplexOfSheafMap f.structureMap).isZero_of_isStrictlyLE 0 i hi

/-- The localization of the cochain cotangent complex of the structure map of a morphism of
ringed topoi has no cohomology in positive degrees. -/
theorem qObj_cotangentCochainComplexOfSheafMap_isLE
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A : Sheaf J CommRingCat.{u}} {B : Sheaf K CommRingCat.{u}}
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf B))]
    (f : Sheaf.RingedToposMorphism A B) :
    (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap f.structureMap)).IsLE 0 :=
  ringedToposCotangentComplex_isLE f

end HodgeAtoms.Stack
