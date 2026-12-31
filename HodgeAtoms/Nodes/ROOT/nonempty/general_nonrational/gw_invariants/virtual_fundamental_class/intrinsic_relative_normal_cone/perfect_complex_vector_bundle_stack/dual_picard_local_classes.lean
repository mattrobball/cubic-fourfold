module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.CategoryTheory.Sites.Sieves.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_local_classes_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_local_classes_small

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

/-- On one small cover the restrictions of Picard objects have small image up to isomorphism. -/
@[blueprint "dual_picard_local_classes"]
theorem dualPicardLocalClasses
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hDM E)
    (W : AsSmall.{1} F.CoGrothendieck) :
    let P := dmStackDualPicard F hF hStk site hDM v E
    ∃ (I : Type) (X : I → AsSmall.{1} F.CoGrothendieck) (f : ∀ i, X i ⟶ W),
      Sieve.ofArrows X f ∈ FlatTopology(F, site) W ∧
      ∀ i, Small.{0} (Set.range (fun x : P.obj ⟨op W⟩ =>
          toSkeleton ((P.map (f i).op.toLoc).toFunctor.obj x))) := by
  classical
  haveI : ∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  obtain ⟨I, X, f, hcov, hpiece⟩ :=
    dualPicardLocalClasses_compare F hF hStk site hDM v E hE W
  show ∃ (I : Type) (X : I → AsSmall.{1} F.CoGrothendieck) (f : ∀ i, X i ⟶ W),
    Sieve.ofArrows X f ∈ FlatTopology(F, site) W ∧
    ∀ i, Small.{0} (Set.range
      (fun x : (dmStackDualPicard F hF hStk site hDM v E).obj ⟨op W⟩ =>
        toSkeleton (((dmStackDualPicard F hF hStk site hDM v E).map
          (f i).op.toLoc).toFunctor.obj x)))
  refine ⟨I, X, f, hcov, fun i => ?_⟩
  obtain ⟨haff, C, hCz, hCreal, hiso⟩ := hpiece i
  haveI : Small.{0} (Skeleton
      ((dmStackDualPicard F hF hStk site hDM v E).obj ⟨op (X i)⟩)) :=
    dualPicardLocalClasses_small F hF hStk site hDM v E (X i) haff C hCz hCreal hiso
  exact small_of_injective (f := Subtype.val) Subtype.val_injective
end HodgeAtoms
