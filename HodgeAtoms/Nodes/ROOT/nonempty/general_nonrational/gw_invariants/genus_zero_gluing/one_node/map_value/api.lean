module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

/-- The dual of a complex on a Deligne--Mumford stack is the internal Hom into the unit, for
the derived closed structure on modules over the structure-sheaf ring. -/
theorem complexDual_eq {M : StackInGroupoids.{0}} (P : DerivedCategory (DifferentialStackModules M)) :
    letI := derivedSheafMonoidalClosedData
      (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M))
    complexDual P = (ihom P).obj (𝟙_ (DerivedCategory (DifferentialStackModules M))) := by
  rfl

/-- The dual of a morphism of complexes is precomposition in the internal Hom into the unit,
for the derived closed structure. -/
theorem complexDualMap_eq {M : StackInGroupoids.{0}}
    {P P' : DerivedCategory (DifferentialStackModules M)} (f : P ⟶ P') :
    letI := derivedSheafMonoidalClosedData
      (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M))
    complexDualMap f = (MonoidalClosed.pre f).app (𝟙_ (DerivedCategory (DifferentialStackModules M))) := by
  rfl

/-- Unfolds the map from a pullback to the dual of the pulled-back dual. -/
theorem pullbackToDual_eq {M Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M) (hY : IsDeligneMumford Y)
    (t : StackInGroupoids.Hom M Y) (A : D[Y]) :
    letI := derivedSheafMonoidalClosedData Ret[M]
    letI := derivedSheafMonoidalClosedData Ret[Y]
    letI : (dmStackDerivedPullback t hY hM).Braided :=
      pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism t hY hM)
    pullbackToDual hM hY t A =
      MonoidalClosed.curry (Functor.LaxMonoidal.μ (dmStackDerivedPullback t hY hM) (complexDual A) A ≫
      (dmStackDerivedPullback t hY hM).map ((β_ (complexDual A) A).hom ≫
        (ihom.ev A).app (𝟙_ D[Y])) ≫ Functor.OplaxMonoidal.η (dmStackDerivedPullback t hY hM)) := by
  rfl

/-- Unfolds the map from the pullback of a dual to the dual of the pullback. -/
theorem dualPullback_eq {M N : StackInGroupoids.{0}} (hM : IsDeligneMumford M) (hN : IsDeligneMumford N)
    (g : StackInGroupoids.Hom N M) (P : D[M]) :
    letI := derivedSheafMonoidalClosedData Ret[M]
    letI := derivedSheafMonoidalClosedData Ret[N]
    letI : (dmStackDerivedPullback g hM hN).Braided :=
      pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hM hN)
    dualPullback hM hN g P =
      ((dmStackDerivedPullback g hM hN).ihomComparison P).app (𝟙_ D[M]) ≫
      (ihom ((dmStackDerivedPullback g hM hN).obj P)).map
        (Functor.OplaxMonoidal.η (dmStackDerivedPullback g hM hN)) := by
  rfl

/-- Unfolds the evaluation of sections. -/
theorem mapEvaluation_eq
    {M U P Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)
    (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom P U) {ϖ : StackInGroupoids.Hom P M} (c : Cell(P, M; ϖ, l.vcomp π))
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P, Y; l.vcomp F, G)) (Z : D[Y]) :
    mapEvaluation hM hU hP hY π F l c ε Z =
      (dmEtaleDerivedTwoMorphism hM hP c ≪≫ dmDerivedPullbackCompIso π l hM hU hP).hom.app _ ≫
      (dmStackDerivedPullback l hU hP).map ((adj(π,hM,hU)).counit.app _) ≫
        (dmDerivedPullbackCompIso F l hY hU hP).inv.app Z ≫ (dmEtaleDerivedTwoMorphism hY hP ε).hom.app Z := by
  rfl

/-- Unfolds the restriction of sections to a piece. -/
theorem mapRestriction_eq
    {M U P Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)
    (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom P U) {ϖ : StackInGroupoids.Hom P M} (c : Cell(P, M; ϖ, l.vcomp π))
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P, Y; l.vcomp F, G)) (Z : D[Y]) :
    mapRestriction hM hU hP hY π F l c ε Z =
      (adj(ϖ,hM,hP)).homEquiv _ _ (mapEvaluation hM hU hP hY π F l c ε Z) := by
  rfl

/-- Unfolds the base change map for sections. -/
theorem mapBaseChange_eq
    {M U P Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y)
    (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom P U) {N : StackInGroupoids.{0}} (hN : IsDeligneMumford N) {ϖ : StackInGroupoids.Hom P N}
    {g : StackInGroupoids.Hom N M} (c : Cell(P, M; ϖ.vcomp g, l.vcomp π))
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P, Y; l.vcomp F, G)) (Z : D[Y]) :
    mapBaseChange hM hU hP hY π F l hN c ε Z =
      (adj(ϖ,hN,hP)).homEquiv _ _
      ((dmDerivedPullbackCompIso g ϖ hM hN hP).inv.app _ ≫ mapEvaluation hM hU hP hY π F l c ε Z) := by
  rfl

/-- Unfolds the value at a section of the curves. -/
theorem mapValue_eq {M U Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hY : IsDeligneMumford Y) (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (s : StackInGroupoids.Hom M U)
    (c : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp π))
    {t : StackInGroupoids.Hom M Y} (ε : Cell(M, Y; s.vcomp F, t)) (Z : D[Y]) :
    mapValue hM hU hY π F s c ε Z =
      (dmDerivedPullbackIdentityIso M hM).inv.app _ ≫ mapEvaluation hM hU hM hY π F s c ε Z := by
  rfl

end HodgeAtoms.Stack
