module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.iterated

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
set_option backward.isDefEq.respectTransparency true

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


attribute [local irreducible] HodgeAtoms.Stack.inducedEtaleRingedToposMorphism HodgeAtoms.Stack.inducedEtaleGeometricMorphism
universe u


/-- The comparison from direct chart pullback to iterated pullback
is natural in the module on the target scheme. -/
theorem chartPullbackComparisonHom_map
    {Z U : Scheme.{u}} {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Z))
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (eg : Cell(ofAlgSpace X, schemeStack Z; r.vcomp fP, algebraicSpaceStackMap g))
    {A A' : DifferentialStackModules (schemeStack Z)} (v : A ⟶ A')
    (uMap : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace X))
    (gU : U ⟶ Z)
    (eComp : Cell(schemeStack U, schemeStack Z;
      uMap.vcomp (algebraicSpaceStackMap g), schemeStackMap gU)) :
    let hX := algebraicSpace_isDeligneMumford X
    let RZ := structureSheafCommRing (ofAlgSpace (AlgSpace.ofScheme.obj Z)).toSchPseudofunctor
    let RP := structureSheafCommRing P.toSchPseudofunctor
    let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
    let RU := structureSheafCommRing (ofAlgSpace (AlgSpace.ofScheme.obj U)).toSchPseudofunctor
    let D := modulePullback RZ RU
      (inducedEtaleRingedToposMorphism
        (X := ofAlgSpace (AlgSpace.ofScheme.obj Z))
        (X' := ofAlgSpace (AlgSpace.ofScheme.obj U))
        (schemeStackMap gU) (SDM Z) (SDM U))
    let F := modulePullback RZ RP
      (inducedEtaleRingedToposMorphism
        (X := ofAlgSpace (AlgSpace.ofScheme.obj Z)) (X' := P) fP (SDM Z) hP)
    let G := modulePullback RP RX
      (inducedEtaleRingedToposMorphism (X := P) (X' := ofAlgSpace X) r hP hX)
    let H := modulePullback RX RU
      (inducedEtaleRingedToposMorphism
        (X := ofAlgSpace X) (X' := ofAlgSpace (AlgSpace.ofScheme.obj U))
        uMap hX (SDM U))
    D.map v ≫ chartPullbackComparisonHom hP fP X r g eg A' uMap gU eComp =
      chartPullbackComparisonHom hP fP X r g eg A uMap gU eComp ≫ H.map (G.map (F.map v)) := by
  intro hX RZ RP RX RU D F G H
  let totalCell : Cell(schemeStack U, schemeStack Z;
      schemeStackMap gU, uMap.vcomp (r.vcomp fP)) :=
    eComp.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) uMap eg.symm
  let e₁ := HodgeAtoms.etaleModuleTwoIso
    (X := ofAlgSpace (AlgSpace.ofScheme.obj Z))
    (Y := ofAlgSpace (AlgSpace.ofScheme.obj U))
    totalCell (SDM Z) (SDM U)
  let e₂ := HodgeAtoms.etaleModuleCompIso
    (X := ofAlgSpace (AlgSpace.ofScheme.obj Z)) (Y := ofAlgSpace X)
    (Z := ofAlgSpace (AlgSpace.ofScheme.obj U))
    (r.vcomp fP) uMap (SDM Z) hX (SDM U)
  let e₃ := HodgeAtoms.etaleModuleCompIso
    (X := ofAlgSpace (AlgSpace.ofScheme.obj Z)) (Y := P) (Z := ofAlgSpace X)
    fP r (SDM Z) hP hX
  have h := iteratedPullbackComparison_natural (F := F) (G := G) (L := D) H e₁.hom e₂.hom e₃.hom v
  unfold chartPullbackComparisonHom
  exact h

end HodgeAtoms.Stack
