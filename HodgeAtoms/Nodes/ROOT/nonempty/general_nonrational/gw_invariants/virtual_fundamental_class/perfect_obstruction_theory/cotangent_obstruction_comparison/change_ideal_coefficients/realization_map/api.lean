module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.chart_comparison.api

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


universe u


set_option cleanup.letToHave false in
theorem chartPullbackComparisonHom_square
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
    let RZ := structureSheafCommRing (ofAlgSpace (AlgSpace.ofScheme.obj Z)).toSchPseudofunctor
    let RP := structureSheafCommRing P.toSchPseudofunctor
    let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
    let RU := structureSheafCommRing (ofAlgSpace (AlgSpace.ofScheme.obj U)).toSchPseudofunctor
    let D' := modulePullback RZ RU
      (inducedEtaleRingedToposMorphism
        (X := ofAlgSpace (AlgSpace.ofScheme.obj Z))
        (X' := ofAlgSpace (AlgSpace.ofScheme.obj U))
        (schemeStackMap gU) (SDM Z) (SDM U))
    let F := modulePullback RZ RP
      (inducedEtaleRingedToposMorphism
        (X := ofAlgSpace (AlgSpace.ofScheme.obj Z)) (X' := P) fP (SDM Z) hP)
    let G := modulePullback RP RX
      (inducedEtaleRingedToposMorphism (X := P) (X' := ofAlgSpace X) r hP (algebraicSpace_isDeligneMumford X))
    let H := modulePullback RX RU
      (inducedEtaleRingedToposMorphism
        (X := ofAlgSpace X) (X' := ofAlgSpace (AlgSpace.ofScheme.obj U))
        uMap (algebraicSpace_isDeligneMumford X) (SDM U))
    let D := modulePullback (structureSheafCommRing (schemeStack Z).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack U).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (schemeStackMap gU) (SDM Z) (SDM U))
    let B (N : DifferentialStackModules (schemeStack Z)) :=
      dmModulePullbackObj (algebraicSpace_isDeligneMumford X) (SDM U) uMap
        (dmModulePullbackObj hP (algebraicSpace_isDeligneMumford X) r (dmModulePullbackObj (SDM Z) hP fP N))
    ∀ (m : D.obj A ⟶ B A) (m' : D.obj A' ⟶ B A'),
      HEq m (chartPullbackComparisonHom hP fP X r g eg A uMap gU eComp) →
      HEq m' (chartPullbackComparisonHom hP fP X r g eg A' uMap gU eComp) →
      D.map v ≫ m' = m ≫ H.map (G.map (F.map v)) := by
  intro RZ RP RX RU D' F G H D B
  have hd : D = D' := rfl
  rw [hd]
  intro m m' hm hm'
  dsimp only [B, D', F, G, H, RZ, RP, RX, RU, dmModulePullbackObj] at hm hm' ⊢
  have h₁ := eq_of_heq hm
  have h₂ := eq_of_heq hm'
  rw [h₁,h₂]
  have h := chartPullbackComparisonHom_map hP fP X r g eg v uMap gU eComp
  dsimp only at h
  exact h

end HodgeAtoms.Stack
