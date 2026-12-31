module
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_boundary.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false



/-- The correction, third comparison and shifted boundary on an augmented site. -/
def BigJFixedSiteBoundary
    {C D E : Type 1} [SmallCategory C] [SmallCategory D] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasWeakSheafify H AddCommGrpCat.{1}] [H.WEqualsLocallyBijective AddCommGrpCat.{1}]
    {A B : Sheaf J CommRingCat.{1}} {S : Sheaf K CommRingCat.{1}} {W : Sheaf H CommRingCat.{1}}
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf B))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf S))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf W))]
    (t : A ⟶ B) (d : RingedToposMorphism B S) (ε : RingedToposMorphism W S)
    {L : DerivedCategory (SheafOfModules.{1} (ringCatSheaf B))}
    (c : L ⟶ DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} t))
    {N : DerivedCategory (SheafOfModules.{1} (ringCatSheaf W))}
    (f : (unboundedTotalDirectImage ε).obj (ringedToposCotangentComplex.{1} d) ⟶ N⟦(1 : ℤ)⟧) : Prop :=
    let a := (ringedInverseImage d.geometric).map t
    let b := d.structureMap
    let R := unboundedTotalDirectImage ε
    let D := ringedToposTotalLeftPullback _ _ d
    let row := cotangentTowerRow.{1} a b
    let M := D.obj L
    letI : R.CommShift ℤ := unboundedTotalDirectImageCommShift ε
    ∃ (z : row.X₃ ⟶ cotangentCochainComplexOfSheafMap.{1} b)
      (ζ : D.obj (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} t)) ⟶
        DerivedCategory.Q.obj row.X₁)
      (r : DerivedCategory.Q.obj row.X₃ ≅ ringedToposCotangentComplex.{1} d),
      IsCotangentTowerComparison a b z ∧
      IsCotangentTowerPullbackDerivedMap t d ζ ∧
      r.hom = DerivedCategory.Q.map z ∧
      IsIso (R.map ((D.map c ≫ ζ)⟦(1 : ℤ)⟧')) ∧
      ∃ k : N = R.obj M,
        f ≫ ((eqToHom k)⟦(1 : ℤ)⟧' ≫ (R.commShiftIso 1).inv.app M) ≫ R.map ((D.map c ≫ ζ)⟦(1 : ℤ)⟧') =
          R.map (r.inv ≫ (DerivedCategory.triangleOfSES (cotangentTowerRow_shortExact a b)).mor₃)
end HodgeAtoms.Stack
