module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.detect
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_diagonal
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reindex_section
public import HodgeAtoms.Nodes.Concepts.cech_ringed_split_pair.canonical_retraction

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.agreement
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
universe u w
section
variable {C D : Type w} [SmallCategory C] [SmallCategory D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency true in
theorem directImage_single_isZero_of_whisker (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf S))
    (t : RingedToposMorphism S S)
    (i j : (RingedToposMorphism.id S).geometric.L ⟶ t.geometric.L)
    (hw : Functor.whiskerLeft φ.geometric.L i = Functor.whiskerLeft φ.geometric.L j)
    (he : ∀
    (hi : (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction t.geometric).homEquiv S S
          t.structureMap) ≫
      (conjugateEquiv t.geometric.adj (RingedToposMorphism.id S).geometric.adj i).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction (RingedToposMorphism.id S).geometric).homEquiv S S
          (RingedToposMorphism.id S).structureMap))
    (hj : (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction t.geometric).homEquiv S S
          t.structureMap) ≫
      (conjugateEquiv t.geometric.adj (RingedToposMorphism.id S).geometric.adj j).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction (RingedToposMorphism.id S).geometric).homEquiv S S
          (RingedToposMorphism.id S).structureMap)),
      ∃ r : (modulePullback S S t).obj M ⟶ M,
        (modulePullbackMapOfEta i hi).app M ≫ r = (modulePullbackIdIso S).hom.app M ∧
        (modulePullbackMapOfEta j hj).app M ≫ r = 0)
    (hi : (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction t.geometric).homEquiv S S
          t.structureMap) ≫
      (conjugateEquiv t.geometric.adj (RingedToposMorphism.id S).geometric.adj i).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction (RingedToposMorphism.id S).geometric).homEquiv S S
          (RingedToposMorphism.id S).structureMap))
    (hj : (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction t.geometric).homEquiv S S
          t.structureMap) ≫
      (conjugateEquiv t.geometric.adj (RingedToposMorphism.id S).geometric.adj j).app
        ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose K (forget CommRingCat.{w})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction (RingedToposMorphism.id S).geometric).homEquiv S S
          (RingedToposMorphism.id S).structureMap)) :
    IsZero ((unboundedTotalDirectImage φ).obj ((DerivedCategory.singleFunctor _ 0).obj M)) := by
  obtain ⟨r, hr, hz⟩ := he hi hj
  exact directImage_single_isZero_of_eta φ M t i j hi hj
    (derivedPullback_agree_of_whisker φ (p := RingedToposMorphism.id S) (t := t) i j hi hj hw) r hr hz

end
attribute [local instance] _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency true in
theorem reindexSection_directImage_isZero
    (Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (δ : Y ⟶ semiSimplexDoubleFunctor.op ⋙ Y)
    (hp : δ ≫ semiSimplexDoubleMap₁ Y = 𝟙 Y) (hq : δ ≫ semiSimplexDoubleMap₂ Y = 𝟙 Y)
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{u+1}}
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf
      (SimplicialSpaceEtaleSite.structureSheaf Y)))]
    (φ : RingedToposMorphism R (SimplicialSpaceEtaleSite.structureSheaf Y))
    (M : SheafOfModules.{u+1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
      Y)))
    (H :
      let S := SimplicialSpaceEtaleSite.structureSheaf Y
      let I := RingedToposMorphism.id S
      let G := semiSimplexDoubleFunctor
      let p := semiSimplexDoubleMap₁ Y
      let q := semiSimplexDoubleMap₂ Y
      let e := (exists_ringed_retraction_canonical p δ hp).choose_spec.choose
      let f := (exists_ringed_retraction_canonical q δ hq).choose_spec.choose
      let t : RingedToposMorphism S S := (simplicialSpaceEtaleSiteReindexRinged G Y).comp (Ringed δ)
      let i : I.geometric.L ⟶ t.geometric.L := e.toGeometricIso.alpha.inv ≫
        Functor.whiskerRight (reindexEtaNatTrans G Y semiSimplexDoubleTheta₁ p
          (semiSimplexDoubleMap₁_app Y)) (Ringed δ).geometric.L
      let j : I.geometric.L ⟶ t.geometric.L := f.toGeometricIso.alpha.inv ≫
        Functor.whiskerRight (reindexEtaNatTrans G Y semiSimplexDoubleTheta₂ q
          (semiSimplexDoubleMap₂_app Y)) (Ringed δ).geometric.L
      Functor.whiskerLeft φ.geometric.L i = Functor.whiskerLeft φ.geometric.L j ∧
      ∀
    (hi : (sheafCompose (topology Y) (forget CommRingCat.{u+1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction t.geometric).homEquiv S S
          t.structureMap) ≫
      (conjugateEquiv t.geometric.adj I.geometric.adj i).app
        ((sheafCompose (topology Y) (forget CommRingCat.{u+1})).obj S) =
      (sheafCompose (topology Y) (forget CommRingCat.{u+1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction I.geometric).homEquiv S S
          I.structureMap))
    (hj : (sheafCompose (topology Y) (forget CommRingCat.{u+1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction t.geometric).homEquiv S S
          t.structureMap) ≫
      (conjugateEquiv t.geometric.adj I.geometric.adj j).app
        ((sheafCompose (topology Y) (forget CommRingCat.{u+1})).obj S) =
      (sheafCompose (topology Y) (forget CommRingCat.{u+1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction I.geometric).homEquiv S S
          I.structureMap)),
      ∃ r : (modulePullback S S t).obj M ⟶ M,
        (modulePullbackMapOfEta (f := I) (f' := t) i hi).app M ≫ r = (modulePullbackIdIso S).hom.app M ∧
        (modulePullbackMapOfEta (f := I) (f' := t) j hj).app M ≫ r = 0) :
    IsZero ((unboundedTotalDirectImage φ).obj ((DerivedCategory.singleFunctor _ 0).obj M)) := by
  let p := semiSimplexDoubleMap₁ Y
  let q := semiSimplexDoubleMap₂ Y
  let e := (exists_ringed_retraction_canonical p δ hp).choose_spec.choose
  let f := (exists_ringed_retraction_canonical q δ hq).choose_spec.choose
  let t := (simplicialSpaceEtaleSiteReindexRinged semiSimplexDoubleFunctor Y).comp (Ringed δ)
  let I := RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf Y)
  let i : I.geometric.L ⟶ t.geometric.L := e.toGeometricIso.alpha.inv ≫
    Functor.whiskerRight (reindexEtaNatTrans semiSimplexDoubleFunctor Y semiSimplexDoubleTheta₁ p
      (semiSimplexDoubleMap₁_app Y)) (Ringed δ).geometric.L
  let j : I.geometric.L ⟶ t.geometric.L := f.toGeometricIso.alpha.inv ≫
    Functor.whiskerRight (reindexEtaNatTrans semiSimplexDoubleFunctor Y semiSimplexDoubleTheta₂ q
      (semiSimplexDoubleMap₂_app Y)) (Ringed δ).geometric.L
  have hi := reindexSectionEta semiSimplexDoubleFunctor Y semiSimplexDoubleTheta₁ p (semiSimplexDoubleMap₁_app Y) δ e
  have hj := reindexSectionEta semiSimplexDoubleFunctor Y semiSimplexDoubleTheta₂ q (semiSimplexDoubleMap₂_app Y) δ f
  exact directImage_single_isZero_of_whisker φ M t i j H.1 H.2 hi hj

end HodgeAtoms.Stack
