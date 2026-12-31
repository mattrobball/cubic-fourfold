module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.detect
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_diagonal
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reindex_section
public import HodgeAtoms.Nodes.Concepts.cech_ringed_split_pair.canonical_retraction

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
universe u
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency true in
def DoubleCechAgrees
    (Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u})
    (δ : Y ⟶ semiSimplexDoubleFunctor.op ⋙ Y)
    (hp : δ ≫ semiSimplexDoubleMap₁ Y = 𝟙 Y) (hq : δ ≫ semiSimplexDoubleMap₂ Y = 𝟙 Y)
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{u+1}}
    (φ : RingedToposMorphism R (SimplicialSpaceEtaleSite.structureSheaf Y)) : Prop :=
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
      Functor.whiskerLeft φ.geometric.L i = Functor.whiskerLeft φ.geometric.L j

end HodgeAtoms.Stack
