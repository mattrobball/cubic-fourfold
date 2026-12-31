module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.transferSquare.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.ringMapCells
public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack.CotangentLocal
universe w

variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B C : Sheaf J CommRingCat.{w}}
  (α : A ⟶ B) (β : B ⟶ C)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))]

set_option backward.isDefEq.respectTransparency false in
/-- A square of maps between pairs of composable arrows of ring sheaves
induces a strict comparison of the two composition maps on cochains. -/
theorem ringMapSquareTransfers
    {D' : Type w} [SmallCategory D'] {J' : GrothendieckTopology D'}
    [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A' B' C' : Sheaf J' CommRingCat.{w}} (α' : A' ⟶ B') (β' : B' ⟶ C')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C'))]
    (g : RingedToposMorphism C C')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (b : (ringedInverseImage g.geometric).obj B ⟶ B')
    (ha : (ringedInverseImage g.geometric).map α ≫ b = a ≫ α')
    (hb : (ringedInverseImage g.geometric).map β ≫ g.structureMap = b ≫ β') :
    let f : RingedToposMorphism B B' := ⟨g.geometric, b⟩
    let p : RingedToposMorphism B C' := ⟨g.geometric, b ≫ β'⟩
    let i := ringedToposMorphismOfRingMap β
    let j := ringedToposMorphismOfRingMap β'
    let hc : (ringedInverseImage g.geometric).map (α ≫ β) ≫ g.structureMap = a ≫ (α' ≫ β') := by
      rw [Functor.map_comp, Category.assoc, hb, ← Category.assoc, ha, Category.assoc]
    ∃ (σ : RingedToposMorphism.Iso p (i.comp g)) (τ : RingedToposMorphism.Iso p (f.comp j)),
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C i).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B' C' j).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B B' f).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso C C' g).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' p).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' (i.comp g)).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso B C' (f.comp j)).choose
    let L := cotangentCochainComplexOfSheafMap α
    let r := Functor.mapHomologicalComplexCompIso
      ((modulePullbackTwoIso σ).trans (modulePullbackCompIso i g)).symm (ComplexShape.up ℤ)
    let t := Functor.mapHomologicalComplexCompIso
      ((modulePullbackTwoIso τ).trans (modulePullbackCompIso f j)).symm (ComplexShape.up ℤ)
    ((modulePullback C C' g).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (ringedCotangentCompositionChainMap α β) ≫ cotangentTransferComplexMap (α ≫ β) (α' ≫ β') g a hc =
      (r.hom.app L ≫ t.inv.app L ≫
        ((modulePullback B' C' j).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (cotangentTransferComplexMap α α' f a ha)) ≫ ringedCotangentCompositionChainMap α' β' := by
  intro f p i j hc
  refine (ringMapSquareCells β β' g b hb).elim fun σ hh => hh.elim fun τ hστ => ?_
  refine ⟨σ, τ, ?_⟩
  have hp : (ringedInverseImage p.geometric).map α ≫ p.structureMap = a ≫ (α' ≫ β') := by
    change (ringedInverseImage g.geometric).map α ≫ b ≫ β' = _
    rw [← Category.assoc, ha, Category.assoc]
  have hi : (ringedInverseImage i.geometric).map α ≫ i.structureMap =
      (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A ≫ (α ≫ β) :=
    (reassoc_of% (RingedToposMorphism.inverseImageIdentityComparison J).hom.naturality α) β
  have hj : (ringedInverseImage j.geometric).map α' ≫ j.structureMap =
      (RingedToposMorphism.inverseImageIdentityComparison J').hom.app A' ≫ (α' ≫ β') :=
    (reassoc_of% (RingedToposMorphism.inverseImageIdentityComparison J').hom.naturality α') β'
  with_reducible exact ringedCotangentCompositionChainMap_square α β α' β' f g p a a a ha hc hp hi hj σ τ (hστ a).1 (hστ a).2
end HodgeAtoms.Stack.CotangentLocal
