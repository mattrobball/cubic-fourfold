module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.transferSquare.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.ringMapCells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition.api
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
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
theorem ringMapSquareCanonical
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
    σ.toGeometricIso.alpha = (Functor.leftUnitor g.geometric.L).symm ∧
    τ.toGeometricIso.alpha = (Functor.rightUnitor g.geometric.L).symm ∧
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
  have cells :
    ∃ (σ : RingedToposMorphism.Iso p (i.comp g)) (τ : RingedToposMorphism.Iso p (f.comp j)),
    σ.toGeometricIso.alpha = (Functor.leftUnitor g.geometric.L).symm ∧
    τ.toGeometricIso.alpha = (Functor.rightUnitor g.geometric.L).symm ∧
    a = (inverseImageTwoMorphismComparison σ.toGeometricIso).hom.app A ≫
      (inverseImageCompositionComparison i.geometric g.geometric).hom.app A ≫
      (ringedInverseImage g.geometric).map ((inverseImageIdentityComparison J).hom.app A) ≫ a ∧
    a = (inverseImageTwoMorphismComparison τ.toGeometricIso).hom.app A ≫
      (inverseImageCompositionComparison f.geometric j.geometric).hom.app A ≫
      (ringedInverseImage j.geometric).map a ≫ (inverseImageIdentityComparison J').hom.app A' := by
    let σ := geometricIsoFromInverseImage (f := g.geometric)
      (g := GeometricMorphism.comp (GeometricMorphism.id J) g.geometric) (Functor.leftUnitor g.geometric.L).symm
    let τ := geometricIsoFromInverseImage (f := g.geometric)
      (g := GeometricMorphism.comp g.geometric (GeometricMorphism.id J')) (Functor.rightUnitor g.geometric.L).symm
    refine ⟨⟨σ, ?_⟩, ⟨τ, ?_⟩, rfl, rfl, ringMapSquareUnit g.geometric a⟩
    · have eq := (ringMapSquareUnit g.geometric (b ≫ β')).1
      rw [← hb] at eq
      simpa only [i, p, comp_structureMap, ringedToposMorphismOfRingMap, σ, Functor.map_comp, Category.assoc, hb]
        using! eq.symm
    · have eq := congrArg (fun t => t ≫ β') (ringMapSquareUnit g.geometric b).2
      simpa only [f, j, p, comp_structureMap, ringedToposMorphismOfRingMap, τ, Category.assoc] using! eq.symm
  obtain ⟨σ, τ, hσ, hτ, hστ⟩ := cells
  refine ⟨σ, τ, hσ, hτ, ?_⟩
  have hp : (ringedInverseImage p.geometric).map α ≫ p.structureMap = a ≫ (α' ≫ β') := by
    change (ringedInverseImage g.geometric).map α ≫ b ≫ β' = _
    rw [← Category.assoc, ha, Category.assoc]
  have hi : (ringedInverseImage i.geometric).map α ≫ i.structureMap =
      (RingedToposMorphism.inverseImageIdentityComparison J).hom.app A ≫ (α ≫ β) :=
    (reassoc_of% (RingedToposMorphism.inverseImageIdentityComparison J).hom.naturality α) β
  have hj : (ringedInverseImage j.geometric).map α' ≫ j.structureMap =
      (RingedToposMorphism.inverseImageIdentityComparison J').hom.app A' ≫ (α' ≫ β') :=
    (reassoc_of% (RingedToposMorphism.inverseImageIdentityComparison J').hom.naturality α') β'
  with_reducible exact ringedCotangentCompositionChainMap_square α β α' β' f g p a a a ha hc hp hi hj σ τ hστ.1 hστ.2
end HodgeAtoms.Stack.CotangentLocal
