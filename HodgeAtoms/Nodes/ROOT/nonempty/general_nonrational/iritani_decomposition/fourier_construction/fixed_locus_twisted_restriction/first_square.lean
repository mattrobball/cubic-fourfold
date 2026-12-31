module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.identity_triangle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_paste.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_reindex_counit_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition_comparison_associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism

public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
namespace HodgeAtoms.Stack

/-- The square for the first map in transitivity, with the base-ring identity
needed to paste the two cotangent maps. -/
theorem bigJFixed_first_square_explicit {C D E V : Type 1}
    [SmallCategory C] [SmallCategory D] [SmallCategory E] [SmallCategory V]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {H : GrothendieckTopology E} {I : GrothendieckTopology V}
    {A : Sheaf I CommRingCat.{1}} {B : Sheaf J CommRingCat.{1}}
    {R : Sheaf K CommRingCat.{1}} {R' : Sheaf H CommRingCat.{1}}
    (t : RingedToposMorphism A B) (d : RingedToposMorphism B R)
    (p : RingedToposMorphism R R') (f : RingedToposMorphism B R')
    (e : RingedToposMorphism.Iso f (d.comp p)) :
    let δ := (RingedToposMorphism.associator t d p).trans
      (ringedToposIsoSymm ((RingedToposMorphism.leftUnitor (t.comp f)).trans
        (ringedToposCompWhiskerSecondIso t e)))
    (inverseImageCompositionComparison t.geometric f.geometric).inv.app A =
        (inverseImageTwoMorphismComparison e.toGeometricIso).hom.app ((ringedInverseImage t.geometric).obj A) ≫
        (inverseImageCompositionComparison d.geometric p.geometric).hom.app ((ringedInverseImage t.geometric).obj A) ≫
        (ringedInverseImage p.geometric).map
          ((inverseImageCompositionComparison t.geometric d.geometric).inv.app A) ≫
        (squareBaseRingMap (t.comp d) (t.comp f) (RingedToposMorphism.id A) p δ).1 := by
  let a := RingedToposMorphism.associator t d p
  let w := ringedToposCompWhiskerSecondIso t e
  let u := RingedToposMorphism.leftUnitor (t.comp f)
  intro δ
  have hδ : ((δ.trans u).trans w).toGeometricIso.alpha = a.toGeometricIso.alpha := by
    change ((((a.trans (ringedToposIsoSymm (u.trans w))).trans u).trans w).toGeometricIso.alpha) = _
    simp only [RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha]
    ext
    simp
  let W := geometricIsoFromInverseImage
    (f := GeometricMorphism.comp t.geometric f.geometric)
    (g := GeometricMorphism.comp t.geometric (d.comp p).geometric)
    (Functor.isoWhiskerLeft t.geometric.L e.toGeometricIso.alpha)
  have hw : W.alpha = w.toGeometricIso.alpha := by
    rw [ringedToposCompWhiskerSecondIso_alpha]
    exact (geometricIsoFromInverseImage_projections _).1
  have tr := twoMorphismComparisonFunctoriality.2 _ _ _ (δ.trans u).toGeometricIso W
  rw [RingedToposMorphism.Iso.trans_alpha] at hδ
  erw [hw, hδ, ringedToposAssociator_alpha] at tr
  have tu : inverseImageTwoMorphismComparison (δ.trans u).toGeometricIso =
      inverseImageTwoMorphismComparison δ.toGeometricIso ≪≫
        inverseImageTwoMorphismComparison u.toGeometricIso :=
    twoMorphismComparisonFunctoriality.2 _ _ _ δ.toGeometricIso u.toGeometricIso
  rw [tu] at tr
  let f₀ : RingedToposMorphism A ((ringedInverseImage (t.comp f).geometric).obj A) :=
    ⟨(t.comp f).geometric, 𝟙 _⟩
  have hu := (RingedToposMorphism.leftUnitor f₀).structureMap_compat
  change (inverseImageTwoMorphismComparison u.toGeometricIso).hom.app A ≫ 𝟙 _ =
    (inverseImageCompositionComparison (RingedToposMorphism.id A).geometric (t.comp f).geometric).hom.app A ≫
    (ringedInverseImage (t.comp f).geometric).map (RingedToposMorphism.id A).structureMap ≫ 𝟙 _ at hu
  rw [Category.comp_id, Category.comp_id] at hu
  have ha := inverseImageCompositionComparison_associator t d p
  erw [tr] at ha
  dsimp only [CategoryTheory.Iso.trans_hom, NatTrans.comp_app] at ha
  have hw' := inverseImageCompositionComparison_whiskerLeft (f := t.geometric) e.toGeometricIso A
  erw [squareBaseRingMap_val, ← hu]
  have cancel {𝒞 : Type 2} [Category.{1} 𝒞] {O P Q X Y Z M N : 𝒞}
      (i : O ≅ P) (j : P ≅ Q) (k : Q ≅ X) (v : X ≅ Y)
      (r : Q ≅ Z) (s : Z ≅ Y) (h : Y ≅ M) (b : O ≅ N) (c : N ≅ M)
      (a₁ : ((i.hom ≫ j.hom) ≫ k.hom) ≫ v.hom ≫ h.hom = b.hom ≫ c.hom)
      (a₂ : k.hom ≫ v.hom = r.hom ≫ s.hom) :
      r.inv = s.hom ≫ h.hom ≫ c.inv ≫ b.inv ≫ i.hom ≫ j.hom := by
    rw [Category.assoc, Category.assoc, ← Category.assoc k.hom, a₂] at a₁
    apply (cancel_epi (i.hom ≫ j.hom ≫ r.hom)).mp
    simp only [Category.assoc, CategoryTheory.Iso.hom_inv_id, Category.comp_id]
    simp only [← Category.assoc] at a₁ ⊢
    rw [a₁]
    simp
  exact cancel ((inverseImageTwoMorphismComparison δ.toGeometricIso).app A)
    ((inverseImageTwoMorphismComparison u.toGeometricIso).app A)
    ((inverseImageTwoMorphismComparison W).app A)
    ((inverseImageCompositionComparison t.geometric (d.comp p).geometric).app A)
    ((inverseImageCompositionComparison t.geometric f.geometric).app A)
    ((inverseImageTwoMorphismComparison e.toGeometricIso).app _)
    ((inverseImageCompositionComparison d.geometric p.geometric).app _)
    ((inverseImageCompositionComparison (t.comp d).geometric p.geometric).app A)
    ((ringedInverseImage p.geometric).mapIso
      ((inverseImageCompositionComparison t.geometric d.geometric).app A)) ha hw'

/-- The square for the first map in transitivity, with the base-ring identity
needed to paste the two cotangent maps. -/
theorem bigJFixed_first_square {C D E V : Type 1}
    [SmallCategory C] [SmallCategory D] [SmallCategory E] [SmallCategory V]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {H : GrothendieckTopology E} {I : GrothendieckTopology V}
    {A : Sheaf I CommRingCat.{1}} {B : Sheaf J CommRingCat.{1}}
    {R : Sheaf K CommRingCat.{1}} {R' : Sheaf H CommRingCat.{1}}
    (t : RingedToposMorphism A B) (d : RingedToposMorphism B R)
    (p : RingedToposMorphism R R') (f : RingedToposMorphism B R')
    (e : RingedToposMorphism.Iso f (d.comp p)) :
    ∃ δ : RingedToposMorphism.Iso ((t.comp d).comp p) ((RingedToposMorphism.id A).comp (t.comp f)),
      (inverseImageCompositionComparison t.geometric f.geometric).inv.app A =
        (inverseImageTwoMorphismComparison e.toGeometricIso).hom.app ((ringedInverseImage t.geometric).obj A) ≫
        (inverseImageCompositionComparison d.geometric p.geometric).hom.app ((ringedInverseImage t.geometric).obj A) ≫
        (ringedInverseImage p.geometric).map
          ((inverseImageCompositionComparison t.geometric d.geometric).inv.app A) ≫
        (squareBaseRingMap (t.comp d) (t.comp f) (RingedToposMorphism.id A) p δ).1 := by
  exact ⟨_, bigJFixed_first_square_explicit t d p f e⟩

end HodgeAtoms.Stack
