module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_ring_sheaves
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data_public.comp

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe w

@[expose] section

namespace CategoryTheory.Sheaf.RingedToposMorphism

open CategoryTheory.Sheaf
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory
variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {B : Type w} [Category.{w} B]

/-- Inverse image along a composite is naturally isomorphic to the composite of the
inverse-image functors; the middle sheaf/ring-object equivalence is canceled by its counit. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_composition_comparison"]
noncomputable def inverseImageCompositionComparison
    {H : GrothendieckTopology B} (f : GeometricMorphism J K)
    (g : GeometricMorphism K H) :
    ringedInverseImage (GeometricMorphism.comp f g) ≅
      ringedInverseImage f ⋙ ringedInverseImage g := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf H (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : PreservesFiniteLimits g.L := g.preservesFiniteLimits
  letI : PreservesFiniteLimits (f.L ⋙ g.L) := inferInstance
  letI : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  letI : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
  letI : (f.L ⋙ g.L).Braided :=
    Functor.Braided.ofChosenFiniteProducts (f.L ⋙ g.L)
  let E₁ := sheafCommRingEquivCommRingObj J
  let E₂ := sheafCommRingEquivCommRingObj K
  let E₃ := sheafCommRingEquivCommRingObj H
  let T₁ := (finiteProductCommRingObjectTransport.1
    (Sheaf J (Type w)) (Sheaf K (Type w)) f.L).1
  let T₂ := (finiteProductCommRingObjectTransport.1
    (Sheaf K (Type w)) (Sheaf H (Type w)) g.L).1
  let T₁₂ := (finiteProductCommRingObjectTransport.1
    (Sheaf J (Type w)) (Sheaf H (Type w)) (f.L ⋙ g.L)).1
  let standardCompositeBraided : (f.L ⋙ g.L).Braided :=
    Functor.Braided.instComp f.L g.L
  let T₁₂standard := @finiteProductCommRingObjectTransport.1
    (Sheaf J (Type w)) (Sheaf H (Type w))
    _ _ _ _ _ _ (f.L ⋙ g.L) standardCompositeBraided |>.1
  let bridge :=
    (@finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J (Type w)) (Sheaf H (Type w))
      _ _ _ _ _ _ (f.L ⋙ g.L) (f.L ⋙ g.L)
      (Functor.Braided.ofChosenFiniteProducts (f.L ⋙ g.L))
      standardCompositeBraided (Iso.refl (f.L ⋙ g.L))).1
  let compositionComparison : T₁₂standard ≅ T₁ ⋙ T₂ := by
    letI : (f.L ⋙ g.L).Braided := standardCompositeBraided
    exact finiteProductCommRingObjectTransport.2.2.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) (Sheaf H (Type w)) f.L g.L
  let comparison := bridge ≪≫ compositionComparison
  change E₁.functor ⋙ T₁₂ ⋙ E₃.inverse ≅
    (E₁.functor ⋙ T₁ ⋙ E₂.inverse) ⋙ (E₂.functor ⋙ T₂ ⋙ E₃.inverse)
  refine NatIso.ofComponents (fun A =>
    (E₃.inverse.mapIso (comparison.app (E₁.functor.obj A))) ≪≫
      E₃.inverse.mapIso
        (T₂.mapIso (E₂.counitIso.symm.app (T₁.obj (E₁.functor.obj A))))) ?_
  intro A A' h
  simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom]
  repeat rw [← Functor.map_comp]
  apply congrArg E₃.inverse.map
  let q := E₁.functor.map h
  let u := E₂.counitIso.symm.hom.app (T₁.obj (E₁.functor.obj A))
  let u' := E₂.counitIso.symm.hom.app (T₁.obj (E₁.functor.obj A'))
  have hcomp := comparison.hom.naturality q
  have hunit := E₂.counitIso.symm.hom.naturality (T₁.map q)
  have hunit' : T₁.map q ≫ u' =
      u ≫ (E₂.inverse ⋙ E₂.functor).map (T₁.map q) := by
    simpa only [Functor.id_map] using hunit
  calc
    T₁₂.map q ≫ comparison.hom.app (E₁.functor.obj A') ≫ T₂.map u' =
      comparison.hom.app (E₁.functor.obj A) ≫
        (T₁ ⋙ T₂).map q ≫ T₂.map u' := by
          simpa only [Category.assoc] using
            congrArg (fun k => k ≫ T₂.map u') hcomp
    _ = comparison.hom.app (E₁.functor.obj A) ≫
        T₂.map (T₁.map q ≫ u') := by
          simp only [Functor.comp_map]
          rw [← T₂.map_comp]
    _ = comparison.hom.app (E₁.functor.obj A) ≫
        T₂.map (u ≫ (E₂.inverse ⋙ E₂.functor).map (T₁.map q)) := by
          have hu := congrArg T₂.map hunit'
          simpa only [Category.assoc] using
            congrArg (fun k => comparison.hom.app (E₁.functor.obj A) ≫ k) hu
    _ = comparison.hom.app (E₁.functor.obj A) ≫ T₂.map u ≫
        T₂.map (E₂.functor.map (E₂.inverse.map (T₁.map q))) := by
          simp only [Functor.comp_map, Functor.map_comp]

end CategoryTheory.Sheaf.RingedToposMorphism

end

end
