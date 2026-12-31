module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison_hom_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe w

section

namespace CategoryTheory.Sheaf.RingedToposMorphism

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}

/-- The canonical inverse-image unitors commute with the structure maps of the
already defined identity and composite ringed morphisms. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_unitor_compatibility"]
theorem ringedUnitorCompatibility
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f : RingedToposMorphism R S) :
    ((inverseImageTwoMorphismComparison
      (geometricIsoFromInverseImage
        (f := GeometricMorphism.comp (GeometricMorphism.id J) f.geometric)
        (g := f.geometric) (Functor.leftUnitor f.geometric.L))).hom.app R ≫
      f.structureMap = (comp (id R) f).structureMap) ∧
    ((inverseImageTwoMorphismComparison
      (geometricIsoFromInverseImage
        (f := GeometricMorphism.comp f.geometric (GeometricMorphism.id K))
        (g := f.geometric) (Functor.rightUnitor f.geometric.L))).hom.app R ≫
      f.structureMap = (comp f (id S)).structureMap) := by
  let : MonoidalCategory (Sheaf J (Type w)) := SemiCartesianMonoidalCategory.toMonoidalCategory
  let : MonoidalCategory (Sheaf K (Type w)) := SemiCartesianMonoidalCategory.toMonoidalCategory
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let E₁ : Sheaf J CommRingCat.{w} ≌ CommRingObjCat (Sheaf J (Type w)) :=
    sheafCommRingEquivCommRingObj J
  let E₂ : Sheaf K CommRingCat.{w} ≌ CommRingObjCat (Sheaf K (Type w)) :=
    sheafCommRingEquivCommRingObj K
  let : PreservesFiniteLimits f.geometric.L := f.geometric.preservesFiniteLimits
  let : f.geometric.L.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.L
  let Tf := (finiteProductCommRingObjectTransport.1
    (Sheaf J (Type w)) (Sheaf K (Type w)) f.geometric.L).1
  constructor
  · dsimp only [comp, id]
    rw [← Category.assoc]
    refine congrArg (· ≫ f.structureMap) ?_
    let : PreservesFiniteLimits (𝟭 (Sheaf J (Type w))) := inferInstance
    let : PreservesFiniteLimits (𝟭 (Sheaf J (Type w)) ⋙ f.geometric.L) := inferInstance
    let chosenIdJ : (𝟭 (Sheaf J (Type w))).Braided :=
      Functor.Braided.ofChosenFiniteProducts (𝟭 (Sheaf J (Type w)))
    let stdIdJ : (𝟭 (Sheaf J (Type w))).Braided := Functor.Braided.instId
    let chosenComp : (𝟭 (Sheaf J (Type w)) ⋙ f.geometric.L).Braided :=
      Functor.Braided.ofChosenFiniteProducts (𝟭 (Sheaf J (Type w)) ⋙ f.geometric.L)
    let stdComp : (𝟭 (Sheaf J (Type w)) ⋙ f.geometric.L).Braided :=
      @Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _
        (𝟭 (Sheaf J (Type w))) f.geometric.L chosenIdJ _
    let T1J := (@finiteProductCommRingObjectTransport.1
      (Sheaf J (Type w)) (Sheaf J (Type w)) _ _ _ _ _ _ (𝟭 (Sheaf J (Type w))) chosenIdJ).1
    let N := (@finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) _ _ _ _ _ _
      (𝟭 (Sheaf J (Type w)) ⋙ f.geometric.L) f.geometric.L chosenComp _
      (Functor.leftUnitor f.geometric.L)).1
    let c1f := (@finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) _ _ _ _ _ _
      (𝟭 (Sheaf J (Type w)) ⋙ f.geometric.L) (𝟭 (Sheaf J (Type w)) ⋙ f.geometric.L)
      chosenComp stdComp (CategoryTheory.Iso.refl _)).1 ≪≫
      @finiteProductCommRingObjectTransport.2.2.1
        (Sheaf J (Type w)) (Sheaf J (Type w)) (Sheaf K (Type w))
        _ _ _ _ _ _ _ _ _ (𝟭 (Sheaf J (Type w))) chosenIdJ f.geometric.L _
    let idJ := (@finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J (Type w)) (Sheaf J (Type w)) _ _ _ _ _ _
      (𝟭 (Sheaf J (Type w))) (𝟭 (Sheaf J (Type w)))
      chosenIdJ stdIdJ (CategoryTheory.Iso.refl _)).1 ≪≫
      finiteProductCommRingObjectTransport.2.1 (Sheaf J (Type w))
    have hmapF : ∀ {A B : Sheaf J CommRingCat.{w}} (m : A ⟶ B),
        (ringedInverseImage f.geometric).map m = E₂.inverse.map (Tf.map (E₁.functor.map m)) :=
      fun _ => rfl
    have hE₁ : ∀ {X : CommRingObjCat (Sheaf J (Type w))} (m : X ⟶ E₁.functor.obj R),
        E₁.counitIso.inv.app X ≫ E₁.functor.map (E₁.inverse.map m ≫ E₁.unitIso.inv.app R) = m := by
      intro X m
      rw [Functor.map_comp, ← Category.assoc]
      have hn : E₁.counitIso.inv.app X ≫ E₁.functor.map (E₁.inverse.map m) =
          m ≫ E₁.counitIso.inv.app (E₁.functor.obj R) := by
        simpa only [Functor.id_map, Functor.comp_map] using (E₁.counitIso.inv.naturality m).symm
      rw [hn, Category.assoc]
      have htri : E₁.counitIso.inv.app (E₁.functor.obj R) ≫
          E₁.functor.map (E₁.unitIso.inv.app R) = 𝟙 (E₁.functor.obj R) :=
        E₁.counitInv_functor_comp R
      rw [htri, Category.comp_id]
    rw [inverseImageTwoMorphismComparison_hom_app,
      inverseImageCompositionComparison_hom_app (GeometricMorphism.id J) f.geometric R,
      hmapF, inverseImageIdentityComparison_hom_app J R]
    have hTf :
        Tf.map (E₁.counitIso.inv.app (T1J.obj (E₁.functor.obj R))) ≫
          Tf.map (E₁.functor.map
            (E₁.inverse.map (idJ.hom.app (E₁.functor.obj R)) ≫ E₁.unitIso.inv.app R)) =
        Tf.map (idJ.hom.app (E₁.functor.obj R)) :=
      (Tf.map_comp _ _).symm.trans (congrArg Tf.map (hE₁ (idJ.hom.app (E₁.functor.obj R))))
    refine Eq.trans (congrArg E₂.inverse.map ?_) (E₂.inverse.map_comp _ _)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (c1f.hom.app (E₁.functor.obj R) ≫ ·) hTf.symm)
    suffices ∀ X : CommRingObjCat (Sheaf J (Type w)),
        N.hom.app X = c1f.hom.app X ≫ Tf.map (idJ.hom.app X) from
      this (E₁.functor.obj R)
    intro X
    apply CommRingObjCat.hom_ext
    change 𝟙 (f.geometric.L.obj X.X) =
      (𝟙 _ ≫ 𝟙 _) ≫ f.geometric.L.map (𝟙 _ ≫ 𝟙 _)
    simp only [Category.id_comp, Functor.map_id]
  · dsimp only [comp, id]
    have hnat := (inverseImageIdentityComparison K).hom.naturality f.structureMap
    simp only [Functor.id_map] at hnat
    rw [hnat, ← Category.assoc]
    refine congrArg (· ≫ f.structureMap) ?_
    let : PreservesFiniteLimits (𝟭 (Sheaf K (Type w))) := inferInstance
    let : PreservesFiniteLimits (f.geometric.L ⋙ 𝟭 (Sheaf K (Type w))) := inferInstance
    let chosenIdK : (𝟭 (Sheaf K (Type w))).Braided :=
      Functor.Braided.ofChosenFiniteProducts (𝟭 (Sheaf K (Type w)))
    let stdIdK : (𝟭 (Sheaf K (Type w))).Braided := Functor.Braided.instId
    let chosenComp : (f.geometric.L ⋙ 𝟭 (Sheaf K (Type w))).Braided :=
      Functor.Braided.ofChosenFiniteProducts (f.geometric.L ⋙ 𝟭 (Sheaf K (Type w)))
    let stdComp : (f.geometric.L ⋙ 𝟭 (Sheaf K (Type w))).Braided :=
      @Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _
        f.geometric.L (𝟭 (Sheaf K (Type w))) _ chosenIdK
    let T1K := (@finiteProductCommRingObjectTransport.1
      (Sheaf K (Type w)) (Sheaf K (Type w)) _ _ _ _ _ _ (𝟭 (Sheaf K (Type w))) chosenIdK).1
    let N := (@finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) _ _ _ _ _ _
      (f.geometric.L ⋙ 𝟭 (Sheaf K (Type w))) f.geometric.L chosenComp _
      (Functor.rightUnitor f.geometric.L)).1
    let cf1 := (@finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) _ _ _ _ _ _
      (f.geometric.L ⋙ 𝟭 (Sheaf K (Type w))) (f.geometric.L ⋙ 𝟭 (Sheaf K (Type w)))
      chosenComp stdComp (CategoryTheory.Iso.refl _)).1 ≪≫
      @finiteProductCommRingObjectTransport.2.2.1
        (Sheaf J (Type w)) (Sheaf K (Type w)) (Sheaf K (Type w))
        _ _ _ _ _ _ _ _ _ f.geometric.L _ (𝟭 (Sheaf K (Type w))) chosenIdK
    let idK := (@finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf K (Type w)) (Sheaf K (Type w)) _ _ _ _ _ _
      (𝟭 (Sheaf K (Type w))) (𝟭 (Sheaf K (Type w)))
      chosenIdK stdIdK (CategoryTheory.Iso.refl _)).1 ≪≫
      finiteProductCommRingObjectTransport.2.1 (Sheaf K (Type w))
    have hunitInv :
        E₂.unitIso.inv.app ((ringedInverseImage f.geometric).obj R) =
          E₂.inverse.map (E₂.counitIso.hom.app (Tf.obj (E₁.functor.obj R))) :=
      E₂.unitInv_app_inverse (Tf.obj (E₁.functor.obj R))
    rw [inverseImageTwoMorphismComparison_hom_app,
      inverseImageCompositionComparison_hom_app f.geometric (GeometricMorphism.id K) R,
      inverseImageIdentityComparison_hom_app K ((ringedInverseImage f.geometric).obj R),
      hunitInv]
    let m₁ := cf1.hom.app (E₁.functor.obj R) ≫
      T1K.map (E₂.counitIso.inv.app (Tf.obj (E₁.functor.obj R)))
    let m₂ := idK.hom.app
      (E₂.functor.obj (E₂.inverse.obj (Tf.obj (E₁.functor.obj R))))
    let m₃ := E₂.counitIso.hom.app (Tf.obj (E₁.functor.obj R))
    have hrhs : E₂.inverse.map (m₁ ≫ m₂ ≫ m₃) =
        E₂.inverse.map m₁ ≫ E₂.inverse.map m₂ ≫ E₂.inverse.map m₃ := by
      rw [E₂.inverse.map_comp m₁ (m₂ ≫ m₃), E₂.inverse.map_comp m₂ m₃]
    refine Eq.trans (congrArg E₂.inverse.map ?_) hrhs
    dsimp only [m₁, m₂, m₃]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    have hnatK := idK.hom.naturality_assoc
      (E₂.counitIso.inv.app (Tf.obj (E₁.functor.obj R)))
      (E₂.counitIso.hom.app (Tf.obj (E₁.functor.obj R)))
    simp only [Functor.id_map, Functor.id_obj, Functor.comp_obj, Iso.inv_hom_id_app,
      Category.comp_id] at hnatK
    refine Eq.trans ?_ (congrArg (cf1.hom.app (E₁.functor.obj R) ≫ ·) hnatK.symm)
    suffices ∀ X : CommRingObjCat (Sheaf J (Type w)),
        N.hom.app X = cf1.hom.app X ≫ idK.hom.app (Tf.obj X) from
      this (E₁.functor.obj R)
    intro X
    apply CommRingObjCat.hom_ext
    change 𝟙 (f.geometric.L.obj X.X) = (𝟙 _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _)
    simp only [Category.id_comp]

end CategoryTheory.Sheaf.RingedToposMorphism

end

end
