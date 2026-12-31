module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison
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
variable {E : Type w} [Category.{w} E] {I : GrothendieckTopology E}

/-- For every universe `w`, categories `C`, `D`, `B`, and `E` with Grothendieck
topologies `J`, `K`, `H`, and `I`, ring sheaves `R`, `S`, `T`, and `U` on those
sites, and ringed-topos morphisms `f : R ⟶ S`, `g : S ⟶ T`, and `h : T ⟶ U`,
the inverse-image comparison induced by the functor associator, followed by the
structure map of `f` and then the composite `g`-then-`h`, equals the structure
map of the composite `(f then g) then h`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_associator_compatibility"]
theorem ringedAssociatorCompatibility
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}} {U : Sheaf I CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    (h : RingedToposMorphism T U) :
    (inverseImageTwoMorphismComparison
      (geometricIsoFromInverseImage
        (f := GeometricMorphism.comp (GeometricMorphism.comp f.geometric g.geometric) h.geometric)
        (g := GeometricMorphism.comp f.geometric (GeometricMorphism.comp g.geometric h.geometric))
        (Functor.associator f.geometric.L g.geometric.L h.geometric.L))).hom.app R ≫
      (comp f (comp g h)).structureMap = (comp (comp f g) h).structureMap := by
  dsimp only [comp]
  have hnat :=
    (inverseImageCompositionComparison g.geometric h.geometric).hom.naturality f.structureMap
  simp only [Functor.comp_map] at hnat
  have hcoh :
      (inverseImageTwoMorphismComparison
        (geometricIsoFromInverseImage
          (f := GeometricMorphism.comp
            (GeometricMorphism.comp f.geometric g.geometric) h.geometric)
          (g := GeometricMorphism.comp f.geometric
            (GeometricMorphism.comp g.geometric h.geometric))
          (Functor.associator f.geometric.L g.geometric.L h.geometric.L))).hom.app R ≫
        (inverseImageCompositionComparison f.geometric
          (GeometricMorphism.comp g.geometric h.geometric)).hom.app R ≫
        (inverseImageCompositionComparison g.geometric h.geometric).hom.app
          ((ringedInverseImage f.geometric).obj R) =
      (inverseImageCompositionComparison
          (GeometricMorphism.comp f.geometric g.geometric) h.geometric).hom.app R ≫
        (ringedInverseImage h.geometric).map
          ((inverseImageCompositionComparison f.geometric g.geometric).hom.app R) := by
    let : MonoidalCategory (Sheaf J (Type w)) := SemiCartesianMonoidalCategory.toMonoidalCategory
    let : MonoidalCategory (Sheaf K (Type w)) := SemiCartesianMonoidalCategory.toMonoidalCategory
    let : MonoidalCategory (Sheaf H (Type w)) := SemiCartesianMonoidalCategory.toMonoidalCategory
    let : MonoidalCategory (Sheaf I (Type w)) := SemiCartesianMonoidalCategory.toMonoidalCategory
    let : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf H (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf I (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let E₁ : Sheaf J CommRingCat.{w} ≌ CommRingObjCat (Sheaf J (Type w)) :=
      sheafCommRingEquivCommRingObj J
    let E₂ : Sheaf K CommRingCat.{w} ≌ CommRingObjCat (Sheaf K (Type w)) :=
      sheafCommRingEquivCommRingObj K
    let E₃ : Sheaf H CommRingCat.{w} ≌ CommRingObjCat (Sheaf H (Type w)) :=
      sheafCommRingEquivCommRingObj H
    let E₄ : Sheaf I CommRingCat.{w} ≌ CommRingObjCat (Sheaf I (Type w)) :=
      sheafCommRingEquivCommRingObj I
    let : PreservesFiniteLimits f.geometric.L := f.geometric.preservesFiniteLimits
    let : PreservesFiniteLimits g.geometric.L := g.geometric.preservesFiniteLimits
    let : PreservesFiniteLimits h.geometric.L := h.geometric.preservesFiniteLimits
    let : PreservesFiniteLimits (f.geometric.L ⋙ g.geometric.L) := inferInstance
    let : PreservesFiniteLimits (g.geometric.L ⋙ h.geometric.L) := inferInstance
    let : PreservesFiniteLimits ((f.geometric.L ⋙ g.geometric.L) ⋙ h.geometric.L) := inferInstance
    let : PreservesFiniteLimits (f.geometric.L ⋙ g.geometric.L ⋙ h.geometric.L) := inferInstance
    let bF : f.geometric.L.Braided := Functor.Braided.ofChosenFiniteProducts f.geometric.L
    let bG : g.geometric.L.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.L
    let bH : h.geometric.L.Braided := Functor.Braided.ofChosenFiniteProducts h.geometric.L
    let bFG : (f.geometric.L ⋙ g.geometric.L).Braided :=
      Functor.Braided.ofChosenFiniteProducts (f.geometric.L ⋙ g.geometric.L)
    let bGH : (g.geometric.L ⋙ h.geometric.L).Braided :=
      Functor.Braided.ofChosenFiniteProducts (g.geometric.L ⋙ h.geometric.L)
    let bFGH1 : ((f.geometric.L ⋙ g.geometric.L) ⋙ h.geometric.L).Braided :=
      Functor.Braided.ofChosenFiniteProducts ((f.geometric.L ⋙ g.geometric.L) ⋙ h.geometric.L)
    let bFGH2 : (f.geometric.L ⋙ g.geometric.L ⋙ h.geometric.L).Braided :=
      Functor.Braided.ofChosenFiniteProducts (f.geometric.L ⋙ g.geometric.L ⋙ h.geometric.L)
    let Tf := (@finiteProductCommRingObjectTransport.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) _ _ _ _ _ _ f.geometric.L bF).1
    let Tg := (@finiteProductCommRingObjectTransport.1
      (Sheaf K (Type w)) (Sheaf H (Type w)) _ _ _ _ _ _ g.geometric.L bG).1
    let Th := (@finiteProductCommRingObjectTransport.1
      (Sheaf H (Type w)) (Sheaf I (Type w)) _ _ _ _ _ _ h.geometric.L bH).1
    let Tfg := (@finiteProductCommRingObjectTransport.1
      (Sheaf J (Type w)) (Sheaf H (Type w)) _ _ _ _ _ _ (f.geometric.L ⋙ g.geometric.L) bFG).1
    let Tgh := (@finiteProductCommRingObjectTransport.1
      (Sheaf K (Type w)) (Sheaf I (Type w)) _ _ _ _ _ _ (g.geometric.L ⋙ h.geometric.L) bGH).1
    let N := (@finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J (Type w)) (Sheaf I (Type w)) _ _ _ _ _ _
      ((f.geometric.L ⋙ g.geometric.L) ⋙ h.geometric.L)
      (f.geometric.L ⋙ g.geometric.L ⋙ h.geometric.L) bFGH1 bFGH2
      (Functor.associator f.geometric.L g.geometric.L h.geometric.L)).1
    let cFG :=
      (@finiteProductCommRingObjectTransport.2.2.2.1
        (Sheaf J (Type w)) (Sheaf H (Type w)) _ _ _ _ _ _
        (f.geometric.L ⋙ g.geometric.L) (f.geometric.L ⋙ g.geometric.L)
        bFG (@Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ f.geometric.L g.geometric.L bF bG)
        (CategoryTheory.Iso.refl _)).1 ≪≫
      @finiteProductCommRingObjectTransport.2.2.1
        (Sheaf J (Type w)) (Sheaf K (Type w)) (Sheaf H (Type w))
        _ _ _ _ _ _ _ _ _ f.geometric.L bF g.geometric.L bG
    let cGH :=
      (@finiteProductCommRingObjectTransport.2.2.2.1
        (Sheaf K (Type w)) (Sheaf I (Type w)) _ _ _ _ _ _
        (g.geometric.L ⋙ h.geometric.L) (g.geometric.L ⋙ h.geometric.L)
        bGH (@Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ g.geometric.L h.geometric.L bG bH)
        (CategoryTheory.Iso.refl _)).1 ≪≫
      @finiteProductCommRingObjectTransport.2.2.1
        (Sheaf K (Type w)) (Sheaf H (Type w)) (Sheaf I (Type w))
        _ _ _ _ _ _ _ _ _ g.geometric.L bG h.geometric.L bH
    let cF_GH :=
      (@finiteProductCommRingObjectTransport.2.2.2.1
        (Sheaf J (Type w)) (Sheaf I (Type w)) _ _ _ _ _ _
        (f.geometric.L ⋙ g.geometric.L ⋙ h.geometric.L)
        (f.geometric.L ⋙ g.geometric.L ⋙ h.geometric.L)
        bFGH2 (@Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _
          f.geometric.L (g.geometric.L ⋙ h.geometric.L) bF bGH)
        (CategoryTheory.Iso.refl _)).1 ≪≫
      @finiteProductCommRingObjectTransport.2.2.1
        (Sheaf J (Type w)) (Sheaf K (Type w)) (Sheaf I (Type w))
        _ _ _ _ _ _ _ _ _ f.geometric.L bF (g.geometric.L ⋙ h.geometric.L) bGH
    let cFG_H :=
      (@finiteProductCommRingObjectTransport.2.2.2.1
        (Sheaf J (Type w)) (Sheaf I (Type w)) _ _ _ _ _ _
        ((f.geometric.L ⋙ g.geometric.L) ⋙ h.geometric.L)
        ((f.geometric.L ⋙ g.geometric.L) ⋙ h.geometric.L)
        bFGH1 (@Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _
          (f.geometric.L ⋙ g.geometric.L) h.geometric.L bFG bH)
        (CategoryTheory.Iso.refl _)).1 ≪≫
      @finiteProductCommRingObjectTransport.2.2.1
        (Sheaf J (Type w)) (Sheaf H (Type w)) (Sheaf I (Type w))
        _ _ _ _ _ _ _ _ _ (f.geometric.L ⋙ g.geometric.L) bFG h.geometric.L bH
    have hmapH : ∀ {A B : Sheaf H CommRingCat.{w}} (m : A ⟶ B),
        (ringedInverseImage h.geometric).map m = E₄.inverse.map (Th.map (E₃.functor.map m)) :=
      fun _ => rfl
    rw [inverseImageTwoMorphismComparison_hom_app,
      inverseImageCompositionComparison_hom_app f.geometric
        (GeometricMorphism.comp g.geometric h.geometric) R,
      inverseImageCompositionComparison_hom_app g.geometric h.geometric
        ((ringedInverseImage f.geometric).obj R),
      inverseImageCompositionComparison_hom_app
        (GeometricMorphism.comp f.geometric g.geometric) h.geometric R,
      hmapH,
      inverseImageCompositionComparison_hom_app f.geometric g.geometric R]
    let l₁ := N.hom.app (E₁.functor.obj R)
    let l₂ := cF_GH.hom.app (E₁.functor.obj R) ≫
      Tgh.map (E₂.counitIso.inv.app (Tf.obj (E₁.functor.obj R)))
    let l₃ := cGH.hom.app (E₂.functor.obj (E₂.inverse.obj (Tf.obj (E₁.functor.obj R)))) ≫
      Th.map (E₃.counitIso.inv.app
        (Tg.obj (E₂.functor.obj (E₂.inverse.obj (Tf.obj (E₁.functor.obj R))))))
    let r₁ := cFG_H.hom.app (E₁.functor.obj R) ≫
      Th.map (E₃.counitIso.inv.app (Tfg.obj (E₁.functor.obj R)))
    let r₂ := Th.map (E₃.functor.map (E₃.inverse.map
      (cFG.hom.app (E₁.functor.obj R) ≫
        Tg.map (E₂.counitIso.inv.app (Tf.obj (E₁.functor.obj R))))))
    have hlhs : E₄.inverse.map (l₁ ≫ l₂ ≫ l₃) =
        E₄.inverse.map l₁ ≫ E₄.inverse.map l₂ ≫ E₄.inverse.map l₃ := by
      rw [E₄.inverse.map_comp l₁ (l₂ ≫ l₃), E₄.inverse.map_comp l₂ l₃]
    have hrhs : E₄.inverse.map (r₁ ≫ r₂) = E₄.inverse.map r₁ ≫ E₄.inverse.map r₂ :=
      E₄.inverse.map_comp r₁ r₂
    refine Eq.trans hlhs.symm (Eq.trans (congrArg E₄.inverse.map ?_) hrhs)
    dsimp only [l₁, l₂, l₃, r₁, r₂, Functor.comp_obj]
    simp only [Category.assoc]
    have hnatGH := cGH.hom.naturality_assoc
      (E₂.counitIso.inv.app (Tf.obj (E₁.functor.obj R)))
      (Th.map (E₃.counitIso.inv.app
        (Tg.obj (E₂.functor.obj (E₂.inverse.obj (Tf.obj (E₁.functor.obj R)))))))
    simp only [Functor.comp_map, Functor.comp_obj] at hnatGH
    rw [hnatGH]
    have hnatE₃ :
        E₃.counitIso.inv.app (Tfg.obj (E₁.functor.obj R)) ≫
          E₃.functor.map (E₃.inverse.map
            (cFG.hom.app (E₁.functor.obj R) ≫
              Tg.map (E₂.counitIso.inv.app (Tf.obj (E₁.functor.obj R))))) =
        (cFG.hom.app (E₁.functor.obj R) ≫
          Tg.map (E₂.counitIso.inv.app (Tf.obj (E₁.functor.obj R)))) ≫
          E₃.counitIso.inv.app
            (Tg.obj (E₂.functor.obj (E₂.inverse.obj (Tf.obj (E₁.functor.obj R))))) := by
      simpa only [Functor.id_map, Functor.comp_map, Functor.comp_obj] using
        (E₃.counitIso.inv.naturality
          (cFG.hom.app (E₁.functor.obj R) ≫
            Tg.map (E₂.counitIso.inv.app (Tf.obj (E₁.functor.obj R))))).symm
    have hTh :
        Th.map (E₃.counitIso.inv.app (Tfg.obj (E₁.functor.obj R))) ≫
          Th.map (E₃.functor.map (E₃.inverse.map
            (cFG.hom.app (E₁.functor.obj R) ≫
              Tg.map (E₂.counitIso.inv.app (Tf.obj (E₁.functor.obj R)))))) =
        Th.map (cFG.hom.app (E₁.functor.obj R)) ≫
          Th.map (Tg.map (E₂.counitIso.inv.app (Tf.obj (E₁.functor.obj R)))) ≫
          Th.map (E₃.counitIso.inv.app
            (Tg.obj (E₂.functor.obj (E₂.inverse.obj (Tf.obj (E₁.functor.obj R)))))) := by
      refine (Th.map_comp _ _).symm.trans ((congrArg Th.map hnatE₃).trans ?_)
      simp only [Functor.map_comp, Category.assoc]
    rw [hTh]
    simp only [← Category.assoc]
    refine congrArg (· ≫ Th.map (E₃.counitIso.inv.app
      (Tg.obj (E₂.functor.obj (E₂.inverse.obj (Tf.obj (E₁.functor.obj R))))))) ?_
    refine congrArg (· ≫ Th.map (Tg.map (E₂.counitIso.inv.app (Tf.obj (E₁.functor.obj R))))) ?_
    suffices ∀ X : CommRingObjCat (Sheaf J (Type w)),
        ((N.hom.app X ≫ cF_GH.hom.app X) ≫ cGH.hom.app (Tf.obj X)) =
          cFG_H.hom.app X ≫ Th.map (cFG.hom.app X) from
      this (E₁.functor.obj R)
    intro X
    apply CommRingObjCat.hom_ext
    change ((𝟙 (h.geometric.L.obj (g.geometric.L.obj (f.geometric.L.obj X.X))) ≫ (𝟙 _ ≫ 𝟙 _)) ≫
        (𝟙 _ ≫ 𝟙 _)) =
      (𝟙 _ ≫ 𝟙 _) ≫ h.geometric.L.map (𝟙 _ ≫ 𝟙 _)
    simp only [Category.id_comp, Functor.map_id]
  calc
    (inverseImageTwoMorphismComparison
      (geometricIsoFromInverseImage
        (f := GeometricMorphism.comp (GeometricMorphism.comp f.geometric g.geometric) h.geometric)
        (g := GeometricMorphism.comp f.geometric (GeometricMorphism.comp g.geometric h.geometric))
        (Functor.associator f.geometric.L g.geometric.L h.geometric.L))).hom.app R ≫
      (inverseImageCompositionComparison f.geometric
        (GeometricMorphism.comp g.geometric h.geometric)).hom.app R ≫
      (ringedInverseImage (GeometricMorphism.comp g.geometric h.geometric)).map f.structureMap ≫
      (inverseImageCompositionComparison g.geometric h.geometric).hom.app S ≫
      (ringedInverseImage h.geometric).map g.structureMap ≫ h.structureMap
        = ((inverseImageTwoMorphismComparison
            (geometricIsoFromInverseImage
              (f := GeometricMorphism.comp (GeometricMorphism.comp f.geometric g.geometric) h.geometric)
              (g := GeometricMorphism.comp f.geometric (GeometricMorphism.comp g.geometric h.geometric))
              (Functor.associator f.geometric.L g.geometric.L h.geometric.L))).hom.app R ≫
            (inverseImageCompositionComparison f.geometric
              (GeometricMorphism.comp g.geometric h.geometric)).hom.app R ≫
            (inverseImageCompositionComparison g.geometric h.geometric).hom.app
              ((ringedInverseImage f.geometric).obj R)) ≫
          (ringedInverseImage h.geometric).map ((ringedInverseImage g.geometric).map f.structureMap) ≫
          (ringedInverseImage h.geometric).map g.structureMap ≫ h.structureMap := by
            simp only [Category.assoc]
            rw [reassoc_of% hnat]
    _ = ((inverseImageCompositionComparison
            (GeometricMorphism.comp f.geometric g.geometric) h.geometric).hom.app R ≫
          (ringedInverseImage h.geometric).map
            ((inverseImageCompositionComparison f.geometric g.geometric).hom.app R)) ≫
          (ringedInverseImage h.geometric).map ((ringedInverseImage g.geometric).map f.structureMap) ≫
          (ringedInverseImage h.geometric).map g.structureMap ≫ h.structureMap := by
            rw [hcoh]
    _ = (inverseImageCompositionComparison
          (GeometricMorphism.comp f.geometric g.geometric) h.geometric).hom.app R ≫
        (ringedInverseImage h.geometric).map
          ((inverseImageCompositionComparison f.geometric g.geometric).hom.app R ≫
            (ringedInverseImage g.geometric).map f.structureMap ≫ g.structureMap) ≫
        h.structureMap := by
          simp only [Functor.map_comp, Category.assoc]

end CategoryTheory.Sheaf.RingedToposMorphism

end

end
