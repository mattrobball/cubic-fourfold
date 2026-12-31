module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_composition_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison_hom_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_composition_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison_hom_app
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers

/-!
# Naturality of the inverse-image composition comparison

The inverse-image composition comparison of ringed-topos inverse images is natural in an
invertible 2-morphism of either factor.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

universe w

namespace CategoryTheory.Sheaf.RingedToposMorphism

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- The inverse-image composition comparison is natural in an invertible 2-morphism
of the first geometric morphism. -/
theorem inverseImageCompositionComparison_whiskerRight
    {f f' : GeometricMorphism J K} {g : GeometricMorphism K H}
    (t : GeometricMorphism.Iso f f') :
    ∀ A : Sheaf J CommRingCat.{w},
      (inverseImageTwoMorphismComparison
        (geometricIsoFromInverseImage
          (f := GeometricMorphism.comp f g) (g := GeometricMorphism.comp f' g)
          (Functor.isoWhiskerRight t.alpha g.L))).hom.app A ≫
        (inverseImageCompositionComparison f' g).hom.app A =
      (inverseImageCompositionComparison f g).hom.app A ≫
        (ringedInverseImage g).map
          ((inverseImageTwoMorphismComparison t).hom.app A) := by
  intro A
  let : MonoidalCategory (Sheaf J (Type w)) := SemiCartesianMonoidalCategory.toMonoidalCategory
  let : MonoidalCategory (Sheaf K (Type w)) := SemiCartesianMonoidalCategory.toMonoidalCategory
  let : MonoidalCategory (Sheaf H (Type w)) := SemiCartesianMonoidalCategory.toMonoidalCategory
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf H (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let : PreservesFiniteLimits f'.L := f'.preservesFiniteLimits
  let : PreservesFiniteLimits g.L := g.preservesFiniteLimits
  let : PreservesFiniteLimits (f.L ⋙ g.L) := inferInstance
  let : PreservesFiniteLimits (f'.L ⋙ g.L) := inferInstance
  let bF : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let bF' : f'.L.Braided := Functor.Braided.ofChosenFiniteProducts f'.L
  let bG : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
  let bFG : (f.L ⋙ g.L).Braided := Functor.Braided.ofChosenFiniteProducts (f.L ⋙ g.L)
  let bF'G : (f'.L ⋙ g.L).Braided := Functor.Braided.ofChosenFiniteProducts (f'.L ⋙ g.L)
  let E₁ : Sheaf J CommRingCat.{w} ≌ CommRingObjCat (Sheaf J (Type w)) :=
    sheafCommRingEquivCommRingObj J
  let E₂ : Sheaf K CommRingCat.{w} ≌ CommRingObjCat (Sheaf K (Type w)) :=
    sheafCommRingEquivCommRingObj K
  let E₃ : Sheaf H CommRingCat.{w} ≌ CommRingObjCat (Sheaf H (Type w)) :=
    sheafCommRingEquivCommRingObj H
  let Tf := (@finiteProductCommRingObjectTransport.1
    (Sheaf J (Type w)) (Sheaf K (Type w)) _ _ _ _ _ _ f.L bF).1
  let Tf' := (@finiteProductCommRingObjectTransport.1
    (Sheaf J (Type w)) (Sheaf K (Type w)) _ _ _ _ _ _ f'.L bF').1
  let Tg := (@finiteProductCommRingObjectTransport.1
    (Sheaf K (Type w)) (Sheaf H (Type w)) _ _ _ _ _ _ g.L bG).1
  let stdFG : (f.L ⋙ g.L).Braided :=
    @Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ f.L g.L bF bG
  let stdF'G : (f'.L ⋙ g.L).Braided :=
    @Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ f'.L g.L bF' bG
  let Nw := (@finiteProductCommRingObjectTransport.2.2.2.1
    (Sheaf J (Type w)) (Sheaf H (Type w)) _ _ _ _ _ _
    (f.L ⋙ g.L) (f'.L ⋙ g.L) bFG bF'G (Functor.isoWhiskerRight t.alpha g.L)).1
  let Nt := (@finiteProductCommRingObjectTransport.2.2.2.1
    (Sheaf J (Type w)) (Sheaf K (Type w)) _ _ _ _ _ _ f.L f'.L bF bF' t.alpha).1
  let cFG :=
    (@finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J (Type w)) (Sheaf H (Type w)) _ _ _ _ _ _
      (f.L ⋙ g.L) (f.L ⋙ g.L) bFG stdFG (CategoryTheory.Iso.refl _)).1 ≪≫
    @finiteProductCommRingObjectTransport.2.2.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) (Sheaf H (Type w))
      _ _ _ _ _ _ _ _ _ f.L bF g.L bG
  let cF'G :=
    (@finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J (Type w)) (Sheaf H (Type w)) _ _ _ _ _ _
      (f'.L ⋙ g.L) (f'.L ⋙ g.L) bF'G stdF'G (CategoryTheory.Iso.refl _)).1 ≪≫
    @finiteProductCommRingObjectTransport.2.2.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) (Sheaf H (Type w))
      _ _ _ _ _ _ _ _ _ f'.L bF' g.L bG
  have hmap : ∀ {X Y : Sheaf K CommRingCat.{w}} (φ : X ⟶ Y),
      (ringedInverseImage g).map φ = E₃.inverse.map (Tg.map (E₂.functor.map φ)) :=
    fun _ => rfl
  rw [inverseImageTwoMorphismComparison_hom_app,
    inverseImageCompositionComparison_hom_app f' g A,
    inverseImageCompositionComparison_hom_app f g A,
    hmap,
    inverseImageTwoMorphismComparison_hom_app t A]
  set X := E₁.functor.obj A
  let l₁ := Nw.hom.app X
  let l₂ := cF'G.hom.app X ≫ Tg.map (E₂.counitIso.inv.app (Tf'.obj X))
  let r₁ := cFG.hom.app X ≫ Tg.map (E₂.counitIso.inv.app (Tf.obj X))
  let r₂ := Tg.map (E₂.functor.map (E₂.inverse.map (Nt.hom.app X)))
  have hlhs : E₃.inverse.map (l₁ ≫ l₂) = E₃.inverse.map l₁ ≫ E₃.inverse.map l₂ :=
    E₃.inverse.map_comp l₁ l₂
  have hrhs : E₃.inverse.map (r₁ ≫ r₂) = E₃.inverse.map r₁ ≫ E₃.inverse.map r₂ :=
    E₃.inverse.map_comp r₁ r₂
  refine Eq.trans hlhs.symm (Eq.trans (congrArg E₃.inverse.map ?_) hrhs)
  dsimp only [l₁, l₂, r₁, r₂]
  simp only [Category.assoc]
  have hnat : E₂.counitIso.inv.app (Tf.obj X) ≫
      E₂.functor.map (E₂.inverse.map (Nt.hom.app X)) =
      Nt.hom.app X ≫ E₂.counitIso.inv.app (Tf'.obj X) := by
    simpa only [Functor.id_map, Functor.comp_map] using
      (E₂.counitIso.inv.naturality (Nt.hom.app X)).symm
  have hTg : Tg.map (E₂.counitIso.inv.app (Tf.obj X)) ≫
      Tg.map (E₂.functor.map (E₂.inverse.map (Nt.hom.app X))) =
      Tg.map (Nt.hom.app X) ≫ Tg.map (E₂.counitIso.inv.app (Tf'.obj X)) := by
    refine (Tg.map_comp _ _).symm.trans ((congrArg Tg.map hnat).trans ?_)
    simp only [Functor.map_comp]
  rw [hTg]
  simp only [← Category.assoc]
  refine congrArg (· ≫ Tg.map (E₂.counitIso.inv.app (Tf'.obj X))) ?_
  suffices ∀ R : CommRingObjCat (Sheaf J (Type w)),
      Nw.hom.app R ≫ cF'G.hom.app R = cFG.hom.app R ≫ Tg.map (Nt.hom.app R) from
    this X
  intro R
  apply CommRingObjCat.hom_ext
  change g.L.map (t.alpha.hom.app R.X) ≫ (𝟙 _ ≫ 𝟙 _) =
    (𝟙 _ ≫ 𝟙 _) ≫ g.L.map (t.alpha.hom.app R.X)
  simp only [Category.id_comp, Category.comp_id]

/-- The inverse-image composition comparison is natural in an invertible 2-morphism
of the second geometric morphism. -/
theorem inverseImageCompositionComparison_whiskerLeft
    {f : GeometricMorphism J K} {g g' : GeometricMorphism K H}
    (b : GeometricMorphism.Iso g g') :
    ∀ A : Sheaf J CommRingCat.{w},
      (inverseImageTwoMorphismComparison
        (geometricIsoFromInverseImage
          (f := GeometricMorphism.comp f g) (g := GeometricMorphism.comp f g')
          (Functor.isoWhiskerLeft f.L b.alpha))).hom.app A ≫
        (inverseImageCompositionComparison f g').hom.app A =
      (inverseImageCompositionComparison f g).hom.app A ≫
        (inverseImageTwoMorphismComparison b).hom.app ((ringedInverseImage f).obj A) := by
  intro A
  let : MonoidalCategory (Sheaf J (Type w)) := SemiCartesianMonoidalCategory.toMonoidalCategory
  let : MonoidalCategory (Sheaf K (Type w)) := SemiCartesianMonoidalCategory.toMonoidalCategory
  let : MonoidalCategory (Sheaf H (Type w)) := SemiCartesianMonoidalCategory.toMonoidalCategory
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf H (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let : PreservesFiniteLimits g.L := g.preservesFiniteLimits
  let : PreservesFiniteLimits g'.L := g'.preservesFiniteLimits
  let : PreservesFiniteLimits (f.L ⋙ g.L) := inferInstance
  let : PreservesFiniteLimits (f.L ⋙ g'.L) := inferInstance
  let bF : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let bG : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
  let bG' : g'.L.Braided := Functor.Braided.ofChosenFiniteProducts g'.L
  let bFG : (f.L ⋙ g.L).Braided := Functor.Braided.ofChosenFiniteProducts (f.L ⋙ g.L)
  let bFG' : (f.L ⋙ g'.L).Braided := Functor.Braided.ofChosenFiniteProducts (f.L ⋙ g'.L)
  let E₁ : Sheaf J CommRingCat.{w} ≌ CommRingObjCat (Sheaf J (Type w)) :=
    sheafCommRingEquivCommRingObj J
  let E₂ : Sheaf K CommRingCat.{w} ≌ CommRingObjCat (Sheaf K (Type w)) :=
    sheafCommRingEquivCommRingObj K
  let E₃ : Sheaf H CommRingCat.{w} ≌ CommRingObjCat (Sheaf H (Type w)) :=
    sheafCommRingEquivCommRingObj H
  let Tf := (@finiteProductCommRingObjectTransport.1
    (Sheaf J (Type w)) (Sheaf K (Type w)) _ _ _ _ _ _ f.L bF).1
  let Tg := (@finiteProductCommRingObjectTransport.1
    (Sheaf K (Type w)) (Sheaf H (Type w)) _ _ _ _ _ _ g.L bG).1
  let Tg' := (@finiteProductCommRingObjectTransport.1
    (Sheaf K (Type w)) (Sheaf H (Type w)) _ _ _ _ _ _ g'.L bG').1
  let stdFG : (f.L ⋙ g.L).Braided :=
    @Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ f.L g.L bF bG
  let stdFG' : (f.L ⋙ g'.L).Braided :=
    @Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ f.L g'.L bF bG'
  let Nw := (@finiteProductCommRingObjectTransport.2.2.2.1
    (Sheaf J (Type w)) (Sheaf H (Type w)) _ _ _ _ _ _
    (f.L ⋙ g.L) (f.L ⋙ g'.L) bFG bFG' (Functor.isoWhiskerLeft f.L b.alpha)).1
  let Nb := (@finiteProductCommRingObjectTransport.2.2.2.1
    (Sheaf K (Type w)) (Sheaf H (Type w)) _ _ _ _ _ _ g.L g'.L bG bG' b.alpha).1
  let cFG :=
    (@finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J (Type w)) (Sheaf H (Type w)) _ _ _ _ _ _
      (f.L ⋙ g.L) (f.L ⋙ g.L) bFG stdFG (CategoryTheory.Iso.refl _)).1 ≪≫
    @finiteProductCommRingObjectTransport.2.2.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) (Sheaf H (Type w))
      _ _ _ _ _ _ _ _ _ f.L bF g.L bG
  let cFG' :=
    (@finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J (Type w)) (Sheaf H (Type w)) _ _ _ _ _ _
      (f.L ⋙ g'.L) (f.L ⋙ g'.L) bFG' stdFG' (CategoryTheory.Iso.refl _)).1 ≪≫
    @finiteProductCommRingObjectTransport.2.2.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) (Sheaf H (Type w))
      _ _ _ _ _ _ _ _ _ f.L bF g'.L bG'
  rw [inverseImageTwoMorphismComparison_hom_app,
    inverseImageCompositionComparison_hom_app f g' A,
    inverseImageCompositionComparison_hom_app f g A,
    inverseImageTwoMorphismComparison_hom_app b ((ringedInverseImage f).obj A)]
  set X := E₁.functor.obj A
  let l₁ := Nw.hom.app X
  let l₂ := cFG'.hom.app X ≫ Tg'.map (E₂.counitIso.inv.app (Tf.obj X))
  let r₁ := cFG.hom.app X ≫ Tg.map (E₂.counitIso.inv.app (Tf.obj X))
  let r₂ := Nb.hom.app (E₂.functor.obj (E₂.inverse.obj (Tf.obj X)))
  have hlhs : E₃.inverse.map (l₁ ≫ l₂) = E₃.inverse.map l₁ ≫ E₃.inverse.map l₂ :=
    E₃.inverse.map_comp l₁ l₂
  have hrhs : E₃.inverse.map (r₁ ≫ r₂) = E₃.inverse.map r₁ ≫ E₃.inverse.map r₂ :=
    E₃.inverse.map_comp r₁ r₂
  refine Eq.trans hlhs.symm (Eq.trans (congrArg E₃.inverse.map ?_) hrhs)
  dsimp only [l₁, l₂, r₁, r₂]
  simp only [Category.assoc]
  erw [Nb.hom.naturality (E₂.counitIso.inv.app (Tf.obj X))]
  simp only [← Category.assoc]
  refine congrArg (· ≫ Tg'.map (E₂.counitIso.inv.app (Tf.obj X))) ?_
  suffices ∀ R : CommRingObjCat (Sheaf J (Type w)),
      Nw.hom.app R ≫ cFG'.hom.app R = cFG.hom.app R ≫ Nb.hom.app (Tf.obj R) from
    this X
  intro R
  apply CommRingObjCat.hom_ext
  change b.alpha.hom.app (f.L.obj R.X) ≫ (𝟙 _ ≫ 𝟙 _) =
    (𝟙 _ ≫ 𝟙 _) ≫ b.alpha.hom.app (f.L.obj R.X)
  simp only [Category.id_comp, Category.comp_id]

end CategoryTheory.Sheaf.RingedToposMorphism
