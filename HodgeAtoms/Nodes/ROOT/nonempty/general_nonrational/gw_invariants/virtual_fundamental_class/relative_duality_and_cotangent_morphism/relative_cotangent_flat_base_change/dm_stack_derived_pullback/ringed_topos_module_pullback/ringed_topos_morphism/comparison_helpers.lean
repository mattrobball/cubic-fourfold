module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_composition_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_direct_image_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_unitor_compatibility.ring_sheaf_transport_iso_vertical_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_identity_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_identity_comparison.api

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe w

section

namespace CategoryTheory.Sheaf.RingedToposMorphism

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {B : Type w} [Category.{w} B] {H : GrothendieckTopology B}
variable {E : Type w} [Category.{w} E] {I : GrothendieckTopology E}

section

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- Component formula for `inverseImageIdentityComparison` on a ring sheaf `A`. -/
theorem inverseImageIdentityComparison_hom_app
    (J : GrothendieckTopology C) (A : Sheaf J CommRingCat.{w}) :
    let : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : PreservesFiniteLimits (𝟭 (Sheaf J (Type w))) := inferInstance
    let chosenBraided : (𝟭 (Sheaf J (Type w))).Braided :=
      Functor.Braided.ofChosenFiniteProducts (𝟭 (Sheaf J (Type w)))
    let standardBraided : (𝟭 (Sheaf J (Type w))).Braided := Functor.Braided.instId
    let E : Sheaf J CommRingCat.{w} ≌ CommRingObjCat (Sheaf J (Type w)) :=
      sheafCommRingEquivCommRingObj J
    let changeBraiding :=
      (@finiteProductCommRingObjectTransport.2.2.2.1 (Sheaf J (Type w)) (Sheaf J (Type w))
        _ _ _ _ _ _ (𝟭 (Sheaf J (Type w))) (𝟭 (Sheaf J (Type w)))
        chosenBraided standardBraided (CategoryTheory.Iso.refl (𝟭 (Sheaf J (Type w))))).1
    let h := finiteProductCommRingObjectTransport.2.1 (Sheaf J (Type w))
    (inverseImageIdentityComparison J).hom.app A =
      E.inverse.map ((changeBraiding ≪≫ h).hom.app (E.functor.obj A)) ≫ E.unitIso.inv.app A := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesFiniteLimits (𝟭 (Sheaf J (Type w))) := inferInstance
  let chosenBraided : (𝟭 (Sheaf J (Type w))).Braided :=
    Functor.Braided.ofChosenFiniteProducts (𝟭 (Sheaf J (Type w)))
  let standardBraided : (𝟭 (Sheaf J (Type w))).Braided := Functor.Braided.instId
  let E : Sheaf J CommRingCat.{w} ≌ CommRingObjCat (Sheaf J (Type w)) :=
    sheafCommRingEquivCommRingObj J
  let changeBraiding :=
    (@finiteProductCommRingObjectTransport.2.2.2.1 (Sheaf J (Type w)) (Sheaf J (Type w))
      _ _ _ _ _ _ (𝟭 (Sheaf J (Type w))) (𝟭 (Sheaf J (Type w)))
      chosenBraided standardBraided (CategoryTheory.Iso.refl (𝟭 (Sheaf J (Type w))))).1
  let h := finiteProductCommRingObjectTransport.2.1 (Sheaf J (Type w))
  rw [RingedToposMorphism.inverseImageIdentityComparison_def]
  change ((𝟙 _ ≫ E.inverse.map (changeBraiding.hom.app (E.functor.obj A)) ≫ 𝟙 _) ≫
    (E.inverse.map (h.hom.app (E.functor.obj A)) ≫ 𝟙 _)) ≫ E.unitIso.inv.app A = _
  simp only [Category.comp_id, Category.id_comp, ← E.inverse.map_comp, Iso.trans_hom,
    NatTrans.comp_app]
  rfl

/-- Component formula for `inverseImageCompositionComparison` on a ring sheaf `A`. -/
theorem inverseImageCompositionComparison_hom_app
    (f : GeometricMorphism J K) (g : GeometricMorphism K H)
    (A : Sheaf J CommRingCat.{w}) :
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
    let : PreservesFiniteLimits (f.L ⋙ g.L) := inferInstance
    let bF : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
    let bG : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
    let bFG : (f.L ⋙ g.L).Braided := Functor.Braided.ofChosenFiniteProducts (f.L ⋙ g.L)
    let stdFG : (f.L ⋙ g.L).Braided :=
      @Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ f.L g.L bF bG
    let E₁ : Sheaf J CommRingCat.{w} ≌ CommRingObjCat (Sheaf J (Type w)) :=
      sheafCommRingEquivCommRingObj J
    let E₂ : Sheaf K CommRingCat.{w} ≌ CommRingObjCat (Sheaf K (Type w)) :=
      sheafCommRingEquivCommRingObj K
    let E₃ : Sheaf H CommRingCat.{w} ≌ CommRingObjCat (Sheaf H (Type w)) :=
      sheafCommRingEquivCommRingObj H
    let T₁ := (@finiteProductCommRingObjectTransport.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) _ _ _ _ _ _ f.L bF).1
    let T₂ := (@finiteProductCommRingObjectTransport.1
      (Sheaf K (Type w)) (Sheaf H (Type w)) _ _ _ _ _ _ g.L bG).1
    let comparison :=
      (@finiteProductCommRingObjectTransport.2.2.2.1 (Sheaf J (Type w)) (Sheaf H (Type w))
        _ _ _ _ _ _ (f.L ⋙ g.L) (f.L ⋙ g.L) bFG stdFG (CategoryTheory.Iso.refl _)).1 ≪≫
      @finiteProductCommRingObjectTransport.2.2.1
        (Sheaf J (Type w)) (Sheaf K (Type w)) (Sheaf H (Type w))
        _ _ _ _ _ _ _ _ _ f.L bF g.L bG
    (inverseImageCompositionComparison f g).hom.app A =
      E₃.inverse.map (comparison.hom.app (E₁.functor.obj A) ≫
        T₂.map (E₂.counitIso.inv.app (T₁.obj (E₁.functor.obj A)))) := by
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
  let : PreservesFiniteLimits (f.L ⋙ g.L) := inferInstance
  let bF : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let bG : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
  let bFG : (f.L ⋙ g.L).Braided := Functor.Braided.ofChosenFiniteProducts (f.L ⋙ g.L)
  let stdFG : (f.L ⋙ g.L).Braided :=
    @Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _ f.L g.L bF bG
  let E₁ : Sheaf J CommRingCat.{w} ≌ CommRingObjCat (Sheaf J (Type w)) :=
    sheafCommRingEquivCommRingObj J
  let E₂ : Sheaf K CommRingCat.{w} ≌ CommRingObjCat (Sheaf K (Type w)) :=
    sheafCommRingEquivCommRingObj K
  let E₃ : Sheaf H CommRingCat.{w} ≌ CommRingObjCat (Sheaf H (Type w)) :=
    sheafCommRingEquivCommRingObj H
  let T₁ := (@finiteProductCommRingObjectTransport.1
    (Sheaf J (Type w)) (Sheaf K (Type w)) _ _ _ _ _ _ f.L bF).1
  let T₂ := (@finiteProductCommRingObjectTransport.1
    (Sheaf K (Type w)) (Sheaf H (Type w)) _ _ _ _ _ _ g.L bG).1
  let comparison :=
    (@finiteProductCommRingObjectTransport.2.2.2.1 (Sheaf J (Type w)) (Sheaf H (Type w))
      _ _ _ _ _ _ (f.L ⋙ g.L) (f.L ⋙ g.L) bFG stdFG (CategoryTheory.Iso.refl _)).1 ≪≫
    @finiteProductCommRingObjectTransport.2.2.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) (Sheaf H (Type w))
      _ _ _ _ _ _ _ _ _ f.L bF g.L bG
  change E₃.inverse.map (comparison.hom.app (E₁.functor.obj A)) ≫
    E₃.inverse.map (T₂.map (E₂.counitIso.inv.app (T₁.obj (E₁.functor.obj A)))) = _
  rw [← E₃.inverse.map_comp]

set_option linter.style.haveILetI false in
/-- Transport of inverse-image isomorphisms preserves identities and vertical
composition. These are equalities of the already constructed natural isomorphisms. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_comparison_functoriality"]
theorem twoMorphismComparisonFunctoriality :
    (∀ f : GeometricMorphism J K,
      inverseImageTwoMorphismComparison
        (geometricIsoFromInverseImage (f := f) (g := f) (CategoryTheory.Iso.refl f.L)) =
      CategoryTheory.Iso.refl (ringedInverseImage f)) ∧
    (∀ (f g h : GeometricMorphism J K)
      (t : GeometricMorphism.Iso f g) (u : GeometricMorphism.Iso g h),
      inverseImageTwoMorphismComparison
        (geometricIsoFromInverseImage (f := f) (g := h) (t.alpha ≪≫ u.alpha)) =
      inverseImageTwoMorphismComparison t ≪≫ inverseImageTwoMorphismComparison u) := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let E₁ := sheafCommRingEquivCommRingObj J
  let E₂ := sheafCommRingEquivCommRingObj K
  let whisker {F G : CommRingObjCat (Sheaf J (Type w)) ⥤ CommRingObjCat (Sheaf K (Type w))}
      (a : F ≅ G) :=
    Functor.isoWhiskerLeft E₁.functor (Functor.isoWhiskerRight a E₂.inverse)
  constructor
  · intro f
    letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    letI : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
    let T := (finiteProductCommRingObjectTransport.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) f.L).1
    let N := (finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) f.L f.L (Iso.refl f.L)).1
    let a := Functor.associator E₁.functor T E₂.inverse
    have hN : N = Iso.refl T :=
      finiteProductCommRingObjectTransport_comparison_coherence.1
        (Sheaf J (Type w)) (Sheaf K (Type w)) f.L
    change a ≪≫ whisker N ≪≫ a.symm = Iso.refl _
    rw [hN]
    simp only [whisker, Functor.isoWhiskerRight_refl, Functor.isoWhiskerLeft_refl,
      Iso.refl_trans, Iso.self_symm_id]
  · intro f g h t u
    letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
    letI : PreservesFiniteLimits g.L := g.preservesFiniteLimits
    letI : PreservesFiniteLimits h.L := h.preservesFiniteLimits
    letI : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
    letI : g.L.Braided := Functor.Braided.ofChosenFiniteProducts g.L
    letI : h.L.Braided := Functor.Braided.ofChosenFiniteProducts h.L
    let Tf := (finiteProductCommRingObjectTransport.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) f.L).1
    let Tg := (finiteProductCommRingObjectTransport.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) g.L).1
    let Th := (finiteProductCommRingObjectTransport.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) h.L).1
    let aF := Functor.associator E₁.functor Tf E₂.inverse
    let aG := Functor.associator E₁.functor Tg E₂.inverse
    let aH := Functor.associator E₁.functor Th E₂.inverse
    let Nfg := (finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) f.L g.L t.alpha).1
    let Ngh := (finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) g.L h.L u.alpha).1
    let Nfh := (finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) f.L h.L (t.alpha ≪≫ u.alpha)).1
    have hN : Nfh = Nfg ≪≫ Ngh :=
      finiteProductCommRingObjectTransport_comparison_coherence.2.1
        (Sheaf J (Type w)) (Sheaf K (Type w)) f.L g.L h.L t.alpha u.alpha
    change aF ≪≫ whisker Nfh ≪≫ aH.symm =
      (aF ≪≫ whisker Nfg ≪≫ aG.symm) ≪≫ (aG ≪≫ whisker Ngh ≪≫ aH.symm)
    rw [hN]
    simp only [whisker, Functor.isoWhiskerRight_trans, Functor.isoWhiskerLeft_trans,
      Iso.trans_assoc, Iso.symm_self_id_assoc]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The hom-set equivalence agrees, in both directions, with the geometric
adjunction after identifying the underlying sheaves of sets. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.hom_equivalence_underlying_agreement"]
theorem ringedHomEquivalenceUnderlyingAgreement (f : GeometricMorphism J K)
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) :
    let : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf K (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let UJ := (sheafCommRingEquivCommRingObj J).functor ⋙
      CommRingObjCat.forget (Sheaf J (Type w))
    let UK := (sheafCommRingEquivCommRingObj K).functor ⋙
      CommRingObjCat.forget (Sheaf K (Type w))
    (∀ h : (ringedInverseImage f).obj R ⟶ S,
      UJ.map ((ringedInverseDirectAdjunction f).homEquiv R S h) ≫
        (underlyingDirectImageIdentification f).inv.app S =
      f.adj.homEquiv (UJ.obj R) (UK.obj S)
        ((underlyingInverseImageIdentification f).hom.app R ≫ UK.map h)) ∧
    (∀ k : R ⟶ (ringedDirectImage f).obj S,
      (underlyingInverseImageIdentification f).hom.app R ≫
        UK.map (((ringedInverseDirectAdjunction f).homEquiv R S).symm k) =
      (f.adj.homEquiv (UJ.obj R) (UK.obj S)).symm
        (UJ.map k ≫ (underlyingDirectImageIdentification f).inv.app S)) := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  let : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  let : PreservesFiniteProducts f.R := inferInstance
  let : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
  let E₁ := sheafCommRingEquivCommRingObj J
  let E₂ := sheafCommRingEquivCommRingObj K
  let a := finiteProductCommRingObjectTransport.2.2.2.2
    (Sheaf J (Type w)) (Sheaf K (Type w)) f.L f.R f.adj
  let UJ := E₁.functor ⋙ CommRingObjCat.forget (Sheaf J (Type w))
  let UK := E₂.functor ⋙ CommRingObjCat.forget (Sheaf K (Type w))
  change
    (∀ h : (ringedInverseImage f).obj R ⟶ S,
      UJ.map ((ringedInverseDirectAdjunction f).homEquiv R S h) ≫
        (underlyingDirectImageIdentification f).inv.app S =
      f.adj.homEquiv (UJ.obj R) (UK.obj S)
        ((underlyingInverseImageIdentification f).hom.app R ≫ UK.map h)) ∧ _
  have forward : ∀ h : (ringedInverseImage f).obj R ⟶ S,
      UJ.map ((ringedInverseDirectAdjunction f).homEquiv R S h) ≫
        (underlyingDirectImageIdentification f).inv.app S =
      f.adj.homEquiv (UJ.obj R) (UK.obj S)
        ((underlyingInverseImageIdentification f).hom.app R ≫ UK.map h) := by
    intro h
    let h' := E₂.symm.toAdjunction.homEquiv _ S h
    have ha := eq_of_heq (a.2.1 (E₁.functor.obj R) (E₂.functor.obj S) h')
    dsimp only [ringedInverseDirectAdjunction]
    rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
    simp only
    ext U x
    exact congrArg (fun m => (m.hom.app U) x) ha
  refine ⟨forward, ?_⟩
  intro k
  change (underlyingInverseImageIdentification f).hom.app R ≫
      UK.map (((ringedInverseDirectAdjunction f).homEquiv R S).symm k) =
    (f.adj.homEquiv (UJ.obj R) (UK.obj S)).symm
      (UJ.map k ≫ (underlyingDirectImageIdentification f).inv.app S)
  apply (f.adj.homEquiv (UJ.obj R) (UK.obj S)).injective
  rw [Equiv.apply_symm_apply]
  simpa only [Equiv.apply_symm_apply] using
    (forward (((ringedInverseDirectAdjunction f).homEquiv R S).symm k)).symm

end

end CategoryTheory.Sheaf.RingedToposMorphism

end

end
