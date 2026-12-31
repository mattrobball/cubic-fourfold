module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison_hom_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.Sheaf.RingedToposMorphism

universe w

private theorem inverseImageCompositionComparison_associator
    {C D B E : Type w} [Category.{w} C] [Category.{w} D]
    [Category.{w} B] [Category.{w} E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {H : GrothendieckTopology B} {I : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}} {U : Sheaf I CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    (h : RingedToposMorphism T U) :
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
      bFG (@Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _
        f.geometric.L g.geometric.L bF bG)
      (CategoryTheory.Iso.refl _)).1 ≪≫
    @finiteProductCommRingObjectTransport.2.2.1
      (Sheaf J (Type w)) (Sheaf K (Type w)) (Sheaf H (Type w))
      _ _ _ _ _ _ _ _ _ f.geometric.L bF g.geometric.L bG
  let cGH :=
    (@finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf K (Type w)) (Sheaf I (Type w)) _ _ _ _ _ _
      (g.geometric.L ⋙ h.geometric.L) (g.geometric.L ⋙ h.geometric.L)
      bGH (@Functor.Braided.instComp _ _ _ _ _ _ _ _ _ _ _ _
        g.geometric.L h.geometric.L bG bH)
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
      (ringedInverseImage h.geometric).map m =
        E₄.inverse.map (Th.map (E₃.functor.map m)) :=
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

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem chartCellMiddleAssoc
    {C D B E : Type w} [Category.{w} C] [Category.{w} D]
    [Category.{w} B] [Category.{w} E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {H : GrothendieckTopology B} {I : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}} {U : Sheaf I CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
    (h : RingedToposMorphism T U) :
    (inverseImageTwoMorphismComparison
        (geometricIsoFromInverseImage
          (f := ((f.comp g).comp h).geometric)
          (g := (f.comp (g.comp h)).geometric)
          (Functor.associator f.geometric.L g.geometric.L h.geometric.L))).hom.app R ≫
      ((inverseImageCompositionComparison f.geometric (g.comp h).geometric).hom.app R ≫
        (inverseImageCompositionComparison g.geometric h.geometric).hom.app
          ((ringedInverseImage f.geometric).obj R)) =
    (inverseImageCompositionComparison (f.comp g).geometric h.geometric).hom.app R ≫
      (ringedInverseImage h.geometric).map
        ((inverseImageCompositionComparison f.geometric g.geometric).hom.app R) := by
  exact inverseImageCompositionComparison_associator f g h

end CategoryTheory.Sheaf.RingedToposMorphism

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

private theorem chartCellSlideForward {X : Type (w + 1)} [Category.{w} X]
    {A Siter P Q Q' Scomp Sflat M P2 D E : X}
    (ks : A ⟶ Siter) (cp : Siter ⟶ P) (mpi : P ⟶ Q) (kd : Q ⟶ Q')
    (cri : Q' ⟶ Scomp) (cr : Scomp ⟶ Q')
    (ka : Scomp ⟶ Sflat) (k5 : Sflat ⟶ D) (r : D ⟶ E)
    (cFlat : Sflat ⟶ M) (cFlatInv : M ⟶ Sflat)
    (cFm : M ⟶ P2) (cFmInv : P2 ⟶ M) (mapc : Q' ⟶ P2)
    (hassoc : ka ≫ (cFlat ≫ cFm) = cr ≫ mapc)
    (hinv : cri ≫ cr = 𝟙 Q')
    (hFlat : cFlat ≫ cFlatInv = 𝟙 Sflat)
    (hFm : cFm ≫ cFmInv = 𝟙 M) :
    ks ≫ (cp ≫ ((mpi ≫ (kd ≫ (cri ≫ (ka ≫ k5)))) ≫ r)) =
      ks ≫ (cp ≫ ((mpi ≫ (kd ≫ (mapc ≫ (cFmInv ≫ (cFlatInv ≫ k5))))) ≫ r)) := by
  have hka : cri ≫ ka = mapc ≫ (cFmInv ≫ cFlatInv) := by
    calc
      cri ≫ ka = cri ≫ (ka ≫ 𝟙 Sflat) := by
        conv_lhs => rw [← Category.comp_id (f := ka)]
      _ = cri ≫ (ka ≫ (cFlat ≫ cFlatInv)) := by rw [← hFlat]
      _ = cri ≫ ((ka ≫ cFlat) ≫ cFlatInv) := by
        rw [← Category.assoc ka cFlat cFlatInv]
      _ = (cri ≫ (ka ≫ cFlat)) ≫ cFlatInv := by
        rw [← Category.assoc cri (ka ≫ cFlat) cFlatInv]
      _ = (cri ≫ (ka ≫ (cFlat ≫ 𝟙 M))) ≫ cFlatInv := by
        conv_lhs => rw [← Category.comp_id (f := cFlat)]
      _ = (cri ≫ (ka ≫ (cFlat ≫ (cFm ≫ cFmInv)))) ≫ cFlatInv := by rw [← hFm]
      _ = (cri ≫ (ka ≫ ((cFlat ≫ cFm) ≫ cFmInv))) ≫ cFlatInv := by
        rw [← Category.assoc cFlat cFm cFmInv]
      _ = (cri ≫ ((ka ≫ (cFlat ≫ cFm)) ≫ cFmInv)) ≫ cFlatInv := by
        rw [← Category.assoc ka (cFlat ≫ cFm) cFmInv]
      _ = ((cri ≫ (ka ≫ (cFlat ≫ cFm))) ≫ cFmInv) ≫ cFlatInv := by
        rw [← Category.assoc cri (ka ≫ (cFlat ≫ cFm)) cFmInv]
      _ = ((cri ≫ (cr ≫ mapc)) ≫ cFmInv) ≫ cFlatInv := by rw [hassoc]
      _ = (((cri ≫ cr) ≫ mapc) ≫ cFmInv) ≫ cFlatInv := by
        rw [← Category.assoc cri cr mapc]
      _ = ((𝟙 Q' ≫ mapc) ≫ cFmInv) ≫ cFlatInv := by rw [hinv]
      _ = (mapc ≫ cFmInv) ≫ cFlatInv := by rw [Category.id_comp (f := mapc)]
      _ = mapc ≫ (cFmInv ≫ cFlatInv) := by
        rw [Category.assoc mapc cFmInv cFlatInv]
  have h1 :
      mpi ≫ (kd ≫ (cri ≫ (ka ≫ k5))) =
        mpi ≫ (kd ≫ (mapc ≫ (cFmInv ≫ (cFlatInv ≫ k5)))) := by
    calc
      mpi ≫ (kd ≫ (cri ≫ (ka ≫ k5))) =
          mpi ≫ (kd ≫ ((cri ≫ ka) ≫ k5)) := by
        rw [← Category.assoc cri ka k5]
      _ = mpi ≫ (kd ≫ ((mapc ≫ (cFmInv ≫ cFlatInv)) ≫ k5)) := by rw [hka]
      _ = mpi ≫ (kd ≫ (mapc ≫ ((cFmInv ≫ cFlatInv) ≫ k5))) := by
        rw [Category.assoc mapc (cFmInv ≫ cFlatInv) k5]
      _ = mpi ≫ (kd ≫ (mapc ≫ (cFmInv ≫ (cFlatInv ≫ k5)))) := by
        rw [Category.assoc cFmInv cFlatInv k5]
  rw [h1]

private theorem chartCellSlideLeft {X : Type (w + 1)} [Category.{w} X]
    {A Siter P Q Q' R S T U V D E : X}
    (ks : A ⟶ Siter) (cp : Siter ⟶ P) (mpi : P ⟶ Q) (kd : Q ⟶ Q')
    (mapc : Q' ⟶ R) (pre : R ⟶ S)
    (cri : S ⟶ T) (cr : T ⟶ S) (kw : T ⟶ U) (k6 : U ⟶ D) (r : D ⟶ E)
    (cr' : U ⟶ V) (cri' : V ⟶ U) (kd2 : S ⟶ V)
    (hw : kw ≫ cr' = cr ≫ kd2)
    (hinv : cri ≫ cr = 𝟙 S)
    (hhom : cr' ≫ cri' = 𝟙 U) :
    ks ≫ (cp ≫ ((mpi ≫ (kd ≫ (mapc ≫ (pre ≫ (cri ≫ (kw ≫ k6)))))) ≫ r)) =
      ks ≫ (cp ≫ ((mpi ≫ (kd ≫ (mapc ≫ (pre ≫ (kd2 ≫ (cri' ≫ k6)))))) ≫ r)) := by
  have hkw : cri ≫ kw = kd2 ≫ cri' := by
    calc
      cri ≫ kw = cri ≫ (kw ≫ 𝟙 U) := by
        conv_lhs => rw [← Category.comp_id (f := kw)]
      _ = cri ≫ (kw ≫ (cr' ≫ cri')) := by rw [← hhom]
      _ = cri ≫ ((kw ≫ cr') ≫ cri') := by rw [← Category.assoc kw cr' cri']
      _ = (cri ≫ (kw ≫ cr')) ≫ cri' := by rw [← Category.assoc cri (kw ≫ cr') cri']
      _ = (cri ≫ (cr ≫ kd2)) ≫ cri' := by rw [hw]
      _ = ((cri ≫ cr) ≫ kd2) ≫ cri' := by rw [← Category.assoc cri cr kd2]
      _ = (𝟙 S ≫ kd2) ≫ cri' := by rw [hinv]
      _ = kd2 ≫ cri' := by rw [Category.id_comp (f := kd2)]
  have h1 :
      mapc ≫ (pre ≫ (cri ≫ (kw ≫ k6))) =
        mapc ≫ (pre ≫ (kd2 ≫ (cri' ≫ k6))) := by
    calc
      mapc ≫ (pre ≫ (cri ≫ (kw ≫ k6))) =
          mapc ≫ (pre ≫ ((cri ≫ kw) ≫ k6)) := by
        rw [← Category.assoc cri kw k6]
      _ = mapc ≫ (pre ≫ ((kd2 ≫ cri') ≫ k6)) := by rw [hkw]
      _ = mapc ≫ (pre ≫ (kd2 ≫ (cri' ≫ k6))) := by rw [Category.assoc kd2 cri' k6]
  rw [h1]

private theorem chartCellCancelAssoc {X : Type (w + 1)} [Category.{w} X]
    {A Sflat Scomp Siter D E P Q : X}
    (ks : A ⟶ Siter) (ci : Siter ⟶ Sflat) (ch : Sflat ⟶ Siter)
    (i : Sflat ⟶ Scomp) (m : Scomp ⟶ Sflat)
    (k3 : Scomp ⟶ D) (r : D ⟶ E)
    (cp : Siter ⟶ P) (cr : Scomp ⟶ Q) (cri : Q ⟶ Scomp)
    (mp : Q ⟶ P) (mpi : P ⟶ Q)
    (hassoc : m ≫ (ch ≫ cp) = cr ≫ mp)
    (him : i ≫ m = 𝟙 Sflat)
    (hci : ci ≫ ch = 𝟙 Siter)
    (hcr : cr ≫ cri = 𝟙 Scomp)
    (hmp : mp ≫ mpi = 𝟙 Q) :
    ks ≫ (ci ≫ ((i ≫ k3) ≫ r)) =
      ks ≫ (cp ≫ ((mpi ≫ (cri ≫ k3)) ≫ r)) := by
  have h2 : i ≫ (cr ≫ mp) = ch ≫ cp := by
    calc
      i ≫ (cr ≫ mp) = i ≫ (m ≫ (ch ≫ cp)) := by rw [← hassoc]
      _ = (i ≫ m) ≫ (ch ≫ cp) := by rw [← Category.assoc i m (ch ≫ cp)]
      _ = (𝟙 Sflat ≫ (ch ≫ cp)) := by rw [him]
      _ = ch ≫ cp := by rw [Category.id_comp (f := ch ≫ cp)]
  have h3 : cp = ci ≫ (i ≫ (cr ≫ mp)) := by
    calc
      cp = 𝟙 Siter ≫ cp := by
        conv_lhs => rw [← Category.id_comp (f := cp)]
      _ = (ci ≫ ch) ≫ cp := by rw [← hci]
      _ = ci ≫ (ch ≫ cp) := by rw [Category.assoc ci ch cp]
      _ = ci ≫ (i ≫ (cr ≫ mp)) := by rw [← h2]
  have h4 : cp ≫ mpi = ci ≫ (i ≫ cr) := by
    calc
      cp ≫ mpi = (ci ≫ (i ≫ (cr ≫ mp))) ≫ mpi := by rw [h3]
      _ = ci ≫ ((i ≫ (cr ≫ mp)) ≫ mpi) := by
        rw [Category.assoc ci (i ≫ (cr ≫ mp)) mpi]
      _ = ci ≫ (i ≫ ((cr ≫ mp) ≫ mpi)) := by
        rw [Category.assoc i (cr ≫ mp) mpi]
      _ = ci ≫ (i ≫ (cr ≫ (mp ≫ mpi))) := by
        rw [Category.assoc cr mp mpi]
      _ = ci ≫ (i ≫ (cr ≫ 𝟙 Q)) := by rw [hmp]
      _ = ci ≫ (i ≫ cr) := by rw [Category.comp_id (f := cr)]
  have h5 : ci ≫ i = (cp ≫ mpi) ≫ cri := by
    calc
      ci ≫ i = ci ≫ (i ≫ 𝟙 Scomp) := by
        conv_lhs => rw [← Category.comp_id (f := i)]
      _ = ci ≫ (i ≫ (cr ≫ cri)) := by rw [← hcr]
      _ = ci ≫ ((i ≫ cr) ≫ cri) := by rw [← Category.assoc i cr cri]
      _ = (ci ≫ (i ≫ cr)) ≫ cri := by rw [← Category.assoc ci (i ≫ cr) cri]
      _ = (cp ≫ mpi) ≫ cri := by rw [← h4]
  have h1 : ci ≫ ((i ≫ k3) ≫ r) = cp ≫ ((mpi ≫ (cri ≫ k3)) ≫ r) := by
    calc
      ci ≫ ((i ≫ k3) ≫ r) = (ci ≫ (i ≫ k3)) ≫ r := by
        rw [← Category.assoc ci (i ≫ k3) r]
      _ = ((ci ≫ i) ≫ k3) ≫ r := by rw [← Category.assoc ci i k3]
      _ = (((cp ≫ mpi) ≫ cri) ≫ k3) ≫ r := by rw [h5]
      _ = ((cp ≫ (mpi ≫ cri)) ≫ k3) ≫ r := by rw [Category.assoc cp mpi cri]
      _ = (cp ≫ ((mpi ≫ cri) ≫ k3)) ≫ r := by
        rw [Category.assoc cp (mpi ≫ cri) k3]
      _ = cp ≫ (((mpi ≫ cri) ≫ k3) ≫ r) := by
        rw [Category.assoc cp ((mpi ≫ cri) ≫ k3) r]
      _ = cp ≫ ((mpi ≫ (cri ≫ k3)) ≫ r) := by rw [Category.assoc mpi cri k3]
  rw [h1]

private theorem chartCellSlideWhisker {X : Type (w + 1)} [Category.{w} X]
    {A Siter P Q Q' Scomp Scomp' D E : X}
    (ks : A ⟶ Siter) (cp : Siter ⟶ P)
    (mpi : P ⟶ Q) (cri : Q ⟶ Scomp) (cr : Scomp ⟶ Q)
    (kw : Scomp ⟶ Scomp') (k4 : Scomp' ⟶ D) (r : D ⟶ E)
    (cr' : Scomp' ⟶ Q') (cri' : Q' ⟶ Scomp') (kd : Q ⟶ Q')
    (hw : kw ≫ cr' = cr ≫ kd)
    (hinv : cri ≫ cr = 𝟙 Q)
    (hhom : cr' ≫ cri' = 𝟙 Scomp') :
    ks ≫ (cp ≫ ((mpi ≫ (cri ≫ (kw ≫ k4))) ≫ r)) =
      ks ≫ (cp ≫ ((mpi ≫ (kd ≫ (cri' ≫ k4))) ≫ r)) := by
  have hkw : cri ≫ kw = kd ≫ cri' := by
    calc
      cri ≫ kw = cri ≫ (kw ≫ 𝟙 Scomp') := by
        conv_lhs => rw [← Category.comp_id (f := kw)]
      _ = cri ≫ (kw ≫ (cr' ≫ cri')) := by rw [← hhom]
      _ = cri ≫ ((kw ≫ cr') ≫ cri') := by rw [← Category.assoc kw cr' cri']
      _ = (cri ≫ (kw ≫ cr')) ≫ cri' := by
        rw [← Category.assoc cri (kw ≫ cr') cri']
      _ = (cri ≫ (cr ≫ kd)) ≫ cri' := by rw [hw]
      _ = ((cri ≫ cr) ≫ kd) ≫ cri' := by rw [← Category.assoc cri cr kd]
      _ = (𝟙 Q ≫ kd) ≫ cri' := by rw [hinv]
      _ = kd ≫ cri' := by rw [Category.id_comp (f := kd)]
  have h1 : mpi ≫ (cri ≫ (kw ≫ k4)) = mpi ≫ (kd ≫ (cri' ≫ k4)) := by
    calc
      mpi ≫ (cri ≫ (kw ≫ k4)) = mpi ≫ ((cri ≫ kw) ≫ k4) := by
        rw [← Category.assoc cri kw k4]
      _ = mpi ≫ ((kd ≫ cri') ≫ k4) := by rw [hkw]
      _ = mpi ≫ (kd ≫ (cri' ≫ k4)) := by rw [Category.assoc kd cri' k4]
  rw [h1]

private theorem chartCellCancelInner {X : Type (w + 1)} [Category.{w} X]
    {Sflat Scomp Siter D P Q : X}
    (ci : Siter ⟶ Sflat) (ch : Sflat ⟶ Siter)
    (i : Sflat ⟶ Scomp) (m : Scomp ⟶ Sflat)
    (k3 : Scomp ⟶ D)
    (cp : Siter ⟶ P) (cr : Scomp ⟶ Q) (cri : Q ⟶ Scomp)
    (mp : Q ⟶ P) (mpi : P ⟶ Q)
    (hassoc : m ≫ (ch ≫ cp) = cr ≫ mp)
    (him : i ≫ m = 𝟙 Sflat)
    (hci : ci ≫ ch = 𝟙 Siter)
    (hcr : cr ≫ cri = 𝟙 Scomp)
    (hmp : mp ≫ mpi = 𝟙 Q) :
    ci ≫ (i ≫ k3) = cp ≫ (mpi ≫ (cri ≫ k3)) := by
  have h :=
    chartCellCancelAssoc (𝟙 Siter) ci ch i m k3 (𝟙 D) cp cr cri mp mpi
      hassoc him hci hcr hmp
  simp only [Category.id_comp, Category.comp_id] at h
  exact h

private theorem chartCellSlideSigma {X : Type (w + 1)} [Category.{w} X]
    {A Siter P Q Q' R S T U V W Z M N : X}
    (ks : A ⟶ Siter) (cp : Siter ⟶ P) (mpi : P ⟶ Q) (kd : Q ⟶ Q')
    (mapc : Q' ⟶ R) (pre : R ⟶ S) (kd2 : S ⟶ T)
    (cpW : T ⟶ U) (mpiW : U ⟶ V) (criW : V ⟶ W) (kw : W ⟶ Z)
    (cQF : Z ⟶ M) (fmap : M ⟶ N) (cComp : W ⟶ V) (mapped : V ⟶ M)
    (hw : kw ≫ cQF = cComp ≫ mapped) (hcancel : criW ≫ cComp = 𝟙 V) :
    ks ≫ (cp ≫ ((mpi ≫ (kd ≫ (mapc ≫ (pre ≫ (kd2 ≫
      (cpW ≫ (mpiW ≫ (criW ≫ kw)))))))) ≫ (cQF ≫ fmap))) =
      ks ≫ (cp ≫ (mpi ≫ (kd ≫ (mapc ≫ (pre ≫ (kd2 ≫
        (cpW ≫ (mpiW ≫ (mapped ≫ fmap))))))))) := by
  have htail :
      (mpi ≫ (kd ≫ (mapc ≫ (pre ≫ (kd2 ≫ (cpW ≫ (mpiW ≫ (criW ≫ kw)))))))) ≫
          (cQF ≫ fmap) =
        mpi ≫ (kd ≫ (mapc ≫ (pre ≫ (kd2 ≫ (cpW ≫ (mpiW ≫ (mapped ≫ fmap))))))) := by
    calc
      (mpi ≫ (kd ≫ (mapc ≫ (pre ≫ (kd2 ≫ (cpW ≫ (mpiW ≫ (criW ≫ kw)))))))) ≫
            (cQF ≫ fmap) =
          mpi ≫ ((kd ≫ (mapc ≫ (pre ≫ (kd2 ≫ (cpW ≫ (mpiW ≫ (criW ≫ kw))))))) ≫
            (cQF ≫ fmap)) := by
        rw [Category.assoc mpi
          (kd ≫ (mapc ≫ (pre ≫ (kd2 ≫ (cpW ≫ (mpiW ≫ (criW ≫ kw))))))) (cQF ≫ fmap)]
      _ = mpi ≫ (kd ≫ ((mapc ≫ (pre ≫ (kd2 ≫ (cpW ≫ (mpiW ≫ (criW ≫ kw)))))) ≫
            (cQF ≫ fmap))) := by
        rw [Category.assoc kd
          (mapc ≫ (pre ≫ (kd2 ≫ (cpW ≫ (mpiW ≫ (criW ≫ kw)))))) (cQF ≫ fmap)]
      _ = mpi ≫ (kd ≫ (mapc ≫ ((pre ≫ (kd2 ≫ (cpW ≫ (mpiW ≫ (criW ≫ kw))))) ≫
            (cQF ≫ fmap)))) := by
        rw [Category.assoc mapc
          (pre ≫ (kd2 ≫ (cpW ≫ (mpiW ≫ (criW ≫ kw))))) (cQF ≫ fmap)]
      _ = mpi ≫ (kd ≫ (mapc ≫ (pre ≫ ((kd2 ≫ (cpW ≫ (mpiW ≫ (criW ≫ kw)))) ≫
            (cQF ≫ fmap))))) := by
        rw [Category.assoc pre
          (kd2 ≫ (cpW ≫ (mpiW ≫ (criW ≫ kw)))) (cQF ≫ fmap)]
      _ = mpi ≫ (kd ≫ (mapc ≫ (pre ≫ (kd2 ≫ ((cpW ≫ (mpiW ≫ (criW ≫ kw))) ≫
            (cQF ≫ fmap)))))) := by
        rw [Category.assoc kd2 (cpW ≫ (mpiW ≫ (criW ≫ kw))) (cQF ≫ fmap)]
      _ = mpi ≫ (kd ≫ (mapc ≫ (pre ≫ (kd2 ≫ (cpW ≫ ((mpiW ≫ (criW ≫ kw)) ≫
            (cQF ≫ fmap))))))) := by
        rw [Category.assoc cpW (mpiW ≫ (criW ≫ kw)) (cQF ≫ fmap)]
      _ = mpi ≫ (kd ≫ (mapc ≫ (pre ≫ (kd2 ≫ (cpW ≫ (mpiW ≫ ((criW ≫ kw) ≫
            (cQF ≫ fmap)))))))) := by
        rw [Category.assoc mpiW (criW ≫ kw) (cQF ≫ fmap)]
      _ = mpi ≫ (kd ≫ (mapc ≫ (pre ≫ (kd2 ≫ (cpW ≫ (mpiW ≫ (criW ≫ (kw ≫
            (cQF ≫ fmap))))))))) := by
        rw [Category.assoc criW kw (cQF ≫ fmap)]
      _ = mpi ≫ (kd ≫ (mapc ≫ (pre ≫ (kd2 ≫ (cpW ≫ (mpiW ≫ (criW ≫ ((kw ≫ cQF) ≫
            fmap)))))))) := by
        rw [Category.assoc kw cQF fmap]
      _ = mpi ≫ (kd ≫ (mapc ≫ (pre ≫ (kd2 ≫ (cpW ≫ (mpiW ≫ (criW ≫
            ((cComp ≫ mapped) ≫ fmap)))))))) := by
        rw [hw]
      _ = mpi ≫ (kd ≫ (mapc ≫ (pre ≫ (kd2 ≫ (cpW ≫ (mpiW ≫ (criW ≫ (cComp ≫
            (mapped ≫ fmap))))))))) := by
        rw [Category.assoc cComp mapped fmap]
      _ = mpi ≫ (kd ≫ (mapc ≫ (pre ≫ (kd2 ≫ (cpW ≫ (mpiW ≫ ((criW ≫ cComp) ≫
            (mapped ≫ fmap)))))))) := by
        rw [← Category.assoc criW cComp (mapped ≫ fmap)]
      _ = mpi ≫ (kd ≫ (mapc ≫ (pre ≫ (kd2 ≫ (cpW ≫ (mpiW ≫ (𝟙 V ≫
            (mapped ≫ fmap)))))))) := by
        rw [hcancel]
      _ = mpi ≫ (kd ≫ (mapc ≫ (pre ≫ (kd2 ≫ (cpW ≫ (mpiW ≫ (mapped ≫ fmap))))))) := by
        rw [Category.id_comp (f := mapped ≫ fmap)]
  rw [htail]

private theorem chartCellReassocStage {X : Type (w + 1)} [Category.{w} X]
    {A Siter P Q Q' R S2 N : X}
    (ks : A ⟶ Siter) (cp : Siter ⟶ P)
    (mpi : P ⟶ Q) (kd : Q ⟶ Q') (mapc : Q' ⟶ R)
    (mapPhi : R ⟶ S2) (stage2 : S2 ⟶ N) :
    ks ≫ (cp ≫ (mpi ≫ (kd ≫ (mapc ≫ (mapPhi ≫ stage2))))) =
      ks ≫ (cp ≫ ((mpi ≫ (kd ≫ (mapc ≫ mapPhi))) ≫ stage2)) := by
  have hinner :
      mpi ≫ (kd ≫ (mapc ≫ (mapPhi ≫ stage2))) =
        (mpi ≫ (kd ≫ (mapc ≫ mapPhi))) ≫ stage2 := by
    calc
      mpi ≫ (kd ≫ (mapc ≫ (mapPhi ≫ stage2)))
          = mpi ≫ (kd ≫ ((mapc ≫ mapPhi) ≫ stage2)) := by
            rw [← Category.assoc mapc mapPhi stage2]
      _ = mpi ≫ ((kd ≫ (mapc ≫ mapPhi)) ≫ stage2) := by
            rw [← Category.assoc kd (mapc ≫ mapPhi) stage2]
      _ = (mpi ≫ (kd ≫ (mapc ≫ mapPhi))) ≫ stage2 := by
            rw [← Category.assoc mpi (kd ≫ (mapc ≫ mapPhi)) stage2]
  rw [hinner]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem chartCellComparisonSymm
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {f g : GeometricMorphism J K} (α : g.L ≅ f.L) :
    RingedToposMorphism.inverseImageTwoMorphismComparison
        (RingedToposMorphism.geometricIsoFromInverseImage (f := f) (g := g) α.symm) =
      (RingedToposMorphism.inverseImageTwoMorphismComparison
        (RingedToposMorphism.geometricIsoFromInverseImage (f := g) (g := f) α)).symm := by
  have hfun {f1 g1 h1 : GeometricMorphism J K} (a : f1.L ≅ g1.L) (b : g1.L ≅ h1.L) :
      RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage (a ≪≫ b)) =
        RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage a) ≪≫
          RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage b) :=
    RingedToposMorphism.twoMorphismComparisonFunctoriality.2 f1 g1 h1
      (RingedToposMorphism.geometricIsoFromInverseImage a)
      (RingedToposMorphism.geometricIsoFromInverseImage b)
  have hfac := hfun (f1 := f) (g1 := g) (h1 := f) α.symm α
  rw [Iso.symm_self_id α] at hfac
  have href :
      RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage
            (f := f) (g := f) (Iso.refl f.L)) =
        Iso.refl (ringedInverseImage f) :=
    RingedToposMorphism.twoMorphismComparisonFunctoriality.1 f
  rw [href] at hfac
  have hfac' :
      RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage (f := f) (g := g) α.symm) ≪≫
        RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage (f := g) (g := f) α) =
        Iso.refl _ := hfac.symm
  calc
    RingedToposMorphism.inverseImageTwoMorphismComparison
        (RingedToposMorphism.geometricIsoFromInverseImage (f := f) (g := g) α.symm) =
        RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage (f := f) (g := g) α.symm) ≪≫
          Iso.refl _ := by
      rw [Iso.trans_refl]
    _ = RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage (f := f) (g := g) α.symm) ≪≫
        (RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage (f := g) (g := f) α) ≪≫
          (RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage (f := g) (g := f) α)).symm) := by
      rw [Iso.self_symm_id]
    _ = (RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage (f := f) (g := g) α.symm) ≪≫
        RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage (f := g) (g := f) α)) ≪≫
      (RingedToposMorphism.inverseImageTwoMorphismComparison
        (RingedToposMorphism.geometricIsoFromInverseImage (f := g) (g := f) α)).symm := by
      rw [Iso.trans_assoc]
    _ = Iso.refl _ ≪≫
        (RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage (f := g) (g := f) α)).symm := by
      rw [hfac']
    _ = (RingedToposMorphism.inverseImageTwoMorphismComparison
        (RingedToposMorphism.geometricIsoFromInverseImage (f := g) (g := f) α)).symm := by
      rw [Iso.refl_trans]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private def chartCellAfterMiddle
    {C C' Cm E E' Em : Type w} [SmallCategory C] [SmallCategory C']
    [SmallCategory Cm] [SmallCategory E] [SmallCategory E'] [SmallCategory Em]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {Jm : GrothendieckTopology Cm} {M : GrothendieckTopology E}
    {M' : GrothendieckTopology E'} {Mm : GrothendieckTopology Em}
    {RA : Sheaf J CommRingCat.{w}} {RB : Sheaf J' CommRingCat.{w}}
    {Bm : Sheaf Jm CommRingCat.{w}} {TA : Sheaf M CommRingCat.{w}}
    {TB : Sheaf M' CommRingCat.{w}} {Tm : Sheaf Mm CommRingCat.{w}}
    (F : RingedToposMorphism TA RA) (F' : RingedToposMorphism TB RB)
    (Fm : RingedToposMorphism Tm Bm)
    (p : RingedToposMorphism RA RB) (q : RingedToposMorphism TA TB)
    (p₁ : RingedToposMorphism RA Bm) (p₂ : RingedToposMorphism Bm RB)
    (q₁ : RingedToposMorphism TA Tm) (q₂ : RingedToposMorphism Tm TB)
    (d₁ : RingedToposMorphism.Iso (F.comp p₁) (q₁.comp Fm))
    (d₂ : RingedToposMorphism.Iso (Fm.comp p₂) (q₂.comp F'))
    (σP : RingedToposMorphism.Iso p (p₁.comp p₂))
    (σQ : RingedToposMorphism.Iso q (q₁.comp q₂)) : Prop :=
  (RingedToposMorphism.inverseImageTwoMorphismComparison σP.toGeometricIso).hom.app
      ((ringedInverseImage F.geometric).obj TA) ≫
    ((RingedToposMorphism.inverseImageCompositionComparison
        p₁.geometric p₂.geometric).hom.app
      ((ringedInverseImage F.geometric).obj TA) ≫
      (((ringedInverseImage p₂.geometric).map
          ((RingedToposMorphism.inverseImageCompositionComparison
            F.geometric p₁.geometric).inv.app TA) ≫
        ((ringedInverseImage p₂.geometric).map
            ((RingedToposMorphism.inverseImageTwoMorphismComparison
              d₁.toGeometricIso).hom.app TA) ≫
          ((ringedInverseImage p₂.geometric).map
              ((RingedToposMorphism.inverseImageCompositionComparison
                q₁.geometric Fm.geometric).hom.app TA) ≫
            ((RingedToposMorphism.inverseImageCompositionComparison
                Fm.geometric p₂.geometric).inv.app
              ((ringedInverseImage q₁.geometric).obj TA) ≫
              ((RingedToposMorphism.inverseImageCompositionComparison
                  q₁.geometric (Fm.comp p₂).geometric).inv.app TA ≫
                (RingedToposMorphism.inverseImageTwoMorphismComparison
                  (RingedToposMorphism.geometricIsoFromInverseImage
                    (f := (q₁.comp (Fm.comp p₂)).geometric)
                    (g := (q.comp F').geometric)
                    (Functor.isoWhiskerLeft q₁.geometric.L d₂.toGeometricIso.alpha ≪≫
                      (Functor.associator q₁.geometric.L q₂.geometric.L
                        F'.geometric.L).symm ≪≫
                        Functor.isoWhiskerRight σQ.toGeometricIso.alpha.symm
                          F'.geometric.L))).hom.app TA))))) ≫
        ((RingedToposMorphism.inverseImageCompositionComparison
            q.geometric F'.geometric).hom.app TA ≫
          (ringedInverseImage F'.geometric).map q.structureMap))) =
  (RingedToposMorphism.inverseImageTwoMorphismComparison σP.toGeometricIso).hom.app
      ((ringedInverseImage F.geometric).obj TA) ≫
    (RingedToposMorphism.inverseImageCompositionComparison p₁.geometric p₂.geometric).hom.app
      ((ringedInverseImage F.geometric).obj TA) ≫
    ((ringedInverseImage p₂.geometric).map
          ((RingedToposMorphism.inverseImageCompositionComparison
            F.geometric p₁.geometric).inv.app TA) ≫
        (ringedInverseImage p₂.geometric).map
            ((RingedToposMorphism.inverseImageTwoMorphismComparison
              d₁.toGeometricIso).hom.app TA) ≫
          (ringedInverseImage p₂.geometric).map
              ((RingedToposMorphism.inverseImageCompositionComparison
                q₁.geometric Fm.geometric).hom.app TA) ≫
            (ringedInverseImage p₂.geometric).map
              ((ringedInverseImage Fm.geometric).map q₁.structureMap)) ≫
      (RingedToposMorphism.inverseImageCompositionComparison
          Fm.geometric p₂.geometric).inv.app Tm ≫
        (RingedToposMorphism.inverseImageTwoMorphismComparison
            d₂.toGeometricIso).hom.app Tm ≫
          (RingedToposMorphism.inverseImageCompositionComparison
              q₂.geometric F'.geometric).hom.app Tm ≫
            (ringedInverseImage F'.geometric).map q₂.structureMap

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The ring comparison of a pasted chart cell is the composite of the constituent
ring comparisons, transported by the inverse-image comparisons on the source. -/
private theorem chartCellBaseRingMap_toMiddle
    {C C' Cm E E' Em : Type w} [SmallCategory C] [SmallCategory C']
    [SmallCategory Cm] [SmallCategory E] [SmallCategory E'] [SmallCategory Em]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {Jm : GrothendieckTopology Cm} {M : GrothendieckTopology E}
    {M' : GrothendieckTopology E'} {Mm : GrothendieckTopology Em}
    {RA : Sheaf J CommRingCat.{w}} {RB : Sheaf J' CommRingCat.{w}}
    {Bm : Sheaf Jm CommRingCat.{w}} {TA : Sheaf M CommRingCat.{w}}
    {TB : Sheaf M' CommRingCat.{w}} {Tm : Sheaf Mm CommRingCat.{w}}
    {F : RingedToposMorphism TA RA} {F' : RingedToposMorphism TB RB}
    {Fm : RingedToposMorphism Tm Bm}
    {p : RingedToposMorphism RA RB} {q : RingedToposMorphism TA TB}
    {p₁ : RingedToposMorphism RA Bm} {p₂ : RingedToposMorphism Bm RB}
    {q₁ : RingedToposMorphism TA Tm} {q₂ : RingedToposMorphism Tm TB}
    {δ : RingedToposMorphism.Iso (F.comp p) (q.comp F')}
    {d₁ : RingedToposMorphism.Iso (F.comp p₁) (q₁.comp Fm)}
    {d₂ : RingedToposMorphism.Iso (Fm.comp p₂) (q₂.comp F')}
    {σP : RingedToposMorphism.Iso p (p₁.comp p₂)}
    {σQ : RingedToposMorphism.Iso q (q₁.comp q₂)}
    (hcell : RingedToposChartCellPastes δ d₁ d₂ σP σQ)
    (hclose : chartCellAfterMiddle F F' Fm p q p₁ p₂ q₁ q₂ d₁ d₂ σP σQ) :
    (RingedToposMorphism.squareBaseRingMap F F' q p δ).1 =
      (RingedToposMorphism.inverseImageTwoMorphismComparison σP.toGeometricIso).hom.app
          ((ringedInverseImage F.geometric).obj TA) ≫
        (RingedToposMorphism.inverseImageCompositionComparison p₁.geometric p₂.geometric).hom.app
          ((ringedInverseImage F.geometric).obj TA) ≫
        (ringedInverseImage p₂.geometric).map
          (RingedToposMorphism.squareBaseRingMap F Fm q₁ p₁ d₁).1 ≫
        (RingedToposMorphism.squareBaseRingMap Fm F' q₂ p₂ d₂).1 := by
    rw [RingedToposMorphism.squareBaseRingMap_val F F' q p δ]
    rw [RingedToposMorphism.squareBaseRingMap_val F Fm q₁ p₁ d₁]
    rw [RingedToposMorphism.squareBaseRingMap_val Fm F' q₂ p₂ d₂]
    simp only [Functor.map_comp]
    have hδiso :
        δ.toGeometricIso =
          RingedToposMorphism.geometricIsoFromInverseImage δ.toGeometricIso.alpha := by
      cases δ.toGeometricIso with
      | mk a b hu hc =>
        have hb : b =
            conjugateIsoEquiv (F.comp p).geometric.adj (q.comp F').geometric.adj a.symm :=
          geometricIso_beta_eq_conjugate (GeometricMorphism.Iso.mk a b hu hc)
        subst hb
        rfl
    have hfun {X Y : Type w} [Category.{w} X] [Category.{w} Y]
        {JX : GrothendieckTopology X} {JY : GrothendieckTopology Y}
        {f g h : GeometricMorphism JX JY} (a : f.L ≅ g.L) (b : g.L ≅ h.L) :
        RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage (a ≪≫ b)) =
          RingedToposMorphism.inverseImageTwoMorphismComparison
              (RingedToposMorphism.geometricIsoFromInverseImage a) ≪≫
            RingedToposMorphism.inverseImageTwoMorphismComparison
              (RingedToposMorphism.geometricIsoFromInverseImage b) :=
      RingedToposMorphism.twoMorphismComparisonFunctoriality.2 f g h
        (RingedToposMorphism.geometricIsoFromInverseImage a)
        (RingedToposMorphism.geometricIsoFromInverseImage b)
    have hα := (ringedToposChartCellPastes_iff δ d₁ d₂ σP σQ).mp hcell
    rw [hδiso, hα]
    let tail :
        (F.comp (p₁.comp p₂)).geometric.L ≅ (q.comp F').geometric.L :=
      (Functor.associator F.geometric.L p₁.geometric.L p₂.geometric.L).symm ≪≫
        Functor.isoWhiskerRight d₁.toGeometricIso.alpha p₂.geometric.L ≪≫
          Functor.associator q₁.geometric.L Fm.geometric.L p₂.geometric.L ≪≫
            Functor.isoWhiskerLeft q₁.geometric.L d₂.toGeometricIso.alpha ≪≫
              (Functor.associator q₁.geometric.L q₂.geometric.L F'.geometric.L).symm ≪≫
                Functor.isoWhiskerRight σQ.toGeometricIso.alpha.symm F'.geometric.L
    have hsplit :=
      hfun (f := (F.comp p).geometric) (g := (F.comp (p₁.comp p₂)).geometric)
        (h := (q.comp F').geometric)
        (Functor.isoWhiskerLeft F.geometric.L σP.toGeometricIso.alpha) tail
    rw [hsplit]
    simp only [Iso.trans_hom, NatTrans.comp_app]
    have hwP :
        (RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage
              (f := (F.comp p).geometric) (g := (F.comp (p₁.comp p₂)).geometric)
              (Functor.isoWhiskerLeft F.geometric.L σP.toGeometricIso.alpha))).hom.app TA ≫
          (RingedToposMorphism.inverseImageCompositionComparison
            F.geometric (p₁.comp p₂).geometric).hom.app TA =
        (RingedToposMorphism.inverseImageCompositionComparison
            F.geometric p.geometric).hom.app TA ≫
          (RingedToposMorphism.inverseImageTwoMorphismComparison σP.toGeometricIso).hom.app
            ((ringedInverseImage F.geometric).obj TA) :=
      RingedToposMorphism.inverseImageCompositionComparison_whiskerLeft
        (f := F.geometric) (g := p.geometric) (g' := (p₁.comp p₂).geometric)
        σP.toGeometricIso TA
    have slidePast {X : Type (w + 1)} [Category.{w} X] {A B B' C0 D E : X}
        {i : A ⟶ B} {hp : B ⟶ A} {ks : A ⟶ B'} {ch : C0 ⟶ B'} {ci : B' ⟶ C0}
        {m : B ⟶ C0} {k : C0 ⟶ D} {r : D ⟶ E}
        (hw : m ≫ ch = hp ≫ ks) (hcomp : ch ≫ ci = 𝟙 C0) (houter : i ≫ hp = 𝟙 A) :
        i ≫ ((m ≫ k) ≫ r) = ks ≫ (ci ≫ (k ≫ r)) := by
      have h1 : m ≫ k = (m ≫ ch) ≫ (ci ≫ k) := by
        conv_lhs =>
          rw [← Category.id_comp (f := k)]
          rw [← hcomp]
          rw [← Category.assoc m (ch ≫ ci) k]
          rw [← Category.assoc m ch ci]
          rw [Category.assoc (m ≫ ch) ci k]
      rw [h1, hw]
      conv_lhs =>
        rw [Category.assoc hp ks (ci ≫ k)]
        rw [Category.assoc hp (ks ≫ (ci ≫ k)) r]
        rw [← Category.assoc i hp ((ks ≫ (ci ≫ k)) ≫ r)]
        rw [houter]
        rw [Category.id_comp (f := (ks ≫ (ci ≫ k)) ≫ r)]
        rw [Category.assoc ks (ci ≫ k) r]
        rw [Category.assoc ci k r]
    set m1 :=
      (RingedToposMorphism.inverseImageTwoMorphismComparison
        (RingedToposMorphism.geometricIsoFromInverseImage
          (f := (F.comp p).geometric) (g := (F.comp (p₁.comp p₂)).geometric)
          (Functor.isoWhiskerLeft F.geometric.L σP.toGeometricIso.alpha))).hom.app TA
      with hm1
    set kt :=
      (RingedToposMorphism.inverseImageTwoMorphismComparison
        (RingedToposMorphism.geometricIsoFromInverseImage tail)).hom.app TA
      with hkt
    set rest :=
      (RingedToposMorphism.inverseImageCompositionComparison
          q.geometric F'.geometric).hom.app TA ≫
        (ringedInverseImage F'.geometric).map q.structureMap
      with hrestEq
    have hwP' :
        m1 ≫ (RingedToposMorphism.inverseImageCompositionComparison
          F.geometric (p₁.comp p₂).geometric).hom.app TA =
        (RingedToposMorphism.inverseImageCompositionComparison
            F.geometric p.geometric).hom.app TA ≫
          (RingedToposMorphism.inverseImageTwoMorphismComparison
            σP.toGeometricIso).hom.app
            ((ringedInverseImage F.geometric).obj TA) := by
      rw [hm1]
      exact hwP
    have hslide :
        (RingedToposMorphism.inverseImageCompositionComparison
            F.geometric p.geometric).inv.app TA ≫
          ((m1 ≫ kt) ≫ rest) =
        (RingedToposMorphism.inverseImageTwoMorphismComparison
            σP.toGeometricIso).hom.app
            ((ringedInverseImage F.geometric).obj TA) ≫
          ((RingedToposMorphism.inverseImageCompositionComparison
              F.geometric (p₁.comp p₂).geometric).inv.app TA ≫
            (kt ≫ rest)) :=
      slidePast (k := kt) (r := rest) hwP'
        (Iso.hom_inv_id_app
          (RingedToposMorphism.inverseImageCompositionComparison
            F.geometric (p₁.comp p₂).geometric) TA)
        (Iso.inv_hom_id_app
          (RingedToposMorphism.inverseImageCompositionComparison
            F.geometric p.geometric) TA)
    refine Eq.trans hslide ?_
    have hassoc :=
      CategoryTheory.Sheaf.RingedToposMorphism.inverseImageCompositionComparison_associator
        F p₁ p₂
    rw [hkt]
    let tail3 :
        ((F.comp p₁).comp p₂).geometric.L ≅ (q.comp F').geometric.L :=
      Functor.isoWhiskerRight d₁.toGeometricIso.alpha p₂.geometric.L ≪≫
        Functor.associator q₁.geometric.L Fm.geometric.L p₂.geometric.L ≪≫
          Functor.isoWhiskerLeft q₁.geometric.L d₂.toGeometricIso.alpha ≪≫
            (Functor.associator q₁.geometric.L q₂.geometric.L F'.geometric.L).symm ≪≫
              Functor.isoWhiskerRight σQ.toGeometricIso.alpha.symm F'.geometric.L
    have hsplit2 :=
      hfun (f := (F.comp (p₁.comp p₂)).geometric)
        (g := ((F.comp p₁).comp p₂).geometric)
        (h := (q.comp F').geometric)
        (Functor.associator F.geometric.L p₁.geometric.L p₂.geometric.L).symm tail3
    rw [hsplit2]
    simp only [Iso.trans_hom, NatTrans.comp_app]
    have hkSymm :
        RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage
            (f := (F.comp (p₁.comp p₂)).geometric)
            (g := ((F.comp p₁).comp p₂).geometric)
            (Functor.associator F.geometric.L p₁.geometric.L p₂.geometric.L).symm) =
        (RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage
            (f := ((F.comp p₁).comp p₂).geometric)
            (g := (F.comp (p₁.comp p₂)).geometric)
            (Functor.associator F.geometric.L p₁.geometric.L p₂.geometric.L))).symm := by
      let αiso := Functor.associator F.geometric.L p₁.geometric.L p₂.geometric.L
      have hfac :=
        hfun (f := (F.comp (p₁.comp p₂)).geometric)
          (g := ((F.comp p₁).comp p₂).geometric)
          (h := (F.comp (p₁.comp p₂)).geometric)
          αiso.symm αiso
      rw [Iso.symm_self_id αiso] at hfac
      have href :
          RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage
              (f := (F.comp (p₁.comp p₂)).geometric)
              (g := (F.comp (p₁.comp p₂)).geometric)
              (Iso.refl (F.geometric.L ⋙ p₁.geometric.L ⋙ p₂.geometric.L))) =
          Iso.refl (ringedInverseImage (F.comp (p₁.comp p₂)).geometric) := by
        exact RingedToposMorphism.twoMorphismComparisonFunctoriality.1
          (F.comp (p₁.comp p₂)).geometric
      rw [href] at hfac
      have hfac' :
          RingedToposMorphism.inverseImageTwoMorphismComparison
              (RingedToposMorphism.geometricIsoFromInverseImage
                (f := (F.comp (p₁.comp p₂)).geometric)
                (g := ((F.comp p₁).comp p₂).geometric) αiso.symm) ≪≫
            RingedToposMorphism.inverseImageTwoMorphismComparison
              (RingedToposMorphism.geometricIsoFromInverseImage
                (f := ((F.comp p₁).comp p₂).geometric)
                (g := (F.comp (p₁.comp p₂)).geometric) αiso) =
          Iso.refl _ := hfac.symm
      calc
        RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage
              (f := (F.comp (p₁.comp p₂)).geometric)
              (g := ((F.comp p₁).comp p₂).geometric) αiso.symm) =
            RingedToposMorphism.inverseImageTwoMorphismComparison
              (RingedToposMorphism.geometricIsoFromInverseImage
                (f := (F.comp (p₁.comp p₂)).geometric)
                (g := ((F.comp p₁).comp p₂).geometric) αiso.symm) ≪≫
              Iso.refl _ := by
          rw [Iso.trans_refl]
        _ = RingedToposMorphism.inverseImageTwoMorphismComparison
              (RingedToposMorphism.geometricIsoFromInverseImage
                (f := (F.comp (p₁.comp p₂)).geometric)
                (g := ((F.comp p₁).comp p₂).geometric) αiso.symm) ≪≫
            (RingedToposMorphism.inverseImageTwoMorphismComparison
              (RingedToposMorphism.geometricIsoFromInverseImage
                (f := ((F.comp p₁).comp p₂).geometric)
                (g := (F.comp (p₁.comp p₂)).geometric) αiso) ≪≫
              (RingedToposMorphism.inverseImageTwoMorphismComparison
                (RingedToposMorphism.geometricIsoFromInverseImage
                  (f := ((F.comp p₁).comp p₂).geometric)
                  (g := (F.comp (p₁.comp p₂)).geometric) αiso)).symm) := by
          rw [Iso.self_symm_id]
        _ = (RingedToposMorphism.inverseImageTwoMorphismComparison
              (RingedToposMorphism.geometricIsoFromInverseImage
                (f := (F.comp (p₁.comp p₂)).geometric)
                (g := ((F.comp p₁).comp p₂).geometric) αiso.symm) ≪≫
            RingedToposMorphism.inverseImageTwoMorphismComparison
              (RingedToposMorphism.geometricIsoFromInverseImage
                (f := ((F.comp p₁).comp p₂).geometric)
                (g := (F.comp (p₁.comp p₂)).geometric) αiso)) ≪≫
          (RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage
              (f := ((F.comp p₁).comp p₂).geometric)
              (g := (F.comp (p₁.comp p₂)).geometric) αiso)).symm := by
          rw [Iso.trans_assoc]
        _ = Iso.refl _ ≪≫
            (RingedToposMorphism.inverseImageTwoMorphismComparison
              (RingedToposMorphism.geometricIsoFromInverseImage
                (f := ((F.comp p₁).comp p₂).geometric)
                (g := (F.comp (p₁.comp p₂)).geometric) αiso)).symm := by
          rw [hfac']
        _ = (RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage
              (f := ((F.comp p₁).comp p₂).geometric)
              (g := (F.comp (p₁.comp p₂)).geometric) αiso)).symm := by
          rw [Iso.refl_trans]
    rw [hkSymm]
    simp only [Iso.symm_hom]
    have hassocUse :
        (RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage
            (f := ((F.comp p₁).comp p₂).geometric)
            (g := (F.comp (p₁.comp p₂)).geometric)
            (Functor.associator F.geometric.L p₁.geometric.L p₂.geometric.L))).hom.app TA ≫
          ((RingedToposMorphism.inverseImageCompositionComparison
              F.geometric (p₁.comp p₂).geometric).hom.app TA ≫
            (RingedToposMorphism.inverseImageCompositionComparison
              p₁.geometric p₂.geometric).hom.app
              ((ringedInverseImage F.geometric).obj TA)) =
        (RingedToposMorphism.inverseImageCompositionComparison
            (F.comp p₁).geometric p₂.geometric).hom.app TA ≫
          (ringedInverseImage p₂.geometric).map
            ((RingedToposMorphism.inverseImageCompositionComparison
              F.geometric p₁.geometric).hom.app TA) := by
      exact hassoc
    have hslide2 :=
      chartCellCancelAssoc
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
            σP.toGeometricIso).hom.app
          ((ringedInverseImage F.geometric).obj TA))
        ((RingedToposMorphism.inverseImageCompositionComparison
            F.geometric (p₁.comp p₂).geometric).inv.app TA)
        ((RingedToposMorphism.inverseImageCompositionComparison
            F.geometric (p₁.comp p₂).geometric).hom.app TA)
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage
            (f := ((F.comp p₁).comp p₂).geometric)
            (g := (F.comp (p₁.comp p₂)).geometric)
            (Functor.associator F.geometric.L p₁.geometric.L p₂.geometric.L))).inv.app TA)
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage
            (f := ((F.comp p₁).comp p₂).geometric)
            (g := (F.comp (p₁.comp p₂)).geometric)
            (Functor.associator F.geometric.L p₁.geometric.L p₂.geometric.L))).hom.app TA)
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage tail3)).hom.app TA)
        rest
        ((RingedToposMorphism.inverseImageCompositionComparison
            p₁.geometric p₂.geometric).hom.app
          ((ringedInverseImage F.geometric).obj TA))
        ((RingedToposMorphism.inverseImageCompositionComparison
            (F.comp p₁).geometric p₂.geometric).hom.app TA)
        ((RingedToposMorphism.inverseImageCompositionComparison
            (F.comp p₁).geometric p₂.geometric).inv.app TA)
        ((ringedInverseImage p₂.geometric).map
          ((RingedToposMorphism.inverseImageCompositionComparison
            F.geometric p₁.geometric).hom.app TA))
        ((ringedInverseImage p₂.geometric).map
          ((RingedToposMorphism.inverseImageCompositionComparison
            F.geometric p₁.geometric).inv.app TA))
        hassocUse
        (Iso.inv_hom_id_app
          (RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage
              (f := ((F.comp p₁).comp p₂).geometric)
              (g := (F.comp (p₁.comp p₂)).geometric)
              (Functor.associator F.geometric.L p₁.geometric.L p₂.geometric.L))) TA)
        (Iso.inv_hom_id_app
          (RingedToposMorphism.inverseImageCompositionComparison
            F.geometric (p₁.comp p₂).geometric) TA)
        (Iso.hom_inv_id_app
          (RingedToposMorphism.inverseImageCompositionComparison
            (F.comp p₁).geometric p₂.geometric) TA)
        (Iso.hom_inv_id
          ((ringedInverseImage p₂.geometric).mapIso
            ((RingedToposMorphism.inverseImageCompositionComparison
              F.geometric p₁.geometric).app TA)))
    refine Eq.trans hslide2 ?_
    let tail4 :
        ((q₁.comp Fm).comp p₂).geometric.L ≅ (q.comp F').geometric.L :=
      Functor.associator q₁.geometric.L Fm.geometric.L p₂.geometric.L ≪≫
        Functor.isoWhiskerLeft q₁.geometric.L d₂.toGeometricIso.alpha ≪≫
          (Functor.associator q₁.geometric.L q₂.geometric.L F'.geometric.L).symm ≪≫
            Functor.isoWhiskerRight σQ.toGeometricIso.alpha.symm F'.geometric.L
    have hsplit3 :=
      hfun (f := ((F.comp p₁).comp p₂).geometric)
        (g := ((q₁.comp Fm).comp p₂).geometric)
        (h := (q.comp F').geometric)
        (Functor.isoWhiskerRight d₁.toGeometricIso.alpha p₂.geometric.L) tail4
    rw [hsplit3]
    simp only [Iso.trans_hom, NatTrans.comp_app]
    have hwD :
        (RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage
              (f := ((F.comp p₁).comp p₂).geometric)
              (g := ((q₁.comp Fm).comp p₂).geometric)
              (Functor.isoWhiskerRight d₁.toGeometricIso.alpha
                p₂.geometric.L))).hom.app TA ≫
          (RingedToposMorphism.inverseImageCompositionComparison
            (q₁.comp Fm).geometric p₂.geometric).hom.app TA =
        (RingedToposMorphism.inverseImageCompositionComparison
            (F.comp p₁).geometric p₂.geometric).hom.app TA ≫
          (ringedInverseImage p₂.geometric).map
            ((RingedToposMorphism.inverseImageTwoMorphismComparison
              d₁.toGeometricIso).hom.app TA) :=
      RingedToposMorphism.inverseImageCompositionComparison_whiskerRight
        (f := (F.comp p₁).geometric) (f' := (q₁.comp Fm).geometric)
        (g := p₂.geometric) d₁.toGeometricIso TA
    have hslide3 :=
      chartCellSlideWhisker
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
            σP.toGeometricIso).hom.app
          ((ringedInverseImage F.geometric).obj TA))
        ((RingedToposMorphism.inverseImageCompositionComparison
            p₁.geometric p₂.geometric).hom.app
          ((ringedInverseImage F.geometric).obj TA))
        ((ringedInverseImage p₂.geometric).map
          ((RingedToposMorphism.inverseImageCompositionComparison
            F.geometric p₁.geometric).inv.app TA))
        ((RingedToposMorphism.inverseImageCompositionComparison
            (F.comp p₁).geometric p₂.geometric).inv.app TA)
        ((RingedToposMorphism.inverseImageCompositionComparison
            (F.comp p₁).geometric p₂.geometric).hom.app TA)
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage
              (f := ((F.comp p₁).comp p₂).geometric)
              (g := ((q₁.comp Fm).comp p₂).geometric)
              (Functor.isoWhiskerRight d₁.toGeometricIso.alpha
                p₂.geometric.L))).hom.app TA)
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage tail4)).hom.app TA)
        rest
        ((RingedToposMorphism.inverseImageCompositionComparison
            (q₁.comp Fm).geometric p₂.geometric).hom.app TA)
        ((RingedToposMorphism.inverseImageCompositionComparison
            (q₁.comp Fm).geometric p₂.geometric).inv.app TA)
        ((ringedInverseImage p₂.geometric).map
          ((RingedToposMorphism.inverseImageTwoMorphismComparison
            d₁.toGeometricIso).hom.app TA))
        hwD
        (Iso.inv_hom_id_app
          (RingedToposMorphism.inverseImageCompositionComparison
            (F.comp p₁).geometric p₂.geometric) TA)
        (Iso.hom_inv_id_app
          (RingedToposMorphism.inverseImageCompositionComparison
            (q₁.comp Fm).geometric p₂.geometric) TA)
    refine Eq.trans hslide3 ?_
    let tail5 :
        (q₁.comp (Fm.comp p₂)).geometric.L ≅ (q.comp F').geometric.L :=
      Functor.isoWhiskerLeft q₁.geometric.L d₂.toGeometricIso.alpha ≪≫
        (Functor.associator q₁.geometric.L q₂.geometric.L F'.geometric.L).symm ≪≫
          Functor.isoWhiskerRight σQ.toGeometricIso.alpha.symm F'.geometric.L
    have hsplit4 :=
      hfun (f := ((q₁.comp Fm).comp p₂).geometric)
        (g := (q₁.comp (Fm.comp p₂)).geometric)
        (h := (q.comp F').geometric)
        (Functor.associator q₁.geometric.L Fm.geometric.L p₂.geometric.L) tail5
    rw [hsplit4]
    simp only [Iso.trans_hom, NatTrans.comp_app]
    have hassoc2Use :=
      CategoryTheory.Sheaf.RingedToposMorphism.chartCellMiddleAssoc q₁ Fm p₂
    have hslide4 :=
      chartCellSlideForward
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
            σP.toGeometricIso).hom.app
          ((ringedInverseImage F.geometric).obj TA))
        ((RingedToposMorphism.inverseImageCompositionComparison
            p₁.geometric p₂.geometric).hom.app
          ((ringedInverseImage F.geometric).obj TA))
        ((ringedInverseImage p₂.geometric).map
          ((RingedToposMorphism.inverseImageCompositionComparison
            F.geometric p₁.geometric).inv.app TA))
        ((ringedInverseImage p₂.geometric).map
          ((RingedToposMorphism.inverseImageTwoMorphismComparison
            d₁.toGeometricIso).hom.app TA))
        ((RingedToposMorphism.inverseImageCompositionComparison
            (q₁.comp Fm).geometric p₂.geometric).inv.app TA)
        ((RingedToposMorphism.inverseImageCompositionComparison
            (q₁.comp Fm).geometric p₂.geometric).hom.app TA)
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage
              (f := ((q₁.comp Fm).comp p₂).geometric)
              (g := (q₁.comp (Fm.comp p₂)).geometric)
              (Functor.associator q₁.geometric.L Fm.geometric.L
                p₂.geometric.L))).hom.app TA)
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage tail5)).hom.app TA)
        rest
        ((RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric (Fm.comp p₂).geometric).hom.app TA)
        ((RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric (Fm.comp p₂).geometric).inv.app TA)
        ((RingedToposMorphism.inverseImageCompositionComparison
            Fm.geometric p₂.geometric).hom.app
          ((ringedInverseImage q₁.geometric).obj TA))
        ((RingedToposMorphism.inverseImageCompositionComparison
            Fm.geometric p₂.geometric).inv.app
          ((ringedInverseImage q₁.geometric).obj TA))
        ((ringedInverseImage p₂.geometric).map
          ((RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric Fm.geometric).hom.app TA))
        hassoc2Use
        (Iso.inv_hom_id_app
          (RingedToposMorphism.inverseImageCompositionComparison
            (q₁.comp Fm).geometric p₂.geometric) TA)
        (Iso.hom_inv_id_app
          (RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric (Fm.comp p₂).geometric) TA)
        (Iso.hom_inv_id_app
          (RingedToposMorphism.inverseImageCompositionComparison
            Fm.geometric p₂.geometric)
          ((ringedInverseImage q₁.geometric).obj TA))
    refine Eq.trans hslide4 ?_
    exact hclose

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Slide σQ's structure map through the second chart cell by naturality. -/
private theorem chartCellStageTwo
    {C C' Cm E E' Em : Type w} [SmallCategory C] [SmallCategory C']
    [SmallCategory Cm] [SmallCategory E] [SmallCategory E'] [SmallCategory Em]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {Jm : GrothendieckTopology Cm} {M : GrothendieckTopology E}
    {M' : GrothendieckTopology E'} {Mm : GrothendieckTopology Em}
    {RA : Sheaf J CommRingCat.{w}} {RB : Sheaf J' CommRingCat.{w}}
    {Bm : Sheaf Jm CommRingCat.{w}} {TA : Sheaf M CommRingCat.{w}}
    {TB : Sheaf M' CommRingCat.{w}} {Tm : Sheaf Mm CommRingCat.{w}}
    {F : RingedToposMorphism TA RA} {F' : RingedToposMorphism TB RB}
    {Fm : RingedToposMorphism Tm Bm}
    {p : RingedToposMorphism RA RB}
    {p₁ : RingedToposMorphism RA Bm} {p₂ : RingedToposMorphism Bm RB}
    {q : RingedToposMorphism TA TB}
    {q₁ : RingedToposMorphism TA Tm} {q₂ : RingedToposMorphism Tm TB}
    {d₁ : RingedToposMorphism.Iso (F.comp p₁) (q₁.comp Fm)}
    {d₂ : RingedToposMorphism.Iso (Fm.comp p₂) (q₂.comp F')}
    {σP : RingedToposMorphism.Iso p (p₁.comp p₂)}
    {σQ : RingedToposMorphism.Iso q (q₁.comp q₂)} :
    (RingedToposMorphism.inverseImageTwoMorphismComparison σP.toGeometricIso).hom.app
        ((ringedInverseImage F.geometric).obj TA) ≫
      ((RingedToposMorphism.inverseImageCompositionComparison
          p₁.geometric p₂.geometric).hom.app
        ((ringedInverseImage F.geometric).obj TA) ≫
        ((ringedInverseImage p₂.geometric).map
            ((RingedToposMorphism.inverseImageCompositionComparison
              F.geometric p₁.geometric).inv.app TA) ≫
          ((ringedInverseImage p₂.geometric).map
              ((RingedToposMorphism.inverseImageTwoMorphismComparison
                d₁.toGeometricIso).hom.app TA) ≫
            ((ringedInverseImage p₂.geometric).map
                ((RingedToposMorphism.inverseImageCompositionComparison
                  q₁.geometric Fm.geometric).hom.app TA) ≫
              ((RingedToposMorphism.inverseImageCompositionComparison
                  Fm.geometric p₂.geometric).inv.app
                ((ringedInverseImage q₁.geometric).obj TA) ≫
                ((RingedToposMorphism.inverseImageTwoMorphismComparison
                    d₂.toGeometricIso).hom.app
                  ((ringedInverseImage q₁.geometric).obj TA) ≫
                  ((RingedToposMorphism.inverseImageCompositionComparison
                      q₂.geometric F'.geometric).hom.app
                    ((ringedInverseImage q₁.geometric).obj TA) ≫
                    ((ringedInverseImage F'.geometric).map
                        ((RingedToposMorphism.inverseImageCompositionComparison
                          q₁.geometric q₂.geometric).inv.app TA) ≫
                      ((ringedInverseImage F'.geometric).map
                          ((RingedToposMorphism.inverseImageTwoMorphismComparison
                            (RingedToposMorphism.geometricIsoFromInverseImage
                              σQ.toGeometricIso.alpha.symm)).hom.app TA) ≫
                        (ringedInverseImage F'.geometric).map q.structureMap))))))))) =
    (RingedToposMorphism.inverseImageTwoMorphismComparison σP.toGeometricIso).hom.app
        ((ringedInverseImage F.geometric).obj TA) ≫
      (RingedToposMorphism.inverseImageCompositionComparison
          p₁.geometric p₂.geometric).hom.app
        ((ringedInverseImage F.geometric).obj TA) ≫
      ((ringedInverseImage p₂.geometric).map
            ((RingedToposMorphism.inverseImageCompositionComparison
              F.geometric p₁.geometric).inv.app TA) ≫
          (ringedInverseImage p₂.geometric).map
              ((RingedToposMorphism.inverseImageTwoMorphismComparison
                d₁.toGeometricIso).hom.app TA) ≫
            (ringedInverseImage p₂.geometric).map
                ((RingedToposMorphism.inverseImageCompositionComparison
                  q₁.geometric Fm.geometric).hom.app TA) ≫
              (ringedInverseImage p₂.geometric).map
                ((ringedInverseImage Fm.geometric).map q₁.structureMap)) ≫
        (RingedToposMorphism.inverseImageCompositionComparison
            Fm.geometric p₂.geometric).inv.app Tm ≫
          (RingedToposMorphism.inverseImageTwoMorphismComparison
              d₂.toGeometricIso).hom.app Tm ≫
            (RingedToposMorphism.inverseImageCompositionComparison
                q₂.geometric F'.geometric).hom.app Tm ≫
              (ringedInverseImage F'.geometric).map q₂.structureMap := by
  have hcompat :
      (RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage
            σQ.toGeometricIso.alpha.symm)).hom.app TA ≫
        q.structureMap =
      (q₁.comp q₂).structureMap := by
    have h := (ringedToposIsoSymm σQ).structureMap_compat
    rw [ringedToposIsoSymm_toGeometricIso] at h
    exact h
  have hcomp :
      (q₁.comp q₂).structureMap =
        (RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric q₂.geometric).hom.app TA ≫
          ((ringedInverseImage q₂.geometric).map q₁.structureMap ≫
            q₂.structureMap) :=
    RingedToposMorphism.comp_structureMap q₁ q₂
  have harg :
      (RingedToposMorphism.inverseImageCompositionComparison
          q₁.geometric q₂.geometric).inv.app TA ≫
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage
              σQ.toGeometricIso.alpha.symm)).hom.app TA ≫
          q.structureMap) =
      (ringedInverseImage q₂.geometric).map q₁.structureMap ≫
        q₂.structureMap := by
    rw [hcompat]
    rw [hcomp]
    rw [← Category.assoc
      ((RingedToposMorphism.inverseImageCompositionComparison
          q₁.geometric q₂.geometric).inv.app TA)
      ((RingedToposMorphism.inverseImageCompositionComparison
          q₁.geometric q₂.geometric).hom.app TA)
      ((ringedInverseImage q₂.geometric).map q₁.structureMap ≫ q₂.structureMap)]
    rw [Iso.inv_hom_id_app
      (RingedToposMorphism.inverseImageCompositionComparison
        q₁.geometric q₂.geometric) TA]
    rw [Category.id_comp]
  have hnatHom :
      (RingedToposMorphism.inverseImageCompositionComparison
          q₂.geometric F'.geometric).hom.app
        ((ringedInverseImage q₁.geometric).obj TA) ≫
      (ringedInverseImage F'.geometric).map
        ((ringedInverseImage q₂.geometric).map q₁.structureMap) =
      (ringedInverseImage (q₂.comp F').geometric).map q₁.structureMap ≫
        (RingedToposMorphism.inverseImageCompositionComparison
            q₂.geometric F'.geometric).hom.app Tm := by
    have h :=
      (RingedToposMorphism.inverseImageCompositionComparison
          q₂.geometric F'.geometric).hom.naturality q₁.structureMap
    simp only [Functor.comp_map] at h
    exact h.symm
  have hnatK :
      (RingedToposMorphism.inverseImageTwoMorphismComparison
          d₂.toGeometricIso).hom.app
        ((ringedInverseImage q₁.geometric).obj TA) ≫
      (ringedInverseImage (q₂.comp F').geometric).map q₁.structureMap =
      (ringedInverseImage (Fm.comp p₂).geometric).map q₁.structureMap ≫
        (RingedToposMorphism.inverseImageTwoMorphismComparison
            d₂.toGeometricIso).hom.app Tm := by
    exact (RingedToposMorphism.inverseImageTwoMorphismComparison
        d₂.toGeometricIso).hom.naturality q₁.structureMap |>.symm
  have hnatInv :
      (RingedToposMorphism.inverseImageCompositionComparison
          Fm.geometric p₂.geometric).inv.app
        ((ringedInverseImage q₁.geometric).obj TA) ≫
      (ringedInverseImage (Fm.comp p₂).geometric).map q₁.structureMap =
      (ringedInverseImage p₂.geometric).map
          ((ringedInverseImage Fm.geometric).map q₁.structureMap) ≫
        (RingedToposMorphism.inverseImageCompositionComparison
            Fm.geometric p₂.geometric).inv.app Tm := by
    have h :=
      (RingedToposMorphism.inverseImageCompositionComparison
          Fm.geometric p₂.geometric).inv.naturality q₁.structureMap
    simp only [Functor.comp_map] at h
    exact h.symm
  have htail :
      (RingedToposMorphism.inverseImageCompositionComparison
          Fm.geometric p₂.geometric).inv.app
        ((ringedInverseImage q₁.geometric).obj TA) ≫
      ((RingedToposMorphism.inverseImageTwoMorphismComparison
          d₂.toGeometricIso).hom.app
        ((ringedInverseImage q₁.geometric).obj TA) ≫
        ((RingedToposMorphism.inverseImageCompositionComparison
            q₂.geometric F'.geometric).hom.app
          ((ringedInverseImage q₁.geometric).obj TA) ≫
          ((ringedInverseImage F'.geometric).map
              ((RingedToposMorphism.inverseImageCompositionComparison
                q₁.geometric q₂.geometric).inv.app TA) ≫
            ((ringedInverseImage F'.geometric).map
                ((RingedToposMorphism.inverseImageTwoMorphismComparison
                  (RingedToposMorphism.geometricIsoFromInverseImage
                    σQ.toGeometricIso.alpha.symm)).hom.app TA) ≫
              (ringedInverseImage F'.geometric).map q.structureMap)))) =
      (ringedInverseImage p₂.geometric).map
          ((ringedInverseImage Fm.geometric).map q₁.structureMap) ≫
        ((RingedToposMorphism.inverseImageCompositionComparison
            Fm.geometric p₂.geometric).inv.app Tm ≫
          ((RingedToposMorphism.inverseImageTwoMorphismComparison
              d₂.toGeometricIso).hom.app Tm ≫
            ((RingedToposMorphism.inverseImageCompositionComparison
                q₂.geometric F'.geometric).hom.app Tm ≫
              (ringedInverseImage F'.geometric).map q₂.structureMap))) := by
    simp only [← Functor.map_comp]
    rw [harg]
    rw [Functor.map_comp]
    rw [← Category.assoc
      ((RingedToposMorphism.inverseImageCompositionComparison
          q₂.geometric F'.geometric).hom.app
        ((ringedInverseImage q₁.geometric).obj TA))
      ((ringedInverseImage F'.geometric).map
        ((ringedInverseImage q₂.geometric).map q₁.structureMap))
      ((ringedInverseImage F'.geometric).map q₂.structureMap)]
    rw [hnatHom]
    rw [Category.assoc
      ((ringedInverseImage (q₂.comp F').geometric).map q₁.structureMap)
      ((RingedToposMorphism.inverseImageCompositionComparison
          q₂.geometric F'.geometric).hom.app Tm)
      ((ringedInverseImage F'.geometric).map q₂.structureMap)]
    rw [← Category.assoc
      ((RingedToposMorphism.inverseImageTwoMorphismComparison
          d₂.toGeometricIso).hom.app
        ((ringedInverseImage q₁.geometric).obj TA))
      ((ringedInverseImage (q₂.comp F').geometric).map q₁.structureMap)
      ((RingedToposMorphism.inverseImageCompositionComparison
          q₂.geometric F'.geometric).hom.app Tm ≫
        (ringedInverseImage F'.geometric).map q₂.structureMap)]
    rw [hnatK]
    rw [Category.assoc
      ((ringedInverseImage (Fm.comp p₂).geometric).map q₁.structureMap)
      ((RingedToposMorphism.inverseImageTwoMorphismComparison
          d₂.toGeometricIso).hom.app Tm)
      ((RingedToposMorphism.inverseImageCompositionComparison
          q₂.geometric F'.geometric).hom.app Tm ≫
        (ringedInverseImage F'.geometric).map q₂.structureMap)]
    rw [← Category.assoc
      ((RingedToposMorphism.inverseImageCompositionComparison
          Fm.geometric p₂.geometric).inv.app
        ((ringedInverseImage q₁.geometric).obj TA))
      ((ringedInverseImage (Fm.comp p₂).geometric).map q₁.structureMap)
      ((RingedToposMorphism.inverseImageTwoMorphismComparison
          d₂.toGeometricIso).hom.app Tm ≫
        ((RingedToposMorphism.inverseImageCompositionComparison
            q₂.geometric F'.geometric).hom.app Tm ≫
          (ringedInverseImage F'.geometric).map q₂.structureMap))]
    rw [hnatInv]
    rw [Category.assoc
      ((ringedInverseImage p₂.geometric).map
        ((ringedInverseImage Fm.geometric).map q₁.structureMap))
      ((RingedToposMorphism.inverseImageCompositionComparison
          Fm.geometric p₂.geometric).inv.app Tm)
      ((RingedToposMorphism.inverseImageTwoMorphismComparison
          d₂.toGeometricIso).hom.app Tm ≫
        ((RingedToposMorphism.inverseImageCompositionComparison
            q₂.geometric F'.geometric).hom.app Tm ≫
          (ringedInverseImage F'.geometric).map q₂.structureMap))]
  rw [htail]
  exact chartCellReassocStage
    ((RingedToposMorphism.inverseImageTwoMorphismComparison σP.toGeometricIso).hom.app
      ((ringedInverseImage F.geometric).obj TA))
    ((RingedToposMorphism.inverseImageCompositionComparison
        p₁.geometric p₂.geometric).hom.app
      ((ringedInverseImage F.geometric).obj TA))
    ((ringedInverseImage p₂.geometric).map
      ((RingedToposMorphism.inverseImageCompositionComparison
        F.geometric p₁.geometric).inv.app TA))
    ((ringedInverseImage p₂.geometric).map
      ((RingedToposMorphism.inverseImageTwoMorphismComparison
        d₁.toGeometricIso).hom.app TA))
    ((ringedInverseImage p₂.geometric).map
      ((RingedToposMorphism.inverseImageCompositionComparison
        q₁.geometric Fm.geometric).hom.app TA))
    ((ringedInverseImage p₂.geometric).map
      ((ringedInverseImage Fm.geometric).map q₁.structureMap))
    ((RingedToposMorphism.inverseImageCompositionComparison
        Fm.geometric p₂.geometric).inv.app Tm ≫
      ((RingedToposMorphism.inverseImageTwoMorphismComparison
          d₂.toGeometricIso).hom.app Tm ≫
        ((RingedToposMorphism.inverseImageCompositionComparison
            q₂.geometric F'.geometric).hom.app Tm ≫
          (ringedInverseImage F'.geometric).map q₂.structureMap)))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The ring comparison of a pasted chart cell is the composite of the constituent
ring comparisons, transported by the inverse-image comparisons on the source. -/
@[blueprint "ringed_topos_chart_cell_base_ring_paste"]
theorem ringedToposChartCellPastes_baseRingMap
    {C C' Cm E E' Em : Type w} [SmallCategory C] [SmallCategory C']
    [SmallCategory Cm] [SmallCategory E] [SmallCategory E'] [SmallCategory Em]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}
    {Jm : GrothendieckTopology Cm} {M : GrothendieckTopology E}
    {M' : GrothendieckTopology E'} {Mm : GrothendieckTopology Em}
    {RA : Sheaf J CommRingCat.{w}} {RB : Sheaf J' CommRingCat.{w}}
    {Bm : Sheaf Jm CommRingCat.{w}} {TA : Sheaf M CommRingCat.{w}}
    {TB : Sheaf M' CommRingCat.{w}} {Tm : Sheaf Mm CommRingCat.{w}}
    {F : RingedToposMorphism TA RA} {F' : RingedToposMorphism TB RB}
    {Fm : RingedToposMorphism Tm Bm}
    {p : RingedToposMorphism RA RB} {q : RingedToposMorphism TA TB}
    {p₁ : RingedToposMorphism RA Bm} {p₂ : RingedToposMorphism Bm RB}
    {q₁ : RingedToposMorphism TA Tm} {q₂ : RingedToposMorphism Tm TB}
    {δ : RingedToposMorphism.Iso (F.comp p) (q.comp F')}
    {d₁ : RingedToposMorphism.Iso (F.comp p₁) (q₁.comp Fm)}
    {d₂ : RingedToposMorphism.Iso (Fm.comp p₂) (q₂.comp F')}
    {σP : RingedToposMorphism.Iso p (p₁.comp p₂)}
    {σQ : RingedToposMorphism.Iso q (q₁.comp q₂)}
    (hcell : RingedToposChartCellPastes δ d₁ d₂ σP σQ) :
    (RingedToposMorphism.squareBaseRingMap F F' q p δ).1 =
      (RingedToposMorphism.inverseImageTwoMorphismComparison σP.toGeometricIso).hom.app
          ((ringedInverseImage F.geometric).obj TA) ≫
        (RingedToposMorphism.inverseImageCompositionComparison p₁.geometric p₂.geometric).hom.app
          ((ringedInverseImage F.geometric).obj TA) ≫
        (ringedInverseImage p₂.geometric).map
          (RingedToposMorphism.squareBaseRingMap F Fm q₁ p₁ d₁).1 ≫
        (RingedToposMorphism.squareBaseRingMap Fm F' q₂ p₂ d₂).1 :=
  chartCellBaseRingMap_toMiddle hcell (by
    unfold chartCellAfterMiddle
    have hfun {X Y : Type w} [Category.{w} X] [Category.{w} Y]
        {JX : GrothendieckTopology X} {JY : GrothendieckTopology Y}
        {f g h : GeometricMorphism JX JY} (a : f.L ≅ g.L) (b : g.L ≅ h.L) :
        RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage (a ≪≫ b)) =
          RingedToposMorphism.inverseImageTwoMorphismComparison
              (RingedToposMorphism.geometricIsoFromInverseImage a) ≪≫
            RingedToposMorphism.inverseImageTwoMorphismComparison
              (RingedToposMorphism.geometricIsoFromInverseImage b) :=
      RingedToposMorphism.twoMorphismComparisonFunctoriality.2 f g h
        (RingedToposMorphism.geometricIsoFromInverseImage a)
        (RingedToposMorphism.geometricIsoFromInverseImage b)
    set rest :=
      (RingedToposMorphism.inverseImageCompositionComparison
          q.geometric F'.geometric).hom.app TA ≫
        (ringedInverseImage F'.geometric).map q.structureMap
    set tail5 :=
      Functor.isoWhiskerLeft q₁.geometric.L d₂.toGeometricIso.alpha ≪≫
        (Functor.associator q₁.geometric.L q₂.geometric.L F'.geometric.L).symm ≪≫
          Functor.isoWhiskerRight σQ.toGeometricIso.alpha.symm F'.geometric.L
    let tail6 :
        (q₁.comp (q₂.comp F')).geometric.L ≅ (q.comp F').geometric.L :=
      (Functor.associator q₁.geometric.L q₂.geometric.L F'.geometric.L).symm ≪≫
        Functor.isoWhiskerRight σQ.toGeometricIso.alpha.symm F'.geometric.L
    have hsplit5 :=
      hfun (f := (q₁.comp (Fm.comp p₂)).geometric)
        (g := (q₁.comp (q₂.comp F')).geometric)
        (h := (q.comp F').geometric)
        (Functor.isoWhiskerLeft q₁.geometric.L d₂.toGeometricIso.alpha) tail6
    rw [hsplit5]
    simp only [Iso.trans_hom, NatTrans.comp_app]
    have hwL :
        (RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage
              (f := (q₁.comp (Fm.comp p₂)).geometric)
              (g := (q₁.comp (q₂.comp F')).geometric)
              (Functor.isoWhiskerLeft q₁.geometric.L
                d₂.toGeometricIso.alpha))).hom.app TA ≫
          (RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric (q₂.comp F').geometric).hom.app TA =
        (RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric (Fm.comp p₂).geometric).hom.app TA ≫
          (RingedToposMorphism.inverseImageTwoMorphismComparison
            d₂.toGeometricIso).hom.app
            ((ringedInverseImage q₁.geometric).obj TA) :=
      RingedToposMorphism.inverseImageCompositionComparison_whiskerLeft
        (f := q₁.geometric) (g := (Fm.comp p₂).geometric)
        (g' := (q₂.comp F').geometric) d₂.toGeometricIso TA
    have hslide5 :=
      chartCellSlideLeft
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
            σP.toGeometricIso).hom.app
          ((ringedInverseImage F.geometric).obj TA))
        ((RingedToposMorphism.inverseImageCompositionComparison
            p₁.geometric p₂.geometric).hom.app
          ((ringedInverseImage F.geometric).obj TA))
        ((ringedInverseImage p₂.geometric).map
          ((RingedToposMorphism.inverseImageCompositionComparison
            F.geometric p₁.geometric).inv.app TA))
        ((ringedInverseImage p₂.geometric).map
          ((RingedToposMorphism.inverseImageTwoMorphismComparison
            d₁.toGeometricIso).hom.app TA))
        ((ringedInverseImage p₂.geometric).map
          ((RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric Fm.geometric).hom.app TA))
        ((RingedToposMorphism.inverseImageCompositionComparison
            Fm.geometric p₂.geometric).inv.app
          ((ringedInverseImage q₁.geometric).obj TA))
        ((RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric (Fm.comp p₂).geometric).inv.app TA)
        ((RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric (Fm.comp p₂).geometric).hom.app TA)
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage
              (f := (q₁.comp (Fm.comp p₂)).geometric)
              (g := (q₁.comp (q₂.comp F')).geometric)
              (Functor.isoWhiskerLeft q₁.geometric.L
                d₂.toGeometricIso.alpha))).hom.app TA)
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage tail6)).hom.app TA)
        rest
        ((RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric (q₂.comp F').geometric).hom.app TA)
        ((RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric (q₂.comp F').geometric).inv.app TA)
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
            d₂.toGeometricIso).hom.app
          ((ringedInverseImage q₁.geometric).obj TA))
        hwL
        (Iso.inv_hom_id_app
          (RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric (Fm.comp p₂).geometric) TA)
        (Iso.hom_inv_id_app
          (RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric (q₂.comp F').geometric) TA)
    refine Eq.trans hslide5 ?_
    let tail7 :
        ((q₁.comp q₂).comp F').geometric.L ≅ (q.comp F').geometric.L :=
      Functor.isoWhiskerRight σQ.toGeometricIso.alpha.symm F'.geometric.L
    have hsplit6 :=
      hfun (f := (q₁.comp (q₂.comp F')).geometric)
        (g := ((q₁.comp q₂).comp F').geometric)
        (h := (q.comp F').geometric)
        (Functor.associator q₁.geometric.L q₂.geometric.L F'.geometric.L).symm tail7
    rw [hsplit6]
    simp only [Iso.trans_hom, NatTrans.comp_app]
    have hsymm6 :=
      chartCellComparisonSymm
        (f := (q₁.comp (q₂.comp F')).geometric)
        (g := ((q₁.comp q₂).comp F').geometric)
        (Functor.associator q₁.geometric.L q₂.geometric.L F'.geometric.L)
    rw [hsymm6]
    simp only [Iso.symm_hom]
    have hassoc3 :=
      CategoryTheory.Sheaf.RingedToposMorphism.chartCellMiddleAssoc q₁ q₂ F'
    have hinner :=
      chartCellCancelInner
        ((RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric (q₂.comp F').geometric).inv.app TA)
        ((RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric (q₂.comp F').geometric).hom.app TA)
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage
            (f := ((q₁.comp q₂).comp F').geometric)
            (g := (q₁.comp (q₂.comp F')).geometric)
            (Functor.associator q₁.geometric.L q₂.geometric.L F'.geometric.L))).inv.app TA)
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage
            (f := ((q₁.comp q₂).comp F').geometric)
            (g := (q₁.comp (q₂.comp F')).geometric)
            (Functor.associator q₁.geometric.L q₂.geometric.L F'.geometric.L))).hom.app TA)
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
          (RingedToposMorphism.geometricIsoFromInverseImage tail7)).hom.app TA)
        ((RingedToposMorphism.inverseImageCompositionComparison
            q₂.geometric F'.geometric).hom.app
          ((ringedInverseImage q₁.geometric).obj TA))
        ((RingedToposMorphism.inverseImageCompositionComparison
            (q₁.comp q₂).geometric F'.geometric).hom.app TA)
        ((RingedToposMorphism.inverseImageCompositionComparison
            (q₁.comp q₂).geometric F'.geometric).inv.app TA)
        ((ringedInverseImage F'.geometric).map
          ((RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric q₂.geometric).hom.app TA))
        ((ringedInverseImage F'.geometric).map
          ((RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric q₂.geometric).inv.app TA))
        hassoc3
        (Iso.inv_hom_id_app
          (RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage
              (f := ((q₁.comp q₂).comp F').geometric)
              (g := (q₁.comp (q₂.comp F')).geometric)
              (Functor.associator q₁.geometric.L q₂.geometric.L F'.geometric.L))) TA)
        (Iso.inv_hom_id_app
          (RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric (q₂.comp F').geometric) TA)
        (Iso.hom_inv_id_app
          (RingedToposMorphism.inverseImageCompositionComparison
            (q₁.comp q₂).geometric F'.geometric) TA)
        (Iso.hom_inv_id
          ((ringedInverseImage F'.geometric).mapIso
            ((RingedToposMorphism.inverseImageCompositionComparison
              q₁.geometric q₂.geometric).app TA)))
    rw [hinner]
    unfold rest
    have hwS :
        (RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage tail7)).hom.app TA ≫
          (RingedToposMorphism.inverseImageCompositionComparison
              q.geometric F'.geometric).hom.app TA =
        (RingedToposMorphism.inverseImageCompositionComparison
            (q₁.comp q₂).geometric F'.geometric).hom.app TA ≫
          (ringedInverseImage F'.geometric).map
            ((RingedToposMorphism.inverseImageTwoMorphismComparison
              (RingedToposMorphism.geometricIsoFromInverseImage
                σQ.toGeometricIso.alpha.symm)).hom.app TA) :=
      RingedToposMorphism.inverseImageCompositionComparison_whiskerRight
        (f := (q₁.comp q₂).geometric) (f' := q.geometric) (g := F'.geometric)
        (RingedToposMorphism.geometricIsoFromInverseImage
          σQ.toGeometricIso.alpha.symm) TA
    have hslideS :=
      chartCellSlideSigma
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
            σP.toGeometricIso).hom.app
          ((ringedInverseImage F.geometric).obj TA))
        ((RingedToposMorphism.inverseImageCompositionComparison
            p₁.geometric p₂.geometric).hom.app
          ((ringedInverseImage F.geometric).obj TA))
        ((ringedInverseImage p₂.geometric).map
          ((RingedToposMorphism.inverseImageCompositionComparison
            F.geometric p₁.geometric).inv.app TA))
        ((ringedInverseImage p₂.geometric).map
          ((RingedToposMorphism.inverseImageTwoMorphismComparison
            d₁.toGeometricIso).hom.app TA))
        ((ringedInverseImage p₂.geometric).map
          ((RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric Fm.geometric).hom.app TA))
        ((RingedToposMorphism.inverseImageCompositionComparison
            Fm.geometric p₂.geometric).inv.app
          ((ringedInverseImage q₁.geometric).obj TA))
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
            d₂.toGeometricIso).hom.app
          ((ringedInverseImage q₁.geometric).obj TA))
        ((RingedToposMorphism.inverseImageCompositionComparison
            q₂.geometric F'.geometric).hom.app
          ((ringedInverseImage q₁.geometric).obj TA))
        ((ringedInverseImage F'.geometric).map
          ((RingedToposMorphism.inverseImageCompositionComparison
            q₁.geometric q₂.geometric).inv.app TA))
        ((RingedToposMorphism.inverseImageCompositionComparison
            (q₁.comp q₂).geometric F'.geometric).inv.app TA)
        ((RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage tail7)).hom.app TA)
        ((RingedToposMorphism.inverseImageCompositionComparison
            q.geometric F'.geometric).hom.app TA)
        ((ringedInverseImage F'.geometric).map q.structureMap)
        ((RingedToposMorphism.inverseImageCompositionComparison
            (q₁.comp q₂).geometric F'.geometric).hom.app TA)
        ((ringedInverseImage F'.geometric).map
          ((RingedToposMorphism.inverseImageTwoMorphismComparison
            (RingedToposMorphism.geometricIsoFromInverseImage
              σQ.toGeometricIso.alpha.symm)).hom.app TA))
        hwS
        (Iso.inv_hom_id_app
          (RingedToposMorphism.inverseImageCompositionComparison
            (q₁.comp q₂).geometric F'.geometric) TA)
    rw [hslideS]
    exact chartCellStageTwo)

end HodgeAtoms.Stack
