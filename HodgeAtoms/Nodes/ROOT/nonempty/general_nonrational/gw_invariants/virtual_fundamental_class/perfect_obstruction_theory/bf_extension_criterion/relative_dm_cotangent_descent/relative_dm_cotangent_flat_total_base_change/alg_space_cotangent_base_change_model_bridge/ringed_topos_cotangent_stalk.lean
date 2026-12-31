module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.project_cotangent_stalk_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.ringedToposCotangentSimplicialMap_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend
public import StacksFrontier.Cotangent.Triangle.DisplayMorphisms
import StacksFrontier.Cotangent.SheavesOfRings.SectionwiseFundamentalTriangle
import StacksFrontier.Cotangent.FlatTowerDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.geometric_morphism_to_topos
import StacksFrontier.AlgebraicGeometry.Spaces.Pushouts.DirectImageFiberMapGerm
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkPullbackAtAPointPair
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SitePointStalkAdditive
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf (sectionsAlgebra pointStalkAlgebra pointGermSquare)
open scoped TensorProduct ChangeOfRings Simplicial

namespace HodgeAtoms.Stack

universe w

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

private theorem prodComparison_eq : ∀ {C₁ C₂ : Type w} [Category.{w} C₁] [Category.{w} C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    (Φ : Sheaf J₁ (Type w) ⥤ Sheaf J₂ (Type w)) [PreservesFiniteProducts Φ]
    (X₁ X₂ : Sheaf J₁ (Type w)) (U : C₂ᵒᵖ)
    (x₁ : (Φ.obj X₁).obj.obj U) (x₂ : (Φ.obj X₂).obj.obj U),
    letI : @BraidedCategory (Sheaf J₁ (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf J₂ (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : Φ.Braided := Functor.Braided.ofChosenFiniteProducts Φ
    let e : X₁ ⊗ X₂ ⟶ X₁ ⨯ X₂ := prod.lift (fst X₁ X₂) (snd X₁ X₂)
    (Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U).map e
      (show (Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U).obj (X₁ ⊗ X₂) from
        (μ Φ X₁ X₂).hom.app U (show (Φ.obj X₁ ⊗ Φ.obj X₂).obj.obj U from (x₁, x₂))) =
      Stacks.CategoryTheory.Functor.prodObjMk
        (P := Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U) (A := X₁) (B := X₂)
        x₁ x₂ := by
  intro C₁ C₂ _ _ J₁ J₂ Φ _ X₁ X₂ U x₁ x₂
  letI : @BraidedCategory (Sheaf J₁ (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J₂ (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : Φ.Braided := Functor.Braided.ofChosenFiniteProducts Φ
  let e : X₁ ⊗ X₂ ⟶ X₁ ⨯ X₂ := prod.lift (fst X₁ X₂) (snd X₁ X₂)
  haveI : PreservesFiniteProducts (Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U) :=
    comp_preservesFiniteProducts Φ (Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U)
  refine Stacks.CategoryTheory.Functor.prodObjMk_ext.{w}
    (P := Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U) ?_ ?_
  · rw [Stacks.CategoryTheory.Functor.map_fst_prodObjMk
      (P := Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U)]
    change ((Φ.map e ≫ Φ.map prod.fst).hom.app U)
      ((μ Φ X₁ X₂).hom.app U (show (Φ.obj X₁ ⊗ Φ.obj X₂).obj.obj U from (x₁, x₂))) = x₁
    rw [← Φ.map_comp, Limits.prod.lift_fst]
    have hfst : μ Φ X₁ X₂ ≫ Φ.map (fst X₁ X₂) = fst (Φ.obj X₁) (Φ.obj X₂) := by
      simp [Functor.Monoidal.μ_fst]
    exact ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hfst) U)
      (show (Φ.obj X₁ ⊗ Φ.obj X₂).obj.obj U from (x₁, x₂))
  · rw [Stacks.CategoryTheory.Functor.map_snd_prodObjMk
      (P := Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U)]
    change ((Φ.map e ≫ Φ.map prod.snd).hom.app U)
      ((μ Φ X₁ X₂).hom.app U (show (Φ.obj X₁ ⊗ Φ.obj X₂).obj.obj U from (x₁, x₂))) = x₂
    rw [← Φ.map_comp, Limits.prod.lift_snd]
    have hsnd : μ Φ X₁ X₂ ≫ Φ.map (snd X₁ X₂) = snd (Φ.obj X₁) (Φ.obj X₂) := by
      simp [Functor.Monoidal.μ_snd]
    exact ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hsnd) U)
      (show (Φ.obj X₁ ⊗ Φ.obj X₂).obj.obj U from (x₁, x₂))
private theorem sectionsProdLift_eq : ∀ {C₁ : Type w} [Category.{w} C₁] {J₁ : GrothendieckTopology C₁}
    (X₁ X₂ : Sheaf J₁ (Type w)) (U : C₁ᵒᵖ) (x₁ : X₁.obj.obj U) (x₂ : X₂.obj.obj U),
    letI : @BraidedCategory (Sheaf J₁ (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    (Stacks.CategoryTheory.Sheaf.sectionsFunctor J₁ U).map (prod.lift (fst X₁ X₂) (snd X₁ X₂))
      (show (X₁ ⊗ X₂).obj.obj U from (x₁, x₂)) =
      Stacks.CategoryTheory.Functor.prodObjMk
        (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor J₁ U) (A := X₁) (B := X₂) x₁ x₂ := by
  intro C₁ _ J₁ X₁ X₂ U x₁ x₂
  letI : @BraidedCategory (Sheaf J₁ (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  apply Stacks.CategoryTheory.Functor.prodObjMk_ext.{w}
    (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor J₁ U)
  · exact (ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
        (Limits.prod.lift_fst (fst X₁ X₂) (snd X₁ X₂))) U)
      (show (X₁ ⊗ X₂).obj.obj U from (x₁, x₂))).trans
      (Stacks.CategoryTheory.Functor.map_fst_prodObjMk
        (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor J₁ U) x₁ x₂).symm
  · exact (ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
        (Limits.prod.lift_snd (fst X₁ X₂) (snd X₁ X₂))) U)
      (show (X₁ ⊗ X₂).obj.obj U from (x₁, x₂))).trans
      (Stacks.CategoryTheory.Functor.map_snd_prodObjMk
        (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor J₁ U) x₁ x₂).symm
private theorem ringTransport_eq : ∀ {C₁ C₂ : Type w} [Category.{w} C₁] [Category.{w} C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (Φ : Sheaf J₁ (Type w) ⥤ Sheaf J₂ (Type w)) [PreservesFiniteProducts Φ]
    (R : Sheaf J₁ CommRingCat.{w}),
    letI : @BraidedCategory (Sheaf J₁ (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf J₂ (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : Φ.Braided := Functor.Braided.ofChosenFiniteProducts Φ
    let T := (finiteProductCommRingObjectTransport.1
      (Sheaf J₁ (Type w)) (Sheaf J₂ (Type w)) Φ).1
    let A_Hodge := ((Sheaf.sheafCommRingEquivCommRingObj J₁).functor ⋙ T ⋙
      (Sheaf.sheafCommRingEquivCommRingObj J₂).inverse).obj R
    let A_Stacks := Stacks.Sheaves.ToposPullback.pullbackRingSheaf J₂ Φ
      (Stacks.SheafOfModules.Tensor.ringSheaf R)
    ∃ e : ringCatSheaf A_Hodge ≅ A_Stacks,
      ∀ (U : C₂ᵒᵖ) (x : A_Hodge.obj.obj U), (e.hom.hom.app U).hom x = x := by
  intro C₁ C₂ _ _ J₁ J₂ _ _ Φ _ R
  letI : @BraidedCategory (Sheaf J₁ (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf J₂ (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : Φ.Braided := Functor.Braided.ofChosenFiniteProducts Φ
  let R₁ := ((Sheaf.sheafCommRingEquivCommRingObj J₁).functor.obj R).X
  letI : CommRingObj R₁ :=
    ((Sheaf.sheafCommRingEquivCommRingObj J₁).functor.obj R).commRingObj
  have hadd_mor : prod.lift (fst R₁ R₁) (snd R₁ R₁) ≫
      Stacks.CategoryTheory.Sheaf.ringAddHom (Stacks.SheafOfModules.Tensor.ringSheaf R) =
      AddMonObj.add (X := R₁) := by
    ext U ⟨x₁, x₂⟩
    have h := Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringAddHom
      (Stacks.SheafOfModules.Tensor.ringSheaf R) U x₁ x₂
    have hp := sectionsProdLift_eq R₁ R₁ U x₁ x₂
    change (Stacks.CategoryTheory.Sheaf.sectionsFunctor J₁ U).map
      (Stacks.CategoryTheory.Sheaf.ringAddHom (Stacks.SheafOfModules.Tensor.ringSheaf R))
      ((Stacks.CategoryTheory.Sheaf.sectionsFunctor J₁ U).map
        (prod.lift (fst R₁ R₁) (snd R₁ R₁)) (show (R₁ ⊗ R₁).obj.obj U from (x₁, x₂))) =
      (show R.obj.obj U from x₁) + (show R.obj.obj U from x₂)
    rw [hp, h]
  have hmul_mor : prod.lift (fst R₁ R₁) (snd R₁ R₁) ≫
      Stacks.CategoryTheory.Sheaf.ringMulHom (Stacks.SheafOfModules.Tensor.ringSheaf R) =
      MonObj.mul (X := R₁) := by
    ext U ⟨x₁, x₂⟩
    have h := Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringMulHom
      (Stacks.SheafOfModules.Tensor.ringSheaf R) U x₁ x₂
    have hp := sectionsProdLift_eq R₁ R₁ U x₁ x₂
    change (Stacks.CategoryTheory.Sheaf.sectionsFunctor J₁ U).map
      (Stacks.CategoryTheory.Sheaf.ringMulHom (Stacks.SheafOfModules.Tensor.ringSheaf R))
      ((Stacks.CategoryTheory.Sheaf.sectionsFunctor J₁ U).map
        (prod.lift (fst R₁ R₁) (snd R₁ R₁)) (show (R₁ ⊗ R₁).obj.obj U from (x₁, x₂))) =
      (show R.obj.obj U from x₁) * (show R.obj.obj U from x₂)
    rw [hp, h]
  let T := (finiteProductCommRingObjectTransport.1
    (Sheaf J₁ (Type w)) (Sheaf J₂ (Type w)) Φ).1
  let A_Hodge := ((Sheaf.sheafCommRingEquivCommRingObj J₁).functor ⋙ T ⋙
    (Sheaf.sheafCommRingEquivCommRingObj J₂).inverse).obj R
  let A_Stacks := Stacks.Sheaves.ToposPullback.pullbackRingSheaf J₂ Φ
    (Stacks.SheafOfModules.Tensor.ringSheaf R)
  let ringEquivU (U : C₂ᵒᵖ) :
      (ringCatSheaf A_Hodge).obj.obj U ≃+* A_Stacks.obj.obj U :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun x₁ x₂ => by
        have hcomp := prodComparison_eq Φ R₁ R₁ U x₁ x₂
        have h1 := congrArg (fun h => (Φ.map h).hom.app U
          ((μ Φ R₁ R₁).hom.app U (show (Φ.obj R₁ ⊗ Φ.obj R₁).obj.obj U from (x₁, x₂)))) hmul_mor
        rw [Φ.map_comp] at h1
        exact h1.symm.trans (congrArg ((Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U).map
          (Stacks.CategoryTheory.Sheaf.ringMulHom (Stacks.SheafOfModules.Tensor.ringSheaf R)))
          hcomp)
      map_add' := fun x₁ x₂ => by
        have hcomp := prodComparison_eq Φ R₁ R₁ U x₁ x₂
        have h1 := congrArg (fun h => (Φ.map h).hom.app U
          ((μ Φ R₁ R₁).hom.app U (show (Φ.obj R₁ ⊗ Φ.obj R₁).obj.obj U from (x₁, x₂)))) hadd_mor
        rw [Φ.map_comp] at h1
        exact h1.symm.trans (congrArg ((Φ ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J₂ U).map
          (Stacks.CategoryTheory.Sheaf.ringAddHom (Stacks.SheafOfModules.Tensor.ringSheaf R)))
          hcomp) }
  let hom : ringCatSheaf A_Hodge ⟶ A_Stacks :=
    { hom :=
        { app U := RingCat.ofHom (R := (ringCatSheaf A_Hodge).obj.obj U) (S := A_Stacks.obj.obj U)
            (ringEquivU U).toRingHom
          naturality {U V} h := by ext x; rfl } }
  let inv : A_Stacks ⟶ ringCatSheaf A_Hodge :=
    { hom :=
        { app U := RingCat.ofHom (R := A_Stacks.obj.obj U) (S := (ringCatSheaf A_Hodge).obj.obj U)
            (ringEquivU U).symm.toRingHom
          naturality {U V} h := by ext x; rfl } }
  exact ⟨⟨hom, inv, by ext U x; rfl, by ext U x; rfl⟩, fun _ _ => rfl⟩

private theorem evalGerm_aux
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {B : Sheaf J CommRingCat.{w}} {B' : Sheaf K CommRingCat.{w}}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w})]
    [J.HasSheafCompose (forget AddCommGrpCat.{w})] [K.HasSheafCompose (forget AddCommGrpCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (g : Sheaf.RingedToposMorphism B B')
    (p : K.Point.{w}) (q : J.Point.{w})
    (e_stalk : q.sheafFiber (A := Type w) ≅ g.geometric.L ⋙ p.sheafFiber (A := Type w)) :
    ∀ (Fsh : Sheaf K (Type w)) (V : C) (y : q.fiber.obj V)
    (U : D) (z : p.fiber.obj U)
    (sU : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (hsU : p.toPresheafFiber U z (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj sU =
      e_stalk.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))
        (q.toPresheafFiber V y ((presheafToSheaf J (Type w)).obj (yoneda.obj V)).obj
          ((toSheafify J (yoneda.obj V)).app (op V) (𝟙 V))))
    (x : (g.geometric.R.obj Fsh).obj.obj (op V)),
    (p.sheafFiber (A := Type w)).map (g.geometric.adj.counit.app Fsh)
        (e_stalk.hom.app (g.geometric.R.obj Fsh)
          (q.toPresheafFiber V y (g.geometric.R.obj Fsh).obj x)) =
      p.toPresheafFiber U z Fsh.obj (evaluateDirectImageSection g.geometric sU x) := by
  intro Fsh V y U z sU hsU x
  let YV := (presheafToSheaf J (Type w)).obj (yoneda.obj V)
  let mv : YV ⟶ g.geometric.R.obj Fsh :=
    ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V) (g.geometric.R.obj Fsh)).symm
      (yonedaEquiv.symm x)
  have hmv_id : mv.hom.app (op V) ((toSheafify J (yoneda.obj V)).app (op V) (𝟙 V)) = x := by
    have h1 := ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V)
      (g.geometric.R.obj Fsh)).apply_symm_apply (yonedaEquiv.symm x)
    have h2 := congrArg (fun f : yoneda.obj V ⟶ (g.geometric.R.obj Fsh).obj => f.app (op V) (𝟙 V)) h1
    exact h2.trans (by simp [yonedaEquiv])
  have hq_mv : q.toPresheafFiber V y (g.geometric.R.obj Fsh).obj x =
      (q.sheafFiber (A := Type w)).map mv
        (q.toPresheafFiber V y YV.obj ((toSheafify J (yoneda.obj V)).app (op V) (𝟙 V))) := by
    rw [← hmv_id]
    exact (q.toPresheafFiber_naturality_apply mv.hom V y _).symm
  rw [hq_mv]
  have hnat := ConcreteCategory.congr_hom (e_stalk.hom.naturality mv)
    (q.toPresheafFiber V y YV.obj ((toSheafify J (yoneda.obj V)).app (op V) (𝟙 V)))
  have hnat' : e_stalk.hom.app (g.geometric.R.obj Fsh)
      ((q.sheafFiber (A := Type w)).map mv
        (q.toPresheafFiber V y YV.obj ((toSheafify J (yoneda.obj V)).app (op V) (𝟙 V)))) =
      (p.sheafFiber (A := Type w)).map (g.geometric.L.map mv) (p.toPresheafFiber U z (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj sU) := by
    rw [hsU]
    exact hnat
  rw [hnat']
  have hcomp : (p.sheafFiber (A := Type w)).map (g.geometric.adj.counit.app Fsh)
      ((p.sheafFiber (A := Type w)).map (g.geometric.L.map mv) (p.toPresheafFiber U z (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj sU)) =
      (p.sheafFiber (A := Type w)).map (g.geometric.L.map mv ≫ g.geometric.adj.counit.app Fsh)
        (p.toPresheafFiber U z (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj sU) := by
    rw [Functor.map_comp]
    rfl
  rw [hcomp]
  refine (p.toPresheafFiber_naturality_apply
    (g.geometric.L.map mv ≫ g.geometric.adj.counit.app Fsh).hom U z sU).trans ?_
  congr 1

/-- Public form of `evalGerm_aux`: the germ at `p` of a direct-image section,
transported along the counit and the stalk identification `e_stalk`, is the germ of
the evaluated section over any representing étale object. -/
theorem evalGerm_of_ringedToposMorphism
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {B : Sheaf J CommRingCat.{w}} {B' : Sheaf K CommRingCat.{w}}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w})]
    [J.HasSheafCompose (forget AddCommGrpCat.{w})] [K.HasSheafCompose (forget AddCommGrpCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (g : Sheaf.RingedToposMorphism B B')
    (p : K.Point.{w}) (q : J.Point.{w})
    (e_stalk : q.sheafFiber (A := Type w) ≅ g.geometric.L ⋙ p.sheafFiber (A := Type w)) :
    ∀ (Fsh : Sheaf K (Type w)) (V : C) (y : q.fiber.obj V)
    (U : D) (z : p.fiber.obj U)
    (sU : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (hsU : p.toPresheafFiber U z (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj sU =
      e_stalk.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))
        (q.toPresheafFiber V y ((presheafToSheaf J (Type w)).obj (yoneda.obj V)).obj
          ((toSheafify J (yoneda.obj V)).app (op V) (𝟙 V))))
    (x : (g.geometric.R.obj Fsh).obj.obj (op V)),
    (p.sheafFiber (A := Type w)).map (g.geometric.adj.counit.app Fsh)
        (e_stalk.hom.app (g.geometric.R.obj Fsh)
          (q.toPresheafFiber V y (g.geometric.R.obj Fsh).obj x)) =
      p.toPresheafFiber U z Fsh.obj (evaluateDirectImageSection g.geometric sU x) :=
  evalGerm_aux g p q e_stalk

/-- A chosen identification of the two ring structures on the image of a ring sheaf under a
finite-product-preserving functor of sheaf topoi. -/
private noncomputable def ringTransportIso {C₁ C₂ : Type w} [Category.{w} C₁] [Category.{w} C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (Φ : Sheaf J₁ (Type w) ⥤ Sheaf J₂ (Type w)) [PreservesFiniteProducts Φ]
    (R : Sheaf J₁ CommRingCat.{w}) :=
  (ringTransport_eq Φ R).choose

private theorem ringTransportIso_apply {C₁ C₂ : Type w} [Category.{w} C₁] [Category.{w} C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (Φ : Sheaf J₁ (Type w) ⥤ Sheaf J₂ (Type w)) [PreservesFiniteProducts Φ]
    (R : Sheaf J₁ CommRingCat.{w}) :
    ∀ (U : C₂ᵒᵖ) x, ((ringTransportIso Φ R).hom.hom.app U).hom x = x :=
  (ringTransport_eq Φ R).choose_spec

private theorem ringTransportIso_inv_app {C₁ C₂ : Type w} [Category.{w} C₁] [Category.{w} C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget RingCat.{w})]
    (Φ : Sheaf J₁ (Type w) ⥤ Sheaf J₂ (Type w)) [PreservesFiniteProducts Φ]
    (R : Sheaf J₁ CommRingCat.{w}) :
    ∀ V r, ((sheafCompose J₂ (forget RingCat.{w})).map (ringTransportIso Φ R).inv).hom.app V r = r := by
  intro V r
  change ((ringTransportIso Φ R).inv.hom.app V).hom r = r
  have h1 := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (ringTransportIso Φ R).inv_hom_id) V) r
  exact (ringTransportIso_apply Φ R V (((ringTransportIso Φ R).inv.hom.app V).hom r)).symm.trans h1

/-- Public form of `ringTransport_eq` for a geometric morphism: the inverse-image ring
sheaf `(ringedInverseImage f).obj R` and the `StacksFrontier` pullback ring sheaf of `R`
along `f.L` are isomorphic by the identity on sections. -/
theorem ringTransportIso_exists_of_geometricMorphism {C₁ C₂ : Type w} [Category.{w} C₁] [Category.{w} C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (f : GeometricMorphism J₁ J₂) [PreservesFiniteProducts f.L] (R : Sheaf J₁ CommRingCat.{w}) :
    ∃ e : ringCatSheaf ((Sheaf.ringedInverseImage f).obj R) ≅
        Stacks.Sheaves.ToposPullback.pullbackRingSheaf J₂ f.L
          (Stacks.SheafOfModules.Tensor.ringSheaf R),
      ∀ (U : C₂ᵒᵖ) (x : ((Sheaf.ringedInverseImage f).obj R).obj.obj U),
        (e.hom.hom.app U).hom x = x := by
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  exact ringTransport_eq f.L R

section Construction

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w})]
    [J.HasSheafCompose (forget AddCommGrpCat.{w})] [K.HasSheafCompose (forget AddCommGrpCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {B : Sheaf J CommRingCat.{w}} {B' : Sheaf K CommRingCat.{w}}
    (g : Sheaf.RingedToposMorphism B B')

private instance instPFLOfGeom : PreservesFiniteLimits g.geometric.L :=
  g.geometric.preservesFiniteLimits

private instance instPLROfGeom : PreservesLimitsOfSize.{0, 0} g.geometric.R :=
  g.geometric.adj.rightAdjoint_preservesLimits

private noncomputable def toToposOf : Stacks.MorphismOfTopoi
    (⟨D, K, B'⟩ : Stacks.AlgebraicGeometry.RingedSite.{w, w, w}).Topos
    (⟨C, J, B⟩ : Stacks.AlgebraicGeometry.RingedSite.{w, w, w}).Topos :=
  geometricMorphismToMorphismOfTopoi g.geometric

private noncomputable def bDirOf : B ⟶ (Sheaf.ringedDirectImage g.geometric).obj B' :=
  (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
    B B' g.structureMap

private noncomputable def fSharpInvOf :
    Stacks.Sheaves.ToposPullback.pullbackRingSheaf K (toToposOf g).inverseImage
        (Stacks.SheafOfModules.Tensor.ringSheaf B) ⟶
      Stacks.SheafOfModules.Tensor.ringSheaf B' :=
  (ringTransportIso g.geometric.L B).inv ≫
    (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map g.structureMap

private noncomputable def fSharpDirOf : Stacks.SheafOfModules.Tensor.ringSheaf B ⟶
    Stacks.Sheaves.ToposPushforward.pushforwardRingSheaf (toToposOf g)
      (Stacks.SheafOfModules.Tensor.ringSheaf B') :=
  (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map (bDirOf g) ≫
    (ringTransportIso g.geometric.R B').hom

private theorem hfSharpAdj_of :
    (sheafCompose J (forget RingCat.{w})).map (fSharpDirOf g) =
      (toToposOf g).adj.homEquiv
        (Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.SheafOfModules.Tensor.ringSheaf B))
        (Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.SheafOfModules.Tensor.ringSheaf B'))
        ((sheafCompose K (forget RingCat.{w})).map (fSharpInvOf g)) := by

  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteProducts g.geometric.L := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  let X : Stacks.AlgebraicGeometry.RingedSite.{w, w, w} := ⟨D, K, B'⟩
  let Y : Stacks.AlgebraicGeometry.RingedSite.{w, w, w} := ⟨C, J, B⟩
  let toTopos := toToposOf g
  let b_dir := bDirOf g
  let fSharpInv := fSharpInvOf g
  let fSharpDir := fSharpDirOf g
  have heR := ringTransportIso_apply g.geometric.R B'
  have heLinv := ringTransportIso_inv_app g.geometric.L B

  show (sheafCompose Y.J (forget RingCat.{w})).map fSharpDir =
      toTopos.adj.homEquiv
          (Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.SheafOfModules.Tensor.ringSheaf Y.O))
          (Stacks.CategoryTheory.Sheaf.ringSheaf (Stacks.SheafOfModules.Tensor.ringSheaf X.O))
          ((sheafCompose X.J (forget RingCat.{w})).map fSharpInv)

  have h1 : (sheafCompose Y.J (forget RingCat.{w})).map fSharpDir =
      (sheafCompose J (forget CommRingCat.{w})).map b_dir := by
    ext V r; exact heR V _
  have h2 : (sheafCompose X.J (forget RingCat.{w})).map fSharpInv =
      (sheafCompose K (forget CommRingCat.{w})).map g.structureMap := by
    ext V r; exact congrArg (g.structureMap.hom.app V).hom (heLinv V r)
  rw [h1, h2]
  letI : g.geometric.L.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.L
  let E₁ := Sheaf.sheafCommRingEquivCommRingObj J
  let E₂ := Sheaf.sheafCommRingEquivCommRingObj K
  let aT := finiteProductCommRingObjectTransport.2.2.2.2
    (Sheaf J (Type w)) (Sheaf K (Type w)) g.geometric.L g.geometric.R g.geometric.adj
  have hheq := aT.2.1 (E₁.functor.obj B) (E₂.functor.obj B')
    (E₂.counitIso.inv.app ((finiteProductCommRingObjectTransport.1 _ _ g.geometric.L).1.obj
        (E₁.functor.obj B)) ≫ E₂.functor.map g.structureMap)
  have heq := eq_of_heq hheq
  have hb_dir : (sheafCompose J (forget CommRingCat.{w})).map b_dir =
      ((aT.1.homEquiv (E₁.functor.obj B) (E₂.functor.obj B'))
        (E₂.counitIso.inv.app ((finiteProductCommRingObjectTransport.1
          (Sheaf J (Type w)) (Sheaf K (Type w)) g.geometric.L).1.obj (E₁.functor.obj B)) ≫
          E₂.functor.map g.structureMap)).hom := by
    have hcomp : b_dir =
        E₁.unit.app B ≫ E₁.inverse.map
          ((aT.1.homEquiv (E₁.functor.obj B) (E₂.functor.obj B'))
            (E₂.counitIso.inv.app ((finiteProductCommRingObjectTransport.1
              (Sheaf J (Type w)) (Sheaf K (Type w)) g.geometric.L).1.obj (E₁.functor.obj B)) ≫
              E₂.functor.map g.structureMap)) :=
      (Stacks.Adjunction.comp_homEquiv_apply _ _ _).trans
        ((Stacks.Adjunction.comp_homEquiv_apply _ _ _).trans rfl)
    rw [hcomp]; ext V r; rfl
  have hEq : eqToHom (congrArg (fun H => H.obj (E₁.functor.obj B))
        (finiteProductCommRingObjectTransport.1 (Sheaf J (Type w)) (Sheaf K (Type w))
          g.geometric.L).2).symm ≫
      (E₂.counitIso.inv.app ((finiteProductCommRingObjectTransport.1 _ _ g.geometric.L).1.obj
        (E₁.functor.obj B)) ≫ E₂.functor.map g.structureMap).hom =
      (sheafCompose K (forget CommRingCat.{w})).map g.structureMap := by
    rw [eqToHom_refl, Category.id_comp]; ext V r; rfl
  exact hb_dir.trans (heq.trans (congrArg (toTopos.adj.homEquiv _ _) hEq))

private noncomputable def ringedHomOf :
    Stacks.Sheaves.RingedToposModules.RingedToposHom
      (⟨D, K, B'⟩ : Stacks.AlgebraicGeometry.RingedSite.{w, w, w})
      (⟨C, J, B⟩ : Stacks.AlgebraicGeometry.RingedSite.{w, w, w}) :=
  { toToposHom := toToposOf g
    fSharp := fSharpDirOf g
    fSharpInverseImage := fSharpInvOf g
    fSharp_adjunct := hfSharpAdj_of g }

private noncomputable def dirIsoObjOf (M : SheafOfModules.{w} (ringCatSheaf B')) :
    (Sheaf.moduleDirectImage g).obj M ≅
      (Stacks.Sheaves.RingedToposModules.pushforwardModules (ringedHomOf g)).obj M := by

  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteProducts g.geometric.L := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  let X : Stacks.AlgebraicGeometry.RingedSite.{w, w, w} := ⟨D, K, B'⟩
  let Y : Stacks.AlgebraicGeometry.RingedSite.{w, w, w} := ⟨C, J, B⟩
  let toTopos := toToposOf g
  let b_dir := bDirOf g
  let fSharpInv := fSharpInvOf g
  let fSharpDir := fSharpDirOf g
  have heR := ringTransportIso_apply g.geometric.R B'

  let f := ringedHomOf g

  let XM := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj M
  let SR := (sheafCompose K (forget CommRingCat.{w})).obj B'
  letI : AddGrpObj XM := Sheaf.moduleSheafAdditiveObject B' M
  have hadd_mor : prod.lift (fst XM XM) (snd XM XM) ≫
      Stacks.CategoryTheory.Sheaf.moduleAddHom (Stacks.SheafOfModules.Tensor.ringSheaf B') M =
      AddMonObj.add (X := XM) := by
    ext U ⟨x₁, x₂⟩
    have h := Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_moduleAddHom
      (Stacks.SheafOfModules.Tensor.ringSheaf B') M U x₁ x₂
    have hp := sectionsProdLift_eq XM XM U x₁ x₂
    change (Stacks.CategoryTheory.Sheaf.sectionsFunctor K U).map
      (Stacks.CategoryTheory.Sheaf.moduleAddHom (Stacks.SheafOfModules.Tensor.ringSheaf B') M)
      ((Stacks.CategoryTheory.Sheaf.sectionsFunctor K U).map
        (prod.lift (fst XM XM) (snd XM XM)) (show (XM ⊗ XM).obj.obj U from (x₁, x₂))) =
      (show M.val.obj U from x₁) + (show M.val.obj U from x₂)
    rw [hp, h]
  have hsmul_mor : prod.lift (fst SR XM) (snd SR XM) ≫
      Stacks.CategoryTheory.Sheaf.moduleSMulHom (Stacks.SheafOfModules.Tensor.ringSheaf B') M =
      Sheaf.moduleSheafScalarAction B' M := by
    ext U ⟨r, x⟩
    have h := Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_moduleSMulHom
      (Stacks.SheafOfModules.Tensor.ringSheaf B') M U r x
    have hp := sectionsProdLift_eq SR XM U r x
    change (Stacks.CategoryTheory.Sheaf.sectionsFunctor K U).map
      (Stacks.CategoryTheory.Sheaf.moduleSMulHom (Stacks.SheafOfModules.Tensor.ringSheaf B') M)
      ((Stacks.CategoryTheory.Sheaf.sectionsFunctor K U).map
        (prod.lift (fst SR XM) (snd SR XM)) (show (SR ⊗ XM).obj.obj U from (r, x))) =
      (show B'.obj.obj U from r) • (show M.val.obj U from x)
    rw [hp, h]
  let eqU (U : Cᵒᵖ) :
      ((Sheaf.moduleDirectImage g).obj M).val.obj U ≃ₗ[(ringCatSheaf B).obj.obj U]
        ((Stacks.Sheaves.RingedToposModules.pushforwardModules f).obj M).val.obj U :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun x₁ x₂ => by
        have hcomp := prodComparison_eq g.geometric.R XM XM U x₁ x₂
        have h1 := congrArg (fun h => (g.geometric.R.map h).hom.app U
          ((μ g.geometric.R XM XM).hom.app U
            (show (g.geometric.R.obj XM ⊗ g.geometric.R.obj XM).obj.obj U from (x₁, x₂))))
          hadd_mor
        rw [g.geometric.R.map_comp] at h1
        exact h1.symm.trans (congrArg
          ((g.geometric.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map
            (Stacks.CategoryTheory.Sheaf.moduleAddHom
              (Stacks.SheafOfModules.Tensor.ringSheaf B') M)) hcomp)
      map_smul' := fun r x => by
        let M' : SheafOfModules.{w} (Stacks.SheafOfModules.Tensor.ringSheaf X.O) := M
        have hsm := Stacks.Sheaves.RingedToposModules.pushforwardModules_smul f M' U r x
        have hr : (Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map
            ((sheafCompose J (forget RingCat.{w})).map f.fSharp) r =
            (b_dir.hom.app U).hom r := heR U ((b_dir.hom.app U).hom r)
        have hcomp := prodComparison_eq g.geometric.R SR XM U ((b_dir.hom.app U).hom r) x
        have h1 := congrArg (fun h => (g.geometric.R.map h).hom.app U
          ((μ g.geometric.R SR XM).hom.app U
            (show (g.geometric.R.obj SR ⊗ g.geometric.R.obj XM).obj.obj U from
              ((b_dir.hom.app U).hom r, x)))) hsmul_mor
        rw [g.geometric.R.map_comp] at h1
        have h2 := h1.symm.trans (congrArg
          ((g.geometric.R ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map
            (Stacks.CategoryTheory.Sheaf.moduleSMulHom
              (Stacks.SheafOfModules.Tensor.ringSheaf B') M)) hcomp)
        exact h2.trans (by rw [← hr]; exact hsm.symm) }
  exact (SheafOfModules.fullyFaithfulForget (ringCatSheaf B)).preimageIso
    (PresheafOfModules.isoMk (fun U => (eqU U).toModuleIso) (fun _ _ _ => by ext x; rfl))

private noncomputable def eDirOf : Sheaf.moduleDirectImage g ≅
    Stacks.Sheaves.RingedToposModules.pushforwardModules (ringedHomOf g) :=
  NatIso.ofComponents (dirIsoObjOf g) (fun {M₁ M₂} h => by
    apply (SheafOfModules.fullyFaithfulForget (ringCatSheaf B)).map_injective
    ext U x; rfl)

private noncomputable def ePullOf : Sheaf.modulePullback B B' g ≅ (ringedHomOf g).pullbackModules :=
  Adjunction.leftAdjointUniq (Sheaf.modulePullbackDirectImageAdjunction B B' g)
    ((Stacks.Sheaves.RingedToposModules.pullbackAdjPushforwardModules (ringedHomOf g)).ofNatIsoRight
      (eDirOf g).symm)

private theorem ePullOf_counit (M : SheafOfModules.{w} (ringCatSheaf B')) :
    (ePullOf g).inv.app ((Sheaf.moduleDirectImage g).obj M) ≫
        (Sheaf.modulePullbackDirectImageAdjunction B B' g).counit.app M =
      (ringedHomOf g).pullbackModules.map ((eDirOf g).hom.app M) ≫
        (Stacks.Sheaves.RingedToposModules.pullbackAdjPushforwardModules (ringedHomOf g)).counit.app
          M := by
  unfold ePullOf
  rw [Adjunction.leftAdjointUniq_inv_app, Adjunction.leftAdjointUniq_hom_app_counit]
  rfl

private noncomputable def ePullStalkOf (p : K.Point.{w}) (q : J.Point.{w})
    (e_stalk : q.sheafFiber (A := Type w) ≅ g.geometric.L ⋙ p.sheafFiber (A := Type w)) :
    Sheaf.modulePullback B B' g ⋙ Stacks.sheafModuleFiberOfCommRing p B' ≅
      Stacks.sheafModuleFiberOfCommRing q B ⋙ ModuleCat.extendScalars.{w}
        (Stacks.Sheaves.StalkPullback.stalkRingMap (ringedHomOf g) p q e_stalk) :=
  Functor.isoWhiskerRight (ePullOf g) (Stacks.sheafModuleFiberOfCommRing p B') ≪≫
    Stacks.Sheaves.StalkPullback.stalkFunctorIso (ringedHomOf g) p q e_stalk

private theorem stalkRingMap_eq_of (p : K.Point.{w}) (q : J.Point.{w})
    (e_stalk : q.sheafFiber (A := Type w) ≅ g.geometric.L ⋙ p.sheafFiber (A := Type w))
    (β : (q.presheafFiber (A := CommRingCat.{w})).obj B.obj →+*
      (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj)
    (hβ : ∀ (V : C) (y : q.fiber.obj V) (r : B.obj.obj (op V)),
      β ((q.toPresheafFiber V y B.obj).hom r) =
        (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app B'.obj
          ((p.sheafFiber (A := Type w)).map
            (g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj B'))
            (e_stalk.hom.app (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj B'))
              (q.toPresheafFiber V y
                (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj B')).obj
                (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
                  B B' g.structureMap).hom.app (op V) r))))) :
    β = Stacks.Sheaves.StalkPullback.stalkRingMap (ringedHomOf g) p q e_stalk := by

  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteProducts g.geometric.L := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  let X : Stacks.AlgebraicGeometry.RingedSite.{w, w, w} := ⟨D, K, B'⟩
  let Y : Stacks.AlgebraicGeometry.RingedSite.{w, w, w} := ⟨C, J, B⟩
  let toTopos := toToposOf g
  let b_dir := bDirOf g
  let fSharpInv := fSharpInvOf g
  let fSharpDir := fSharpDirOf g
  have heR := ringTransportIso_apply g.geometric.R B'
  have heLinv := ringTransportIso_inv_app g.geometric.L B

  let f := ringedHomOf g

  refine RingHom.ext fun z => ?_
  obtain ⟨V, y, r, rfl⟩ := q.toPresheafFiber_jointly_surjective (P := B.obj) z
  rw [hβ V y r]
  -- Compute `stalkRingMap f p q e_stalk (q.toPresheafFiber V y B.obj r)`:
  have hcomp_ring : ∀ (u : (p.sheafFiber (A := Type w)).obj
      ((sheafCompose K (forget CommRingCat.{w})).obj B')),
      (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app B'.obj u =
        (Stacks.commRingPresheafFiberIso p B'.obj).hom.hom
          (Stacks.Sheaves.StalkTransport.ringStalkComparison p
            (Stacks.SheafOfModules.Tensor.ringSheaf B') u) := by
    intro u
    obtain ⟨U, v, t, rfl⟩ := p.toPresheafFiber_jointly_surjective
      (P := ((sheafCompose K (forget CommRingCat.{w})).obj B').obj) u
    have h1 := ConcreteCategory.congr_hom
      (p.toPresheafFiber_presheafFiberCompIso_hom_app (forget CommRingCat.{w}) U v B'.obj) t
    have hL : (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app B'.obj
        (p.toPresheafFiber U v ((sheafCompose K (forget CommRingCat.{w})).obj B').obj t) =
        p.toPresheafFiber U v B'.obj t := h1
    have hR1 := Stacks.Sheaves.StalkTransport.ringStalkComparison_germ p
      (Stacks.SheafOfModules.Tensor.ringSheaf B') U v t
    have hR2 := ConcreteCategory.congr_hom
      (p.toPresheafFiber_presheafFiberCompIso_hom_app
        (forget₂ CommRingCat.{w} RingCat.{w}) U v B'.obj) t
    exact hL.trans ((congrArg (Stacks.commRingPresheafFiberIso p B'.obj).hom.hom hR1).trans hR2).symm
  have hq_ring :
      (Stacks.Sheaves.StalkPullback.commRingStalkEquiv f p q e_stalk)
        ((q.toPresheafFiber V y B.obj).hom r) =
      (Stacks.commRingPresheafFiberIso p
          (Stacks.Sheaves.StalkPullback.inverseImageStructure f)).hom.hom
        (Stacks.Sheaves.StalkTransport.ringStalkComparison p
          (Stacks.Sheaves.StalkPullback.inverseImageStructureRing f)
          (e_stalk.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj B)
            (q.toPresheafFiber V y ((sheafCompose J (forget CommRingCat.{w})).obj B).obj r))) := by
    refine congrArg (Stacks.commRingPresheafFiberIso p
      (Stacks.Sheaves.StalkPullback.inverseImageStructure f)).hom.hom ?_
    have hq1 : (Stacks.commRingPresheafFiberIso q B.obj).ringCatIsoToRingEquiv.symm
        ((q.toPresheafFiber V y B.obj).hom r) =
        (q.toPresheafFiber V y (Stacks.SheafOfModules.Tensor.ringSheaf B).obj).hom r :=
      Stacks.CategoryTheory.Sheaf.commRingSheafFiberIso_inv_toPresheafFiber J q B V y r
    have hq2 := Stacks.Sheaves.StalkTransport.ringStalkComparison_germ q
      (Stacks.SheafOfModules.Tensor.ringSheaf B) V y r
    refine (congrArg (Stacks.Sheaves.StalkInverseImage.stalkRingEquiv f.toToposHom
      (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) p q e_stalk) hq1).trans ?_
    refine (congrArg (Stacks.Sheaves.StalkInverseImage.stalkRingEquiv f.toToposHom
      (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) p q e_stalk) hq2.symm).trans ?_
    refine (Stacks.Sheaves.StalkInverseImage.stalkRingEquiv_apply _ _ _ _ _ _).trans ?_
    exact congrArg (fun u => Stacks.Sheaves.StalkTransport.ringStalkComparison p
      (Stacks.Sheaves.StalkPullback.inverseImageStructureRing f) (e_stalk.hom.app _ u))
      (Equiv.ofBijective_symm_apply_apply _
        (Stacks.Sheaves.StalkTransport.bijective_ringStalkComparison q
          (Stacks.SheafOfModules.Tensor.ringSheaf B)) _)
  change _ = (Stacks.Sheaves.StalkPullback.fSharpStalk f p)
    (Stacks.Sheaves.StalkPullback.commRingStalkEquiv f p q e_stalk
      ((q.toPresheafFiber V y B.obj).hom r))
  rw [hq_ring, Stacks.Sheaves.StalkPullback.fSharpStalk_commRingPresheafFiberIso_ringStalkComparison,
    hcomp_ring]
  congr 2
  -- Show `p.sheafFiber.map f.fSharpInverseImage (e_stalk.hom (q.germ r)) = p.sheafFiber.map counit (e_stalk.hom (q.germ (b_dir r)))`!
  have hadj : (sheafCompose K (forget RingCat.{w})).map f.fSharpInverseImage =
      g.geometric.L.map ((sheafCompose J (forget RingCat.{w})).map f.fSharp) ≫
        g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj B') := by
    have h := (congrArg (toTopos.adj.homEquiv _ _).symm f.fSharp_adjunct).trans
      (Equiv.symm_apply_apply _ _)
    exact h.symm.trans (Adjunction.homEquiv_counit _ _ _ _)
  have hfdir_eq : (sheafCompose J (forget RingCat.{w})).map f.fSharp =
      (sheafCompose J (forget CommRingCat.{w})).map b_dir := by
    ext U x; exact heR U _
  rw [hadj, hfdir_eq, Functor.map_comp]
  change _ = (p.sheafFiber (A := Type w)).map (g.geometric.adj.counit.app _)
    ((p.sheafFiber (A := Type w)).map (g.geometric.L.map ((sheafCompose J (forget CommRingCat.{w})).map b_dir))
      (e_stalk.hom.app _ (q.toPresheafFiber V y ((sheafCompose J (forget CommRingCat.{w})).obj B).obj r)))
  congr 1
  have hnat := ConcreteCategory.congr_hom
    (e_stalk.hom.naturality ((sheafCompose J (forget CommRingCat.{w})).map b_dir))
    (q.toPresheafFiber V y ((sheafCompose J (forget CommRingCat.{w})).obj B).obj r)
  exact (congrArg (e_stalk.hom.app _)
    (q.toPresheafFiber_naturality_apply
      ((sheafCompose J (forget CommRingCat.{w})).map b_dir).hom V y r).symm).trans hnat

end Construction

section MainAux

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w})]
    [J.HasSheafCompose (forget AddCommGrpCat.{w})] [K.HasSheafCompose (forget AddCommGrpCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (g : Sheaf.RingedToposMorphism B B')
    (a : (Sheaf.ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (Sheaf.ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    (p : K.Point.{w}) (q : J.Point.{w})
    (e_stalk : q.sheafFiber (A := Type w) ≅ g.geometric.L ⋙ p.sheafFiber (A := Type w))

include φ φ' g a comm p q e_stalk

private theorem hstepCounit_aux
    (r : ℕ) (V : C) (y : q.fiber.obj V) (U : D) (z : p.fiber.obj U)
    (sU : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (hsU : p.toPresheafFiber U z
        (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj sU =
      e_stalk.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))
        (q.toPresheafFiber V y ((presheafToSheaf J (Type w)).obj (yoneda.obj V)).obj
          ((toSheafify J (yoneda.obj V)).app (op V) (𝟙 V))))
    (x : ((presheafCotangentAugmentedStages φ.hom).obj
      (op (SimplexCategory.mk r))).left.right.obj (op V)) :
    let F := Sheaf.modulePullback B B' g
    let adj : F ⊣ Sheaf.moduleDirectImage g :=
      Sheaf.modulePullbackDirectImageAdjunction B B' g
    let H := Sheaf.modulePullback_preserves_kflat_and_quasi_iso B B' g
    letI : F.Additive := H.choose
    let k := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose
    let s := cotangentSimplicialModuleOfSheafMap.{w} φ
    let t := cotangentSimplicialModuleOfSheafMap.{w} φ'
    let l : s ⋙ F ⟶ t := (adj.whiskerRight _).homEquiv s t |>.symm k
    let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
    let L := (AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj s
    let m := (E.app s).hom ≫
      (AlgebraicTopology.alternatingFaceMapComplex (SheafOfModules.{w} (ringCatSheaf B'))).map l
    let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
      (ComplexShape.embeddingDownNat.extendFunctor
        (SheafOfModules.{w} (ringCatSheaf B'))).map m
    let f := ringedHomOf g
    let β := Stacks.Sheaves.StalkPullback.stalkRingMap f p q e_stalk
    let ePullStalk := ePullStalkOf g p q e_stalk
    let Bq := (q.presheafFiber (A := CommRingCat.{w})).obj B.obj
    let Bp := (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj
    letI : Algebra Bq Bp := β.toAlgebra
    let wk : (Stacks.sheafModuleFiberOfCommRing q B).obj
        ((Sheaf.moduleDirectImage g).obj (t.obj (op ⦋r⦌))) :=
      Stacks.toPresheafModuleFiber q ((Sheaf.moduleDirectImage g).obj (t.obj (op ⦋r⦌))).val V y
        ((k.app (op ⦋r⦌)).val.app (op V) (cotangentSheafGenerator φ r V x))
    (Stacks.sheafModuleFiberOfCommRing p B').map
        (adj.counit.app (t.obj (op ⦋r⦌)))
        (ePullStalk.inv.app ((Sheaf.moduleDirectImage g).obj (t.obj (op ⦋r⦌)))
          ((1 : Bp) ⊗ₜ[Bq, β] wk)) =
      Stacks.toPresheafModuleFiber p (t.obj (op ⦋r⦌)).val U z
        (evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
            sheafCompose K (forget AddCommGrpCat.{w})).obj (t.obj (op ⦋r⦌)))
          g.geometric sU
          ((k.app (op ⦋r⦌)).val.app (op V) (cotangentSheafGenerator φ r V x))) := by
  intro F adj H k s t l E L m n f β ePullStalk Bq Bp wk
  letI : F.Additive := H.choose
  have heval_germ := evalGerm_aux g p q e_stalk
  let wk' : (Stacks.sheafModuleFiberOfCommRing q B).obj
      ((Stacks.Sheaves.RingedToposModules.pushforwardModules f).obj (t.obj (op ⦋r⦌))) :=
    Stacks.toPresheafModuleFiber q
      ((Stacks.Sheaves.RingedToposModules.pushforwardModules f).obj (t.obj (op ⦋r⦌))).val
      V y ((k.app (op ⦋r⦌)).val.app (op V) (cotangentSheafGenerator φ r V x))
  have hcounit_eq :
      (ePullOf g).inv.app ((Sheaf.moduleDirectImage g).obj (t.obj (op ⦋r⦌))) ≫
        adj.counit.app (t.obj (op ⦋r⦌)) =
      f.pullbackModules.map ((eDirOf g).hom.app (t.obj (op ⦋r⦌))) ≫
        (Stacks.Sheaves.RingedToposModules.pullbackAdjPushforwardModules f).counit.app
          (t.obj (op ⦋r⦌)) := by
    exact ePullOf_counit g _
  -- Rewrite `ePullStalk.inv = stalkFunctorIso.inv ≫ stalk_p.map (ePullOf g).inv`
  dsimp only [ePullStalk, ePullStalkOf, Iso.trans_inv, Functor.isoWhiskerRight_inv, NatTrans.comp_app,
    Functor.whiskerRight_app]
  erw [ModuleCat.comp_apply, ← ModuleCat.comp_apply
    ((Stacks.sheafModuleFiberOfCommRing p B').map
      ((ePullOf g).inv.app ((Sheaf.moduleDirectImage g).obj (t.obj (op ⦋r⦌))))),
    ← Functor.map_comp, hcounit_eq, Functor.map_comp, ModuleCat.comp_apply]
  -- Pull `f.pullbackModules.map ((eDirOf g).hom.app _)` across `stalkFunctorIso.inv`:
  have hnat_dir := (NatTrans.naturality_apply
    (Stacks.Sheaves.StalkPullback.stalkFunctorIso f p q e_stalk).inv
    ((eDirOf g).hom.app (t.obj (op ⦋r⦌))) ((1 : Bp) ⊗ₜ[Bq, β] wk)).symm
  erw [hnat_dir]
  -- Note `(eDirOf g).hom.app _` is the identity on underlying sections!
  have heDir_germ : ((ModuleCat.extendScalars.{w} β).map
      ((Stacks.sheafModuleFiberOfCommRing q B).map ((eDirOf g).hom.app (t.obj (op ⦋r⦌)))))
      ((1 : Bp) ⊗ₜ[Bq, β] wk) =
      (1 : Bp) ⊗ₜ[Bq, β] wk' := by
    have h1 := Stacks.toPresheafModuleFiber_naturality q
      ((eDirOf g).hom.app (t.obj (op ⦋r⦌))).val V y
      ((k.app (op ⦋r⦌)).val.app (op V) (cotangentSheafGenerator φ r V x))
    have h2 : (Stacks.sheafModuleFiberOfCommRing q B).map
        ((eDirOf g).hom.app (t.obj (op ⦋r⦌))) wk = wk' := h1.trans rfl
    change (1 : Bp) ⊗ₜ[Bq, β] ((Stacks.sheafModuleFiberOfCommRing q B).map
      ((eDirOf g).hom.app (t.obj (op ⦋r⦌))) wk) = _
    rw [h2]
  erw [heDir_germ]
  -- Apply `sheafModuleFiberOfCommRing_map_counit_stalkFunctorIso_inv_app_one_tmul_germ`!
  erw [Stacks.Sheaves.StalkPullback.sheafModuleFiberOfCommRing_map_counit_stalkFunctorIso_inv_app_one_tmul_germ
    f p q e_stalk _ rfl (t.obj (op ⦋r⦌)) V y
    ((k.app (op ⦋r⦌)).val.app (op V) (cotangentSheafGenerator φ r V x))]
  -- Apply our `evaluateDirectImageSection` magic identity `heval_germ`!
  erw [heval_germ _ V y U z sU hsU]
  exact Stacks.Sheaves.StalkTransport.moduleStalkComparison_germ p
    (Stacks.SheafOfModules.Tensor.ringSheaf B') (t.obj (op ⦋r⦌)) U z _

private theorem hLHS2_aux
    (r : ℕ) (V : C) (y : q.fiber.obj V) (U : D) (z : p.fiber.obj U)
    (sU : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (hsU : p.toPresheafFiber U z
        (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj sU =
      e_stalk.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))
        (q.toPresheafFiber V y ((presheafToSheaf J (Type w)).obj (yoneda.obj V)).obj
          ((toSheafify J (yoneda.obj V)).app (op V) (𝟙 V))))
    (x : ((presheafCotangentAugmentedStages φ.hom).obj
      (op (SimplexCategory.mk r))).left.right.obj (op V)) :
    let F := Sheaf.modulePullback B B' g
    let adj : F ⊣ Sheaf.moduleDirectImage g :=
      Sheaf.modulePullbackDirectImageAdjunction B B' g
    let H := Sheaf.modulePullback_preserves_kflat_and_quasi_iso B B' g
    letI : F.Additive := H.choose
    let k := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose
    let s := cotangentSimplicialModuleOfSheafMap.{w} φ
    let t := cotangentSimplicialModuleOfSheafMap.{w} φ'
    let l : s ⋙ F ⟶ t := (adj.whiskerRight _).homEquiv s t |>.symm k
    let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
    let L := (AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj s
    let m := (E.app s).hom ≫
      (AlgebraicTopology.alternatingFaceMapComplex (SheafOfModules.{w} (ringCatSheaf B'))).map l
    let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
      (ComplexShape.embeddingDownNat.extendFunctor
        (SheafOfModules.{w} (ringCatSheaf B'))).map m
    let f := ringedHomOf g
    let β := Stacks.Sheaves.StalkPullback.stalkRingMap f p q e_stalk
    let ePullStalk := ePullStalkOf g p q e_stalk
    let Bq := (q.presheafFiber (A := CommRingCat.{w})).obj B.obj
    let Bp := (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj
    letI : Algebra Bq Bp := β.toAlgebra
    let v : (Stacks.sheafModuleFiberOfCommRing q B).obj
        ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(r : ℤ))) := Stacks.toPresheafModuleFiber q
      ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(r : ℤ))).val V y
      (cotangentComplexSheafGenerator φ r V x)
    (Stacks.sheafModuleFiberOfCommRing p B').map (n.f (-(r : ℤ)))
          (ePullStalk.inv.app ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(r : ℤ)))
            ((1 : Bp) ⊗ₜ[Bq, β] v)) =
        Stacks.toPresheafModuleFiber p
          ((cotangentCochainComplexOfSheafMap.{w} φ').X (-(r : ℤ))).val U z
          (cotangentComplexSheafGenerator φ' r U
            ((PresheafPolynomial.stageEquiv φ'.hom (op U) (r + 1)).symm
              (TauCeti.PolynomialResolution.map
                (B := sectionsAlgebra J φ (op V)) (C := sectionsAlgebra K φ' (op U))
                (cotangentPulledBackRingSections g.geometric a sU)
                (cotangentPulledBackRingSections g.geometric g.structureMap sU) (r + 1)
                (PresheafPolynomial.stageEquiv φ.hom (op V) (r + 1) x)))) := by
  intro F adj H k s t l E L m n f β ePullStalk Bq Bp v
  letI : F.Additive := H.choose
  let eDir := eDirOf g
  let ePull := ePullOf g
  let b_dir := bDirOf g
  have heval_germ := evalGerm_aux g p q e_stalk

  let eExt := L.extendXIso ComplexShape.embeddingDownNat (ComplexShape.embeddingDownNat_f r)
  let L' := (AlgebraicTopology.alternatingFaceMapComplex
    (SheafOfModules.{w} (ringCatSheaf B'))).obj t
  let eExt' := L'.extendXIso ComplexShape.embeddingDownNat (ComplexShape.embeddingDownNat_f r)
  have hn_f : n.f (-(r : ℤ)) =
      F.map eExt.hom ≫ F.map (k.app (op ⦋r⦌)) ≫ adj.counit.app (t.obj (op ⦋r⦌)) ≫
        eExt'.inv := by
    dsimp only [n, m, HomologicalComplex.comp_f]
    rw [HomologicalComplex.mapExtendCanonicalIso_hom_f F L ComplexShape.embeddingDownNat
      (ComplexShape.embeddingDownNat_f r)]
    have hext_map : ((ComplexShape.embeddingDownNat.extendFunctor
        (SheafOfModules.{w} (ringCatSheaf B'))).map
        ((E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map l)).f (-(r : ℤ)) =
        (((F.mapHomologicalComplex _).obj L).extendXIso ComplexShape.embeddingDownNat
          (ComplexShape.embeddingDownNat_f r)).hom ≫
        (l.app (op ⦋r⦌)) ≫ eExt'.inv := by
      change (HomologicalComplex.extendMap _ ComplexShape.embeddingDownNat).f (-(r : ℤ)) = _
      rw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingDownNat
        (ComplexShape.embeddingDownNat_f r)]
      simp only [HomologicalComplex.comp_f,
        AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso_hom_app_f,
        Category.id_comp]
      rfl
    rw [hext_map, Category.assoc, Iso.inv_hom_id_assoc]
    have hl_app : l.app (op ⦋r⦌) = F.map (k.app (op ⦋r⦌)) ≫ adj.counit.app (t.obj (op ⦋r⦌)) := by
      change (adj.homEquiv (s.obj (op ⦋r⦌)) (t.obj (op ⦋r⦌))).symm (k.app (op ⦋r⦌)) = _
      exact Adjunction.homEquiv_counit adj _ _ (k.app (op ⦋r⦌))
    rw [hl_app, Category.assoc]
  rw [hn_f]
  simp only [Functor.map_comp, ModuleCat.comp_apply]
  -- Pull `F.map (eExt.hom ≫ k.app (op ⦋r⦌))` across `ePullStalk.inv`:
  -- Naturality of a transformation of module-valued functors, applied elementwise
  -- (`NatTrans.naturality_apply`), stated over abstract functors so unification stays cheap.
  have nat_apply : ∀ {𝒞 : Type _} [Category 𝒞] {S : Type _} [Ring S]
      (G H : 𝒞 ⥤ ModuleCat.{w} S) (η : G ⟶ H) {X Y : 𝒞} (f : X ⟶ Y) (x : G.obj X),
      H.map f (η.app X x) = η.app Y (G.map f x) :=
    fun _ _ η _ _ f x => (NatTrans.naturality_apply η f x).symm
  have hnat1 : (Stacks.sheafModuleFiberOfCommRing p B').map (F.map eExt.hom)
      (ePullStalk.inv.app _ ((1 : Bp) ⊗ₜ[Bq, β] v)) =
      ePullStalk.inv.app _ ((ModuleCat.extendScalars.{w} β).map
        ((Stacks.sheafModuleFiberOfCommRing q B).map eExt.hom) ((1 : Bp) ⊗ₜ[Bq, β] v)) :=
    nat_apply (Stacks.sheafModuleFiberOfCommRing q B ⋙ ModuleCat.extendScalars.{w} β)
      (F ⋙ Stacks.sheafModuleFiberOfCommRing p B') ePullStalk.inv eExt.hom
      ((1 : Bp) ⊗ₜ[Bq, β] v)
  have hnat2 : (Stacks.sheafModuleFiberOfCommRing p B').map (F.map (k.app (op ⦋r⦌)))
      (ePullStalk.inv.app (L.X r) (((ModuleCat.extendScalars.{w} β).map
        ((Stacks.sheafModuleFiberOfCommRing q B).map eExt.hom)) ((1 : Bp) ⊗ₜ[Bq, β] v))) =
      ePullStalk.inv.app _ ((ModuleCat.extendScalars.{w} β).map
        ((Stacks.sheafModuleFiberOfCommRing q B).map (k.app (op ⦋r⦌)))
        (((ModuleCat.extendScalars.{w} β).map
          ((Stacks.sheafModuleFiberOfCommRing q B).map eExt.hom)) ((1 : Bp) ⊗ₜ[Bq, β] v))) :=
    nat_apply (Stacks.sheafModuleFiberOfCommRing q B ⋙ ModuleCat.extendScalars.{w} β)
      (F ⋙ Stacks.sheafModuleFiberOfCommRing p B') ePullStalk.inv (k.app (op ⦋r⦌))
      (((ModuleCat.extendScalars.{w} β).map
        ((Stacks.sheafModuleFiberOfCommRing q B).map eExt.hom)) ((1 : Bp) ⊗ₜ[Bq, β] v))
  change (Stacks.sheafModuleFiberOfCommRing p B').map eExt'.inv
    ((Stacks.sheafModuleFiberOfCommRing p B').map (adj.counit.app (t.obj (op ⦋r⦌)))
      ((Stacks.sheafModuleFiberOfCommRing p B').map (F.map (k.app (op ⦋r⦌)))
        ((Stacks.sheafModuleFiberOfCommRing p B').map (F.map eExt.hom)
          (ePullStalk.inv.app _ ((1 : Bp) ⊗ₜ[Bq, β] v))))) = _
  rw [hnat1, hnat2]
  let wk : (Stacks.sheafModuleFiberOfCommRing q B).obj
      ((Sheaf.moduleDirectImage g).obj (t.obj (op ⦋r⦌))) :=
    Stacks.toPresheafModuleFiber q ((Sheaf.moduleDirectImage g).obj (t.obj (op ⦋r⦌))).val V y
      ((k.app (op ⦋r⦌)).val.app (op V) (cotangentSheafGenerator φ r V x))
  let wk' : (Stacks.sheafModuleFiberOfCommRing q B).obj
      ((Stacks.Sheaves.RingedToposModules.pushforwardModules f).obj (t.obj (op ⦋r⦌))) :=
    Stacks.toPresheafModuleFiber q
      ((Stacks.Sheaves.RingedToposModules.pushforwardModules f).obj (t.obj (op ⦋r⦌))).val
      V y ((k.app (op ⦋r⦌)).val.app (op V) (cotangentSheafGenerator φ r V x))
  -- Compute `(stalk_q.map eExt.hom) v = toPresheafModuleFiber q _ V y (cotangentSheafGenerator φ r V x)`:
  have hv1 : (Stacks.sheafModuleFiberOfCommRing q B).map eExt.hom v =
      Stacks.toPresheafModuleFiber q (s.obj (op ⦋r⦌)).val V y
        (cotangentSheafGenerator φ r V x) := by
    refine (Stacks.toPresheafModuleFiber_naturality q eExt.hom.val V y _).trans ?_
    congr 1
    rw [cotangentComplexSheafGenerator_eq]
    exact congrArg (fun h => h.val.app (op V) (cotangentSheafGenerator φ r V x))
      eExt.inv_hom_id
  have hv2 : (Stacks.sheafModuleFiberOfCommRing q B).map (k.app (op ⦋r⦌))
      ((Stacks.sheafModuleFiberOfCommRing q B).map eExt.hom v) =
      wk := by
    rw [hv1]
    exact Stacks.toPresheafModuleFiber_naturality q (k.app (op ⦋r⦌)).val V y _
  have htmul1 : ((ModuleCat.extendScalars.{w} β).map
      ((Stacks.sheafModuleFiberOfCommRing q B).map (k.app (op ⦋r⦌))))
      (((ModuleCat.extendScalars.{w} β).map
        ((Stacks.sheafModuleFiberOfCommRing q B).map eExt.hom)) ((1 : Bp) ⊗ₜ[Bq, β] v)) =
      (1 : Bp) ⊗ₜ[Bq, β] wk := by
    rw [← hv2]
    rfl
  rw [htmul1]
  have hstep_counit := hstepCounit_aux φ φ' g a comm p q e_stalk r V y U z sU hsU x
  erw [hstep_counit, (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose_spec.1 r V U sU x]
  rw [cotangentComplexSheafGenerator_eq]
  exact Stacks.toPresheafModuleFiber_naturality p eExt'.inv.val U z _

private theorem hRHS_aux
    (α : (q.presheafFiber (A := CommRingCat.{w})).obj A.obj →+*
      (p.presheafFiber (A := CommRingCat.{w})).obj A'.obj)
    (β : (q.presheafFiber (A := CommRingCat.{w})).obj B.obj →+*
      (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj)
    (hsq : ((p.presheafFiber (A := CommRingCat.{w})).map φ'.hom).hom.comp α =
      β.comp ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom)
    (r : ℕ) (V : C) (y : q.fiber.obj V)
    (x : ((presheafCotangentAugmentedStages φ.hom).obj
      (op (SimplexCategory.mk r))).left.right.obj (op V))
    (fq : (Stacks.sheafModuleFiberOfCommRing q B).obj
        ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(r : ℤ))) ⟶
      (Stacks.CommAlgCat.cotangentComplex.{w, w}
        ((q.presheafFiber (A := CommRingCat.{w})).obj A.obj)
        (pointStalkAlgebra J q φ)).X (-(r : ℤ)))
    (hgen : fq (Stacks.toPresheafModuleFiber q
              ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(r : ℤ))).val V y
              (cotangentComplexSheafGenerator φ r V x)) =
          (Stacks.CommAlgCat.cotangentComplex_degreeIso.{w, w}
            ((q.presheafFiber (A := CommRingCat.{w})).obj A.obj)
            (pointStalkAlgebra J q φ) r).inv
            (Stacks.CommAlgCat.cotangentTermDifferential.{w, w}
              ((q.presheafFiber (A := CommRingCat.{w})).obj A.obj)
              (pointStalkAlgebra J q φ) (op (SimplexCategory.mk r))
              ((Stacks.CommAlgCat.squareFunctoriality.{w, w, w}
                (pointGermSquare J q φ V y)).resolution (op (SimplexCategory.mk r))
                (stageToStandardEquiv φ (op V) r x)))) :
    let Aq := (q.presheafFiber (A := CommRingCat.{w})).obj A.obj
    let Ap := (p.presheafFiber (A := CommRingCat.{w})).obj A'.obj
    let Bq := (q.presheafFiber (A := CommRingCat.{w})).obj B.obj
    let Bp := (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj
    letI : Algebra Aq Bq := ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom.toAlgebra
    letI : Algebra Ap Bp := ((p.presheafFiber (A := CommRingCat.{w})).map φ'.hom).hom.toAlgebra
    letI : Algebra Aq Ap := α.toAlgebra
    letI : Algebra Bq Bp := β.toAlgebra
    letI : Algebra Aq Bp :=
      (β.comp ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom).toAlgebra
    haveI : IsScalarTower Aq Ap Bp :=
      IsScalarTower.of_algebraMap_eq fun r => (DFunLike.congr_fun hsq r).symm
    haveI : IsScalarTower Aq Bq Bp := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let φ_alg :=
      Stacks.CommAlgCat.cotangentExtendScalarsComplexMap
          (A := Aq) (A' := Aq) (B := CommAlgCat.of Aq Bq) (B' := CommAlgCat.of Aq Bp)
          (IsScalarTower.toAlgHom Aq Bq Bp) ≫
        Stacks.CommAlgCat.cotangentComplexBaseRingMap.{w} Aq Ap Bp
    let v : (Stacks.sheafModuleFiberOfCommRing q B).obj
        ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(r : ℤ))) := Stacks.toPresheafModuleFiber q
      ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(r : ℤ))).val V y
      (cotangentComplexSheafGenerator φ r V x)
    ((ModuleCat.extendRestrictScalarsAdj.{w} β).homEquiv _ _)
        (((ModuleCat.extendScalars.{w} β).map fq) ≫ φ_alg.f (-(r : ℤ))) v =
      (Stacks.CommAlgCat.cotangentComplex_degreeIso.{w, w} Ap
        (CommAlgCat.of Ap Bp) r).inv
        (Stacks.CommAlgCat.cotangentTermDifferential.{w, w} Ap
          (CommAlgCat.of Ap Bp) (op ⦋r⦌)
          ((Stacks.CommAlgCat.squareFunctoriality.{w, w, w}
            (Stacks.CommAlgCat.AlgebraSquare.comp.{w, w}
              (pointGermSquare J q φ V y)
              { base := α
                map := β
                map_algebraMap := fun r₀ => (DFunLike.congr_fun hsq r₀).symm })).resolution
            (op ⦋r⦌) (stageToStandardEquiv φ (op V) r x))) := by
  intro Aq Ap Bq Bp φ_alg v
  letI : Algebra Aq Bq := ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom.toAlgebra
  letI : Algebra Ap Bp := ((p.presheafFiber (A := CommRingCat.{w})).map φ'.hom).hom.toAlgebra
  letI : Algebra Aq Ap := α.toAlgebra
  letI : Algebra Bq Bp := β.toAlgebra
  letI : Algebra Aq Bp :=
    (β.comp ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom).toAlgebra
  haveI : IsScalarTower Aq Ap Bp :=
    IsScalarTower.of_algebraMap_eq fun r => (DFunLike.congr_fun hsq r).symm
  haveI : IsScalarTower Aq Bq Bp := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hgen' : fq v = _ := hgen
  change (Stacks.CommAlgCat.cotangentComplexBaseRingMap.{w} Aq Ap Bp).f (-(r : ℤ))
    ((Stacks.CommAlgCat.cotangentExtendScalarsComplexMap
        (A := Aq) (A' := Aq) (B := CommAlgCat.of Aq Bq) (B' := CommAlgCat.of Aq Bp)
        (IsScalarTower.toAlgHom Aq Bq Bp)).f (-(r : ℤ))
      ((1 : Bp) ⊗ₜ[Bq, β] (fq v))) = _
  rw [hgen']
  let fAlg : CommAlgCat.of Aq Bq ⟶ CommAlgCat.of Aq Bp :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom Aq Bq Bp)
  erw [Stacks.CommAlgCat.cotangentExtendScalarsComplexMap_one_tmul fAlg (-(r : ℤ))]
  have hstep1 := (Stacks.CommAlgCat.squareFunctoriality.{w, w, w}
    (Stacks.CommAlgCat.idSquare fAlg)).complexMap_differential r
      ((Stacks.CommAlgCat.squareFunctoriality.{w, w, w}
        (pointGermSquare J q φ V y)).resolution (op ⦋r⦌) (stageToStandardEquiv φ (op V) r x))
  have hstep1' := Stacks.CategoryTheory.Sheaf.eq_inv_apply_of_hom_apply_eq'
    (Stacks.CommAlgCat.cotangentComplex_degreeIso.{w, w} Aq (CommAlgCat.of Aq Bp) r) hstep1
  change (Stacks.CommAlgCat.cotangentComplexBaseRingMap.{w} Aq Ap Bp).f (-(r : ℤ))
    ((Stacks.CommAlgCat.squareCotangentComplexMap.{w, w, w}
      (Stacks.CommAlgCat.idSquare fAlg)).f (-(r : ℤ)) _) = _
  first | rw [← hstep1'] | erw [hstep1']
  have hstep2 := Stacks.CommAlgCat.cotangentComplexBaseRingMap_differential.{w} Aq Ap Bp r
    ((Stacks.CommAlgCat.squareFunctoriality.{w, w, w}
      (Stacks.CommAlgCat.idSquare fAlg)).resolution (op ⦋r⦌)
      ((Stacks.CommAlgCat.squareFunctoriality.{w, w, w}
        (pointGermSquare J q φ V y)).resolution (op ⦋r⦌) (stageToStandardEquiv φ (op V) r x)))
  have hstep2' := Stacks.CategoryTheory.Sheaf.eq_inv_apply_of_hom_apply_eq'
    (Stacks.CommAlgCat.cotangentComplex_degreeIso.{w, w} Ap (CommAlgCat.of Ap Bp) r) hstep2
  first | rw [← hstep2'] | erw [hstep2']
  congr 2
  -- Combine the three `standardResolutionSquareMap`s into one `AlgebraSquare.comp`!
  change (Stacks.CommAlgCat.standardResolutionSquareMap.{w, w, w}
      (Stacks.CommAlgCat.displaySquare₂.{w} Aq Ap Bp) (op ⦋r⦌))
      ((Stacks.CommAlgCat.standardResolutionSquareMap.{w, w, w}
        (Stacks.CommAlgCat.idSquare fAlg) (op ⦋r⦌))
        ((Stacks.CommAlgCat.standardResolutionSquareMap.{w, w, w}
          (pointGermSquare J q φ V y) (op ⦋r⦌)) (stageToStandardEquiv φ (op V) r x))) = _
  rw [← RingHom.comp_apply, ← Stacks.CommAlgCat.standardResolutionSquareMap_comp,
    ← RingHom.comp_apply, ← Stacks.CommAlgCat.standardResolutionSquareMap_comp]
  first
    | (congr 2; done)
    | (refine Stacks.CommAlgCat.AlgebraSquare.ext_of_eq ?_ ?_ <;> (ext _; try rfl))
    | (congr 1; refine Stacks.CommAlgCat.AlgebraSquare.ext_of_eq ?_ ?_ <;> (ext _; try rfl))

private theorem hfinal_aux
    (α : (q.presheafFiber (A := CommRingCat.{w})).obj A.obj →+*
      (p.presheafFiber (A := CommRingCat.{w})).obj A'.obj)
    (β : (q.presheafFiber (A := CommRingCat.{w})).obj B.obj →+*
      (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj)
    (hα : ∀ (V : C) (y : q.fiber.obj V) (r : A.obj.obj (op V)),
      α ((q.toPresheafFiber V y A.obj).hom r) =
        (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app A'.obj
          ((p.sheafFiber (A := Type w)).map
            (g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj A'))
            (e_stalk.hom.app (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A'))
              (q.toPresheafFiber V y
                (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A')).obj
                (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
                  A A' a).hom.app (op V) r)))))
    (hβ : ∀ (V : C) (y : q.fiber.obj V) (r : B.obj.obj (op V)),
      β ((q.toPresheafFiber V y B.obj).hom r) =
        (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app B'.obj
          ((p.sheafFiber (A := Type w)).map
            (g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj B'))
            (e_stalk.hom.app (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj B'))
              (q.toPresheafFiber V y
                (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj B')).obj
                (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
                  B B' g.structureMap).hom.app (op V) r)))))
    (hsq : ((p.presheafFiber (A := CommRingCat.{w})).map φ'.hom).hom.comp α =
      β.comp ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom)
    (r : ℕ) (V : C) (y : q.fiber.obj V) (U : D) (z : p.fiber.obj U)
    (sU : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (hsU : p.toPresheafFiber U z
        (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj sU =
      e_stalk.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))
        (q.toPresheafFiber V y ((presheafToSheaf J (Type w)).obj (yoneda.obj V)).obj
          ((toSheafify J (yoneda.obj V)).app (op V) (𝟙 V))))
    (x : ((presheafCotangentAugmentedStages φ.hom).obj
      (op (SimplexCategory.mk r))).left.right.obj (op V)) :
    let Aq := (q.presheafFiber (A := CommRingCat.{w})).obj A.obj
    let Ap := (p.presheafFiber (A := CommRingCat.{w})).obj A'.obj
    let Bq := (q.presheafFiber (A := CommRingCat.{w})).obj B.obj
    let Bp := (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj
    letI : Algebra Aq Bq := ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom.toAlgebra
    letI : Algebra Ap Bp := ((p.presheafFiber (A := CommRingCat.{w})).map φ'.hom).hom.toAlgebra
    letI : Algebra Aq Ap := α.toAlgebra
    letI : Algebra Bq Bp := β.toAlgebra
    letI : Algebra Aq Bp :=
      (β.comp ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom).toAlgebra
    haveI : IsScalarTower Aq Ap Bp :=
      IsScalarTower.of_algebraMap_eq fun r => (DFunLike.congr_fun hsq r).symm
    haveI : IsScalarTower Aq Bq Bp := IsScalarTower.of_algebraMap_eq fun _ => rfl
    (Stacks.CommAlgCat.cotangentComplex_degreeIso.{w, w}
            ((p.presheafFiber (A := CommRingCat.{w})).obj A'.obj)
            (pointStalkAlgebra K p φ') r).inv
            (Stacks.CommAlgCat.cotangentTermDifferential.{w, w}
              ((p.presheafFiber (A := CommRingCat.{w})).obj A'.obj)
              (pointStalkAlgebra K p φ') (op (SimplexCategory.mk r))
              ((Stacks.CommAlgCat.squareFunctoriality.{w, w, w}
                (pointGermSquare K p φ' U z)).resolution (op (SimplexCategory.mk r))
                (stageToStandardEquiv φ' (op U)
                  r ((PresheafPolynomial.stageEquiv φ'.hom (op U) (r + 1)).symm
              (TauCeti.PolynomialResolution.map
                (B := sectionsAlgebra J φ (op V)) (C := sectionsAlgebra K φ' (op U))
                (cotangentPulledBackRingSections g.geometric a sU)
                (cotangentPulledBackRingSections g.geometric g.structureMap sU) (r + 1)
                (PresheafPolynomial.stageEquiv φ.hom (op V) (r + 1) x)))))) =
      (Stacks.CommAlgCat.cotangentComplex_degreeIso.{w, w} Ap
        (CommAlgCat.of Ap Bp) r).inv
        (Stacks.CommAlgCat.cotangentTermDifferential.{w, w} Ap
          (CommAlgCat.of Ap Bp) (op ⦋r⦌)
          ((Stacks.CommAlgCat.squareFunctoriality.{w, w, w}
            (Stacks.CommAlgCat.AlgebraSquare.comp.{w, w}
              (pointGermSquare J q φ V y)
              { base := α
                map := β
                map_algebraMap := fun r₀ => (DFunLike.congr_fun hsq r₀).symm })).resolution
            (op ⦋r⦌) (stageToStandardEquiv φ (op V) r x))) := by
  intro Aq Ap Bq Bp
  letI : Algebra Aq Bq := ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom.toAlgebra
  letI : Algebra Ap Bp := ((p.presheafFiber (A := CommRingCat.{w})).map φ'.hom).hom.toAlgebra
  letI : Algebra Aq Ap := α.toAlgebra
  letI : Algebra Bq Bp := β.toAlgebra
  letI : Algebra Aq Bp :=
    (β.comp ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom).toAlgebra
  haveI : IsScalarTower Aq Ap Bp :=
    IsScalarTower.of_algebraMap_eq fun r => (DFunLike.congr_fun hsq r).symm
  haveI : IsScalarTower Aq Bq Bp := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let b_dir := bDirOf g
  have heval_germ := evalGerm_aux g p q e_stalk
  -- Now match LHS and RHS by comparing the two `AlgebraSquare`s via `stageResEquiv_tauCetiMap`!
  let secSq : Stacks.CommAlgCat.AlgebraSquare.{w, w, w} (A.obj.obj (op V)) (A'.obj.obj (op U))
      (sectionsAlgebra J φ (op V)) (sectionsAlgebra K φ' (op U)) :=
    { base := cotangentPulledBackRingSections g.geometric a sU
      map := cotangentPulledBackRingSections g.geometric g.structureMap sU
      map_algebraMap := fun r₀ =>
        (DFunLike.congr_fun
          (cotangentPulledBackRingSections_square g.geometric φ φ' a g.structureMap comm sU)
          r₀).symm }
  rw [stageResEquiv_tauCetiMap φ φ' V U secSq r x]
  congr 2
  change (Stacks.CommAlgCat.standardResolutionSquareMap.{w, w, w}
      (pointGermSquare K p φ' U z) (op ⦋r⦌))
      ((Stacks.CommAlgCat.standardResolutionSquareMap.{w, w, w} secSq (op ⦋r⦌))
        (stageToStandardEquiv φ (op V) r x)) = _
  rw [← RingHom.comp_apply, ← Stacks.CommAlgCat.standardResolutionSquareMap_comp]
  first
    | (refine Stacks.CommAlgCat.AlgebraSquare.ext_of_eq ?_ ?_)
    | (congr 1; refine Stacks.CommAlgCat.AlgebraSquare.ext_of_eq ?_ ?_)
    | (congr 2; refine Stacks.CommAlgCat.AlgebraSquare.ext_of_eq ?_ ?_)
  · ext r₀
    change (p.toPresheafFiber U z A'.obj).hom
        (cotangentPulledBackRingSections g.geometric a sU r₀) =
      α ((q.toPresheafFiber V y A.obj).hom r₀)
    rw [hα V y r₀, heval_germ _ V y U z sU hsU]
    have hsec : cotangentPulledBackRingSections g.geometric a sU r₀ =
        evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj A')
          g.geometric sU
          (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
            A A' a).hom.app (op V) r₀) :=
      (cotangentPulledBackRingSections_exists g.geometric a sU).choose_spec r₀
    rw [hsec]
    have hinv := ConcreteCategory.congr_hom
      (p.toPresheafFiber_presheafFiberCompIso_hom_app (forget CommRingCat.{w}) U z A'.obj)
      (evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj A')
        g.geometric sU
        (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
          A A' a).hom.app (op V) r₀))
    exact hinv.symm
  · ext b₀
    change (p.toPresheafFiber U z B'.obj).hom
        (cotangentPulledBackRingSections g.geometric g.structureMap sU b₀) =
      β ((q.toPresheafFiber V y B.obj).hom b₀)
    rw [hβ V y b₀, heval_germ _ V y U z sU hsU]
    have hsec : cotangentPulledBackRingSections g.geometric g.structureMap sU b₀ =
        evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj B')
          g.geometric sU (b_dir.hom.app (op V) b₀) :=
      (cotangentPulledBackRingSections_exists g.geometric g.structureMap sU).choose_spec b₀
    rw [hsec]
    have hinv := ConcreteCategory.congr_hom
      (p.toPresheafFiber_presheafFiberCompIso_hom_app (forget CommRingCat.{w}) U z B'.obj)
      (evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj B')
        g.geometric sU (b_dir.hom.app (op V) b₀))
    exact hinv.symm


end MainAux

/-- For a commutative square of ringed topoi `(φ, φ', g, a, comm)` and a matched pair of
site points `(p, q, e_stalk)`, the stalk ring maps `α` (induced by `a`) and `β` (induced by
the structure map of `g`) between the presheaf-fiber stalks exist and satisfy: (1) the germ
formula for `α`: on a `q`-germ `(q.toPresheafFiber V y A.obj).hom r`, `α` gives the element
obtained by taking the adjunct of `a` under `ringedInverseDirectAdjunction` at `op V`,
taking its `q`-germ, transporting along `e_stalk.hom.app` at the right-adjoint sheaf,
applying the `p`-sheaf-fiber map of the counit of `g.geometric.adj`, and converting via
`p.presheafFiberCompIso (forget CommRingCat)`; (2) the same germ formula for `β`, with `B`,
`B'` and `g.structureMap` in place of `A`, `A'` and `a`; and (3) the square identity
`(((p.presheafFiber).map φ'.hom).hom).comp α = β.comp (((q.presheafFiber).map φ.hom).hom)`.
The map `β` is the `StacksFrontier` stalk ring map of the ringed hom of `g`; the map `α` is
descended from the germs of pulled-back ring sections along `a`. -/
theorem exists_alpha_beta_stalkRingMaps
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w})]
    [J.HasSheafCompose (forget AddCommGrpCat.{w})] [K.HasSheafCompose (forget AddCommGrpCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (g : Sheaf.RingedToposMorphism B B')
    (a : (Sheaf.ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (Sheaf.ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    (p : K.Point.{w}) (q : J.Point.{w})
    (e_stalk : q.sheafFiber (A := Type w) ≅ g.geometric.L ⋙ p.sheafFiber (A := Type w)) :
    ∃ (α : (q.presheafFiber (A := CommRingCat.{w})).obj A.obj →+*
        (p.presheafFiber (A := CommRingCat.{w})).obj A'.obj)
      (β : (q.presheafFiber (A := CommRingCat.{w})).obj B.obj →+*
        (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj),
      (∀ (V : C) (y : q.fiber.obj V) (r : A.obj.obj (op V)),
        α ((q.toPresheafFiber V y A.obj).hom r) =
          (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app A'.obj
            ((p.sheafFiber (A := Type w)).map
              (g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj A'))
              (e_stalk.hom.app (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A'))
                (q.toPresheafFiber V y
                  (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A')).obj
                  (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
                    A A' a).hom.app (op V) r))))) ∧
      (∀ (V : C) (y : q.fiber.obj V) (r : B.obj.obj (op V)),
        β ((q.toPresheafFiber V y B.obj).hom r) =
          (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app B'.obj
            ((p.sheafFiber (A := Type w)).map
              (g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj B'))
              (e_stalk.hom.app (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj B'))
                (q.toPresheafFiber V y
                  (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj B')).obj
                  (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
                    B B' g.structureMap).hom.app (op V) r))))) ∧
      (((p.presheafFiber (A := CommRingCat.{w})).map φ'.hom).hom.comp α =
        β.comp ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom) := by
  classical
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteProducts g.geometric.L := inferInstance
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  let X : Stacks.AlgebraicGeometry.RingedSite.{w, w, w} := ⟨D, K, B'⟩
  let Y : Stacks.AlgebraicGeometry.RingedSite.{w, w, w} := ⟨C, J, B⟩
  let toTopos := toToposOf g
  let b_dir := bDirOf g
  have heR := ringTransportIso_apply g.geometric.R B'
  have heLinv := ringTransportIso_inv_app g.geometric.L B
  let f := ringedHomOf g
  -- The germ formula for `β := stalkRingMap f p q e_stalk`, as in `stalkRingMap_eq_of`.
  have hβ : ∀ (V : C) (y : q.fiber.obj V) (r : B.obj.obj (op V)),
      (Stacks.Sheaves.StalkPullback.stalkRingMap f p q e_stalk)
          ((q.toPresheafFiber V y B.obj).hom r) =
        (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app B'.obj
          ((p.sheafFiber (A := Type w)).map
            (g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj B'))
            (e_stalk.hom.app (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj B'))
              (q.toPresheafFiber V y
                (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj B')).obj
                (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
                  B B' g.structureMap).hom.app (op V) r)))) := by
    intro V y r
    have hcomp_ring : ∀ (u : (p.sheafFiber (A := Type w)).obj
        ((sheafCompose K (forget CommRingCat.{w})).obj B')),
        (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app B'.obj u =
          (Stacks.commRingPresheafFiberIso p B'.obj).hom.hom
            (Stacks.Sheaves.StalkTransport.ringStalkComparison p
              (Stacks.SheafOfModules.Tensor.ringSheaf B') u) := by
      intro u
      obtain ⟨U, v, t, rfl⟩ := p.toPresheafFiber_jointly_surjective
        (P := ((sheafCompose K (forget CommRingCat.{w})).obj B').obj) u
      have h1 := ConcreteCategory.congr_hom
        (p.toPresheafFiber_presheafFiberCompIso_hom_app (forget CommRingCat.{w}) U v B'.obj) t
      have hL : (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app B'.obj
          (p.toPresheafFiber U v ((sheafCompose K (forget CommRingCat.{w})).obj B').obj t) =
          p.toPresheafFiber U v B'.obj t := h1
      have hR1 := Stacks.Sheaves.StalkTransport.ringStalkComparison_germ p
        (Stacks.SheafOfModules.Tensor.ringSheaf B') U v t
      have hR2 := ConcreteCategory.congr_hom
        (p.toPresheafFiber_presheafFiberCompIso_hom_app
          (forget₂ CommRingCat.{w} RingCat.{w}) U v B'.obj) t
      exact hL.trans ((congrArg (Stacks.commRingPresheafFiberIso p B'.obj).hom.hom hR1).trans hR2).symm
    have hq_ring :
        (Stacks.Sheaves.StalkPullback.commRingStalkEquiv f p q e_stalk)
          ((q.toPresheafFiber V y B.obj).hom r) =
        (Stacks.commRingPresheafFiberIso p
          (Stacks.Sheaves.StalkPullback.inverseImageStructure f)).hom.hom
          (Stacks.Sheaves.StalkTransport.ringStalkComparison p
            (Stacks.Sheaves.StalkPullback.inverseImageStructureRing f)
            (e_stalk.hom.app ((sheafCompose J (forget CommRingCat.{w})).obj B)
              (q.toPresheafFiber V y ((sheafCompose J (forget CommRingCat.{w})).obj B).obj r))) := by
      refine congrArg (Stacks.commRingPresheafFiberIso p
        (Stacks.Sheaves.StalkPullback.inverseImageStructure f)).hom.hom ?_
      have hq1 : (Stacks.commRingPresheafFiberIso q B.obj).ringCatIsoToRingEquiv.symm
          ((q.toPresheafFiber V y B.obj).hom r) =
          (q.toPresheafFiber V y (Stacks.SheafOfModules.Tensor.ringSheaf B).obj).hom r :=
        Stacks.CategoryTheory.Sheaf.commRingSheafFiberIso_inv_toPresheafFiber J q B V y r
      have hq2 := Stacks.Sheaves.StalkTransport.ringStalkComparison_germ q
        (Stacks.SheafOfModules.Tensor.ringSheaf B) V y r
      refine (congrArg (Stacks.Sheaves.StalkInverseImage.stalkRingEquiv f.toToposHom
        (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) p q e_stalk) hq1).trans ?_
      refine (congrArg (Stacks.Sheaves.StalkInverseImage.stalkRingEquiv f.toToposHom
        (Stacks.SheafOfModules.Tensor.ringSheaf Y.O) p q e_stalk) hq2.symm).trans ?_
      refine (Stacks.Sheaves.StalkInverseImage.stalkRingEquiv_apply _ _ _ _ _ _).trans ?_
      exact congrArg (fun u => Stacks.Sheaves.StalkTransport.ringStalkComparison p
        (Stacks.Sheaves.StalkPullback.inverseImageStructureRing f) (e_stalk.hom.app _ u))
        (Equiv.ofBijective_symm_apply_apply _
          (Stacks.Sheaves.StalkTransport.bijective_ringStalkComparison q
            (Stacks.SheafOfModules.Tensor.ringSheaf B)) _)
    symm
    change _ = (Stacks.Sheaves.StalkPullback.fSharpStalk f p)
      (Stacks.Sheaves.StalkPullback.commRingStalkEquiv f p q e_stalk
        ((q.toPresheafFiber V y B.obj).hom r))
    rw [hq_ring, Stacks.Sheaves.StalkPullback.fSharpStalk_commRingPresheafFiberIso_ringStalkComparison,
      hcomp_ring]
    congr 2
    have hadj : (sheafCompose K (forget RingCat.{w})).map f.fSharpInverseImage =
        g.geometric.L.map ((sheafCompose J (forget RingCat.{w})).map f.fSharp) ≫
          g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj B') := by
      have h := (congrArg (toTopos.adj.homEquiv _ _).symm f.fSharp_adjunct).trans
        (Equiv.symm_apply_apply _ _)
      exact h.symm.trans (Adjunction.homEquiv_counit _ _ _ _)
    have hfdir_eq : (sheafCompose J (forget RingCat.{w})).map f.fSharp =
        (sheafCompose J (forget CommRingCat.{w})).map b_dir := by
      ext U x; exact heR U _
    rw [hadj, hfdir_eq, Functor.map_comp]
    change _ = (p.sheafFiber (A := Type w)).map (g.geometric.adj.counit.app _)
      ((p.sheafFiber (A := Type w)).map (g.geometric.L.map ((sheafCompose J (forget CommRingCat.{w})).map b_dir))
        (e_stalk.hom.app _ (q.toPresheafFiber V y ((sheafCompose J (forget CommRingCat.{w})).obj B).obj r)))
    congr 1
    have hnat := ConcreteCategory.congr_hom
      (e_stalk.hom.naturality ((sheafCompose J (forget CommRingCat.{w})).map b_dir))
      (q.toPresheafFiber V y ((sheafCompose J (forget CommRingCat.{w})).obj B).obj r)
    exact (congrArg (e_stalk.hom.app _)
      (q.toPresheafFiber_naturality_apply
        ((sheafCompose J (forget CommRingCat.{w})).map b_dir).hom V y r).symm).trans hnat
  -- Representatives of `e_stalk` on sheafified representables, and the germ formula
  -- for pulled-back ring sections along any `c`, by `evalGerm_aux`.
  have hex : ∀ (V : C) (y : q.fiber.obj V), ∃ (U : D) (z : p.fiber.obj U)
      (sU : (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)),
      p.toPresheafFiber U z
          (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj sU =
        e_stalk.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))
          (q.toPresheafFiber V y ((presheafToSheaf J (Type w)).obj (yoneda.obj V)).obj
            ((toSheafify J (yoneda.obj V)).app (op V) (𝟙 V))) :=
    fun V y => p.toPresheafFiber_jointly_surjective
      (P := (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj) _
  choose Uof zof sUof hsUof using hex
  have heval := evalGerm_aux g p q e_stalk
  have hgerm_pull : ∀ {W : Sheaf J CommRingCat.{w}} {W' : Sheaf K CommRingCat.{w}}
      (c : (Sheaf.ringedInverseImage g.geometric).obj W ⟶ W') (V : C) (y : q.fiber.obj V)
      (r : W.obj.obj (op V)),
      (p.toPresheafFiber (Uof V y) (zof V y) W'.obj).hom
          (cotangentPulledBackRingSections g.geometric c (sUof V y) r) =
        (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app W'.obj
          ((p.sheafFiber (A := Type w)).map
            (g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj W'))
            (e_stalk.hom.app (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj W'))
              (q.toPresheafFiber V y
                (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj W')).obj
                ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
                  W W' c).hom.app (op V) r))))) := by
    intro W W' c V y r
    have hsec : cotangentPulledBackRingSections g.geometric c (sUof V y) r =
        evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj W')
          g.geometric (sUof V y)
          ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
            W W' c).hom.app (op V) r)) :=
      (cotangentPulledBackRingSections_exists g.geometric c (sUof V y)).choose_spec r
    rw [hsec, heval _ V y (Uof V y) (zof V y) (sUof V y) (hsUof V y)]
    have hinv := ConcreteCategory.congr_hom
      (p.toPresheafFiber_presheafFiberCompIso_hom_app (forget CommRingCat.{w}) (Uof V y) (zof V y) W'.obj)
      (evaluateDirectImageSection (F := (sheafCompose K (forget CommRingCat.{w})).obj W')
        g.geometric (sUof V y)
        ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
          W W' c).hom.app (op V) r)))
    exact hinv.symm
  -- Descend `α` from the germs of pulled-back sections along `a`.
  let t_a : A ⟶ (Sheaf.ringedDirectImage g.geometric).obj A' :=
    (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv A A' a
  let φfam : ∀ (V : C) (y : q.fiber.obj V),
      A.obj.obj (op V) ⟶ (p.presheafFiber (A := CommRingCat.{w})).obj A'.obj :=
    fun V y => CommRingCat.ofHom
      (((p.toPresheafFiber (Uof V y) (zof V y) A'.obj).hom).comp
        (cotangentPulledBackRingSections g.geometric a (sUof V y)))
  have hcompat : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (x : q.fiber.obj X),
      A.obj.map f.op ≫ φfam X x = φfam Y (q.fiber.map f x) := by
    intro X Y f x
    ext r
    simp only [CommRingCat.comp_apply, RingHom.comp_apply]
    change (p.toPresheafFiber (Uof X x) (zof X x) A'.obj).hom
        (cotangentPulledBackRingSections g.geometric a (sUof X x) ((A.obj.map f.op).hom r)) =
      (p.toPresheafFiber (Uof Y (q.fiber.map f x)) (zof Y (q.fiber.map f x)) A'.obj).hom
        (cotangentPulledBackRingSections g.geometric a (sUof Y (q.fiber.map f x)) r)
    rw [hgerm_pull a X x ((A.obj.map f.op).hom r),
      hgerm_pull a Y (q.fiber.map f x) r]
    congr 2
    have hnat_a := ConcreteCategory.congr_hom (t_a.hom.naturality f.op) r
    simp only [NatTrans.comp_app, CommRingCat.comp_apply] at hnat_a
    have hw := ConcreteCategory.congr_hom
      (q.toPresheafFiber_w f x
        (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A')).obj)
      ((t_a.hom.app (op Y)).hom r)
    simp only [ConcreteCategory.comp_apply] at hw
    rw [hnat_a]
    exact congrArg _ hw
  let α : (q.presheafFiber (A := CommRingCat.{w})).obj A.obj →+*
      (p.presheafFiber (A := CommRingCat.{w})).obj A'.obj :=
    (q.presheafFiberDesc φfam hcompat).hom
  have hgerm_a : ∀ (V : C) (y : q.fiber.obj V) (r : A.obj.obj (op V)),
      α ((q.toPresheafFiber V y A.obj).hom r) =
        (p.toPresheafFiber (Uof V y) (zof V y) A'.obj).hom
          (cotangentPulledBackRingSections g.geometric a (sUof V y) r) := by
    intro V y r
    have h := ConcreteCategory.congr_hom (q.toPresheafFiber_presheafFiberDesc φfam hcompat V y) r
    simp only [CommRingCat.comp_apply] at h
    exact h
  have hα : ∀ (V : C) (y : q.fiber.obj V) (r : A.obj.obj (op V)),
      α ((q.toPresheafFiber V y A.obj).hom r) =
        (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app A'.obj
          ((p.sheafFiber (A := Type w)).map
            (g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj A'))
            (e_stalk.hom.app (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A'))
              (q.toPresheafFiber V y
                (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A')).obj
                ((((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
                  A A' a).hom.app (op V) r))))) := by
    intro V y r
    rw [hgerm_a V y r]
    exact hgerm_pull a V y r
  have hgerm_b : ∀ (V : C) (y : q.fiber.obj V) (s : B.obj.obj (op V)),
      (Stacks.Sheaves.StalkPullback.stalkRingMap f p q e_stalk)
          ((q.toPresheafFiber V y B.obj).hom s) =
        (p.toPresheafFiber (Uof V y) (zof V y) B'.obj).hom
          (cotangentPulledBackRingSections g.geometric g.structureMap (sUof V y) s) := by
    intro V y s
    rw [hβ V y s]
    exact (hgerm_pull g.structureMap V y s).symm
  refine ⟨α, Stacks.Sheaves.StalkPullback.stalkRingMap f p q e_stalk, hα, hβ, ?_⟩
  refine RingHom.ext fun z => ?_
  obtain ⟨V, y, r, rfl⟩ := q.toPresheafFiber_jointly_surjective (P := A.obj) z
  simp only [RingHom.comp_apply]
  rw [hgerm_a V y r]
  have hnat_p := ConcreteCategory.congr_hom
    (p.toPresheafFiber_naturality φ'.hom (Uof V y) (zof V y))
    (cotangentPulledBackRingSections g.geometric a (sUof V y) r)
  simp only [NatTrans.comp_app, CommRingCat.comp_apply] at hnat_p
  rw [hnat_p]
  have hsq_sec := cotangentPulledBackRingSections_square g.geometric φ φ' a g.structureMap comm (sUof V y)
  have hsq_r := DFunLike.congr_fun hsq_sec r
  simp only [RingHom.comp_apply] at hsq_r
  rw [hsq_r, ← hgerm_b V y ((φ.hom.app (op V)).hom r)]
  have hnat_q := ConcreteCategory.congr_hom
    (q.toPresheafFiber_naturality φ.hom V y) r
  simp only [NatTrans.comp_app, CommRingCat.comp_apply] at hnat_q
  rw [← hnat_q]

/-- At a matched pair of site points `(p, q, e_stalk)` for a commutative square of ringed topoi
`(φ, φ', g, a, comm)`, the stalk at `p` of the explicit cochain map `n` underlying
`ringedToposCotangentMap φ φ' g a comm` is isomorphic, as a map of complexes, to the algebraic
fundamental composite on the four stalk rings `(A_q, A'_p, B_q, B'_p)`. -/
theorem arrowIso_stalk_ringedToposCotangent_fundamental
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w})]
    [J.HasSheafCompose (forget AddCommGrpCat.{w})] [K.HasSheafCompose (forget AddCommGrpCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (g : Sheaf.RingedToposMorphism B B')
    (a : (Sheaf.ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (Sheaf.ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    (p : K.Point.{w}) (q : J.Point.{w})
    (e_stalk : q.sheafFiber (A := Type w) ≅ g.geometric.L ⋙ p.sheafFiber (A := Type w))
    (α : (q.presheafFiber (A := CommRingCat.{w})).obj A.obj →+*
      (p.presheafFiber (A := CommRingCat.{w})).obj A'.obj)
    (β : (q.presheafFiber (A := CommRingCat.{w})).obj B.obj →+*
      (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj)
    (hα : ∀ (V : C) (y : q.fiber.obj V) (r : A.obj.obj (op V)),
      α ((q.toPresheafFiber V y A.obj).hom r) =
        (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app A'.obj
          ((p.sheafFiber (A := Type w)).map
            (g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj A'))
            (e_stalk.hom.app (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A'))
              (q.toPresheafFiber V y
                (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A')).obj
                (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
                  A A' a).hom.app (op V) r)))))
    (hβ : ∀ (V : C) (y : q.fiber.obj V) (r : B.obj.obj (op V)),
      β ((q.toPresheafFiber V y B.obj).hom r) =
        (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app B'.obj
          ((p.sheafFiber (A := Type w)).map
            (g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj B'))
            (e_stalk.hom.app (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj B'))
              (q.toPresheafFiber V y
                (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj B')).obj
                (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
                  B B' g.structureMap).hom.app (op V) r)))))
    (hsq : ((p.presheafFiber (A := CommRingCat.{w})).map φ'.hom).hom.comp α =
      β.comp ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom) :
    let F := Sheaf.modulePullback B B' g
    let adj : F ⊣ Sheaf.moduleDirectImage g :=
      Sheaf.modulePullbackDirectImageAdjunction B B' g
    let H := Sheaf.modulePullback_preserves_kflat_and_quasi_iso B B' g
    letI : F.Additive := H.choose
    let k := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose
    let s := cotangentSimplicialModuleOfSheafMap.{w} φ
    let t := cotangentSimplicialModuleOfSheafMap.{w} φ'
    let l : s ⋙ F ⟶ t := (adj.whiskerRight _).homEquiv s t |>.symm k
    let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
    let L := (AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj s
    let m := (E.app s).hom ≫
      (AlgebraicTopology.alternatingFaceMapComplex (SheafOfModules.{w} (ringCatSheaf B'))).map l
    let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
      (ComplexShape.embeddingDownNat.extendFunctor
        (SheafOfModules.{w} (ringCatSheaf B'))).map m
    let Aq := (q.presheafFiber (A := CommRingCat.{w})).obj A.obj
    let Ap := (p.presheafFiber (A := CommRingCat.{w})).obj A'.obj
    let Bq := (q.presheafFiber (A := CommRingCat.{w})).obj B.obj
    let Bp := (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj
    letI : Algebra Aq Bq := ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom.toAlgebra
    letI : Algebra Ap Bp := ((p.presheafFiber (A := CommRingCat.{w})).map φ'.hom).hom.toAlgebra
    letI : Algebra Aq Ap := α.toAlgebra
    letI : Algebra Bq Bp := β.toAlgebra
    letI : Algebra Aq Bp :=
      (β.comp ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom).toAlgebra
    haveI : IsScalarTower Aq Ap Bp :=
      IsScalarTower.of_algebraMap_eq fun r => (DFunLike.congr_fun hsq r).symm
    haveI : IsScalarTower Aq Bq Bp := IsScalarTower.of_algebraMap_eq fun _ => rfl
    Nonempty (Arrow.mk (((Stacks.sheafModuleFiberOfCommRing p B').mapHomologicalComplex
      (ComplexShape.up ℤ)).map n) ≅ Arrow.mk
        (Stacks.CommAlgCat.cotangentExtendScalarsComplexMap
            (A := Aq) (A' := Aq) (B := CommAlgCat.of Aq Bq) (B' := CommAlgCat.of Aq Bp)
            (IsScalarTower.toAlgHom Aq Bq Bp) ≫
          Stacks.CommAlgCat.cotangentComplexBaseRingMap.{w} Aq Ap Bp)) := by
  intro F adj H k s t l E L m n
  letI : F.Additive := H.choose
  -- Step 1: Build the StacksFrontier `RingedToposHom` `f` with `eDir` (identity on sections)
  -- and `ePull : F ≅ f.pullbackModules`.
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits g.geometric.L := g.geometric.preservesFiniteLimits
  letI : PreservesFiniteProducts g.geometric.L := inferInstance
  letI : PreservesLimitsOfSize.{0, 0} g.geometric.R := g.geometric.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts g.geometric.R := inferInstance
  letI : g.geometric.R.Braided := Functor.Braided.ofChosenFiniteProducts g.geometric.R
  let f := ringedHomOf g
  let eDir := eDirOf g
  let ePull := ePullOf g
  let b_dir := bDirOf g
  have hβ_eq : β = Stacks.Sheaves.StalkPullback.stalkRingMap f p q e_stalk := stalkRingMap_eq_of g p q e_stalk β hβ
  -- Step 3: Core lemma connecting `e_stalk` + `g.geometric.adj.counit` to `evaluateDirectImageSection`!
  have heval_germ := evalGerm_aux g p q e_stalk
  -- Step 4: Build the pullback-stalk natural isomorphism `ePullStalk : F ⋙ stalk_p ≅ stalk_q ⋙ extendScalars β`.
  subst hβ_eq
  let β := Stacks.Sheaves.StalkPullback.stalkRingMap f p q e_stalk
  let ePullStalk : F ⋙ Stacks.sheafModuleFiberOfCommRing p B' ≅
      Stacks.sheafModuleFiberOfCommRing q B ⋙ ModuleCat.extendScalars.{w} β :=
    ePullStalkOf g p q e_stalk
  let ePullStalkComplex :
      ((Stacks.sheafModuleFiberOfCommRing p B').mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (cotangentCochainComplexOfSheafMap.{w} φ)) ≅
        ((ModuleCat.extendScalars.{w} β).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((Stacks.sheafModuleFiberOfCommRing q B).mapHomologicalComplex (ComplexShape.up ℤ)).obj
            (cotangentCochainComplexOfSheafMap.{w} φ)) :=
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ Stacks.sheafModuleFiberOfCommRing p B'))
      (ComplexShape.up ℤ)).app (cotangentCochainComplexOfSheafMap.{w} φ)) ≪≫
    ((NatIso.mapHomologicalComplex ePullStalk (ComplexShape.up ℤ)).app
      (cotangentCochainComplexOfSheafMap.{w} φ)) ≪≫
    ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (Stacks.sheafModuleFiberOfCommRing q B ⋙ ModuleCat.extendScalars.{w} β))
      (ComplexShape.up ℤ)).symm.app (cotangentCochainComplexOfSheafMap.{w} φ))
  -- Step 5: Obtain the Module-2 stalk identifications at `q` and `p`.
  obtain ⟨eProj_q, heProj_q_gen, heProj_q_ext⟩ := exists_projectPointStalkCotangentComplexIso q φ
  obtain ⟨eProj_p, heProj_p_gen, _⟩ := exists_projectPointStalkCotangentComplexIso p φ'
  let Aq := (q.presheafFiber (A := CommRingCat.{w})).obj A.obj
  let Ap := (p.presheafFiber (A := CommRingCat.{w})).obj A'.obj
  let Bq := (q.presheafFiber (A := CommRingCat.{w})).obj B.obj
  let Bp := (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj
  letI : Algebra Aq Bq := ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom.toAlgebra
  letI : Algebra Ap Bp := ((p.presheafFiber (A := CommRingCat.{w})).map φ'.hom).hom.toAlgebra
  letI : Algebra Aq Ap := α.toAlgebra
  letI : Algebra Bq Bp := β.toAlgebra
  letI : Algebra Aq Bp :=
    (β.comp ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom).toAlgebra
  haveI : IsScalarTower Aq Ap Bp :=
    IsScalarTower.of_algebraMap_eq fun r => (DFunLike.congr_fun hsq r).symm
  haveI : IsScalarTower Aq Bq Bp := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ_alg :=
    Stacks.CommAlgCat.cotangentExtendScalarsComplexMap
        (A := Aq) (A' := Aq) (B := CommAlgCat.of Aq Bq) (B' := CommAlgCat.of Aq Bp)
        (IsScalarTower.toAlgHom Aq Bq Bp) ≫
      Stacks.CommAlgCat.cotangentComplexBaseRingMap.{w} Aq Ap Bp
  let eSrc := ePullStalkComplex ≪≫
    ((ModuleCat.extendScalars.{w} β).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso eProj_q
  -- Step 6: Prove that `eSrc.inv ≫ (stalk_p).map n ≫ eProj_p.hom = φ_alg`!
  have hMain : eSrc.inv ≫
      ((Stacks.sheafModuleFiberOfCommRing p B').mapHomologicalComplex (ComplexShape.up ℤ)).map n ≫
      eProj_p.hom = φ_alg := by
    refine HomologicalComplex.hom_ext _ _ fun deg => ?_
    by_cases hdeg : 0 < deg
    · exact (Stacks.CommAlgCat.cotangentComplex_isZero_pos.{w, w} Ap
        (CommAlgCat.of Ap Bp) deg hdeg).eq_of_tgt _ _
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, deg = -(r : ℤ) := ⟨(-deg).toNat, by omega⟩
      -- Cancel `eProj_q.hom.f (-r)` (extended to `Bp`) on the left, then apply `extendRestrictScalarsAdj β`:
      suffices hpre :
          ((ModuleCat.extendScalars.{w} β).map (eProj_q.hom.f (-(r : ℤ)))) ≫
            (eSrc.inv ≫
              ((Stacks.sheafModuleFiberOfCommRing p B').mapHomologicalComplex
                (ComplexShape.up ℤ)).map n ≫ eProj_p.hom).f (-(r : ℤ)) =
          ((ModuleCat.extendScalars.{w} β).map (eProj_q.hom.f (-(r : ℤ)))) ≫ φ_alg.f (-(r : ℤ)) by
        exact (cancel_epi ((ModuleCat.extendScalars.{w} β).map (eProj_q.hom.f (-(r : ℤ))))).mp hpre
      -- Apply the adjunction `ModuleCat.extendRestrictScalarsAdj β`:
      apply ((ModuleCat.extendRestrictScalarsAdj.{w} β).homEquiv _ _).injective
      -- Now use Module 2's generator extensionality `heProj_q_ext`!
      refine heProj_q_ext r _ _ fun V y x => ?_
      -- Unpack `((extendRestrictScalarsAdj β).homEquiv ... )` on `v = toPresheafModuleFiber q ... (cotangentComplexSheafGenerator φ r V x)`:
      let v : (Stacks.sheafModuleFiberOfCommRing q B).obj
          ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(r : ℤ))) := Stacks.toPresheafModuleFiber q
        ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(r : ℤ))).val V y
        (cotangentComplexSheafGenerator φ r V x)
      -- Pick `(U, z, sU)` representing `e_stalk.hom (q.germ (toSheafify (𝟙 V)))`:
      obtain ⟨U, z, sU, hsU⟩ := p.toPresheafFiber_jointly_surjective
        (P := (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj)
        (e_stalk.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))
          (q.toPresheafFiber V y ((presheafToSheaf J (Type w)).obj (yoneda.obj V)).obj
            ((toSheafify J (yoneda.obj V)).app (op V) (𝟙 V))))
      -- Compute LHS on `v`:
      have hLHS : ((ModuleCat.extendRestrictScalarsAdj.{w} β).homEquiv _ _)
            (((ModuleCat.extendScalars.{w} β).map (eProj_q.hom.f (-(r : ℤ)))) ≫
              (eSrc.inv ≫
                ((Stacks.sheafModuleFiberOfCommRing p B').mapHomologicalComplex
                  (ComplexShape.up ℤ)).map n ≫ eProj_p.hom).f (-(r : ℤ))) v =
          eProj_p.hom.f (-(r : ℤ))
            ((Stacks.sheafModuleFiberOfCommRing p B').map (n.f (-(r : ℤ)))
              (ePullStalk.inv.app ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(r : ℤ)))
                ((1 : Bp) ⊗ₜ[Bq, β] v))) := by
        change (eProj_p.hom.f (-(r : ℤ)))
          (((Stacks.sheafModuleFiberOfCommRing p B').map (n.f (-(r : ℤ))))
            ((ePullStalk.inv.app _)
              (((ModuleCat.extendScalars.{w} β).map (eProj_q.inv.f (-(r : ℤ))))
                (((ModuleCat.extendScalars.{w} β).map (eProj_q.hom.f (-(r : ℤ))))
                  ((1 : Bp) ⊗ₜ[Bq, β] v))))) = _
        have hcancel : ((ModuleCat.extendScalars.{w} β).map (eProj_q.inv.f (-(r : ℤ))))
            (((ModuleCat.extendScalars.{w} β).map (eProj_q.hom.f (-(r : ℤ))))
              ((1 : Bp) ⊗ₜ[Bq, β] v)) = (1 : Bp) ⊗ₜ[Bq, β] v := by
          rw [← ModuleCat.comp_apply, ← Functor.map_comp,
            show eProj_q.hom.f (-(r : ℤ)) ≫ eProj_q.inv.f (-(r : ℤ)) = 𝟙 _ from
              HomologicalComplex.congr_hom eProj_q.hom_inv_id (-(r : ℤ)),
            CategoryTheory.Functor.map_id]
          rfl
        rw [hcancel]
        rfl
      have hLHS2 : (Stacks.sheafModuleFiberOfCommRing p B').map (n.f (-(r : ℤ)))
            (ePullStalk.inv.app ((cotangentCochainComplexOfSheafMap.{w} φ).X (-(r : ℤ)))
              ((1 : Bp) ⊗ₜ[Bq, β] v)) =
          Stacks.toPresheafModuleFiber p
            ((cotangentCochainComplexOfSheafMap.{w} φ').X (-(r : ℤ))).val U z
            (cotangentComplexSheafGenerator φ' r U
              ((PresheafPolynomial.stageEquiv φ'.hom (op U) (r + 1)).symm
                (TauCeti.PolynomialResolution.map
                  (B := sectionsAlgebra J φ (op V)) (C := sectionsAlgebra K φ' (op U))
                  (cotangentPulledBackRingSections g.geometric a sU)
                  (cotangentPulledBackRingSections g.geometric g.structureMap sU) (r + 1)
                  (PresheafPolynomial.stageEquiv φ.hom (op V) (r + 1) x))))
          := hLHS2_aux φ φ' g a comm p q e_stalk r V y U z sU hsU x
      -- Apply `eProj_p.hom.f (-r)` to `hLHS2`:
      refine hLHS.trans ?_
      rw [hLHS2, heProj_p_gen r U z]
      exact (hfinal_aux φ φ' g a comm p q e_stalk α β hα hβ hsq r V y U z sU hsU x).trans
        (hRHS_aux φ φ' g a comm p q e_stalk α β hsq r V y x (eProj_q.hom.f (-(r : ℤ)))
          (heProj_q_gen r V y x)).symm
  intro _ _ _ _
  refine ⟨Arrow.isoMk eSrc eProj_p ?_⟩
  change eSrc.hom ≫ φ_alg = ((Stacks.sheafModuleFiberOfCommRing p B').mapHomologicalComplex
    (ComplexShape.up ℤ)).map n ≫ eProj_p.hom
  rw [← hMain, Iso.hom_inv_id_assoc]

/-- At a matched pair of site points `(p, q, e_stalk)` for a commutative square of ringed topoi
`(φ, φ', g, a, comm)`, if the algebraic fundamental composite on the four stalk rings
`(A_q, A'_p, B_q, B'_p)` is a quasi-isomorphism, then the stalk at `p` of the explicit cochain
map `n` underlying `ringedToposCotangentMap φ φ' g a comm` is a quasi-isomorphism. -/
theorem quasiIso_stalk_ringedToposCotangent_of_fundamental_quasiIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w})]
    [J.HasSheafCompose (forget AddCommGrpCat.{w})] [K.HasSheafCompose (forget AddCommGrpCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B')
    (g : Sheaf.RingedToposMorphism B B')
    (a : (Sheaf.ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (Sheaf.ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    (p : K.Point.{w}) (q : J.Point.{w})
    (e_stalk : q.sheafFiber (A := Type w) ≅ g.geometric.L ⋙ p.sheafFiber (A := Type w))
    (α : (q.presheafFiber (A := CommRingCat.{w})).obj A.obj →+*
      (p.presheafFiber (A := CommRingCat.{w})).obj A'.obj)
    (β : (q.presheafFiber (A := CommRingCat.{w})).obj B.obj →+*
      (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj)
    (hα : ∀ (V : C) (y : q.fiber.obj V) (r : A.obj.obj (op V)),
      α ((q.toPresheafFiber V y A.obj).hom r) =
        (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app A'.obj
          ((p.sheafFiber (A := Type w)).map
            (g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj A'))
            (e_stalk.hom.app (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A'))
              (q.toPresheafFiber V y
                (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A')).obj
                (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
                  A A' a).hom.app (op V) r)))))
    (hβ : ∀ (V : C) (y : q.fiber.obj V) (r : B.obj.obj (op V)),
      β ((q.toPresheafFiber V y B.obj).hom r) =
        (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app B'.obj
          ((p.sheafFiber (A := Type w)).map
            (g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj B'))
            (e_stalk.hom.app (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj B'))
              (q.toPresheafFiber V y
                (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj B')).obj
                (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
                  B B' g.structureMap).hom.app (op V) r)))))
    (hsq : ((p.presheafFiber (A := CommRingCat.{w})).map φ'.hom).hom.comp α =
      β.comp ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom)
    (hqi_alg :
      let Aq := (q.presheafFiber (A := CommRingCat.{w})).obj A.obj
      let Ap := (p.presheafFiber (A := CommRingCat.{w})).obj A'.obj
      let Bq := (q.presheafFiber (A := CommRingCat.{w})).obj B.obj
      let Bp := (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj
      letI : Algebra Aq Bq := ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom.toAlgebra
      letI : Algebra Ap Bp := ((p.presheafFiber (A := CommRingCat.{w})).map φ'.hom).hom.toAlgebra
      letI : Algebra Aq Ap := α.toAlgebra
      letI : Algebra Bq Bp := β.toAlgebra
      letI : Algebra Aq Bp :=
        (β.comp ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom).toAlgebra
      haveI : IsScalarTower Aq Ap Bp :=
        IsScalarTower.of_algebraMap_eq fun r => (DFunLike.congr_fun hsq r).symm
      haveI : IsScalarTower Aq Bq Bp := IsScalarTower.of_algebraMap_eq fun _ => rfl
      QuasiIso
        (Stacks.CommAlgCat.cotangentExtendScalarsComplexMap
            (A := Aq) (A' := Aq) (B := CommAlgCat.of Aq Bq) (B' := CommAlgCat.of Aq Bp)
            (IsScalarTower.toAlgHom Aq Bq Bp) ≫
          Stacks.CommAlgCat.cotangentComplexBaseRingMap.{w} Aq Ap Bp)) :
    let F := Sheaf.modulePullback B B' g
    let adj : F ⊣ Sheaf.moduleDirectImage g :=
      Sheaf.modulePullbackDirectImageAdjunction B B' g
    let H := Sheaf.modulePullback_preserves_kflat_and_quasi_iso B B' g
    letI : F.Additive := H.choose
    let k := (ringedToposCotangentSimplicialMap_exists φ φ' g a comm).choose
    let s := cotangentSimplicialModuleOfSheafMap.{w} φ
    let t := cotangentSimplicialModuleOfSheafMap.{w} φ'
    let l : s ⋙ F ⟶ t := (adj.whiskerRight _).homEquiv s t |>.symm k
    let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
    let L := (AlgebraicTopology.alternatingFaceMapComplex
      (SheafOfModules.{w} (ringCatSheaf B))).obj s
    let m := (E.app s).hom ≫
      (AlgebraicTopology.alternatingFaceMapComplex (SheafOfModules.{w} (ringCatSheaf B'))).map l
    let n := (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
      (ComplexShape.embeddingDownNat.extendFunctor
        (SheafOfModules.{w} (ringCatSheaf B'))).map m
    QuasiIso (((Stacks.sheafModuleFiberOfCommRing p B').mapHomologicalComplex
      (ComplexShape.up ℤ)).map n) := by
  intro F adj H k s t l E L m n
  obtain ⟨hA⟩ := arrowIso_stalk_ringedToposCotangent_fundamental φ φ' g a comm p q e_stalk
    α β hα hβ hsq
  exact (quasiIso_iff_of_arrow_mk_iso _ _ hA).mpr hqi_alg

end HodgeAtoms.Stack
