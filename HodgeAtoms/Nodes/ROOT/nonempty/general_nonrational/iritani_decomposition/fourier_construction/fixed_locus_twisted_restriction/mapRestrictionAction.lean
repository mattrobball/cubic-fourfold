module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "evC(" F "," s "," hY "," hU "," hM "," e ")" =>
  (dmDerivedPullbackCompIso F s hY hU hM).symm ≪≫ dmEtaleDerivedTwoMorphism hY hM e

set_option backward.isDefEq.respectTransparency false in
private theorem bigJFixed_restriction_compose {M U P Q Y : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hP : IsDeligneMumford P)
    (hQ : IsDeligneMumford Q) (hY : IsDeligneMumford Y)
    (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom P U) (l' : StackInGroupoids.Hom Q P)
    {ϖ : StackInGroupoids.Hom P M} (c : Cell(P, M; ϖ, l.vcomp π))
    {ϖ' : StackInGroupoids.Hom Q M} (c' : Cell(Q, M; ϖ', l'.vcomp ϖ))
    {G : StackInGroupoids.Hom P Y} (ε : Cell(P, Y; l.vcomp F, G))
    {G' : StackInGroupoids.Hom Q Y} (ε' : Cell(Q, Y; l'.vcomp G, G')) (Z : D[Y]) :
    mapRestriction hM hU hP hY π F l c ε Z ≫ mapRestriction hM hP hQ hY ϖ G l' c' ε' Z =
    mapRestriction hM hU hQ hY π F (l'.vcomp l)
      (c' ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) l' l π).symm)
      (Bicategory.associator (B := SchPseudofunctor.{0}) l' l F ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l' ε ≪≫ ε') Z := by
  rw [mapRestriction_eq, mapRestriction_eq, mapRestriction_eq, ← Adjunction.homEquiv_naturality_left]
  congr 1
  rw [mapEvaluation_comp, mapEvaluation_eq hM hP]
  let u := dmEtaleDerivedTwoMorphism hM hQ c' ≪≫ dmDerivedPullbackCompIso ϖ l' hM hP hQ
  have hn := u.hom.naturality ((adj(ϖ,hM,hP)).homEquiv _ _ (mapEvaluation hM hU hP hY π F l c ε Z))
  simp only [Functor.comp_map] at hn
  erw [← Category.assoc, hn, Category.assoc, ← Category.assoc ((dmStackDerivedPullback l' hP hQ).map _) ((dmStackDerivedPullback l' hP hQ).map _),
    ← Functor.map_comp, derivedAdj_map_homEquiv_comp_counit]

set_option backward.isDefEq.respectTransparency false in
private theorem bigJFixed_restriction_coeff {M U P Y : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hP : IsDeligneMumford P)
    (hY : IsDeligneMumford Y) (π : StackInGroupoids.Hom U M) (F G : StackInGroupoids.Hom U Y)
    (l : StackInGroupoids.Hom P U) {ϖ : StackInGroupoids.Hom P M} (c : Cell(P, M; ϖ, l.vcomp π))
    {F' G' : StackInGroupoids.Hom P Y} (η : Cell(P,Y; l.vcomp F,F')) (θ : Cell(P,Y; l.vcomp G,G'))
    (Z : D[Y]) (χ : (dmStackDerivedPullback G hY hU).obj Z ⟶ (dmStackDerivedPullback F hY hU).obj Z) :
    (R*(π,hM,hU)).map χ ≫ mapRestriction hM hU hP hY π F l c η Z =
      mapRestriction hM hU hP hY π G l c θ Z ≫ (R*(ϖ,hM,hP)).map
        ((evC(G,l,hY,hU,hP,θ)).inv.app Z ≫ (dmStackDerivedPullback l hU hP).map χ ≫
        (evC(F,l,hY,hU,hP,η)).hom.app Z) := by
  rw [mapRestriction_eq, mapRestriction_eq, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_right]
  congr 1
  rw [mapEvaluation_eq, mapEvaluation_eq]
  let u := dmEtaleDerivedTwoMorphism hM hP c ≪≫ dmDerivedPullbackCompIso π l hM hU hP
  have hn := u.hom.naturality ((R*(π,hM,hU)).map χ)
  simp only [Functor.comp_map] at hn
  let H := dmStackDerivedPullback l hU hP
  have h := (adj(π,hM,hU)).counit.naturality χ
  simp only [Functor.comp_map, Functor.id_map] at h
  erw [← Category.assoc, hn]
  simp only [Category.assoc, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Iso.trans_hom,
    Iso.symm_hom, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc (H.map _) (H.map _), ← H.map_comp]
  erw [h, H.map_comp, Category.assoc]
  simp only [Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem bigJFixed_restriction_transport {M U P Y : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hP : IsDeligneMumford P)
    (hY : IsDeligneMumford Y) (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (l r : StackInGroupoids.Hom P U) {ϖ : StackInGroupoids.Hom P M}
    (c : Cell(P,M; ϖ,l.vcomp π)) (d : Cell(P,M; ϖ,r.vcomp π))
    {G : StackInGroupoids.Hom P Y} (η : Cell(P,Y; l.vcomp F,G)) (θ : Cell(P,Y; r.vcomp F,G))
    (κ : Cell(P,U; l,r))
    (hπ : c ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ π = d)
    (hF : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ F ≪≫ θ = η) (Z : D[Y]) :
    mapRestriction hM hU hP hY π F l c η Z = mapRestriction hM hU hP hY π F r d θ Z := by
  subst d η
  rw [mapRestriction_eq, mapRestriction_eq]
  congr 1
  rw [mapEvaluation_eq, mapEvaluation_eq]
  let K := (dmStackDerivedPullback F hY hU).obj Z
  let t := dmEtaleDerivedTwoMorphism hU hP κ
  have hm := dmDerivedPullbackCompIso_whiskerRight_app hM hU hP π κ ((R*(π,hM,hU)).obj K)
  have hy := dmDerivedPullbackCompIso_whiskerRight_app hY hU hP F κ Z
  have hx := t.hom.naturality ((adj(π,hM,hU)).counit.app K)
  have hy' : (dmDerivedPullbackCompIso F l hY hU hP).inv.app Z ≫
      (dmEtaleDerivedTwoMorphism hY hP (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ F)).hom.app Z =
      t.hom.app K ≫ (dmDerivedPullbackCompIso F r hY hU hP).inv.app Z := by
    apply (cancel_epi ((dmDerivedPullbackCompIso F l hY hU hP).hom.app Z)).mp
    rw [Iso.hom_inv_id_app_assoc, ← Category.assoc, ← hy, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  simp only [Iso.trans_hom, NatTrans.comp_app, dmEtaleDerivedTwoMorphism_trans_app, Category.assoc]
  rw [← Category.assoc _ _ ((dmEtaleDerivedTwoMorphism hY hP θ).hom.app Z), hy',
    ← Category.assoc ((dmEtaleDerivedTwoMorphism hM hP (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ π)).hom.app _) ((dmDerivedPullbackCompIso π r hM hU hP).hom.app _), hm]
  simp only [Category.assoc]
  erw [← Category.assoc (t.hom.app _) ((dmStackDerivedPullback r hU hP).map _), ← hx]
  simp only [Category.assoc]
  rfl

/-- Restriction to an equivariant piece intertwines the two actions on derived sections. -/
theorem bigJFixed_mapRestrictionAction {M U P Y : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hP : IsDeligneMumford P)
    (hY : IsDeligneMumford Y) (π : StackInGroupoids.Hom U M) (F : StackInGroupoids.Hom U Y)
    (k : StackInGroupoids.Hom U U) (a : Cell(U,M; π,k.vcomp π))
    {G : StackInGroupoids.Hom U Y} (ε : Cell(U,Y; k.vcomp F,G))
    (l : StackInGroupoids.Hom P U) {ϖ : StackInGroupoids.Hom P M} (c : Cell(P,M; ϖ,l.vcomp π))
    {F' G' : StackInGroupoids.Hom P Y} (η : Cell(P,Y; l.vcomp F,F')) (θ : Cell(P,Y; l.vcomp G,G'))
    (k' : StackInGroupoids.Hom P P) (a' : Cell(P,M; ϖ,k'.vcomp ϖ)) (ε' : Cell(P,Y; k'.vcomp F',G'))
    (κ : Cell(P,U; l.vcomp k,k'.vcomp l))
    (hπ : (c ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l a ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) l k π).symm) ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ π =
      a' ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) k' c ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) k' l π).symm)
    (hF : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) κ F ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) k' l F ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) k' η ≪≫ ε' =
      Bicategory.associator (B := SchPseudofunctor.{0}) l k F ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l ε ≪≫ θ)
    (Z : D[Y]) (χ : (dmStackDerivedPullback G hY hU).obj Z ⟶ (dmStackDerivedPullback F hY hU).obj Z)
    (χ' : (dmStackDerivedPullback G' hY hP).obj Z ⟶ (dmStackDerivedPullback F' hY hP).obj Z)
    (hχ : χ' = (evC(G,l,hY,hU,hP,θ)).inv.app Z ≫ (dmStackDerivedPullback l hU hP).map χ ≫
        (evC(F,l,hY,hU,hP,η)).hom.app Z) :
    (mapRestriction hM hU hU hY π F k a ε Z ≫ (R*(π,hM,hU)).map χ) ≫
      mapRestriction hM hU hP hY π F l c η Z =
    mapRestriction hM hU hP hY π F l c η Z ≫ mapRestriction hM hP hP hY ϖ F' k' a' ε' Z ≫
      (R*(ϖ,hM,hP)).map χ' := by
  rw [Category.assoc, bigJFixed_restriction_coeff hM hU hP hY π F G l c η θ,
    ← Category.assoc, ← Category.assoc (mapRestriction hM hU hP hY π F l c η Z),
    bigJFixed_restriction_compose, bigJFixed_restriction_compose, hχ]
  exact congrArg (fun t => t ≫ _) (bigJFixed_restriction_transport hM hU hP hY π F
    (l.vcomp k) (k'.vcomp l) _ _ _ _ κ hπ hF Z)

end HodgeAtoms.Stack
