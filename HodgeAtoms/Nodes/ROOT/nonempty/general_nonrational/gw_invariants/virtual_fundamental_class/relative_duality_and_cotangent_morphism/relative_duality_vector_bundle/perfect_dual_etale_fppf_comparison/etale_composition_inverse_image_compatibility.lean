module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composition_section_pair_laws
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

@[expose] public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
open Bicategory
open scoped Bicategory

set_option quotPrecheck false in
local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (X).toSchPseudofunctor
set_option quotPrecheck false in
local notation "J(" X ")" => etaleTopology (X).toSchPseudofunctor
local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom

variable {X Y Z : StackInGroupoids.{u}}

open Sheaf.RingedToposMorphism

local notation "O(" X ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

set_option maxHeartbeats 1500000 in
/-- A geometric inverse-image bridge for composable étale morphisms of stacks. -/
def etaleCompositionGeometricInverseImageIso
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) :
    (inducedEtaleRingedToposMorphism (g.vcomp f) hX hZ).geometric.L ≅
      (inducedEtaleRingedToposMorphism f hX hY).geometric.L ⋙
        (inducedEtaleRingedToposMorphism g hY hZ).geometric.L := by
  let G := (inducedEtaleRingedToposMorphism g hY hZ).geometric
  let P := sectionPairFunctor f hX hY
  let Q := sectionPairFunctor (g.vcomp f) hX hZ
  let I := sheafToPresheaf J(X) (Type (u + 1))
  let β : P ⋙ G.L ≅ Q := NatIso.ofComponents
    (fun V => haveI := (etaleCompositionSectionPairLaws f g hX hY hZ).2 V
              asIso (etaleCompositionOnRepresentable f g hX hY hZ V))
    (fun a => (etaleCompositionSectionPairLaws f g hX hY hZ).1 a)
  letI : G.L.IsLeftAdjoint := G.adj.isLeftAdjoint
  let e := (G.L.lanCompIsoOfPreserves uliftYoneda.{u + 1}).app P
  change I ⋙ uliftYoneda.{u + 1}.leftKanExtension Q ≅
    (I ⋙ uliftYoneda.{u + 1}.leftKanExtension P) ⋙ G.L
  exact Functor.isoWhiskerLeft I (uliftYoneda.{u + 1}.lan.mapIso β.symm ≪≫ e.symm) ≪≫
    (Functor.associator _ _ _).symm

set_option maxHeartbeats 1600000 in
/-- The inverse-image comparison for composition intertwines the structure maps. -/
@[blueprint "etale_composition_inverse_image_compatibility"]
theorem etaleCompositionInverseImageIso_compatibility
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) :
    let pf := inducedEtaleRingedToposMorphism f hX hY
    let pg := inducedEtaleRingedToposMorphism g hY hZ
    let p := inducedEtaleRingedToposMorphism (g.vcomp f) hX hZ
    (inverseImageTwoMorphismComparison
      (geometricIsoFromInverseImage (f := p.geometric) (g := (pf.comp pg).geometric)
        (etaleCompositionGeometricInverseImageIso f g hX hY hZ))).hom.app O(X) ≫
      (inverseImageCompositionComparison pf.geometric pg.geometric).hom.app O(X) ≫
        (Sheaf.ringedInverseImage pg.geometric).map pf.structureMap ≫ pg.structureMap =
      p.structureMap := by
  dsimp only
  let pf := inducedEtaleRingedToposMorphism f hX hY
  let pg := inducedEtaleRingedToposMorphism g hY hZ
  let p := inducedEtaleRingedToposMorphism (g.vcomp f) hX hZ
  let F := pf.geometric
  let G := pg.geometric
  let H := p.geometric
  let α : H.L ≅ F.L ⋙ G.L := etaleCompositionGeometricInverseImageIso f g hX hY hZ
  let t : GeometricMorphism.Iso H (F.comp G) :=
    geometricIsoFromInverseImage (f := H) (g := F.comp G) α
  let lhs : (Sheaf.ringedInverseImage H).obj O(X) ⟶ O(Z) :=
    (inverseImageTwoMorphismComparison t).hom.app O(X) ≫
      (inverseImageCompositionComparison F G).hom.app O(X) ≫
        (Sheaf.ringedInverseImage G).map pf.structureMap ≫ pg.structureMap
  change lhs = p.structureMap
  let : @MonoidalCategory (Sheaf J(X) (Type (u + 1))) _ :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : @MonoidalCategory (Sheaf J(Y) (Type (u + 1))) _ :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : @MonoidalCategory (Sheaf J(Z) (Type (u + 1))) _ :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : @BraidedCategory (Sheaf J(X) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf J(Y) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf J(Z) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let UX := (Sheaf.sheafCommRingEquivCommRingObj J(X)).functor ⋙
    CommRingObjCat.forget (Sheaf J(X) (Type (u + 1)))
  let UY := (Sheaf.sheafCommRingEquivCommRingObj J(Y)).functor ⋙
    CommRingObjCat.forget (Sheaf J(Y) (Type (u + 1)))
  let UZ := (Sheaf.sheafCommRingEquivCommRingObj J(Z)).functor ⋙
    CommRingObjCat.forget (Sheaf J(Z) (Type (u + 1)))
  let cIso : H.R ≅ G.R ⋙ F.R := conjugateIsoEquiv H.adj (F.adj.comp G.adj) α.symm
  let kf : UX.obj O(X) ⟶ F.R.obj (UY.obj O(Y)) :=
    UX.map (structureSheafRingMap f hX hY) ≫
      (underlyingDirectImageIdentification F).inv.app O(Y)
  let kg : UY.obj O(Y) ⟶ G.R.obj (UZ.obj O(Z)) :=
    UY.map (structureSheafRingMap g hY hZ) ≫
      (underlyingDirectImageIdentification G).inv.app O(Z)
  let kgf : UX.obj O(X) ⟶ H.R.obj (UZ.obj O(Z)) :=
    UX.map (structureSheafRingMap (g.vcomp f) hX hZ) ≫
      (underlyingDirectImageIdentification H).inv.app O(Z)
  have hui_eq :
      ∀ {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
        {J : GrothendieckTopology C} {K : GrothendieckTopology D}
        (M : GeometricMorphism J K) (R : Sheaf J CommRingCat.{u + 1}),
        let : @MonoidalCategory (Sheaf J (Type (u + 1))) _ :=
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        let : @MonoidalCategory (Sheaf K (Type (u + 1))) _ :=
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        let : @BraidedCategory (Sheaf J (Type (u + 1))) _
            CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
          BraidedCategory.ofCartesianMonoidalCategory
        let : @BraidedCategory (Sheaf K (Type (u + 1))) _
            CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
          BraidedCategory.ofCartesianMonoidalCategory
        let : PreservesFiniteLimits M.L := M.preservesFiniteLimits
        let : M.L.Braided := Functor.Braided.ofChosenFiniteProducts M.L
        (underlyingInverseImageIdentification M).hom.app R =
          ((Sheaf.sheafCommRingEquivCommRingObj K).counitIso.symm.hom.app
            ((finiteProductCommRingObjectTransport.1 (Sheaf J (Type (u + 1)))
              (Sheaf K (Type (u + 1))) M.L).1.obj
              ((Sheaf.sheafCommRingEquivCommRingObj J).functor.obj R))).hom := by
    intro C D _ _ J K M R
    apply ObjectProperty.hom_ext
    ext W x
    rfl
  have hdi_inv_eq :
      ∀ {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
        {J : GrothendieckTopology C} {K : GrothendieckTopology D}
        (M : GeometricMorphism J K) (S : Sheaf K CommRingCat.{u + 1}) (V : Cᵒᵖ)
        (x : ((Sheaf.ringedDirectImage M).obj S).obj.obj V),
        let : @MonoidalCategory (Sheaf J (Type (u + 1))) _ :=
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        let : @MonoidalCategory (Sheaf K (Type (u + 1))) _ :=
          CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
        let : @BraidedCategory (Sheaf J (Type (u + 1))) _
            CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
          BraidedCategory.ofCartesianMonoidalCategory
        let : @BraidedCategory (Sheaf K (Type (u + 1))) _
            CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
          BraidedCategory.ofCartesianMonoidalCategory
        (((underlyingDirectImageIdentification M).inv.app S).hom.app V x :
          (M.R.obj ((Sheaf.sheafCommRingEquivCommRingObj K).functor.obj S).X).obj.obj V) = x := by
    intro C D _ _ J K M S V x
    rfl
  let uFG : (F.L ⋙ G.L).obj (UX.obj O(X)) ⟶
      UZ.obj ((Sheaf.ringedInverseImage (F.comp G)).obj O(X)) :=
    (underlyingInverseImageIdentification (F.comp G)).hom.app O(X)
  have htwo_underlying :
      (underlyingInverseImageIdentification H).hom.app O(X) ≫
        UZ.map ((inverseImageTwoMorphismComparison t).hom.app O(X)) =
      α.hom.app (UX.obj O(X)) ≫ uFG := by
    let : PreservesFiniteLimits H.L := H.preservesFiniteLimits
    let : PreservesFiniteLimits (F.comp G).L := (F.comp G).preservesFiniteLimits
    let : H.L.Braided := Functor.Braided.ofChosenFiniteProducts H.L
    let : (F.comp G).L.Braided := Functor.Braided.ofChosenFiniteProducts (F.comp G).L
    let EX := Sheaf.sheafCommRingEquivCommRingObj J(X)
    let EZ := Sheaf.sheafCommRingEquivCommRingObj J(Z)
    let comp2 := (finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J(X) (Type (u + 1))) (Sheaf J(Z) (Type (u + 1))) H.L (F.comp G).L t.alpha).1
    have hnat := congrArg CommRingObjCat.Hom.hom
      (EZ.counitIso.symm.hom.naturality (comp2.hom.app (EX.functor.obj O(X))))
    have hcomp2 : (comp2.hom.app (EX.functor.obj O(X))).hom = α.hom.app (UX.obj O(X)) :=
      eq_of_heq ((finiteProductCommRingObjectTransport.2.2.2.1
        (Sheaf J(X) (Type (u + 1))) (Sheaf J(Z) (Type (u + 1))) H.L (F.comp G).L t.alpha).2.1
        (EX.functor.obj O(X)))
    have hmap2 : UZ.map ((inverseImageTwoMorphismComparison t).hom.app O(X)) =
        (EZ.functor.map (EZ.inverse.map (comp2.hom.app (EX.functor.obj O(X))))).hom := by
      apply ObjectProperty.hom_ext
      ext W x
      rfl
    have htarget :
        ((Sheaf.sheafCommRingEquivCommRingObj J(Z)).counitIso.symm.hom.app
            ((finiteProductCommRingObjectTransport.1 (Sheaf J(X) (Type (u + 1)))
              (Sheaf J(Z) (Type (u + 1))) H.L).1.obj (EX.functor.obj O(X)))).hom ≫
          (EZ.functor.map (EZ.inverse.map (comp2.hom.app (EX.functor.obj O(X))))).hom =
        α.hom.app (UX.obj O(X)) ≫
          ((Sheaf.sheafCommRingEquivCommRingObj J(Z)).counitIso.symm.hom.app
            ((finiteProductCommRingObjectTransport.1 (Sheaf J(X) (Type (u + 1)))
              (Sheaf J(Z) (Type (u + 1))) (F.comp G).L).1.obj (EX.functor.obj O(X)))).hom := by
      rw [← hcomp2]
      exact hnat.symm
    change (underlyingInverseImageIdentification H).hom.app O(X) ≫
        UZ.map ((inverseImageTwoMorphismComparison t).hom.app O(X)) =
      α.hom.app (UX.obj O(X)) ≫ (underlyingInverseImageIdentification (F.comp G)).hom.app O(X)
    rw [hui_eq H O(X), hui_eq (F.comp G) O(X), hmap2]
    exact htarget
  have hcomp_underlying :
      uFG ≫ UZ.map ((inverseImageCompositionComparison F G).hom.app O(X)) =
      G.L.map ((underlyingInverseImageIdentification F).hom.app O(X)) ≫
        (underlyingInverseImageIdentification G).hom.app ((Sheaf.ringedInverseImage F).obj O(X)) := by
    let : PreservesFiniteLimits F.L := F.preservesFiniteLimits
    let : PreservesFiniteLimits G.L := G.preservesFiniteLimits
    let : PreservesFiniteLimits (F.L ⋙ G.L) := inferInstance
    let : F.L.Braided := Functor.Braided.ofChosenFiniteProducts F.L
    let : G.L.Braided := Functor.Braided.ofChosenFiniteProducts G.L
    let : (F.L ⋙ G.L).Braided := Functor.Braided.ofChosenFiniteProducts (F.L ⋙ G.L)
    let EX := Sheaf.sheafCommRingEquivCommRingObj J(X)
    let EY := Sheaf.sheafCommRingEquivCommRingObj J(Y)
    let EZ := Sheaf.sheafCommRingEquivCommRingObj J(Z)
    let T₁ := (finiteProductCommRingObjectTransport.1
      (Sheaf J(X) (Type (u + 1))) (Sheaf J(Y) (Type (u + 1))) F.L).1
    let T₂ := (finiteProductCommRingObjectTransport.1
      (Sheaf J(Y) (Type (u + 1))) (Sheaf J(Z) (Type (u + 1))) G.L).1
    let stdBraided : (F.L ⋙ G.L).Braided := Functor.Braided.instComp F.L G.L
    let bridge := (@finiteProductCommRingObjectTransport.2.2.2.1
      (Sheaf J(X) (Type (u + 1))) (Sheaf J(Z) (Type (u + 1)))
      _ _ _ _ _ _ (F.L ⋙ G.L) (F.L ⋙ G.L)
      (Functor.Braided.ofChosenFiniteProducts (F.L ⋙ G.L))
      stdBraided (Iso.refl (F.L ⋙ G.L))).1
    let compT : (@finiteProductCommRingObjectTransport.1
        (Sheaf J(X) (Type (u + 1))) (Sheaf J(Z) (Type (u + 1)))
        _ _ _ _ _ _ (F.L ⋙ G.L) stdBraided).1 ≅ T₁ ⋙ T₂ := by
      let : (F.L ⋙ G.L).Braided := stdBraided
      exact finiteProductCommRingObjectTransport.2.2.1
        (Sheaf J(X) (Type (u + 1))) (Sheaf J(Y) (Type (u + 1))) (Sheaf J(Z) (Type (u + 1)))
        F.L G.L
    let m := (bridge ≪≫ compT).hom.app (EX.functor.obj O(X)) ≫
      T₂.map (EY.counitIso.symm.hom.app (T₁.obj (EX.functor.obj O(X))))
    have hnat := congrArg CommRingObjCat.Hom.hom (EZ.counitIso.symm.hom.naturality m)
    have hm_hom : m.hom = G.L.map (EY.counitIso.symm.hom.app (T₁.obj (EX.functor.obj O(X)))).hom := by
      change ((bridge ≪≫ compT).hom.app (EX.functor.obj O(X))).hom ≫
        (T₂.map (EY.counitIso.symm.hom.app (T₁.obj (EX.functor.obj O(X))))).hom = _
      have hbc : ((bridge ≪≫ compT).hom.app (EX.functor.obj O(X))).hom = 𝟙 _ :=
        Category.id_comp _
      exact (congrArg (· ≫ _) hbc).trans (Category.id_comp _)
    have hmapc : UZ.map ((inverseImageCompositionComparison F G).hom.app O(X)) =
        (EZ.functor.map (EZ.inverse.map m)).hom := by
      apply ObjectProperty.hom_ext
      ext W x
      rfl
    have htarget :
        ((Sheaf.sheafCommRingEquivCommRingObj J(Z)).counitIso.symm.hom.app
            ((finiteProductCommRingObjectTransport.1 (Sheaf J(X) (Type (u + 1)))
              (Sheaf J(Z) (Type (u + 1))) (F.L ⋙ G.L)).1.obj (EX.functor.obj O(X)))).hom ≫
          (EZ.functor.map (EZ.inverse.map m)).hom =
        G.L.map ((Sheaf.sheafCommRingEquivCommRingObj J(Y)).counitIso.symm.hom.app
            (T₁.obj (EX.functor.obj O(X)))).hom ≫
          ((Sheaf.sheafCommRingEquivCommRingObj J(Z)).counitIso.symm.hom.app
            (T₂.obj (EY.functor.obj ((Sheaf.ringedInverseImage F).obj O(X))))).hom := by
      rw [← hm_hom]
      exact hnat.symm
    change (underlyingInverseImageIdentification (F.comp G)).hom.app O(X) ≫
        UZ.map ((inverseImageCompositionComparison F G).hom.app O(X)) = _
    rw [hui_eq (F.comp G) O(X), hui_eq F O(X), hui_eq G ((Sheaf.ringedInverseImage F).obj O(X)),
      hmapc]
    exact htarget
  have hlhs_underlying :
      UX.map ((ringedInverseDirectAdjunction H).homEquiv O(X) O(Z) lhs) ≫
        (underlyingDirectImageIdentification H).inv.app O(Z) ≫
        cIso.hom.app (UZ.obj O(Z)) =
      kf ≫ F.R.map kg := by
    rw [← Category.assoc, (ringedHomEquivalenceUnderlyingAgreement H O(X) O(Z)).1 lhs]
    have hconj :
        ∀ q : H.L.obj (UX.obj O(X)) ⟶ UZ.obj O(Z),
        H.adj.homEquiv (UX.obj O(X)) (UZ.obj O(Z)) q ≫ cIso.hom.app (UZ.obj O(Z)) =
          (F.adj.comp G.adj).homEquiv (UX.obj O(X)) (UZ.obj O(Z))
            (α.inv.app (UX.obj O(X)) ≫ q) := by
      intro q
      apply ((F.adj.comp G.adj).homEquiv (UX.obj O(X)) (UZ.obj O(Z))).symm.injective
      rw [Equiv.symm_apply_apply]
      change ((F.adj.comp G.adj).homEquiv (UX.obj O(X)) (UZ.obj O(Z))).symm
        (H.adj.homEquiv (UX.obj O(X)) (UZ.obj O(Z)) q ≫
          (conjugateEquiv H.adj (F.adj.comp G.adj) α.inv).app (UZ.obj O(Z))) = _
      rw [(F.adj.comp G.adj).homEquiv_naturality_left_symm]
      have hc' : ((F.adj.comp G.adj).homEquiv (H.R.obj (UZ.obj O(Z))) (UZ.obj O(Z))).symm
          ((conjugateEquiv H.adj (F.adj.comp G.adj) α.inv).app (UZ.obj O(Z))) =
          α.inv.app (H.R.obj (UZ.obj O(Z))) ≫ H.adj.counit.app (UZ.obj O(Z)) :=
        conjugateEquiv_counit H.adj (F.adj.comp G.adj) α.inv (UZ.obj O(Z))
      rw [hc', ← Category.assoc, α.inv.naturality, Category.assoc]
      congr 1
      rw [← Adjunction.homEquiv_symm_apply]
      exact (H.adj.homEquiv (UX.obj O(X)) (UZ.obj O(Z))).symm_apply_apply q
    rw [hconj]
    have hmap_lhs :
        α.inv.app (UX.obj O(X)) ≫
          (underlyingInverseImageIdentification H).hom.app O(X) ≫ UZ.map lhs =
        G.L.map ((F.adj.homEquiv (UX.obj O(X)) (UY.obj O(Y))).symm kf) ≫
          (G.adj.homEquiv (UY.obj O(Y)) (UZ.obj O(Z))).symm kg := by
      have hnatG :
          (underlyingInverseImageIdentification G).hom.app ((Sheaf.ringedInverseImage F).obj O(X)) ≫
            UZ.map ((Sheaf.ringedInverseImage G).map pf.structureMap) =
          G.L.map (UY.map pf.structureMap) ≫
            (underlyingInverseImageIdentification G).hom.app O(Y) :=
        ((underlyingInverseImageIdentification G).hom.naturality pf.structureMap).symm
      have hf_adj :
          (underlyingInverseImageIdentification F).hom.app O(X) ≫ UY.map pf.structureMap =
            (F.adj.homEquiv (UX.obj O(X)) (UY.obj O(Y))).symm kf :=
        (ringedHomEquivalenceUnderlyingAgreement F O(X) O(Y)).2
          (structureSheafRingMap f hX hY)
      have hg_adj :
          (underlyingInverseImageIdentification G).hom.app O(Y) ≫ UZ.map pg.structureMap =
            (G.adj.homEquiv (UY.obj O(Y)) (UZ.obj O(Z))).symm kg :=
        (ringedHomEquivalenceUnderlyingAgreement G O(Y) O(Z)).2
          (structureSheafRingMap g hY hZ)
      calc
        α.inv.app (UX.obj O(X)) ≫
            (underlyingInverseImageIdentification H).hom.app O(X) ≫ UZ.map lhs
            = α.inv.app (UX.obj O(X)) ≫
              ((underlyingInverseImageIdentification H).hom.app O(X) ≫
                UZ.map ((inverseImageTwoMorphismComparison t).hom.app O(X))) ≫
              UZ.map ((inverseImageCompositionComparison F G).hom.app O(X)) ≫
              UZ.map ((Sheaf.ringedInverseImage G).map pf.structureMap) ≫
              UZ.map pg.structureMap := by
                simp only [lhs, Functor.map_comp, Category.assoc]
        _ = (α.inv.app (UX.obj O(X)) ≫ α.hom.app (UX.obj O(X))) ≫
              (uFG ≫ UZ.map ((inverseImageCompositionComparison F G).hom.app O(X))) ≫
              UZ.map ((Sheaf.ringedInverseImage G).map pf.structureMap) ≫
              UZ.map pg.structureMap := by
                rw [htwo_underlying, Category.assoc, Category.assoc, Category.assoc]
        _ = G.L.map ((underlyingInverseImageIdentification F).hom.app O(X)) ≫
              ((underlyingInverseImageIdentification G).hom.app
                ((Sheaf.ringedInverseImage F).obj O(X)) ≫
                UZ.map ((Sheaf.ringedInverseImage G).map pf.structureMap)) ≫
              UZ.map pg.structureMap := by
                rw [α.inv_hom_id_app, Category.id_comp, hcomp_underlying, Category.assoc,
                  ← Category.assoc ((underlyingInverseImageIdentification G).hom.app _)]
        _ = G.L.map ((underlyingInverseImageIdentification F).hom.app O(X) ≫
                UY.map pf.structureMap) ≫
              ((underlyingInverseImageIdentification G).hom.app O(Y) ≫
                UZ.map pg.structureMap) := by
                rw [hnatG, G.L.map_comp, Category.assoc, Category.assoc]
        _ = G.L.map ((F.adj.homEquiv (UX.obj O(X)) (UY.obj O(Y))).symm kf) ≫
              (G.adj.homEquiv (UY.obj O(Y)) (UZ.obj O(Z))).symm kg := by
                rw [hf_adj, hg_adj]
    rw [hmap_lhs, Adjunction.comp_homEquiv]
    change F.adj.homEquiv _ _ (G.adj.homEquiv _ _ _) = _
    rw [G.adj.homEquiv_naturality_left, Equiv.apply_symm_apply,
      F.adj.homEquiv_naturality_right, Equiv.apply_symm_apply]
  have hrhs_underlying :
      UX.map ((ringedInverseDirectAdjunction H).homEquiv O(X) O(Z) p.structureMap) ≫
        (underlyingDirectImageIdentification H).inv.app O(Z) ≫
        cIso.hom.app (UZ.obj O(Z)) =
      kgf ≫ cIso.hom.app (UZ.obj O(Z)) := by
    have hp : (ringedInverseDirectAdjunction H).homEquiv O(X) O(Z) p.structureMap =
        structureSheafRingMap (g.vcomp f) hX hZ :=
      ((ringedInverseDirectAdjunction H).homEquiv O(X) O(Z)).apply_symm_apply _
    exact (congrArg (fun m => UX.map m ≫ (underlyingDirectImageIdentification H).inv.app O(Z) ≫
      cIso.hom.app (UZ.obj O(Z))) hp).trans (Category.assoc _ _ _).symm
  have hconj_eval :
      ∀ (B : Sheaf J(Z) (Type (u + 1))) (V : Site(X))
        (ψ : ((sectionPairFunctor (g.vcomp f) hX hZ).obj V ⟶ B)),
      ((cIso.hom.app B).hom.app (op V) ψ : (sectionPairFunctor f hX hY).obj V ⟶ G.R.obj B) =
        G.adj.homEquiv ((sectionPairFunctor f hX hY).obj V) B
          (etaleCompositionOnRepresentable f g hX hY hZ V ≫ ψ) := by
    intro B V ψ
    let P := sectionPairFunctor f hX hY
    let Q := sectionPairFunctor (g.vcomp f) hX hZ
    let β : P ⋙ G.L ≅ Q := NatIso.ofComponents
      (fun V => haveI := (etaleCompositionSectionPairLaws f g hX hY hZ).2 V
                asIso (etaleCompositionOnRepresentable f g hX hY hZ V))
      (fun a => (etaleCompositionSectionPairLaws f g hX hY hZ).1 a)
    let : G.L.IsLeftAdjoint := G.adj.isLeftAdjoint
    let e := (G.L.lanCompIsoOfPreserves uliftYoneda.{u + 1}).app P
    let A := H.R.obj B
    have hf_hom : ∀ (S : Sheaf J(X) (Type (u + 1))) (T : Sheaf J(Y) (Type (u + 1)))
        (φ : F.L.obj S ⟶ T) (x : S.obj.obj (op V)),
        ((F.adj.homEquiv S T φ).hom.app (op V) x : P.obj V ⟶ T) =
          (uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V ≫
            (uliftYoneda.{u + 1}.leftKanExtension P).map (uliftYonedaEquiv.symm x) ≫ φ := by
      intro S T φ x
      have h0 := Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{u + 1}
        (L := uliftYoneda.{u + 1}.leftKanExtension P)
        (uliftYoneda.{u + 1}.leftKanExtensionUnit P) (P := S.obj) (Y := T) φ (Z := op V) x
      let comm2 : 𝟭 _ ⋙ Presheaf.restrictedULiftYoneda.{u + 1} P ≅
          F.R ⋙ sheafToPresheaf J(X) (Type (u + 1)) :=
        (Presheaf.restrictedULiftYoneda.{u + 1} P).leftUnitor.trans
          (Functor.isoWhiskerRight (uliftYonedaIsoYoneda.{u + 1, u + 1})
            ((Functor.whiskeringLeft Site(X)ᵒᵖ (Sheaf J(Y) (Type (u + 1)))ᵒᵖ (Type (u + 1))).obj P.op))
      have h1 := Adjunction.restrictFullyFaithful_homEquiv_apply
        (Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
          (L := uliftYoneda.{u + 1}.leftKanExtension P)
          (uliftYoneda.{u + 1}.leftKanExtensionUnit P))
        (fullyFaithfulSheafToPresheaf J(X) (Type (u + 1)))
        (Functor.FullyFaithful.id (Sheaf J(Y) (Type (u + 1))))
        ((sheafToPresheaf J(X) (Type (u + 1)) ⋙ uliftYoneda.{u + 1}.leftKanExtension P).rightUnitor.symm)
        comm2
        (X := S) (Y := T) φ
      have h2 : (F.adj.homEquiv S T φ).hom =
          ((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
            (L := uliftYoneda.{u + 1}.leftKanExtension P)
            (uliftYoneda.{u + 1}.leftKanExtensionUnit P)).homEquiv S.obj T φ) ≫
          comm2.hom.app T := by
        have h1' : (F.adj.homEquiv S T φ).hom =
            (Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
              (L := uliftYoneda.{u + 1}.leftKanExtension P)
              (uliftYoneda.{u + 1}.leftKanExtensionUnit P)).unit.app S.obj ≫
            (Presheaf.restrictedULiftYoneda.{u + 1} P).map (𝟙 _) ≫
            (Presheaf.restrictedULiftYoneda.{u + 1} P).map φ ≫ comm2.hom.app T :=
          congrArg InducedCategory.Hom.hom h1
        refine h1'.trans ?_
        have hstep :
            (Presheaf.restrictedULiftYoneda.{u + 1} P).map
                (𝟙 ((uliftYoneda.{u + 1}.leftKanExtension P).obj S.obj)) ≫
              (Presheaf.restrictedULiftYoneda.{u + 1} P).map φ ≫ comm2.hom.app T =
            (Presheaf.restrictedULiftYoneda.{u + 1} P).map φ ≫ comm2.hom.app T :=
          (congrArg (· ≫ ((Presheaf.restrictedULiftYoneda.{u + 1} P).map φ ≫ comm2.hom.app T))
            (CategoryTheory.Functor.map_id (Presheaf.restrictedULiftYoneda.{u + 1} P)
              ((uliftYoneda.{u + 1}.leftKanExtension P).obj S.obj))).trans (Category.id_comp _)
        have hu :
            ((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
              (L := uliftYoneda.{u + 1}.leftKanExtension P)
              (uliftYoneda.{u + 1}.leftKanExtensionUnit P)).homEquiv S.obj T φ) =
            (Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
              (L := uliftYoneda.{u + 1}.leftKanExtension P)
              (uliftYoneda.{u + 1}.leftKanExtensionUnit P)).unit.app S.obj ≫
              (Presheaf.restrictedULiftYoneda.{u + 1} P).map φ :=
          Adjunction.homEquiv_unit _ _ _ _
        exact (congrArg
          ((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
            (L := uliftYoneda.{u + 1}.leftKanExtension P)
            (uliftYoneda.{u + 1}.leftKanExtensionUnit P)).unit.app S.obj ≫ ·) hstep).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ comm2.hom.app T) hu.symm))
      have hrf : ((F.adj.homEquiv S T φ).hom.app (op V) x : P.obj V ⟶ T) =
          (((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
            (L := uliftYoneda.{u + 1}.leftKanExtension P)
            (uliftYoneda.{u + 1}.leftKanExtensionUnit P)).homEquiv S.obj T φ).app (op V) x).down :=
        congrArg (fun m => m.app (op V) x) h2
      exact hrf.trans (congrArg ULift.down h0)
    have hh_hom : ∀ (S : Sheaf J(X) (Type (u + 1))) (T : Sheaf J(Z) (Type (u + 1)))
        (φ : H.L.obj S ⟶ T) (x : S.obj.obj (op V)),
        ((H.adj.homEquiv S T φ).hom.app (op V) x : Q.obj V ⟶ T) =
          (uliftYoneda.{u + 1}.leftKanExtensionUnit Q).app V ≫
            (uliftYoneda.{u + 1}.leftKanExtension Q).map (uliftYonedaEquiv.symm x) ≫ φ := by
      intro S T φ x
      have h0 := Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{u + 1}
        (L := uliftYoneda.{u + 1}.leftKanExtension Q)
        (uliftYoneda.{u + 1}.leftKanExtensionUnit Q) (P := S.obj) (Y := T) φ (Z := op V) x
      let comm2 : 𝟭 _ ⋙ Presheaf.restrictedULiftYoneda.{u + 1} Q ≅
          H.R ⋙ sheafToPresheaf J(X) (Type (u + 1)) :=
        (Presheaf.restrictedULiftYoneda.{u + 1} Q).leftUnitor.trans
          (Functor.isoWhiskerRight (uliftYonedaIsoYoneda.{u + 1, u + 1})
            ((Functor.whiskeringLeft Site(X)ᵒᵖ (Sheaf J(Z) (Type (u + 1)))ᵒᵖ (Type (u + 1))).obj Q.op))
      have h1 := Adjunction.restrictFullyFaithful_homEquiv_apply
        (Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
          (L := uliftYoneda.{u + 1}.leftKanExtension Q)
          (uliftYoneda.{u + 1}.leftKanExtensionUnit Q))
        (fullyFaithfulSheafToPresheaf J(X) (Type (u + 1)))
        (Functor.FullyFaithful.id (Sheaf J(Z) (Type (u + 1))))
        ((sheafToPresheaf J(X) (Type (u + 1)) ⋙ uliftYoneda.{u + 1}.leftKanExtension Q).rightUnitor.symm)
        comm2
        (X := S) (Y := T) φ
      have h2 : (H.adj.homEquiv S T φ).hom =
          ((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
            (L := uliftYoneda.{u + 1}.leftKanExtension Q)
            (uliftYoneda.{u + 1}.leftKanExtensionUnit Q)).homEquiv S.obj T φ) ≫
          comm2.hom.app T := by
        have h1' : (H.adj.homEquiv S T φ).hom =
            (Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
              (L := uliftYoneda.{u + 1}.leftKanExtension Q)
              (uliftYoneda.{u + 1}.leftKanExtensionUnit Q)).unit.app S.obj ≫
            (Presheaf.restrictedULiftYoneda.{u + 1} Q).map (𝟙 _) ≫
            (Presheaf.restrictedULiftYoneda.{u + 1} Q).map φ ≫ comm2.hom.app T :=
          congrArg InducedCategory.Hom.hom h1
        refine h1'.trans ?_
        have hstep :
            (Presheaf.restrictedULiftYoneda.{u + 1} Q).map
                (𝟙 ((uliftYoneda.{u + 1}.leftKanExtension Q).obj S.obj)) ≫
              (Presheaf.restrictedULiftYoneda.{u + 1} Q).map φ ≫ comm2.hom.app T =
            (Presheaf.restrictedULiftYoneda.{u + 1} Q).map φ ≫ comm2.hom.app T :=
          (congrArg (· ≫ ((Presheaf.restrictedULiftYoneda.{u + 1} Q).map φ ≫ comm2.hom.app T))
            (CategoryTheory.Functor.map_id (Presheaf.restrictedULiftYoneda.{u + 1} Q)
              ((uliftYoneda.{u + 1}.leftKanExtension Q).obj S.obj))).trans (Category.id_comp _)
        have hu :
            ((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
              (L := uliftYoneda.{u + 1}.leftKanExtension Q)
              (uliftYoneda.{u + 1}.leftKanExtensionUnit Q)).homEquiv S.obj T φ) =
            (Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
              (L := uliftYoneda.{u + 1}.leftKanExtension Q)
              (uliftYoneda.{u + 1}.leftKanExtensionUnit Q)).unit.app S.obj ≫
              (Presheaf.restrictedULiftYoneda.{u + 1} Q).map φ :=
          Adjunction.homEquiv_unit _ _ _ _
        exact (congrArg
          ((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
            (L := uliftYoneda.{u + 1}.leftKanExtension Q)
            (uliftYoneda.{u + 1}.leftKanExtensionUnit Q)).unit.app S.obj ≫ ·) hstep).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ comm2.hom.app T) hu.symm))
      have hrf : ((H.adj.homEquiv S T φ).hom.app (op V) x : Q.obj V ⟶ T) =
          (((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
            (L := uliftYoneda.{u + 1}.leftKanExtension Q)
            (uliftYoneda.{u + 1}.leftKanExtensionUnit Q)).homEquiv S.obj T φ).app (op V) x).down :=
        congrArg (fun m => m.app (op V) x) h2
      exact hrf.trans (congrArg ULift.down h0)
    have hc_def : cIso.hom.app B =
        (F.adj.comp G.adj).homEquiv A B (α.inv.app A ≫ H.adj.counit.app B) := by
      apply ((F.adj.comp G.adj).homEquiv A B).symm.injective
      rw [Equiv.symm_apply_apply]
      exact conjugateEquiv_counit H.adj (F.adj.comp G.adj) α.inv B
    let ψA : A.obj.obj (op V) := ψ
    have hstep1 :
        ((cIso.hom.app B).hom.app (op V) ψA : P.obj V ⟶ G.R.obj B) =
          (uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V ≫
            (uliftYoneda.{u + 1}.leftKanExtension P).map (uliftYonedaEquiv.symm ψA) ≫
            G.adj.homEquiv (F.L.obj A) B (α.inv.app A ≫ H.adj.counit.app B) := by
      have h1 := congrArg (fun m => (m.hom.app (op V) ψA : P.obj V ⟶ G.R.obj B))
        (hc_def.trans (by rw [Adjunction.comp_homEquiv]))
      exact h1.trans (hf_hom A (G.R.obj B)
        (G.adj.homEquiv (F.L.obj A) B (α.inv.app A ≫ H.adj.counit.app B)) ψA)
    have hpull :
        (uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V ≫
          (uliftYoneda.{u + 1}.leftKanExtension P).map (uliftYonedaEquiv.symm ψA) ≫
          G.adj.homEquiv (F.L.obj A) B (α.inv.app A ≫ H.adj.counit.app B) =
        G.adj.homEquiv (P.obj V) B
          (G.L.map ((uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V) ≫
            G.L.map ((uliftYoneda.{u + 1}.leftKanExtension P).map (uliftYonedaEquiv.symm ψA)) ≫
            α.inv.app A ≫ H.adj.counit.app B) := by
      have h2 := (G.adj.homEquiv_naturality_left
        ((uliftYoneda.{u + 1}.leftKanExtension P).map (uliftYonedaEquiv.symm ψA) :
          (uliftYoneda.{u + 1}.leftKanExtension P).obj (uliftYoneda.{u + 1}.obj V) ⟶ F.L.obj A)
        (α.inv.app A ≫ H.adj.counit.app B)).symm
      have h1 := (G.adj.homEquiv_naturality_left
        ((uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V)
        (G.L.map ((uliftYoneda.{u + 1}.leftKanExtension P).map (uliftYonedaEquiv.symm ψA)) ≫
          α.inv.app A ≫ H.adj.counit.app B)).symm
      exact (congrArg ((uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V ≫ ·) h2).trans h1
    refine (hstep1.trans hpull).trans ?_
    apply congrArg (G.adj.homEquiv (P.obj V) B)
    let eA : G.L.obj ((uliftYoneda.{u + 1}.leftKanExtension P).obj A.obj) ⟶
        (uliftYoneda.{u + 1}.leftKanExtension (P ⋙ G.L)).obj A.obj := e.hom.app A.obj
    let eV : G.L.obj ((uliftYoneda.{u + 1}.leftKanExtension P).obj (uliftYoneda.{u + 1}.obj V)) ⟶
        (uliftYoneda.{u + 1}.leftKanExtension (P ⋙ G.L)).obj (uliftYoneda.{u + 1}.obj V) :=
      e.hom.app (uliftYoneda.{u + 1}.obj V)
    let bA : (uliftYoneda.{u + 1}.leftKanExtension (P ⋙ G.L)).obj A.obj ⟶
        (uliftYoneda.{u + 1}.leftKanExtension Q).obj A.obj :=
      (uliftYoneda.{u + 1}.lan.map β.hom).app A.obj
    let bV : (uliftYoneda.{u + 1}.leftKanExtension (P ⋙ G.L)).obj (uliftYoneda.{u + 1}.obj V) ⟶
        (uliftYoneda.{u + 1}.leftKanExtension Q).obj (uliftYoneda.{u + 1}.obj V) :=
      (uliftYoneda.{u + 1}.lan.map β.hom).app (uliftYoneda.{u + 1}.obj V)
    let uP : P.obj V ⟶ (uliftYoneda.{u + 1}.leftKanExtension P).obj (uliftYoneda.{u + 1}.obj V) :=
      (uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V
    let uPG : G.L.obj (P.obj V) ⟶
        (uliftYoneda.{u + 1}.leftKanExtension (P ⋙ G.L)).obj (uliftYoneda.{u + 1}.obj V) :=
      (uliftYoneda.{u + 1}.leftKanExtensionUnit (P ⋙ G.L)).app V
    let uQ : Q.obj V ⟶ (uliftYoneda.{u + 1}.leftKanExtension Q).obj (uliftYoneda.{u + 1}.obj V) :=
      (uliftYoneda.{u + 1}.leftKanExtensionUnit Q).app V
    have hαinv : α.inv.app A = eA ≫ bA := Category.id_comp _
    let yψ : uliftYoneda.{u + 1}.obj V ⟶ A.obj := uliftYonedaEquiv.symm ψA
    have hnat_e :
        G.L.map ((uliftYoneda.{u + 1}.leftKanExtension P).map yψ) ≫ eA =
          eV ≫ (uliftYoneda.{u + 1}.leftKanExtension (P ⋙ G.L)).map yψ :=
      e.hom.naturality yψ
    have hnat_β :
        (uliftYoneda.{u + 1}.leftKanExtension (P ⋙ G.L)).map yψ ≫ bA =
          bV ≫ (uliftYoneda.{u + 1}.leftKanExtension Q).map yψ :=
      (uliftYoneda.{u + 1}.lan.map β.hom).naturality yψ
    have hfac_e : G.L.map uP ≫ eV = uPG :=
      Functor.leftKanExtensionCompIsoOfPreserves_hom_fac_app G.L P uliftYoneda.{u + 1} V
    have hfac_β : uPG ≫ bV = β.hom.app V ≫ uQ := by
      simp [uPG, bV, uQ, Functor.lan]
    let cB : (uliftYoneda.{u + 1}.leftKanExtension Q).obj A.obj ⟶ B := H.adj.counit.app B
    have hcounit_ψ :
        uQ ≫ (uliftYoneda.{u + 1}.leftKanExtension Q).map yψ ≫ cB = ψ := by
      have hc1 : H.adj.homEquiv A B (H.adj.counit.app B) = 𝟙 A := by
        rw [Adjunction.homEquiv_unit]
        exact H.adj.right_triangle_components B
      exact (hh_hom A B (H.adj.counit.app B) ψA).symm.trans
        (congrArg (fun m => m.hom.app (op V) ψA) hc1)
    have hgoal_eq :
        G.L.map uP ≫ G.L.map ((uliftYoneda.{u + 1}.leftKanExtension P).map yψ) ≫
          α.inv.app A ≫ H.adj.counit.app B =
        etaleCompositionOnRepresentable f g hX hY hZ V ≫ ψ := by
      change G.L.map uP ≫ G.L.map ((uliftYoneda.{u + 1}.leftKanExtension P).map yψ) ≫
          (α.inv.app A : G.L.obj ((uliftYoneda.{u + 1}.leftKanExtension P).obj A.obj) ⟶
            (uliftYoneda.{u + 1}.leftKanExtension Q).obj A.obj) ≫ cB = _
      rw [hαinv]
      calc
        G.L.map uP ≫ G.L.map ((uliftYoneda.{u + 1}.leftKanExtension P).map yψ) ≫
            (eA ≫ bA) ≫ cB
            = (G.L.map uP ≫ eV) ≫
              ((uliftYoneda.{u + 1}.leftKanExtension (P ⋙ G.L)).map yψ ≫ bA) ≫ cB := by
                rw [Category.assoc eA bA cB,
                  ← Category.assoc (G.L.map ((uliftYoneda.{u + 1}.leftKanExtension P).map yψ)) eA,
                  hnat_e]
                simp only [Category.assoc]
        _ = (uPG ≫ bV) ≫
              (uliftYoneda.{u + 1}.leftKanExtension Q).map yψ ≫ cB := by
                rw [hfac_e, hnat_β, Category.assoc bV, ← Category.assoc uPG bV]
        _ = β.hom.app V ≫
              (uQ ≫ (uliftYoneda.{u + 1}.leftKanExtension Q).map yψ ≫ cB) := by
                rw [hfac_β, Category.assoc]
        _ = etaleCompositionOnRepresentable f g hX hY hZ V ≫ ψ := by
                rw [hcounit_ψ]; rfl
    exact hgoal_eq
  have hsection_eq :
      ∀ (V : Site(X)) (s : globalFunctions V.V.obj),
      ((kf ≫ F.R.map kg).hom.app (op V))
          (((sheafificationAdjunction J(X) CommRingCat.{u + 1}).unit.app
            (structurePresheaf X.toSchPseudofunctor)).app (op V) s) =
        ((kgf ≫ cIso.hom.app (UZ.obj O(Z))).hom.app (op V))
          (((sheafificationAdjunction J(X) CommRingCat.{u + 1}).unit.app
            (structurePresheaf X.toSchPseudofunctor)).app (op V) s) := by
    intro V s
    have hkf_eval : kf.hom.app (op V)
        (((sheafificationAdjunction J(X) CommRingCat.{u + 1}).unit.app
          (structurePresheaf X.toSchPseudofunctor)).app (op V) s) =
        sectionwiseValue f hX hY V s := by
      have h1 : (((sheafificationAdjunction J(X) CommRingCat.{u + 1}).homEquiv
          (structurePresheaf X.toSchPseudofunctor)
          ((Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism f hX hY)).obj O(Y)))
          (structureSheafRingMap f hX hY)).app (op V) s = sectionwiseValue f hX hY V s :=
        congrArg (fun m => (m.app (op V)) s)
          (((sheafificationAdjunction J(X) CommRingCat.{u + 1}).homEquiv
            (structurePresheaf X.toSchPseudofunctor)
            ((Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism f hX hY)).obj O(Y))).apply_symm_apply _)
      have hu := congrArg (fun m => (m.app (op V)) s)
        ((sheafificationAdjunction J(X) CommRingCat.{u + 1}).homEquiv_unit
          (X := structurePresheaf X.toSchPseudofunctor)
          (Y := (Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism f hX hY)).obj O(Y))
          (structureSheafRingMap f hX hY))
      exact (hdi_inv_eq F O(Y) (op V) _).trans (hu.symm.trans h1)
    have hkg_eval : ∀ (U : Site(Y)) (r : globalFunctions U.V.obj),
        kg.hom.app (op U)
          (((sheafificationAdjunction J(Y) CommRingCat.{u + 1}).unit.app
            (structurePresheaf Y.toSchPseudofunctor)).app (op U) r) =
        sectionwiseValue g hY hZ U r := by
      intro U r
      have h1 : (((sheafificationAdjunction J(Y) CommRingCat.{u + 1}).homEquiv
          (structurePresheaf Y.toSchPseudofunctor)
          ((Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism g hY hZ)).obj O(Z)))
          (structureSheafRingMap g hY hZ)).app (op U) r = sectionwiseValue g hY hZ U r :=
        congrArg (fun m => (m.app (op U)) r)
          (((sheafificationAdjunction J(Y) CommRingCat.{u + 1}).homEquiv
            (structurePresheaf Y.toSchPseudofunctor)
            ((Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism g hY hZ)).obj O(Z))).apply_symm_apply _)
      have hu := congrArg (fun m => (m.app (op U)) r)
        ((sheafificationAdjunction J(Y) CommRingCat.{u + 1}).homEquiv_unit
          (X := structurePresheaf Y.toSchPseudofunctor)
          (Y := (Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism g hY hZ)).obj O(Z))
          (structureSheafRingMap g hY hZ))
      exact (hdi_inv_eq G O(Z) (op U) _).trans (hu.symm.trans h1)
    have hkgf_eval : kgf.hom.app (op V)
        (((sheafificationAdjunction J(X) CommRingCat.{u + 1}).unit.app
          (structurePresheaf X.toSchPseudofunctor)).app (op V) s) =
        sectionwiseValue (g.vcomp f) hX hZ V s := by
      have h1 : (((sheafificationAdjunction J(X) CommRingCat.{u + 1}).homEquiv
          (structurePresheaf X.toSchPseudofunctor)
          ((Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism (g.vcomp f) hX hZ)).obj O(Z)))
          (structureSheafRingMap (g.vcomp f) hX hZ)).app (op V) s =
        sectionwiseValue (g.vcomp f) hX hZ V s :=
        congrArg (fun m => (m.app (op V)) s)
          (((sheafificationAdjunction J(X) CommRingCat.{u + 1}).homEquiv
            (structurePresheaf X.toSchPseudofunctor)
            ((Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism (g.vcomp f) hX hZ)).obj O(Z))).apply_symm_apply _)
      have hu := congrArg (fun m => (m.app (op V)) s)
        ((sheafificationAdjunction J(X) CommRingCat.{u + 1}).homEquiv_unit
          (X := structurePresheaf X.toSchPseudofunctor)
          (Y := (Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism (g.vcomp f) hX hZ)).obj O(Z))
          (structureSheafRingMap (g.vcomp f) hX hZ))
      exact (hdi_inv_eq H O(Z) (op V) _).trans (hu.symm.trans h1)
    let svf : (sectionPairFunctor f hX hY).obj V ⟶ UY.obj O(Y) := sectionwiseValue f hX hY V s
    let svgf : (sectionPairFunctor (g.vcomp f) hX hZ).obj V ⟶ UZ.obj O(Z) :=
      sectionwiseValue (g.vcomp f) hX hZ V s
    have hL_eq :
        ((kf ≫ F.R.map kg).hom.app (op V))
          (((sheafificationAdjunction J(X) CommRingCat.{u + 1}).unit.app
            (structurePresheaf X.toSchPseudofunctor)).app (op V) s) =
        svf ≫ kg :=
      congrArg ((F.R.map kg).hom.app (op V)) hkf_eval
    have hR_eq :
        ((kgf ≫ cIso.hom.app (UZ.obj O(Z))).hom.app (op V))
          (((sheafificationAdjunction J(X) CommRingCat.{u + 1}).unit.app
            (structurePresheaf X.toSchPseudofunctor)).app (op V) s) =
        G.adj.homEquiv ((sectionPairFunctor f hX hY).obj V) (UZ.obj O(Z))
          (etaleCompositionOnRepresentable f g hX hY hZ V ≫ svgf) :=
      (congrArg ((cIso.hom.app (UZ.obj O(Z))).hom.app (op V)) hkgf_eval).trans
        (hconj_eval (UZ.obj O(Z)) V svgf)
    refine hL_eq.trans ((?_ : svf ≫ kg = _).trans hR_eq.symm)
    rw [G.adj.homEquiv_naturality_right]
    have hrep_adj :
        G.adj.homEquiv ((sectionPairFunctor f hX hY).obj V)
          ((sectionPairFunctor (g.vcomp f) hX hZ).obj V)
          (etaleCompositionOnRepresentable f g hX hY hZ V) =
        ⟨{ app := fun U => TypeCat.ofHom (fun sp => etaleComposeOnSectionPair f g hX hY hZ V U.unop sp)
           naturality := fun U U' b => by
             ext sp
             apply ObjectProperty.hom_ext
             ext W tp
             exact (etaleCompositeSectionPairNaturality f g hX hY hZ V).2 b sp W.unop tp }⟩ := by
      let Pg := sectionPairFunctor g hY hZ
      let S0 := (sectionPairFunctor f hX hY).obj V
      let T0 := (sectionPairFunctor (g.vcomp f) hX hZ).obj V
      let comm2 : 𝟭 _ ⋙ Presheaf.restrictedULiftYoneda.{u + 1} Pg ≅
          G.R ⋙ sheafToPresheaf J(Y) (Type (u + 1)) :=
        (Presheaf.restrictedULiftYoneda.{u + 1} Pg).leftUnitor.trans
          (Functor.isoWhiskerRight (uliftYonedaIsoYoneda.{u + 1, u + 1})
            ((Functor.whiskeringLeft Site(Y)ᵒᵖ (Sheaf J(Z) (Type (u + 1)))ᵒᵖ (Type (u + 1))).obj Pg.op))
      have h1 := Adjunction.restrictFullyFaithful_homEquiv_apply
        (Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
          (L := uliftYoneda.{u + 1}.leftKanExtension Pg)
          (uliftYoneda.{u + 1}.leftKanExtensionUnit Pg))
        (fullyFaithfulSheafToPresheaf J(Y) (Type (u + 1)))
        (Functor.FullyFaithful.id (Sheaf J(Z) (Type (u + 1))))
        ((sheafToPresheaf J(Y) (Type (u + 1)) ⋙ uliftYoneda.{u + 1}.leftKanExtension Pg).rightUnitor.symm)
        comm2
        (X := S0) (Y := T0) (etaleCompositionOnRepresentable f g hX hY hZ V)
      have h2 : (G.adj.homEquiv S0 T0 (etaleCompositionOnRepresentable f g hX hY hZ V)).hom =
          ((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
            (L := uliftYoneda.{u + 1}.leftKanExtension Pg)
            (uliftYoneda.{u + 1}.leftKanExtensionUnit Pg)).homEquiv S0.obj T0
              (etaleCompositionOnRepresentable f g hX hY hZ V)) ≫
          comm2.hom.app T0 := by
        have h1' : (G.adj.homEquiv S0 T0 (etaleCompositionOnRepresentable f g hX hY hZ V)).hom =
            (Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
              (L := uliftYoneda.{u + 1}.leftKanExtension Pg)
              (uliftYoneda.{u + 1}.leftKanExtensionUnit Pg)).unit.app S0.obj ≫
            (Presheaf.restrictedULiftYoneda.{u + 1} Pg).map (𝟙 _) ≫
            (Presheaf.restrictedULiftYoneda.{u + 1} Pg).map
              (etaleCompositionOnRepresentable f g hX hY hZ V) ≫ comm2.hom.app T0 :=
          congrArg InducedCategory.Hom.hom h1
        refine h1'.trans ?_
        have hstep :
            (Presheaf.restrictedULiftYoneda.{u + 1} Pg).map
                (𝟙 ((uliftYoneda.{u + 1}.leftKanExtension Pg).obj S0.obj)) ≫
              (Presheaf.restrictedULiftYoneda.{u + 1} Pg).map
                (etaleCompositionOnRepresentable f g hX hY hZ V) ≫ comm2.hom.app T0 =
            (Presheaf.restrictedULiftYoneda.{u + 1} Pg).map
                (etaleCompositionOnRepresentable f g hX hY hZ V) ≫ comm2.hom.app T0 :=
          (congrArg (· ≫ ((Presheaf.restrictedULiftYoneda.{u + 1} Pg).map
              (etaleCompositionOnRepresentable f g hX hY hZ V) ≫ comm2.hom.app T0))
            (CategoryTheory.Functor.map_id (Presheaf.restrictedULiftYoneda.{u + 1} Pg)
              ((uliftYoneda.{u + 1}.leftKanExtension Pg).obj S0.obj))).trans (Category.id_comp _)
        have hu :
            ((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
              (L := uliftYoneda.{u + 1}.leftKanExtension Pg)
              (uliftYoneda.{u + 1}.leftKanExtensionUnit Pg)).homEquiv S0.obj T0
                (etaleCompositionOnRepresentable f g hX hY hZ V)) =
            (Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
              (L := uliftYoneda.{u + 1}.leftKanExtension Pg)
              (uliftYoneda.{u + 1}.leftKanExtensionUnit Pg)).unit.app S0.obj ≫
              (Presheaf.restrictedULiftYoneda.{u + 1} Pg).map
                (etaleCompositionOnRepresentable f g hX hY hZ V) :=
          Adjunction.homEquiv_unit _ _ _ _
        exact (congrArg
          ((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
            (L := uliftYoneda.{u + 1}.leftKanExtension Pg)
            (uliftYoneda.{u + 1}.leftKanExtensionUnit Pg)).unit.app S0.obj ≫ ·) hstep).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ comm2.hom.app T0) hu.symm))
      apply ObjectProperty.hom_ext
      ext U sp
      have hrf : (G.adj.homEquiv S0 T0 (etaleCompositionOnRepresentable f g hX hY hZ V)).hom.app U sp =
          (((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
            (L := uliftYoneda.{u + 1}.leftKanExtension Pg)
            (uliftYoneda.{u + 1}.leftKanExtensionUnit Pg)).homEquiv S0.obj T0
              (etaleCompositionOnRepresentable f g hX hY hZ V)).app U sp).down :=
        congrArg (fun m => m.app U sp) h2
      exact hrf.trans (congrArg (fun m => (m.app U sp).down)
        (((Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
          (L := uliftYoneda.{u + 1}.leftKanExtension Pg)
          (uliftYoneda.{u + 1}.leftKanExtensionUnit Pg)).homEquiv S0.obj T0).apply_symm_apply _))
    rw [hrep_adj]
    apply ObjectProperty.hom_ext
    ext U sp
    change kg.hom.app U ((sectionwiseValue f hX hY V s).hom.app U sp) =
      etaleComposeOnSectionPair f g hX hY hZ V U.unop sp ≫ sectionwiseValue (g.vcomp f) hX hZ V s
    have hval : (sectionwiseValue f hX hY V s).hom.app U sp =
        ((sheafificationAdjunction J(Y) CommRingCat.{u + 1}).unit.app
          (structurePresheaf Y.toSchPseudofunctor)).app U (globalFunctionsMap sp.1.hom s) := rfl
    rw [hval, hkg_eval U.unop (globalFunctionsMap sp.1.hom s)]
    apply ObjectProperty.hom_ext
    ext W tp
    change ((sheafificationAdjunction J(Z) CommRingCat.{u + 1}).unit.app
        (structurePresheaf Z.toSchPseudofunctor)).app W
        (globalFunctionsMap tp.1.hom (globalFunctionsMap sp.1.hom s)) =
      ((sheafificationAdjunction J(Z) CommRingCat.{u + 1}).unit.app
        (structurePresheaf Z.toSchPseudofunctor)).app W
        (globalFunctionsMap (tp.1 ≫ sp.1).hom s)
    rw [globalFunctionsMap_comp_apply]
    rfl
  apply ((ringedInverseDirectAdjunction H).homEquiv O(X) O(Z)).injective
  apply ((sheafificationAdjunction J(X) CommRingCat.{u + 1}).homEquiv
    (structurePresheaf X.toSchPseudofunctor) ((Sheaf.ringedDirectImage H).obj O(Z))).injective
  apply NatTrans.ext
  funext V
  ext s
  let iso := (underlyingDirectImageIdentification H).symm.app O(Z) ≪≫ cIso.app (UZ.obj O(Z))
  have hstep :
      (iso.hom.hom.app V)
        ((((sheafificationAdjunction J(X) CommRingCat.{u + 1}).homEquiv
          (structurePresheaf X.toSchPseudofunctor)
          ((Sheaf.ringedDirectImage H).obj O(Z)))
          ((ringedInverseDirectAdjunction H).homEquiv O(X) O(Z) lhs)).app V s) =
      (iso.hom.hom.app V)
        ((((sheafificationAdjunction J(X) CommRingCat.{u + 1}).homEquiv
          (structurePresheaf X.toSchPseudofunctor)
          ((Sheaf.ringedDirectImage H).obj O(Z)))
          ((ringedInverseDirectAdjunction H).homEquiv O(X) O(Z) p.structureMap)).app V s) := by
    have huL := congrArg (fun m => iso.hom.hom.app V (m.app V s))
      ((sheafificationAdjunction J(X) CommRingCat.{u + 1}).homEquiv_unit
        (X := structurePresheaf X.toSchPseudofunctor)
        (Y := (Sheaf.ringedDirectImage H).obj O(Z))
        ((ringedInverseDirectAdjunction H).homEquiv O(X) O(Z) lhs))
    have huR := congrArg (fun m => iso.hom.hom.app V (m.app V s))
      ((sheafificationAdjunction J(X) CommRingCat.{u + 1}).homEquiv_unit
        (X := structurePresheaf X.toSchPseudofunctor)
        (Y := (Sheaf.ringedDirectImage H).obj O(Z))
        ((ringedInverseDirectAdjunction H).homEquiv O(X) O(Z) p.structureMap))
    have hL := congrArg (fun m => m.hom.app V
      (((sheafificationAdjunction J(X) CommRingCat.{u + 1}).unit.app
        (structurePresheaf X.toSchPseudofunctor)).app V s)) hlhs_underlying
    have hR := congrArg (fun m => m.hom.app V
      (((sheafificationAdjunction J(X) CommRingCat.{u + 1}).unit.app
        (structurePresheaf X.toSchPseudofunctor)).app V s)) hrhs_underlying
    exact huL.trans (hL.trans ((hsection_eq V.unop s).trans (hR.symm.trans huR.symm)))
  have hinv := congrArg (iso.inv.hom.app V) hstep
  have hid : ∀ x, iso.inv.hom.app V (iso.hom.hom.app V x) = x := fun x =>
    congrArg (fun m => m.hom.app V x) iso.hom_inv_id
  exact (hid _).symm.trans (hinv.trans (hid _))

end HodgeAtoms.Stack
