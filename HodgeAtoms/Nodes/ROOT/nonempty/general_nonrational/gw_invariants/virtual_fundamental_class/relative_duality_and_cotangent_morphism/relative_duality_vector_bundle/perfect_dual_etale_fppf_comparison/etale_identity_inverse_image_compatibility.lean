module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_identity_section_pair_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_identity_comparison.api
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

set_option maxHeartbeats 1200000 in
/-- The inverse-image comparison for identity, obtained by extending the inverse of the
diagonal section-pair isomorphism along lifted Yoneda and composing with the sheafification
counit. -/
def etaleIdentityInverseImageIso (hX : IsDeligneMumford X) :
    (inducedEtaleRingedToposMorphism (𝟙 X.toSchPseudofunctor) hX hX).geometric.L ≅ 𝟭 _ := by
  let P := sectionPairFunctor (𝟙 X.toSchPseudofunctor) hX hX
  let A := presheafToSheaf J(X) (Type (u + 1))
  let I := sheafToPresheaf J(X) (Type (u + 1))
  let β : uliftYoneda.{u + 1} ⋙ A ≅ P := NatIso.ofComponents
    (fun V => haveI := (etaleIdentitySectionPairLaws hX).2 V; asIso (etaleIdentityPairOnRepresentable hX V))
    (fun a => (etaleIdentitySectionPairLaws hX).1 a)
  haveI : A.IsLeftKanExtension β.inv :=
    Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits.{u + 1} β
  let e : uliftYoneda.{u + 1}.leftKanExtension P ≅ A :=
    Functor.leftKanExtensionUnique _ (uliftYoneda.{u + 1}.leftKanExtensionUnit P) A β.inv
  change I ⋙ uliftYoneda.{u + 1}.leftKanExtension P ≅ 𝟭 _
  exact Functor.isoWhiskerLeft I e ≪≫
    asIso (sheafificationAdjunction J(X) (Type (u + 1))).counit

open Sheaf.RingedToposMorphism

local notation "O(" X ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

set_option maxHeartbeats 1600000 in
/-- The inverse-image comparison for identity intertwines the structure maps. -/
@[blueprint "etale_identity_inverse_image_compatibility"]
theorem etaleIdentityInverseImageIso_compatibility (hX : IsDeligneMumford X) :
    let f := inducedEtaleRingedToposMorphism (𝟙 X.toSchPseudofunctor) hX hX
    let g := Sheaf.RingedToposMorphism.id O(X)
    (inverseImageTwoMorphismComparison
      (geometricIsoFromInverseImage (f := f.geometric) (g := g.geometric)
        (etaleIdentityInverseImageIso hX))).hom.app O(X) ≫ g.structureMap = f.structureMap := by
  intro f g
  let α := etaleIdentityInverseImageIso hX
  let t := geometricIsoFromInverseImage (f := f.geometric) (g := g.geometric) α
  let P := sectionPairFunctor (𝟙 X.toSchPseudofunctor) hX hX
  let A := presheafToSheaf J(X) (Type (u + 1))
  let I := sheafToPresheaf J(X) (Type (u + 1))
  let T := (Sheaf.ringedDirectImage f.geometric).obj O(X)
  let : @BraidedCategory (Sheaf J(X) (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let U := (Sheaf.sheafCommRingEquivCommRingObj J(X)).functor ⋙
    CommRingObjCat.forget (Sheaf J(X) (Type (u + 1)))
  -- Step 1: pass to the direct-image transpose under `ringedInverseDirectAdjunction f.geometric`.
  apply ((ringedInverseDirectAdjunction f.geometric).homEquiv O(X) O(X)).injective
  have hrhs :
      (ringedInverseDirectAdjunction f.geometric).homEquiv O(X) O(X) f.structureMap =
        structureSheafRingMap (𝟙 X.toSchPseudofunctor) hX hX := by
    exact ((ringedInverseDirectAdjunction f.geometric).homEquiv O(X) O(X)).apply_symm_apply _
  rw [hrhs]
  -- Step 2: pass to the presheaf transpose under `sheafificationAdjunction J(X) CommRingCat`.
  apply ((sheafificationAdjunction J(X) CommRingCat.{u + 1}).homEquiv
    (structurePresheaf X.toSchPseudofunctor) T).injective
  -- Step 3: underlying sheaf-of-sets map of the LHS inverse-image morphism is `α.hom.app (U.obj O(X))`.
  have hlhs_underlying :
      (underlyingInverseImageIdentification f.geometric).hom.app O(X) ≫
        U.map ((inverseImageTwoMorphismComparison t).hom.app O(X) ≫ g.structureMap) =
      α.hom.app (U.obj O(X)) := by
    have h1 : ∀ W (x : (f.geometric.L.obj (U.obj O(X))).obj.obj W),
        ((underlyingInverseImageIdentification f.geometric).hom.app O(X)).hom.app W x = x := by
      intro W x
      rfl
    have h2 : ∀ W (x : (f.geometric.L.obj (U.obj O(X))).obj.obj W),
        (U.map ((inverseImageTwoMorphismComparison t).hom.app O(X))).hom.app W x =
          (α.hom.app (U.obj O(X))).hom.app W x := by
      intro W x
      rfl
    have h3 : ∀ W (y : (U.obj O(X)).obj.obj W),
        (U.map g.structureMap).hom.app W y = y := by
      intro W y
      change (U.map ((Sheaf.RingedToposMorphism.inverseImageIdentityComparison J(X)).hom.app O(X))).hom.app W y = y
      rw [Sheaf.RingedToposMorphism.inverseImageIdentityComparison_def]
      rfl
    ext W x
    change (U.map g.structureMap).hom.app W
        ((U.map ((inverseImageTwoMorphismComparison t).hom.app O(X))).hom.app W
          (((underlyingInverseImageIdentification f.geometric).hom.app O(X)).hom.app W x)) =
      (α.hom.app (U.obj O(X))).hom.app W x
    rw [h1, h2, h3]
  -- Step 4: compare both presheaf morphisms on each `(V, s)`.
  ext V s
  have hdirect :
      U.map ((ringedInverseDirectAdjunction f.geometric).homEquiv O(X) O(X)
          ((inverseImageTwoMorphismComparison t).hom.app O(X) ≫ g.structureMap)) ≫
        (underlyingDirectImageIdentification f.geometric).inv.app O(X) =
      f.geometric.adj.homEquiv (U.obj O(X)) (U.obj O(X)) (α.hom.app (U.obj O(X))) := by
    rw [← hlhs_underlying]
    exact (ringedHomEquivalenceUnderlyingAgreement f.geometric O(X) O(X)).1 _
  let unitO := (sheafificationAdjunction J(X) CommRingCat.{u + 1}).unit.app
    (structurePresheaf X.toSchPseudofunctor)
  let s' : (U.obj O(X)).obj.obj V := unitO.app V s
  -- Step 5: evaluate the geometric adjunction on `α.hom.app (U.obj O(X))`.
  have hgeom :
      (f.geometric.adj.homEquiv (U.obj O(X)) (U.obj O(X)) (α.hom.app (U.obj O(X)))).hom.app V s' =
        sectionwiseValue (𝟙 X.toSchPseudofunctor) hX hX V.unop s := by
    have hadj_eval :
        (f.geometric.adj.homEquiv (U.obj O(X)) (U.obj O(X)) (α.hom.app (U.obj O(X)))).hom.app V s' =
          (uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V.unop ≫
            (uliftYoneda.{u + 1}.leftKanExtension P).map (uliftYonedaEquiv.{u + 1}.symm s') ≫
              α.hom.app (U.obj O(X)) := by
      let R' : Sheaf J(X) (Type (u + 1)) ⥤ Site(X)ᵒᵖ ⥤ Type (u + 1) :=
        Presheaf.restrictedULiftYoneda.{u + 1} P
      let comm1 : sheafToPresheaf J(X) (Type (u + 1)) ⋙
            uliftYoneda.{u + 1}.leftKanExtension P ≅
          f.geometric.L ⋙ 𝟭 _ :=
        (Functor.rightUnitor f.geometric.L).symm
      let comm2 : 𝟭 _ ⋙ R' ≅ f.geometric.R ⋙ sheafToPresheaf J(X) (Type (u + 1)) :=
        (Functor.leftUnitor R').trans
          (Functor.isoWhiskerRight
            (uliftYonedaIsoYoneda.{u + 1, u + 1} (C := Sheaf J(X) (Type (u + 1))))
            ((Functor.whiskeringLeft Site(X)ᵒᵖ (Sheaf J(X) (Type (u + 1)))ᵒᵖ
              (Type (u + 1))).obj P.op))
      let adj0 : uliftYoneda.{u + 1}.leftKanExtension P ⊣ R' :=
        Presheaf.restrictedULiftYonedaAdjunction.{u + 1}
          (L := uliftYoneda.{u + 1}.leftKanExtension P)
          (uliftYoneda.{u + 1}.leftKanExtensionUnit P)
      have hff := Adjunction.restrictFullyFaithful_homEquiv_apply
        (adj := adj0)
        (hiC := fullyFaithfulSheafToPresheaf J(X) (Type (u + 1)))
        (hiD := Functor.FullyFaithful.id (Sheaf J(X) (Type (u + 1))))
        (comm1 := comm1) (comm2 := comm2)
        (X := U.obj O(X)) (Y := U.obj O(X)) (α.hom.app (U.obj O(X)))
      have hff_eq :
          f.geometric.adj.homEquiv (U.obj O(X)) (U.obj O(X)) (α.hom.app (U.obj O(X))) =
            (fullyFaithfulSheafToPresheaf J(X) (Type (u + 1))).preimage
              ((adj0.homEquiv (I.obj (U.obj O(X))) (U.obj O(X)) (α.hom.app (U.obj O(X)))) ≫
                comm2.hom.app (U.obj O(X))) := by
        change (adj0.restrictFullyFaithful
          (fullyFaithfulSheafToPresheaf J(X) (Type (u + 1)))
          (Functor.FullyFaithful.id (Sheaf J(X) (Type (u + 1))))
          comm1 comm2).homEquiv (U.obj O(X)) (U.obj O(X)) (α.hom.app (U.obj O(X))) = _
        rw [hff]
        congr 1
      have hff_app :
          (f.geometric.adj.homEquiv (U.obj O(X)) (U.obj O(X))
            (α.hom.app (U.obj O(X)))).hom.app V s' =
          ULift.down ((adj0.homEquiv
              (I.obj (U.obj O(X))) (U.obj O(X)) (α.hom.app (U.obj O(X)))).app V s') :=
        congrArg (fun m => m.hom.app V s') hff_eq
      have h0 := Presheaf.restrictedULiftYonedaAdjunction_homEquiv_app.{u + 1}
        (α := uliftYoneda.{u + 1}.leftKanExtensionUnit P)
        (f := α.hom.app (U.obj O(X))) (Z := V) s'
      exact hff_app.trans (congrArg ULift.down h0)
    rw [hadj_eval]
    let β : uliftYoneda.{u + 1} ⋙ A ≅ P := NatIso.ofComponents
      (fun W => haveI := (etaleIdentitySectionPairLaws hX).2 W;
        asIso (etaleIdentityPairOnRepresentable hX W))
      (fun a => (etaleIdentitySectionPairLaws hX).1 a)
    have : A.IsLeftKanExtension β.inv :=
      Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits.{u + 1} β
    let e : uliftYoneda.{u + 1}.leftKanExtension P ≅ A :=
      Functor.leftKanExtensionUnique _ (uliftYoneda.{u + 1}.leftKanExtensionUnit P) A β.inv
    have hkan :
        (uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V.unop ≫
          (uliftYoneda.{u + 1}.leftKanExtension P).map (uliftYonedaEquiv.{u + 1}.symm s') ≫
            α.hom.app (U.obj O(X)) =
        β.inv.app V.unop ≫ A.map (uliftYonedaEquiv.{u + 1}.symm s') ≫
          (sheafificationAdjunction J(X) (Type (u + 1))).counit.app (U.obj O(X)) := by
      change (uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V.unop ≫
          (uliftYoneda.{u + 1}.leftKanExtension P).map (uliftYonedaEquiv.{u + 1}.symm s') ≫
            e.hom.app (I.obj (U.obj O(X))) ≫
              (sheafificationAdjunction J(X) (Type (u + 1))).counit.app (U.obj O(X)) = _
      have hnat :
          (uliftYoneda.{u + 1}.leftKanExtension P).map (uliftYonedaEquiv.{u + 1}.symm s') ≫
            e.hom.app (I.obj (U.obj O(X))) =
          e.hom.app (uliftYoneda.{u + 1}.obj V.unop) ≫ A.map (uliftYonedaEquiv.{u + 1}.symm s') :=
        e.hom.naturality (uliftYonedaEquiv.{u + 1}.symm s')
      have hfac :
          (uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V.unop ≫
            e.hom.app (uliftYoneda.{u + 1}.obj V.unop) = β.inv.app V.unop := by
        simp [e, Functor.leftKanExtensionUnique_hom]
      rw [← Category.assoc ((uliftYoneda.{u + 1}.leftKanExtension P).map _), hnat,
        ← Category.assoc ((uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V.unop),
        ← Category.assoc ((uliftYoneda.{u + 1}.leftKanExtensionUnit P).app V.unop),
        hfac, Category.assoc]
    rw [hkan]
    have : IsIso (β.hom.app V.unop) := inferInstance
    apply (cancel_epi (β.hom.app V.unop)).1
    rw [← Category.assoc, β.hom_inv_id_app, Category.id_comp]
    apply ((sheafificationAdjunction J(X) (Type (u + 1))).homEquiv
      (uliftYoneda.{u + 1}.obj V.unop) (U.obj O(X))).injective
    have hlhs_adj :
        ((sheafificationAdjunction J(X) (Type (u + 1))).homEquiv
          (uliftYoneda.{u + 1}.obj V.unop) (U.obj O(X)))
          (A.map (uliftYonedaEquiv.{u + 1}.symm s') ≫
            (sheafificationAdjunction J(X) (Type (u + 1))).counit.app (U.obj O(X))) =
        uliftYonedaEquiv.{u + 1}.symm s' := by
      rw [← (sheafificationAdjunction J(X) (Type (u + 1))).homEquiv_counit]
      exact ((sheafificationAdjunction J(X) (Type (u + 1))).homEquiv
        (uliftYoneda.{u + 1}.obj V.unop) (U.obj O(X))).apply_symm_apply
          (uliftYonedaEquiv.{u + 1}.symm s')
    rw [hlhs_adj]
    let s0 : globalFunctions V.unop.V.obj := s
    have hnat_r := (sheafificationAdjunction J(X) (Type (u + 1))).homEquiv_naturality_right
      (etaleIdentityPairOnRepresentable hX V.unop)
      (sectionwiseValue (𝟙 X.toSchPseudofunctor) hX hX V.unop s0)
    change uliftYonedaEquiv.{u + 1}.symm s' =
      ((sheafificationAdjunction J(X) (Type (u + 1))).homEquiv
        (uliftYoneda.{u + 1}.obj V.unop)
        ((sheafCompose J(X) (forget CommRingCat.{u + 1})).obj O(X)))
        (etaleIdentityPairOnRepresentable hX V.unop ≫
          sectionwiseValue (𝟙 X.toSchPseudofunctor) hX hX V.unop s0)
    rw [hnat_r]
    apply uliftYonedaEquiv.{u + 1}.injective
    rw [Equiv.apply_symm_apply]
    let pDiag : (P.obj V.unop).obj.obj V :=
      uliftYonedaEquiv.{u + 1}
        (((sheafificationAdjunction J(X) (Type (u + 1))).homEquiv
          (uliftYoneda.{u + 1}.obj V.unop) (P.obj V.unop))
          (etaleIdentityPairOnRepresentable hX V.unop))
    have hpDiag_fst : pDiag.1 = 𝟙 V.unop.V := by
      dsimp only [pDiag, etaleIdentityPairOnRepresentable]
      rw [Equiv.apply_symm_apply]
      exact congrArg (fun q : (P.obj V.unop).obj.obj V => q.1)
        (uliftYonedaEquiv.{u + 1}.apply_symm_apply _)
    have hcomp :
        uliftYonedaEquiv.{u + 1}
          (((sheafificationAdjunction J(X) (Type (u + 1))).homEquiv
            (uliftYoneda.{u + 1}.obj V.unop) (P.obj V.unop))
            (etaleIdentityPairOnRepresentable hX V.unop) ≫
            I.map (sectionwiseValue (𝟙 X.toSchPseudofunctor) hX hX V.unop s0)) =
        (sectionwiseValue (𝟙 X.toSchPseudofunctor) hX hX V.unop s0).hom.app V pDiag :=
      uliftYonedaEquiv_comp _ _
    refine Eq.trans ?_ hcomp.symm
    change s' = unitO.app V (globalFunctionsMap pDiag.1.hom s0)
    rw [hpDiag_fst, show (𝟙 V.unop.V : V.unop.V ⟶ V.unop.V).hom = 𝟙 V.unop.V.obj from rfl,
      globalFunctionsMap_id_apply]
  -- Step 6: connect the LHS and RHS of the goal to `hdirect` and `hgeom`.
  have hlhs_eval :
      (((sheafificationAdjunction J(X) CommRingCat.{u + 1}).homEquiv
        (structurePresheaf X.toSchPseudofunctor) T)
        ((ringedInverseDirectAdjunction f.geometric).homEquiv O(X) O(X)
          ((inverseImageTwoMorphismComparison t).hom.app O(X) ≫ g.structureMap))).app V s =
      (f.geometric.adj.homEquiv (U.obj O(X)) (U.obj O(X)) (α.hom.app (U.obj O(X)))).hom.app V s' := by
    rw [Adjunction.homEquiv_unit]
    exact congrArg (fun m => m.hom.app V s') hdirect
  have hrhs_eval :
      (((sheafificationAdjunction J(X) CommRingCat.{u + 1}).homEquiv
        (structurePresheaf X.toSchPseudofunctor) T)
        (structureSheafRingMap (𝟙 X.toSchPseudofunctor) hX hX)).app V s =
      sectionwiseValue (𝟙 X.toSchPseudofunctor) hX hX V.unop s :=
    congrArg (fun m => m.app V s)
      (((sheafificationAdjunction J(X) CommRingCat.{u + 1}).homEquiv
        (structurePresheaf X.toSchPseudofunctor) T).apply_symm_apply _)
  exact hlhs_eval.trans (hgeom.trans hrhs_eval.symm)

end HodgeAtoms.Stack
