module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_underlying_chart_map
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
/-- For a Deligne–Mumford stack X, an étale chart (V,v) and an étale (W,q) over h_V, the componentwise identities between v ∘ q and v after the point map underlying q form a modification. For f:T′→T and x∈W(T), the naturality arrow of v ∘ q equals the image under v at T′ of the naturality arrow of the underlying point map followed by the naturality arrow of v at q_T(x), with the identity components inserted on both sides. -/
@[blueprint "etale_slice_identity_naturality"]
theorem sliceChartArrowNaturality {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (Q : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor)
    {T T' : Scheme.{u}ᵒᵖ} (f : T ⟶ T') (x : Q.V.obj.obj T) :
    ((Q.v.vcomp U.v).naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
      (X.toSchPseudofunctor.map f.toLoc).toFunctor.map (𝟙 _) =
      𝟙 _ ≫ (U.v.app ⟨T'⟩).toFunctor.map
        (⟨NatTrans.naturality_apply (sliceMap Q).hom f x⟩ :
          ULift.up (Discrete.mk ((sliceMap Q).hom.app T' (Q.V.obj.map f x))) ⟶
          ULift.up (Discrete.mk (U.V.obj.map f ((sliceMap Q).hom.app T x)))) ≫
        (U.v.naturality f.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk ((sliceMap Q).hom.app T x))) := by
  have h2 : ((Q.v.vcomp U.v).naturality f.toLoc).hom =
      (α_ _ _ _).inv ≫ (Q.v.naturality f.toLoc).hom ▷ (U.v.app ⟨T'⟩) ≫
        (α_ _ _ _).hom ≫ (Q.v.app ⟨T⟩) ◁ (U.v.naturality f.toLoc).hom ≫ (α_ _ _ _).inv :=
    CategoryTheory.Oplax.StrongTrans.vcomp_naturality_hom Q.v.toOplax U.v.toOplax f.toLoc
  rw [h2]
  have hmid : (Q.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up.{u+1} (Discrete.mk x)) =
      (⟨NatTrans.naturality_apply (sliceMap Q).hom f x⟩ :
        ULift.up.{u+1} (Discrete.mk ((sliceMap Q).hom.app T' (Q.V.obj.map f x))) ⟶
        ULift.up.{u+1} (Discrete.mk (U.V.obj.map f ((sliceMap Q).hom.app T x)))) := rfl

  have hdist : (((α_ ((ofAlgSpace Q.V).toSchPseudofunctor.map f.toLoc) (Q.v.app ⟨T'⟩)
        (U.v.app ⟨T'⟩)).inv ≫ (Q.v.naturality f.toLoc).hom ▷ (U.v.app ⟨T'⟩) ≫
          (α_ (Q.v.app ⟨T⟩) ((ofAlgSpace U.V).toSchPseudofunctor.map f.toLoc)
            (U.v.app ⟨T'⟩)).hom ≫ (Q.v.app ⟨T⟩) ◁ (U.v.naturality f.toLoc).hom ≫
            (α_ (Q.v.app ⟨T⟩) (U.v.app ⟨T⟩) (X.toSchPseudofunctor.map f.toLoc)).inv).toNatTrans.app
        (ULift.up (Discrete.mk x))) =
      ((α_ ((ofAlgSpace Q.V).toSchPseudofunctor.map f.toLoc) (Q.v.app ⟨T'⟩)
        (U.v.app ⟨T'⟩)).inv).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
        (((Q.v.naturality f.toLoc).hom ▷ (U.v.app ⟨T'⟩))).toNatTrans.app
          (ULift.up (Discrete.mk x)) ≫
        ((α_ (Q.v.app ⟨T⟩) ((ofAlgSpace U.V).toSchPseudofunctor.map f.toLoc)
          (U.v.app ⟨T'⟩)).hom).toNatTrans.app (ULift.up (Discrete.mk x)) ≫
        (((Q.v.app ⟨T⟩) ◁ (U.v.naturality f.toLoc).hom)).toNatTrans.app
          (ULift.up (Discrete.mk x)) ≫
        ((α_ (Q.v.app ⟨T⟩) (U.v.app ⟨T⟩) (X.toSchPseudofunctor.map f.toLoc)).inv).toNatTrans.app
          (ULift.up (Discrete.mk x)) := rfl
  rw [hdist]
  have a1 : ((α_ ((ofAlgSpace Q.V).toSchPseudofunctor.map f.toLoc) (Q.v.app ⟨T'⟩)
      (U.v.app ⟨T'⟩)).inv).toNatTrans.app (ULift.up (Discrete.mk x)) = 𝟙 _ := by
    rw [Cat.associator_inv_toNatTrans]; rfl
  have b1 : (((Q.v.naturality f.toLoc).hom ▷ (U.v.app ⟨T'⟩))).toNatTrans.app
      (ULift.up (Discrete.mk x)) =
      ((U.v.app ⟨T'⟩).toFunctor).map
        ((Q.v.naturality f.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) :=
    Cat.whiskerRight_app _ _ _
  have c1 : ((α_ (Q.v.app ⟨T⟩) ((ofAlgSpace U.V).toSchPseudofunctor.map f.toLoc)
      (U.v.app ⟨T'⟩)).hom).toNatTrans.app (ULift.up (Discrete.mk x)) = 𝟙 _ := by
    rw [Cat.associator_hom_toNatTrans]; rfl
  have d1 : (((Q.v.app ⟨T⟩) ◁ (U.v.naturality f.toLoc).hom)).toNatTrans.app
      (ULift.up (Discrete.mk x)) =
      ((U.v.naturality f.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk ((sliceMap Q).hom.app T x)))) :=
    Cat.whiskerLeft_app _ _ _
  have e1 : ((α_ (Q.v.app ⟨T⟩) (U.v.app ⟨T⟩)
      (X.toSchPseudofunctor.map f.toLoc)).inv).toNatTrans.app (ULift.up (Discrete.mk x)) = 𝟙 _ := by
    rw [Cat.associator_inv_toNatTrans]; rfl
  rw [a1, b1, c1, d1, e1, hmid]
  have hmap : (X.toSchPseudofunctor.map f.toLoc).toFunctor.map
      (CategoryStruct.id (((Q.v.vcomp U.v).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) =
      CategoryStruct.id ((X.toSchPseudofunctor.map f.toLoc).toFunctor.obj
        (((Q.v.vcomp U.v).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) :=
    CategoryTheory.Functor.map_id _ _
  rw [hmap]
  simp only [Category.id_comp]
  exact (Category.comp_id _).trans
    (congrArg (fun φ =>
      ((U.v.app ⟨T'⟩).toFunctor).map
        (⟨NatTrans.naturality_apply (sliceMap Q).hom f x⟩ :
          ULift.up (Discrete.mk ((sliceMap Q).hom.app T' (Q.V.obj.map f x))) ⟶
          ULift.up (Discrete.mk (U.V.obj.map f ((sliceMap Q).hom.app T x)))) ≫ φ)
    (Category.comp_id ((U.v.naturality f.toLoc).hom.toNatTrans.app
      (ULift.up (Discrete.mk ((sliceMap Q).hom.app T x))))))

end HodgeAtoms.Stack
