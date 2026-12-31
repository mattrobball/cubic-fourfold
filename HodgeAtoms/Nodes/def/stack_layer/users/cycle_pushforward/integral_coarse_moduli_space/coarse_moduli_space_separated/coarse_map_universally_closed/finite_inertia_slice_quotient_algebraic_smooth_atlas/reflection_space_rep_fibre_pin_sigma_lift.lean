module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
/-!
# Lifting an automorphism of a space restriction to the whole presheaf

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_pin_sigma`:
an automorphism `g` of the restriction of `F` to a big fppf site `B` lifts, by
`StacksBridge.existsUnique_hom_of_spaceRestriction` applied to `g.hom` and to
`g.inv`, to an automorphism `sigma` of `F` over `q`; the two composites are the
identity by the uniqueness part of the same lemma applied to the identity
morphism of the restriction. The section action of `sigma` is that of `g`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_pin_sigma_lift"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_reflection_spaceRep_fibrePinSigmaLift
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (T : Scheme.{u}) (hT : B.Contains T)
    (F : SchemePresheaf.{u}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj T) (π : EtalePresentation F) (hπ : B.Contains π.U)
    (g : (StacksBridge.spaceRestriction B T hT F q).toFunctor ≅
      (StacksBridge.spaceRestriction B T hT F q).toFunctor) :
    ∃ σ : F ≅ F, σ.hom ≫ q = q ∧ σ.inv ≫ q = q ∧
      (∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
        (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
        σ.hom.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj X.unop)) x.1 =
          (g.hom.app X x).1) ∧
      (∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
        (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
        σ.inv.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj X.unop)) x.1 =
          (g.inv.app X x).1) := by
  obtain ⟨fh, ⟨hfhq, hfhact⟩, -⟩ :=
    StacksBridge.existsUnique_hom_of_spaceRestriction B T hT (Spaces.IsAlgebraicSpace.isSheaf hF) (Spaces.IsAlgebraicSpace.isSheaf hF) q q π hπ g.hom
  obtain ⟨fi, ⟨hfihq, hfhact'⟩, -⟩ :=
    StacksBridge.existsUnique_hom_of_spaceRestriction B T hT (Spaces.IsAlgebraicSpace.isSheaf hF) (Spaces.IsAlgebraicSpace.isSheaf hF) q q π hπ g.inv
  have hexId := StacksBridge.existsUnique_hom_of_spaceRestriction B T hT (Spaces.IsAlgebraicSpace.isSheaf hF) (Spaces.IsAlgebraicSpace.isSheaf hF) q q π hπ
    (𝟙 (StacksBridge.spaceRestriction B T hT F q).toFunctor)
  have hidProp : (𝟙 F) ≫ q = q ∧
      ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
        (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
        (CategoryTheory.NatTrans.app (𝟙 (StacksBridge.spaceRestriction B T hT F q).toFunctor) X x).1 =
          (CategoryTheory.NatTrans.app (𝟙 F) (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj X.unop))) x.1 := by
    refine ⟨Category.id_comp q, fun X x => rfl⟩
  have hcompProp : (fh ≫ fi) ≫ q = q ∧
      ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
        (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
        (CategoryTheory.NatTrans.app (𝟙 (StacksBridge.spaceRestriction B T hT F q).toFunctor) X x).1 =
          (fh ≫ fi).app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj X.unop)) x.1 := by
    refine ⟨by rw [Category.assoc, hfihq, hfhq], fun X x => ?_⟩
    show x.1 = (fh ≫ fi).app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj X.unop)) x.1
    rw [NatTrans.comp_app]
    change x.1 = fi.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj X.unop)) (fh.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj X.unop)) x.1)
    rw [← hfhact X x, ← hfhact' X (g.hom.app X x)]
    exact (congrArg Subtype.val (Iso.hom_inv_id_app_apply g X x)).symm
  have hcompProp' : (fi ≫ fh) ≫ q = q ∧
      ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver B T hT)ᵒᵖ)
        (x : (StacksBridge.spaceRestriction B T hT F q).toFunctor.obj X),
        (CategoryTheory.NatTrans.app (𝟙 (StacksBridge.spaceRestriction B T hT F q).toFunctor) X x).1 =
          (fi ≫ fh).app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj X.unop)) x.1 := by
    refine ⟨by rw [Category.assoc, hfhq, hfihq], fun X x => ?_⟩
    show x.1 = (fi ≫ fh).app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj X.unop)) x.1
    rw [NatTrans.comp_app]
    change x.1 = fh.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj X.unop)) (fi.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B T hT).obj X.unop)) x.1)
    rw [← hfhact' X x, ← hfhact X (g.inv.app X x)]
    exact (congrArg Subtype.val (Iso.inv_hom_id_app_apply g X x)).symm
  exact ⟨⟨fh, fi, hexId.unique hcompProp hidProp, hexId.unique hcompProp' hidProp⟩, hfhq,
    hfihq, fun X x => (hfhact X x).symm, fun X x => (hfhact' X x).symm⟩

end HodgeAtoms.Stack
