module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.Topology.PureDimension
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Data.Int.Interval
public import Mathlib.AlgebraicGeometry.Fiber
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.def.stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
import HodgeAtoms.Nodes.def.stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The lift of the generic fibre scheme to the 2-fibre product of the normalization
composite with the generic point: the first component is the restricted atlas followed
by the atlas of the normalization source, the second is the projection to the residue
field spectrum, and the two composites to `M₂` agree because the pullback square over
`φ` and `jB` identifies them over `B`. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.atlas_fibre.generic_fibre_atlas.lift"]
theorem normalizationGenericFibre_atlas_genericFibre_lift {K : Type u} [Field K]
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (U : Scheme.{u})
    (a : StackInGroupoids.Hom (schemeStack U) νM₁.sourceWhole.W.toStack)
    (φ : yoneda.obj U ⟶ M₂.left.obj)
    (hφ : φ = HodgeAtoms.Stack.homOfStrongTrans
        (((a.vcomp (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left).vcomp
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁)
              MW₁.W).left).vcomp
          gStack.left))
    (X₁ : Scheme.{u}) (i₁ : X₁ ⟶ U)
    (f₁ : X₁ ⟶ B)
    (hsq : IsPullback (yoneda.map i₁) (yoneda.map f₁) φ jB) :
    ∃ Ψ : (schemeStack (f₁.fiber (genericPoint B))).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (Pseudofunctor.StrongTrans.vcomp
            (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
              νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left
            gStack.left)
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB))),
      Nonempty (Ψ ≫ TauCeti.Stack.twoFiberProduct.fst _ _ ≅
        (HodgeAtoms.schemeStackMap (f₁.fiberι (genericPoint B) ≫ i₁)).vcomp
          (a.vcomp (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left)) ∧
      Nonempty (Ψ ≫ TauCeti.Stack.twoFiberProduct.snd _ _ ≅
        HodgeAtoms.schemeStackMap (f₁.fiberToSpecResidueField (genericPoint B))) := by
  classical
  set inclS : νM₁.sourceWhole.W.toStack.toSchPseudofunctor.StrongTrans
      νM₁.source.X.toSchPseudofunctor :=
    (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left with hinclSdef
  set aS : (schemeStack U).toSchPseudofunctor.StrongTrans νM₁.source.X.toSchPseudofunctor :=
    a.vcomp inclS with haSdef
  set iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
    show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
      νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W with hiνdef
  set fcomp : νM₁.source.X.toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp iν.left gStack.left with hfcompdef
  set tκ : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB) with htκdef
  set Aι : (schemeStack (f₁.fiber (genericPoint B))).toSchPseudofunctor.StrongTrans
      νM₁.source.X.toSchPseudofunctor :=
    (HodgeAtoms.schemeStackMap (f₁.fiberι (genericPoint B) ≫ i₁)).vcomp aS with hAιdef
  set Bκ : (schemeStack (f₁.fiber (genericPoint B))).toSchPseudofunctor.StrongTrans
      (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap (f₁.fiberToSpecResidueField (genericPoint B)) with hBκdef
  set leftassoc : (schemeStack U).toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
    ((a.vcomp inclS).vcomp iν.left).vcomp gStack.left with hleftdef
  have hpt_hom : ∀ {W : Scheme.{u}}
      (η : (schemeStack W).toSchPseudofunctor.StrongTrans
        (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor) (S : Scheme.{u})
      (y : (yoneda.obj W).obj (op S)),
      (homOfStrongTrans η).app (op S) y =
        HodgeAtoms.Stack.pt M₂.left.obj
          ((η.app ⟨op S⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv
              (P := yoneda.obj W) (op S)).symm y)) := by
    intro W η S y
    simp only [homOfStrongTrans, HodgeAtoms.Stack.pt, Pseudofunctor.ofPresheaf.objEquiv]
    rfl
  have hφapp : ∀ (S : Scheme.{u}) (y : S ⟶ U),
      (homOfStrongTrans (aS.vcomp fcomp)).app (op S) y = φ.app (op S) y := by
    intro S y
    have e := CategoryTheory.Pseudofunctor.StrongTrans.associator aS
      (show νM₁.source.X.toSchPseudofunctor.StrongTrans
        (StackOver.ofAlgSpace M₁).X.toSchPseudofunctor from iν.left)
      (show (StackOver.ofAlgSpace M₁).X.toSchPseudofunctor.StrongTrans
        (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from gStack.left)
    have hpt : HodgeAtoms.Stack.pt M₂.left.obj
          ((aS.vcomp fcomp).app ⟨op S⟩ |>.toFunctor.obj ⟨⟨y⟩⟩) =
        HodgeAtoms.Stack.pt M₂.left.obj
          ((leftassoc.app ⟨op S⟩).toFunctor.obj ⟨⟨y⟩⟩) :=
      Pseudofunctor.ofPresheaf.eq_of_hom ((e.inv.as.app ⟨op S⟩).toNatTrans.app ⟨⟨y⟩⟩)
    calc (homOfStrongTrans (aS.vcomp fcomp)).app (op S) y
        = HodgeAtoms.Stack.pt M₂.left.obj
            ((aS.vcomp fcomp).app ⟨op S⟩ |>.toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op S)).symm y)) :=
          hpt_hom _ _ _
      _ = HodgeAtoms.Stack.pt M₂.left.obj
            ((aS.vcomp fcomp).app ⟨op S⟩ |>.toFunctor.obj ⟨⟨y⟩⟩) := rfl
      _ = HodgeAtoms.Stack.pt M₂.left.obj
            ((leftassoc.app ⟨op S⟩).toFunctor.obj ⟨⟨y⟩⟩) := hpt
      _ = (homOfStrongTrans leftassoc).app (op S) y := (hpt_hom leftassoc S y).symm
      _ = φ.app (op S) y := by
          have hh : homOfStrongTrans leftassoc = φ := hφ.symm
          rw [hh]
  have htκ : homOfStrongTrans tκ =
      yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB := by
    ext S y
    rfl
  have hpres : homOfStrongTrans (Aι.vcomp fcomp) = homOfStrongTrans (Bκ.vcomp tκ) := by
    ext ⟨S⟩ y
    have hsqapp : ((yoneda.map i₁ ≫ φ).app (op S)) (y ≫ f₁.fiberι (genericPoint B)) =
        ((yoneda.map f₁ ≫ jB).app (op S)) (y ≫ f₁.fiberι (genericPoint B)) := by
      rw [hsq.w]
    simp only [CategoryTheory.NatTrans.comp_app] at hsqapp
    change φ.app (op S) ((y ≫ f₁.fiberι (genericPoint B)) ≫ i₁) =
      jB.app (op S) ((y ≫ f₁.fiberι (genericPoint B)) ≫ f₁) at hsqapp
    rw [Category.assoc, Category.assoc, Scheme.Hom.fiber_fac] at hsqapp
    calc (homOfStrongTrans (Aι.vcomp fcomp)).app (op S) y
        = HodgeAtoms.Stack.pt M₂.left.obj
            (((Aι.vcomp fcomp).app ⟨op S⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv
                (P := yoneda.obj (f₁.fiber (genericPoint B))) (op S)).symm y)) :=
          hpt_hom _ _ _
      _ = HodgeAtoms.Stack.pt M₂.left.obj
            (((aS.vcomp fcomp).app ⟨op S⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op S)).symm
                (y ≫ (f₁.fiberι (genericPoint B) ≫ i₁)))) := by
          exact congrArg (HodgeAtoms.Stack.pt M₂.left.obj)
            (congrArg (((aS.vcomp fcomp).app ⟨op S⟩).toFunctor.obj)
              (HodgeAtoms.Stack.schemeStackMap_app_obj_point
                (f₁.fiberι (genericPoint B) ≫ i₁) y))
      _ = (homOfStrongTrans (aS.vcomp fcomp)).app (op S)
            (y ≫ (f₁.fiberι (genericPoint B) ≫ i₁)) := (hpt_hom _ _ _).symm
      _ = φ.app (op S) (y ≫ (f₁.fiberι (genericPoint B) ≫ i₁)) := hφapp S _
      _ = jB.app (op S)
            (y ≫ (f₁.fiberToSpecResidueField (genericPoint B) ≫
              B.fromSpecResidueField (genericPoint B))) := hsqapp
      _ = (homOfStrongTrans tκ).app (op S)
            (y ≫ f₁.fiberToSpecResidueField (genericPoint B)) := by
          simp [htκ, Category.assoc]
      _ = HodgeAtoms.Stack.pt M₂.left.obj
            (((Bκ.vcomp tκ).app ⟨op S⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv
                (P := yoneda.obj (f₁.fiber (genericPoint B))) (op S)).symm y)) := by
          rw [hpt_hom tκ S (y ≫ f₁.fiberToSpecResidueField (genericPoint B))]
          congr 1
      _ = (homOfStrongTrans (Bκ.vcomp tκ)).app (op S) y := (hpt_hom _ _ _).symm
  have heqM2 : Aι.vcomp fcomp = Bκ.vcomp tκ := by
    apply HodgeAtoms.Stack.strongTrans_eq_of_pt
    intro T x0
    have hx0 : x0 = (Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (f₁.fiber (genericPoint B))) (op T)).symm
        (HodgeAtoms.Stack.pt (yoneda.obj (f₁.fiber (genericPoint B))) x0) := by
      apply HodgeAtoms.Stack.pt_injective
      simp [HodgeAtoms.Stack.pt, Pseudofunctor.ofPresheaf.objEquiv]
    calc HodgeAtoms.Stack.pt M₂.left.obj
          (((Aι.vcomp fcomp).app ⟨op T⟩).toFunctor.obj x0)
        = (homOfStrongTrans (Aι.vcomp fcomp)).app (op T)
            (HodgeAtoms.Stack.pt (yoneda.obj (f₁.fiber (genericPoint B))) x0) := by
          rw [hx0]
          exact (hpt_hom _ _ _).symm
      _ = (homOfStrongTrans (Bκ.vcomp tκ)).app (op T)
            (HodgeAtoms.Stack.pt (yoneda.obj (f₁.fiber (genericPoint B))) x0) := by
          rw [hpres]
      _ = HodgeAtoms.Stack.pt M₂.left.obj
            (((Bκ.vcomp tκ).app ⟨op T⟩).toFunctor.obj x0) := by
          rw [hx0]
          exact hpt_hom _ _ _
  refine ⟨TauCeti.Stack.twoFiberProduct.lift fcomp tκ Aι Bκ (CategoryTheory.eqToIso heqM2),
    ⟨TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _⟩,
    ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _⟩⟩

end HodgeAtoms.Stack
