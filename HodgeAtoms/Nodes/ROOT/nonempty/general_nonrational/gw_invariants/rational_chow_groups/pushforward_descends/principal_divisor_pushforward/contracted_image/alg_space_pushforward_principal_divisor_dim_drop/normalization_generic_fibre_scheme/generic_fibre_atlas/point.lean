module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.space_representation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.def.stack_layer.scheme_stack
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.def.stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Evaluation of the map to a representing algebraic space induced by a lift `Ψ` to the
2-fibre product: at a scheme point `x`, it is the point of the representing space attached
to the object `Ψ(x)` of the 2-fibre product. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.atlas_fibre.generic_fibre_atlas.point"]
theorem spaceRep_homOfStrongTrans_inv_app {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f t) {S : Scheme.{u}}
    (Ψ : (schemeStack S).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t))
    (b : Scheme.{u}ᵒᵖ) (x : (yoneda.obj S).obj b) :
    (homOfStrongTrans (Ψ.vcomp R.bicategoricalEquivalence.inv)).app b x =
      R.pointOf ((Ψ.app ⟨b⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b).symm x)) := by
  classical
  have hpt : ∀ (η : (schemeStack S).toSchPseudofunctor.StrongTrans
        (Pseudofunctor.ofPresheaf.{u + 1} R.space)) (y : (yoneda.obj S).obj b),
      (homOfStrongTrans η).app b y =
        HodgeAtoms.Stack.pt R.space
          ((η.app ⟨b⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b).symm y)) := by
    intro η y
    simp only [homOfStrongTrans, HodgeAtoms.Stack.pt, Pseudofunctor.ofPresheaf.objEquiv]
    rfl
  set c := (Ψ.app ⟨b⟩).toFunctor.obj
    ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b).symm x) with hcdef
  have hptx : HodgeAtoms.Stack.pt (yoneda.obj S)
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b).symm x) = x := by
    simp [HodgeAtoms.Stack.pt, Pseudofunctor.ofPresheaf.objEquiv]
  have hcounit : Nonempty ((R.equiv b).obj
      (show ULift.{u + 1} (Discrete (R.space.obj b)) from
        ⟨⟨HodgeAtoms.Stack.pt R.space
          ((R.bicategoricalEquivalence.inv.app ⟨b⟩).toFunctor.obj c)⟩⟩) ≅ c) := by
    have hobj : (show ULift.{u + 1} (Discrete (R.space.obj b)) from
          ⟨⟨HodgeAtoms.Stack.pt R.space
            ((R.bicategoricalEquivalence.inv.app ⟨b⟩).toFunctor.obj c)⟩⟩) =
        (R.bicategoricalEquivalence.inv.app ⟨b⟩).toFunctor.obj c := by
      apply HodgeAtoms.Stack.pt_injective
      simp only [HodgeAtoms.Stack.pt]
      exact Equiv.apply_symm_apply _ _
    rw [hobj]
    have e := Pseudofunctor.StrongTrans.isoApp R.bicategoricalEquivalence.counit ⟨b⟩
    refine ⟨⟨e.hom.toNatTrans.app c, e.inv.toNatTrans.app c, ?_, ?_⟩⟩
    · have h := CategoryTheory.NatTrans.congr_app
        (congrArg CategoryTheory.Cat.Hom₂.toNatTrans e.hom_inv_id) c
      simp only [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.id_app] at h
      exact h
    · have h := CategoryTheory.NatTrans.congr_app
        (congrArg CategoryTheory.Cat.Hom₂.toNatTrans e.inv_hom_id) c
      simp only [CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.id_app] at h
      exact h
  have hy : HodgeAtoms.Stack.pt R.space
        ((R.bicategoricalEquivalence.inv.app ⟨b⟩).toFunctor.obj c) = R.pointOf c := by
    rw [← R.pointOf_objOf (HodgeAtoms.Stack.pt R.space
      ((R.bicategoricalEquivalence.inv.app ⟨b⟩).toFunctor.obj c))]
    rw [SpaceRep.objOf_eq]
    exact (R.pointOf_eq_iff).mpr hcounit
  calc (homOfStrongTrans (Ψ.vcomp R.bicategoricalEquivalence.inv)).app b x
      = HodgeAtoms.Stack.pt R.space
          (((Ψ.vcomp R.bicategoricalEquivalence.inv).app ⟨b⟩).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b).symm x)) :=
        hpt _ x
    _ = HodgeAtoms.Stack.pt R.space
          ((R.bicategoricalEquivalence.inv.app ⟨b⟩).toFunctor.obj c) := rfl
    _ = R.pointOf c := hy

end HodgeAtoms.Stack
