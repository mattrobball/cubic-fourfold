module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import Mathlib.AlgebraicGeometry.Properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion.api.iff
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The morphism of scheme stacks induced by an open immersion of schemes is a representable
open immersion. -/
@[blueprint "birational_alg_space.scheme_open_from_projection.open_immersion_scheme_map"]
theorem representableOpenImmersion_schemeMap {U S : Scheme.{u}} (ι : U ⟶ S)
    [IsOpenImmersion ι] :
    representableOpenImmersion (schemeStack S).toSchPseudofunctor
      (schemeStack U).toSchPseudofunctor
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)) := by
  apply (representableOpenImmersion_iff _).2
  refine ⟨(schemeStack U).isGroupoid, (schemeStack S).isGroupoid, ?_⟩
  intro T t
  classical
  let τ : T ⟶ S := yoneda.preimage (homOfStrongTrans t)
  let W := pullback ι τ
  let m : StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj U))
      (ofAlgSpace (AlgSpace.ofScheme.obj S)) :=
    HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map ι).hom
  have ht : homOfStrongTrans t = yoneda.map τ := by
    simp [τ]
  let p₁ : yoneda.obj W ⟶ (AlgSpace.ofScheme.obj U).obj :=
    yoneda.map (pullback.fst ι τ) ≫ eqToHom (AlgSpace.ofScheme_obj_obj U).symm
  let p₂ : yoneda.obj W ⟶ yoneda.obj T := yoneda.map (pullback.snd ι τ)
  have hp : IsPullback p₁ p₂ (homOfStrongTrans m) (homOfStrongTrans t) := by
    have hp' : IsPullback (yoneda.map (pullback.fst ι τ))
        (yoneda.map (pullback.snd ι τ)) (yoneda.map ι) (yoneda.map τ) := by
      refine IsPullback.of_forall_isPullback_app fun b => ?_
      rw [Types.isPullback_iff]
      refine ⟨?_, ?_, ?_⟩
      · ext w
        show w ≫ pullback.fst ι τ ≫ ι = w ≫ pullback.snd ι τ ≫ τ
        rw [pullback.condition]
      · rintro x y ⟨h₁, h₂⟩
        exact pullback.hom_ext h₁ h₂
      · intro x y hxy
        exact ⟨pullback.lift x y hxy, pullback.lift_fst x y hxy,
          pullback.lift_snd x y hxy⟩
    convert hp' using 1 <;> simp [p₁, m, AlgSpace.ofScheme_map_hom,
      AlgSpace.ofScheme_obj_obj]
    case e'_9 hU =>
      cases hU
      rfl
    case e'_10 hS =>
      cases hS
      exact Eq.ndrec (motive := fun q => HEq (homOfStrongTrans t) q) HEq.rfl ht
  have hP : IsAlgebraicSpace (yoneda.obj W) := by
    simpa only [AlgSpace.ofScheme_obj_obj] using (AlgSpace.ofScheme.obj W).property
  obtain ⟨R, eEq, hbase⟩ := exists_spaceRep_toBase_eq
    (X := AlgSpace.ofScheme.obj U) (Y := AlgSpace.ofScheme.obj S) (m := m)
    (T := T) (t := t) (P := yoneda.obj W)
    (hP := hP) (p₁ := p₁) (p₂ := p₂) hp
  let e : R.space ≅ yoneda.obj W := eqToIso eEq
  refine ⟨R, W, e, ?_⟩
  have hproj : yoneda.preimage (e.inv ≫ R.toBase) = pullback.snd ι τ := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, hbase]
    simp [e, p₂]
  exact hproj.symm ▸ (inferInstance : IsOpenImmersion (pullback.snd ι τ))

end HodgeAtoms.Stack
