module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_factorization_of_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Every reduced test object over the generic point factors through the generic residual gerbe. -/
@[blueprint "stack_coarse_generic_factorization_exists"]
theorem coarseGenericFactorization_exists {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X)
    (hξ : ∃ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      closure {ξ} = Set.range (StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X W.W).left))) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let i := (ClosedSubstack.inclusionOver X W.W).left
    ∀ (T : Scheme.{u}) (y : X.X.toSchPseudofunctor.obj (.mk (op T))),
      IsReduced T →
      (∀ t : T, StackPoints.ofObj y t = ξ) →
      ∃ (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
        (g : T ⟶ Spec V.functionField),
        Nonempty ((i.app (.mk (op T))).toFunctor.obj x ≅ y) ∧
        c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
          pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x) := by
  intro c V i T y hT hy
  obtain ⟨U, t, hE, hS, hcl⟩ := hξ
  have hξmem : ξ ∈ Set.range (StackPoints.ofScheme (t.vcomp i)) := by
    rw [← hcl]; exact subset_closure rfl
  obtain ⟨u, hu⟩ := hξmem
  have hξW : (show dmFiniteTypeProperStacks.points X.X from ξ) ∈ Set.range W.W.pointsMap := by
    refine ⟨StackPoints.ofScheme t u, ?_⟩
    rw [← hu]
    rfl
  have : IsReduced T := hT
  have hmem : W.W.objects.prop (.mk (op T)) y :=
    ClosedSubstack.mem_of_isReduced_of_points W.W y (fun s => by
      have h := hy s
      change StackPoints.ofObj y s ∈ Set.range W.W.pointsMap
      rw [h]
      exact hξW)
  let x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)) := ⟨y, hmem⟩
  have hix : (i.app (.mk (op T))).toFunctor.obj x = y := rfl
  obtain ⟨g, hg⟩ := coarseGenericFactorization_of_substack X W ξ
    ⟨U, t, hE, hS, hcl⟩ T x hT (fun s => by rw [hix]; exact hy s)
  exact ⟨x, g, ⟨eqToIso hix⟩, hg⟩

end HodgeAtoms.Stack
