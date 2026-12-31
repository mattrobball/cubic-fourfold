module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import Mathlib.CategoryTheory.Abelian.Opposite
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Triangulated.Functor

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A generic point of the point space of a stack in groupoids gives a dense map from a
field-valued Deligne-Mumford stack. -/
@[blueprint "dm_stack_integral_points_generic.field_stack_from_generic_point"]
theorem exists_dense_field_substack_of_genericPoint (F : StackInGroupoids.{u})
    (η : StackPoints F)
    (hη : IsGenericPoint η Set.univ) :
    ∃ (K : Type u) (hK : Field K),
      letI : Field K := hK
      ∃ (Y : StackOver (Spec (CommRingCat.of K))),
        IsDeligneMumford Y.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack Y ∧
        IrreducibleSpace (StackPoints Y.X) ∧
        ∃ φ : StackPoints Y.X → StackPoints F,
          Continuous φ ∧ DenseRange φ := by
  classical
  obtain ⟨⟨S, hS, x⟩, hη_rep⟩ := Quot.exists_rep η
  obtain ⟨K, hK, ⟨e⟩⟩ := hS
  letI : Field K := hK.toField
  let S_K : Scheme.{u} := Spec (CommRingCat.of K)
  let Y : StackOver S_K := ⟨schemeStack S_K, schemeStackMap (𝟙 S_K)⟩
  let U : Over S_K := Over.mk (𝟙 S_K)
  letI : IsSeparated U.hom := by
    change IsSeparated (𝟙 S_K)
    infer_instance
  letI : LocallyOfFiniteType U.hom := by
    change LocallyOfFiniteType (𝟙 S_K)
    infer_instance
  letI : QuasiCompact U.hom := by
    change QuasiCompact (𝟙 S_K)
    infer_instance
  have hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y := by
    simpa [Y, U, S_K] using (schemeStackOver_dm_ft U)
  have hIrrY : IrreducibleSpace (StackPoints Y.X) := by
    let ψ := StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack S_K).toSchPseudofunctor)
    have hHomeo := isHomeomorph_stackPointsOfScheme_id S_K
    exact hHomeo.surjective.irreducibleSpace hHomeo.continuous
  refine ⟨K, hK.toField, Y, hY.1, hY.2.1, hY.2.2, hIrrY, ?_⟩
  refine ⟨fun _ => η, continuous_const, ?_⟩
  change Dense (Set.range (fun _ : StackPoints Y.X => η))
  rw [dense_iff_closure_eq]
  have hRange : Set.range (fun _ : StackPoints Y.X => η) = {η} := by
    ext q
    constructor
    · rintro ⟨_, rfl⟩
      simp
    · intro hq
      have : q = η := Set.mem_singleton_iff.mp hq
      subst q
      exact ⟨Classical.choice hIrrY.toNonempty, rfl⟩
  rw [hRange]
  exact hη.def

end HodgeAtoms.Stack
