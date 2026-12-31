module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A separated Deligne–Mumford stack of finite type over `S` which maps to a quasi-separated
`S`-scheme `B` is separated and of finite type over `B`. -/
theorem isSeparatedDMFiniteType_of_comp {X : StackInGroupoids.{u}} {B S : Scheme.{u}}
    (b : StackInGroupoids.Hom X (schemeStack B)) (g : B ⟶ S) [QuasiSeparated g]
    (f : StackInGroupoids.Hom X (schemeStack S)) (hf : f = b.vcomp (schemeStackMap g))
    (h : IsSeparatedDMFiniteType (⟨X, f⟩ : StackOver S)) :
    IsSeparatedDMFiniteType (⟨X, b⟩ : StackOver B) := by
  subst hf
  -- The structure map over `S` is the one over `B` followed by `g`.
  have hstr : ∀ {T : Scheme.{u}} (x : X.toSchPseudofunctor.obj ⟨op T⟩),
      (⟨X, b.vcomp (schemeStackMap g)⟩ : StackOver S).str x = (⟨X, b⟩ : StackOver B).str x ≫ g :=
    fun x => pt_schemeStackMap_apply g ((b.app ⟨op _⟩).toFunctor.obj x)
  refine ⟨h.1, (dmFiniteTypeProperStacks_isSeparated_iff _).mpr
    ⟨((dmFiniteTypeProperStacks_isSeparated_iff _).mp h.2.1).1, fun T a a' e R =>
      ((dmFiniteTypeProperStacks_isSeparated_iff _).mp h.2.1).2 T a a'
        ((hstr _).trans ((congrArg (· ≫ g) e).trans (hstr _).symm)) R⟩,
    (dmFiniteTypeProperStacks_isFiniteTypeStack_iff _).mpr
      ((dmFiniteTypeProperStacks_isFiniteTypeStack_iff _).mp h.2.2 |>.imp id fun hA => ?_)⟩
  obtain ⟨A, h₁, h₂⟩ := hA
  have e : (⟨X, b.vcomp (schemeStackMap g)⟩ : StackOver S).atlasStr A =
      (⟨X, b⟩ : StackOver B).atlasStr A ≫ g := hstr _
  rw [e] at h₁ h₂
  exact ⟨A, QuasiCompact.of_comp _ g, locallyOfFiniteType_of_comp _ g⟩

end HodgeAtoms.Stack
