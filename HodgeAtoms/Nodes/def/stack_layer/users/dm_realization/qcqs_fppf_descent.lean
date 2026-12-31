module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

/-!
# Quasi-compactness and quasi-separatedness descend along fppf covers

New-layer restatement (all schemes of a universe `u`, no base) of the old `qcqs_fppf_descent` (stated there
over schemes over `Spec ℂ` at universe 0).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Quasi-compactness and quasi-separatedness of a morphism `q : X ⟶ h_T` of presheaves of sets on
all schemes descend along a flat, surjective morphism `v : U ⟶ T` locally of finite presentation:
if the base change `X ×_{h_T} h_U ⟶ h_U` has the property, so has `q`. -/
@[blueprint "def.stack_layer.users.dm_realization.qcqs_fppf_descent"]
theorem qcqs_fppf_descent {X : SchemePresheaf.{u}} {U T : Scheme.{u}}
    (q : X ⟶ yoneda.obj T) (v : U ⟶ T)
    (hflat : Flat v) (hsurjective : Surjective v) (hlfp : LocallyOfFinitePresentation v) :
    (IsQuasiCompactHom (pullback.snd q (yoneda.map v)) → IsQuasiCompactHom q) ∧
      (dmFiniteTypeProperStacks.IsQuasiSeparatedHom (pullback.snd q (yoneda.map v)) →
        dmFiniteTypeProperStacks.IsQuasiSeparatedHom q) :=
  -- Both clauses are the fppf-descent conjuncts of
  -- `qcqs_stack_morphism_stability` (`.2.2.2.2`), for an arbitrary presheaf of sets.
  ⟨qcqs_stack_morphism_stability.2.2.2.2.1 (X := X) (U := U) (T := T) q v
      hflat hsurjective hlfp,
    qcqs_stack_morphism_stability.2.2.2.2.2.1 (X := X) (U := U) (T := T) q v
      hflat hsurjective hlfp⟩

end HodgeAtoms.Stack
