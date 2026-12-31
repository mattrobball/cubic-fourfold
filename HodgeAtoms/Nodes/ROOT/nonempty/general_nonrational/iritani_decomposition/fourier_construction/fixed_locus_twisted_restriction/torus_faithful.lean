module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.aut_trivial_locus_isClosed
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.split_torus_connected_fibres

import HodgeAtoms.Nodes.def.stack_layer.dm_automorphism_trivial_locus
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} {T : Grp (Over S)}

/-- An automorphism over the product with a split torus that is trivial
on the unit section is trivial along every test into the product. -/
theorem bigJFixed_torus_faithful (X : StackOver S) (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X) (hT : IsSplitTorusOver T)
    (U : Over S) :
    let W := pullback T.X.hom U.hom
    let e : U.left ⟶ W := pullback.lift (U.hom ≫ (MonObj.one (X := T.X)).left) (𝟙 U.left)
      (by simp [Category.assoc, Over.w])
    ∀ {x : X.X.toSchPseudofunctor.obj ⟨op W⟩} (γ : x ⟶ x),
      (X.X.toSchPseudofunctor.map e.op.toLoc).toFunctor.map γ = 𝟙 _ →
      ∀ {V : Scheme.{u}} (t : V ⟶ W), (X.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map γ = 𝟙 _ := by
  intro W e x γ h V t
  obtain ⟨O,hc,hO⟩ := dmStackAut_trivialLocus_isClosed X hDM hSep γ
  have ht := splitTorusOver_clopen_of_unit hT U O hc ((hO U.left e).mp h)
  exact (hO V t).mpr (by rw [ht]; exact Set.subset_univ _)

end HodgeAtoms.Stack
