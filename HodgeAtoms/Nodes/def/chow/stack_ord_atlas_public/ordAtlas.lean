module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlasRepresents.api
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas_existsUnique_lift

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Topology

namespace HodgeAtoms.Stack

universe u





open Classical in
/-- Read the divisor on the full reduced inverse image of the closure of `ξ`. At a
codimension-one point, evaluate the fraction representing the function on the entire
normalization fibre, summing the orders with residue degrees when normalization is finite. -/
@[blueprint "def.chow.stack_ord_atlas"]
noncomputable def ordAtlas {X : StackInGroupoids.{u}} {ξ : StackPoints X} {U : Scheme.{u}}
    [IsLocallyNoetherian U] (p : StackInGroupoids.Hom (schemeStack U) X) (x : U)
    (f : functionField X ξ) : ℤ := by
  let S := ordAtlasSupport ξ p
  let V := reducedClosedSubscheme S
  let i : V ⟶ U := reducedClosedSubschemeι S
  by_cases hx : ∃ z : V, i z = x ∧ Order.coheight z = 1
  · have hzu : ∃! z : V, i z = x ∧ Order.coheight z = 1 :=
      ordAtlas_existsUnique_lift p x hx
    let z := hzu.exists.choose
    let A := V.presheaf.stalk z
    by_cases hr : ∃ r, ordAtlasRepresents p f z r
    · have hnu : ∃! n : ℤ, ∃ r, ordAtlasRepresents p f z r ∧ branchOrder A r.1 r.2 = n :=
        ⟨branchOrder A hr.choose.1 hr.choose.2, ⟨hr.choose, hr.choose_spec, rfl⟩,
          fun _ ⟨r, hr', hn⟩ => hn.symm.trans
            (ordAtlasRepresents_branchOrder_eq p f z hzu.exists.choose_spec.2 r hr.choose
              hr' hr.choose_spec)⟩
      exact hnu.exists.choose
    · exact 0
  · exact 0


end HodgeAtoms.Stack
