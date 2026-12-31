module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas
import all HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Topology

namespace HodgeAtoms.Stack

universe u






/-- At any codimension-one lift `z` of `x` to the reduced support and any pair `r` representing
the chart pullback at `z`, `ordAtlas` equals the branch order of `r`. -/
theorem ordAtlas_eq_branchOrder {X : StackInGroupoids.{u}} {ξ : StackPoints X} {U : Scheme.{u}}
    [IsLocallyNoetherian U] (p : StackInGroupoids.Hom (schemeStack U) X) (x : U)
    (f : functionField X ξ)
    (z : reducedClosedSubscheme (ordAtlasSupport ξ p))
    (hzx : reducedClosedSubschemeι (ordAtlasSupport ξ p) z = x) (hz : Order.coheight z = 1)
    (r : nonZeroDivisors ((reducedClosedSubscheme (ordAtlasSupport ξ p)).presheaf.stalk z) ×
      nonZeroDivisors ((reducedClosedSubscheme (ordAtlasSupport ξ p)).presheaf.stalk z))
    (hr : ordAtlasRepresents p f z r) :
    ordAtlas p x f =
      branchOrder ((reducedClosedSubscheme (ordAtlasSupport ξ p)).presheaf.stalk z) r.1 r.2 := by
  classical
  have hx : ∃ z' : reducedClosedSubscheme (ordAtlasSupport ξ p),
      reducedClosedSubschemeι (ordAtlasSupport ξ p) z' = x ∧ Order.coheight z' = 1 :=
    ⟨z, hzx, hz⟩
  unfold ordAtlas
  rw [dite_eq_left hx]
  have hzu := ordAtlas_existsUnique_lift p x hx
  have hzeq : hzu.exists.choose = z := hzu.unique hzu.exists.choose_spec ⟨hzx, hz⟩
  subst hzeq
  have hrex : ∃ r', ordAtlasRepresents p f hzu.exists.choose r' := ⟨r, hr⟩
  rw [dite_eq_left hrex]
  let hnu : ∃! n : ℤ, ∃ r', ordAtlasRepresents p f hzu.exists.choose r' ∧
      branchOrder ((reducedClosedSubscheme (ordAtlasSupport ξ p)).presheaf.stalk
        hzu.exists.choose) r'.1 r'.2 = n :=
    ⟨branchOrder _ hrex.choose.1 hrex.choose.2, ⟨hrex.choose, hrex.choose_spec, rfl⟩,
      fun _ ⟨r', hr', hn⟩ => hn.symm.trans
        (ordAtlasRepresents_branchOrder_eq p f hzu.exists.choose hzu.exists.choose_spec.2
          r' hrex.choose hr' hrex.choose_spec)⟩
  exact hnu.unique hnu.exists.choose_spec ⟨r, hr, rfl⟩

/-- If `x` has no codimension-one lift to the reduced support of `ξ` along `p`, then `ordAtlas`
vanishes at `x`. -/
theorem ordAtlas_eq_zero_of_not_exists_lift {X : StackInGroupoids.{u}} {ξ : StackPoints X}
    {U : Scheme.{u}} [IsLocallyNoetherian U]
    (p : StackInGroupoids.Hom (schemeStack U) X) (x : U) (f : functionField X ξ)
    (hno : ¬ ∃ z : reducedClosedSubscheme (ordAtlasSupport ξ p),
      reducedClosedSubschemeι (ordAtlasSupport ξ p) z = x ∧ Order.coheight z = 1) :
    ordAtlas p x f = 0 := by
  classical
  unfold ordAtlas
  exact dite_eq_right hno

end HodgeAtoms.Stack
