module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.branch_order
import HodgeAtoms.Nodes.«def».chow.branch_order_cross_mul
import HodgeAtoms.Nodes.«def».chow.reduced_stalk_eq_zero_of_components
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlasRepresents
import all HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlasRepresents

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Topology

namespace HodgeAtoms.Stack

universe u




/-- Any two pairs of nonzerodivisors representing the chart pullback at a codimension-one point
of the reduced support give the same branch order. -/
theorem ordAtlasRepresents_branchOrder_eq {X : StackInGroupoids.{u}} {ξ : StackPoints X}
    {U : Scheme.{u}} [IsLocallyNoetherian U]
    (p : StackInGroupoids.Hom (schemeStack U) X) (f : functionField X ξ)
    (z : reducedClosedSubscheme (ordAtlasSupport ξ p)) (hz : Order.coheight z = 1)
    (r₁ r₂ : nonZeroDivisors ((reducedClosedSubscheme (ordAtlasSupport ξ p)).presheaf.stalk z) ×
      nonZeroDivisors ((reducedClosedSubscheme (ordAtlasSupport ξ p)).presheaf.stalk z))
    (hr₁ : ordAtlasRepresents p f z r₁) (hr₂ : ordAtlasRepresents p f z r₂) :
    branchOrder ((reducedClosedSubscheme (ordAtlasSupport ξ p)).presheaf.stalk z) r₁.1 r₁.2 =
      branchOrder ((reducedClosedSubscheme (ordAtlasSupport ξ p)).presheaf.stalk z) r₂.1 r₂.2 := by
  let S := ordAtlasSupport ξ p
  let V := reducedClosedSubscheme S
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (reducedClosedSubschemeι S)
  have : IsNoetherianRing (V.presheaf.stalk z) := inferInstance
  have : Ring.KrullDimLE 1 (V.presheaf.stalk z) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hz]
    rfl
  have hcross : r₁.1.val * r₂.2.val = r₂.1.val * r₁.2.val := by
    apply sub_eq_zero.mp
    apply reduced_stalk_eq_zero_of_components z
    intro y w hy h
    have h1 := hr₁ y w hy h
    have h2 := hr₂ y w hy h
    dsimp only at h1 h2
    set g := (algebraMap ((cycleComponent V y).presheaf.stalk w)
        (cycleComponent V y).functionField).comp
      ((cycleComponentι V y).stalkMap w).hom
    have htrans : ∀ a b : V.presheaf.stalk z,
        h.symm ▸ (a - b) = (h.symm ▸ a) - (h.symm ▸ b) := by
      intro a b
      cases h
      rfl
    have htrans_mul : ∀ a b : V.presheaf.stalk z,
        h.symm ▸ (a * b) = (h.symm ▸ a) * (h.symm ▸ b) := by
      intro a b
      cases h
      rfl
    change g (h.symm ▸ (r₁.1.val * r₂.2.val - r₂.1.val * r₁.2.val)) = 0
    rw [htrans, htrans_mul, htrans_mul, map_sub, map_mul, map_mul, h1, h2]
    ring
  exact branchOrder_eq_of_cross_mul (V.presheaf.stalk z) r₁.1 r₁.2 r₂.1 r₂.2 hcross



end HodgeAtoms.Stack
