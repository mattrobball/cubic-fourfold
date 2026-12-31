module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation
import all HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value.api

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

/-- The equation of a point of the cone, written out. -/
theorem conePointEquationAt_iff (c : RelativeConeEmbeddingChart p) {n : ℕ}
    (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    {N₀ N : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N.carrier)
    (s : Fin n → N.carrier.val.obj (op c.point))
    {x : X.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ c.point) (m : N.carrier.val.obj (op x)) :
    letI := c.isClosedImmersion
    ConePointEquationAt c w δ s φ m ↔ ∃ (ν : Over.mk (c.pointBase φ) ⟶ Over.mk c.i.normalConeToBase) (a : N₀.carrier.val.obj (op x)),
    δ.val.app (op x) a = -(∑ k, (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
        X.isGroupoid)).obj.obj (op x) from normalConeSectionValue c.i (Over.mk (c.pointBase φ)) ν (w k)) •
            (show N.carrier.val.obj (op x) from N.carrier.val.map φ.op (s k))) - m :=
  Iff.rfl

/-- The equation of a point of the cone can be restricted. -/
theorem ConePointEquationAt.restrict {c : RelativeConeEmbeddingChart p} {n : ℕ}
    {w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)}
    {N₀ N : StackFiniteLocallyFreeModule X} {δ : N₀.carrier ⟶ N.carrier} {s : Fin n → N.carrier.val.obj (op c.point)}
    {x y : X.toSchPseudofunctor.CoGrothendieck} {φ : x ⟶ c.point} {m : N.carrier.val.obj (op x)}
    (h : ConePointEquationAt c w δ s φ m) (f : y ⟶ x) :
    ConePointEquationAt c w δ s (f ≫ φ) (N.carrier.val.map f.op m) := by
  letI := c.isClosedImmersion
  obtain ⟨ν, a, ha⟩ := h
  let b : Over.mk (c.pointBase (f ≫ φ)) ⟶ Over.mk (c.pointBase φ) := Over.homMk f.base rfl
  refine ⟨b ≫ ν, N₀.carrier.val.map f.op a, ?_⟩
  have h1 := congrArg (N.carrier.val.map f.op) ha
  refine (PresheafOfModules.naturality_apply δ.val f.op a).trans (h1.trans ?_)
  rw [map_sub, map_neg, map_sum]
  refine congrArg (fun t => -t - N.carrier.val.map f.op m) (Finset.sum_congr rfl fun k _ => ?_)
  refine (PresheafOfModules.map_smul N.carrier.val f.op _ _).trans ?_
  refine congrArg₂ (fun (r : (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
    X.isGroupoid)).obj.obj (op y)) (t : N.carrier.val.obj (op y)) => r • t)
    (normalConeSectionValue_comp c.i b ν (w k)).symm ?_
  exact (PresheafOfModules.map_comp_apply N.carrier.val φ.op f.op (s k)).symm

end HodgeAtoms.Stack
