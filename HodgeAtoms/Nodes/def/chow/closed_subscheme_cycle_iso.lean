module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_comp
public import TauCeti.Algebra.Module.Equiv.Length
public import TauCeti.Topology.Sober
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import HodgeAtoms.Nodes.def.chow.closed_subscheme_cycle

/-!
# The cycle of a closed subscheme is invariant under isomorphism

Two closed immersions into a locally Noetherian scheme that differ by an isomorphism of their
sources give the same cycle `[-]_m`: an isomorphism matches points, their dimensions, the generic
points of irreducible components and the lengths of the local rings there.

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardClosedSubscheme.lean
(`Stacks.Chow.closedSubschemeCycleCoeff_eq_of_iso`), Apache-2.0. Modified: restated on TauCeti's
Chow carrier.
-/

@[expose] public section

open AlgebraicGeometry Order CategoryTheory TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

/-- **Invariance of the cycle of a closed subscheme.** If the closed immersions `a : A ⟶ C` and
`a' : A' ⟶ C` into a locally Noetherian scheme differ by an isomorphism `e : A ≅ A'`
(`e ≫ a' = a`), then `[A]_m = [A']_m` on `C`. -/
@[blueprint "def.chow.closed_subscheme_cycle_iso"]
theorem closedSubschemeCycle_eq_of_iso {A A' C : Scheme.{u}} [IsLocallyNoetherian C]
    (a : A ⟶ C) [IsClosedImmersion a] (a' : A' ⟶ C) [IsClosedImmersion a'] (e : A ≅ A')
    (he : e.hom ≫ a' = a) (m : ℤ) :
    closedSubschemeCycle a m = closedSubschemeCycle a' m := by
  classical
  have : IsLocallyNoetherian A' := LocallyOfFiniteType.isLocallyNoetherian a'
  subst he
  have h2 : closedSubschemeCycle a' m =
      cyclesPushforward a' (closedSubschemeCycle (𝟙 A') m) := by
    simpa using closedSubschemeCycle_comp (𝟙 A') a' m
  rw [closedSubschemeCycle_comp, h2]
  congr 1
  apply Subtype.ext
  ext x
  obtain ⟨p, rfl⟩ : ∃ p, e.hom p = x := ⟨e.inv x, by
    rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl⟩
  have hR : (closedSubschemeCycle (𝟙 A') m : AlgebraicCycle A' ℤ) (e.hom p) =
      (closedSubschemeCycle (𝟙 A') m : AlgebraicCycle A' ℤ) ((𝟙 A' : A' ⟶ A') (e.hom p)) := rfl
  rw [hR]
  simp only [closedSubschemeCycle, cyclesPushforward_apply]
  have : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian (e.hom ≫ a')
  change (if p ∈ pointsOfDimension A m then
      SchemeFundamentalCyclePreparation.genericComponentLengthCycle A p else 0) =
    (if e.hom p ∈ pointsOfDimension A' m then
      SchemeFundamentalCyclePreparation.genericComponentLengthCycle A' (e.hom p) else 0)
  have hdim : e.hom p ∈ pointsOfDimension A' m ↔ p ∈ pointsOfDimension A m := by
    simp only [mem_pointsOfDimension, Scheme.Hom.height_apply_eq_height]
  -- The isomorphism `e` matches specializations, hence generic points of components.
  have hsp (q : A) (y : A') : y ⤳ e.hom q ↔ e.inv y ⤳ q := by
    constructor
    · intro h
      simpa [← Scheme.Hom.comp_apply] using h.map e.inv.continuous
    · intro h
      simpa [← Scheme.Hom.comp_apply] using h.map e.hom.continuous
  have hgen : e.hom p ∈ genericPoints A' ↔ p ∈ genericPoints A := by
    rw [TauCeti.mem_genericPoints_iff, TauCeti.mem_genericPoints_iff]
    constructor
    · intro h q hq
      have := h (e.hom q) (by simpa [hsp, ← Scheme.Hom.comp_apply] using hq)
      simpa [← Scheme.Hom.comp_apply] using congrArg e.inv this
    · intro h y hy
      have := h (e.inv y) ((hsp p y).mp hy)
      rw [← this, ← Scheme.Hom.comp_apply, e.inv_hom_id]
      rfl
  have hlen : Module.length (A'.presheaf.stalk (e.hom p)) (A'.presheaf.stalk (e.hom p)) =
      Module.length (A.presheaf.stalk p) (A.presheaf.stalk p) :=
    RingEquiv.length_self_eq (asIso (e.hom.stalkMap p)).commRingCatIsoToRingEquiv
  simp only [SchemeFundamentalCyclePreparation.genericComponentLengthCycle]
  change _ = (if e.hom p ∈ pointsOfDimension A' m then
      (if h : e.hom p ∈ genericPoints A' then
        ((Module.length (A'.presheaf.stalk (e.hom p)) (A'.presheaf.stalk (e.hom p))).toNat : ℤ)
        else 0) else 0)
  change (if p ∈ pointsOfDimension A m then
      (if h : p ∈ genericPoints A then
        ((Module.length (A.presheaf.stalk p) (A.presheaf.stalk p)).toNat : ℤ)
        else 0) else 0) = _
  simp only [hdim, hgen, hlen]

end HodgeAtoms.Chow
