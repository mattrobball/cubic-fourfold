module

public import HodgeAtoms.Nodes.Concepts.dm_torsor_action_overlap
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.test_edge.lift
import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action

/-!
# The map of overlaps of a map of covers
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


private theorem overlapMap_formal {C : Type*} [Category C] {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ y₂ : C}
    {s₁ : x₁ ≅ x₂} {s₂ : y₂ ≅ x₂} {s₃ : x₀ ≅ y₂} {w : x₀ ≅ x₃} {k : x₃ ≅ x₄} {d₂ : x₄ ≅ x₅}
    {l₁ : x₁ ≅ x₆} {l₂ : x₆ ≅ x₇} {l₃ : x₇ ≅ x₈} {l₄ : x₅ ≅ x₈}
    (h : l₁ ≪≫ l₂ ≪≫ l₃ ≪≫ l₄.symm = (s₁ ≪≫ s₂.symm ≪≫ s₃.symm ≪≫ w ≪≫ k) ≪≫ d₂) :
    w ≪≫ k ≪≫ d₂ ≪≫ l₄ = s₃ ≪≫ s₂ ≪≫ s₁.symm ≪≫ l₁ ≪≫ l₂ ≪≫ l₃ := by
  have h' : l₁ ≪≫ l₂ ≪≫ l₃ = (s₁ ≪≫ s₂.symm ≪≫ s₃.symm ≪≫ w ≪≫ k) ≪≫ d₂ ≪≫ l₄ := by
    rw [← Iso.trans_assoc _ d₂ l₄, ← h]
    ext
    simp
  rw [h']
  ext
  simp

/-- A map of covers, commuting with a map of the bases up to a 2-cell, gives a map of the overlaps which
commutes with both projections, compatibly with the 2-cells of the overlaps. -/
theorem exists_coverOverlapMap {P Y P' Y' : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom P Y) (q' : StackInGroupoids.Hom P' Y')
    (κ : StackInGroupoids.Hom P' P) (ν : StackInGroupoids.Hom Y' Y)
    (cq : Cell(P', Y; q'.vcomp ν, κ.vcomp q)) :
    let a : StackInGroupoids.Hom (twoFibreProductStack q q) P := TauCeti.Stack.twoFiberProduct.fst.{1, 0} q q
    let b : StackInGroupoids.Hom (twoFibreProductStack q q) P := TauCeti.Stack.twoFiberProduct.snd.{1, 0} q q
    let a' : StackInGroupoids.Hom (twoFibreProductStack q' q') P' := TauCeti.Stack.twoFiberProduct.fst.{1, 0} q' q'
    let b' : StackInGroupoids.Hom (twoFibreProductStack q' q') P' := TauCeti.Stack.twoFiberProduct.snd.{1, 0} q' q'
    ∃ (r : StackInGroupoids.Hom (twoFibreProductStack q' q') (twoFibreProductStack q q))
      (h₁ : a'.vcomp κ = r.vcomp a) (h₂ : b'.vcomp κ = r.vcomp b),
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (twoFibreProductComm.{0, 1} q' q') ν ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) b' q' ν ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b' cq ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) b' κ q).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso h₂) q ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) r b q =
      Bicategory.associator (B := SchPseudofunctor.{0}) a' q' ν ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a' cq ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) a' κ q).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso h₁) q ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) r a q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) r (twoFibreProductComm.{0, 1} q q) := by
  intro a b a' b'
  let z : Cell(twoFibreProductStack q' q', Y; (a'.vcomp κ).vcomp q, (b'.vcomp κ).vcomp q) :=
    Bicategory.associator (B := SchPseudofunctor.{0}) a' κ q ≪≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a' cq).symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) a' q' ν).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (twoFibreProductComm.{0, 1} q' q') ν ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) b' q' ν ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) b' cq ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) b' κ q).symm)
  have hz := twoFiberProduct_lift_cell q q (a'.vcomp κ) (b'.vcomp κ) z
  refine ⟨TauCeti.Stack.twoFiberProduct.lift.{1, 0} q q (a'.vcomp κ) (b'.vcomp κ) z,
    (twoFiberProduct_lift_comp_fst_eq (a'.vcomp κ) (b'.vcomp κ) z).symm,
    (twoFiberProduct_lift_comp_snd_eq (a'.vcomp κ) (b'.vcomp κ) z).symm, ?_⟩
  have key := overlapMap_formal hz
  simpa only [Iso.trans_assoc] using key

end HodgeAtoms
