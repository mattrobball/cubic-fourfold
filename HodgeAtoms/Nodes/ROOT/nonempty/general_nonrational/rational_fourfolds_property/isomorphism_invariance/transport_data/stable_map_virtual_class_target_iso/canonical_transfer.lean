module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.vfc_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.identify_slice

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open AlgebraicTopology.Singular

local notation "BaseC" => Spec (CommRingCat.of ℂ)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- For a moduli equivalence over a common prestable curve, compatible
stable-map obstruction theories give the pullback identity for canonical classes. -/
theorem virtualFundamentalClass_equiv_of_compatible
    (Y Y' : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over)) :
    let M := stableMapDMRealization Y n β
    let M' := stableMapDMRealization Y' n β'
    ∀ (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
      (g : StackOver.Hom M' M) (_hg : g.left.IsFiberwiseEquiv)
      (fg : IsFlatMorphismDMStacks g.left) (dg : IsPureRelativeDimensionDMStacks g.left 0)
      {B C : StackInGroupoids.{0}} (p : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B),
      let p' := g.left.vcomp p
      (∀ Q : ∀ {D E : StackInGroupoids.{0}}, StackInGroupoids.Hom M.X D →
          StackInGroupoids.Hom E D → Prop, Q p q → stableMapUniversalSquareWith Y n β (some Q)) →
      (∀ Q : ∀ {D E : StackInGroupoids.{0}}, StackInGroupoids.Hom M'.X D →
          StackInGroupoids.Hom E D → Prop, Q p' q → stableMapUniversalSquareWith Y' n β' (some Q)) →
      ∀ (D : StableMapRelativePOTData (U := twoFibreProductStack p q) Y.structureMap ((n : ℤ) - 3) M p q
          (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
          (twoFibreProductComm p q) (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F))
        (D' : StableMapRelativePOTData (U := twoFibreProductStack p' q) Y'.structureMap ((n : ℤ) - 3) M' p' q
          (TauCeti.Stack.twoFiberProduct.fst p' q) (TauCeti.Stack.twoFiberProduct.snd p' q)
          (twoFibreProductComm p' q) (fun h F => IsUniversalStableMapTargetAbsoluteLift Y' n β' p' q h F)),
        D'.b = D.b →
        D.pot.IsBaseChangeCompatible D'.pot g.left (𝟙 B)
          (Bicategory.rightUnitor (g.left ≫ p : M'.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)).symm →
        ∀ k : ℤ, rationalChowReindex (X := M'.X) (Int.add_zero k)
          (rationalChowFlatPullback hM' hM g fg 0 dg k (virtualFundamentalClass Y n β k)) =
          virtualFundamentalClass Y' n β' k := by
  intro M M' hM hM' g hg fg dg B C p q p' H H' D D' hb hc k
  obtain ⟨d, hd⟩ := Smooth.exists_smoothOfRelativeDimension Y.structureMap
  obtain ⟨d', hd'⟩ := Smooth.exists_smoothOfRelativeDimension Y'.structureMap
  obtain ⟨z, z', hz, hz', ht⟩ := stableMapVfc_transfer Y Y' d d' n β β' M M' rfl rfl
    hM hM' g hg fg dg (U := twoFibreProductStack p q) (U' := twoFibreProductStack p' q)
    p q (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
    (TauCeti.Stack.twoFiberProduct.fst p' q) (TauCeti.Stack.twoFiberProduct.snd p' q)
    (twoFibreProductComm p q) (twoFibreProductComm p' q)
    (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (fun h F => IsUniversalStableMapTargetAbsoluteLift Y' n β' p' q h F)
    ⟨p, HEq.rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩
    ⟨p', HEq.rfl, rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩ D D' hb hc
  rw [virtualFundamentalClass_eq_of_universal_slice Y d n β p q H z hz,
    virtualFundamentalClass_eq_of_universal_slice Y' d' n β' p' q H' z' hz']
  exact ht k

end HodgeAtoms.Stack
