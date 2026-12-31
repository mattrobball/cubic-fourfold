module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.partition_cones
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.slice_formula

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open AlgebraicTopology.Singular

local notation "BaseC" => Spec (CommRingCat.of ℂ)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Compatible stable-map obstruction theories on two universal squares
over the same prestable curve give virtual classes related by flat pullback. -/
theorem stableMapVfc_transfer
    (Y Y' : SmoothProjectiveComplexVariety) (d d' : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap] [SmoothOfRelativeDimension d' Y'.structureMap]
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (M M' : StackOver BaseC)
    (hm : M = stableMapDMRealization Y n β) (hm' : M' = stableMapDMRealization Y' n β')
    (hM : IsSeparatedDMFiniteType M) (hM' : IsSeparatedDMFiniteType M')
    (g : StackOver.Hom M' M) (hg : g.left.IsFiberwiseEquiv)
    (fg : IsFlatMorphismDMStacks g.left) (dg : IsPureRelativeDimensionDMStacks g.left 0)
    {B C U U' : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M.X) (ρ : StackInGroupoids.Hom U C)
    (π' : StackInGroupoids.Hom U' M'.X) (ρ' : StackInGroupoids.Hom U' C)
    (e : (π ≫ p : U.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ ρ ≫ q)
    (e' : (π' ≫ g.left ≫ p : U'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ ρ' ≫ q)
    (L : StackInGroupoids.Hom C (schemeStack BaseC) →
      StackInGroupoids.Hom U (schemeStack Y.scheme) → Prop)
    (L' : StackInGroupoids.Hom C (schemeStack BaseC) →
      StackInGroupoids.Hom U' (schemeStack Y'.scheme) → Prop)
    (sq : ∃ p₀ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B,
      HEq p p₀ ∧ U = twoFibreProductStack p₀ q ∧
      HEq π (TauCeti.Stack.twoFiberProduct.fst p₀ q) ∧
      HEq ρ (TauCeti.Stack.twoFiberProduct.snd p₀ q) ∧ HEq e (twoFibreProductComm p₀ q) ∧
      HEq L (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p₀ q h F))
    (sq' : ∃ p₀ : StackInGroupoids.Hom (stableMapDMRealization Y' n β').X B,
      HEq (g.left.vcomp p) p₀ ∧ U' = twoFibreProductStack p₀ q ∧
      HEq π' (TauCeti.Stack.twoFiberProduct.fst p₀ q) ∧
      HEq ρ' (TauCeti.Stack.twoFiberProduct.snd p₀ q) ∧ HEq e' (twoFibreProductComm p₀ q) ∧
      HEq L' (fun h F => IsUniversalStableMapTargetAbsoluteLift Y' n β' p₀ q h F))
    (D : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3) M p q π ρ e L)
    (D' : StableMapRelativePOTData Y'.structureMap ((n : ℤ) - 3) M' (g.left.vcomp p) q π' ρ' e' L')
    (hb : D'.b = D.b)
    (hc : D.pot.IsBaseChangeCompatible D'.pot g.left (𝟙 B)
      (Bicategory.rightUnitor (g.left ≫ p : M'.X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)).symm) :
    ∃ (z : RationalChowDegreeFamily M.X) (z' : RationalChowDegreeFamily M'.X),
      IsVirtualFundamentalClassOnSlice Y d n β M p q π ρ e L z ∧
      IsVirtualFundamentalClassOnSlice Y' d' n β' M' (g.left.vcomp p) q π' ρ' e' L' z' ∧
      ∀ k : ℤ, rationalChowReindex (X := M'.X) (Int.add_zero k)
        (rationalChowFlatPullback hM' hM g fg 0 dg k (z k)) = z' k := by
  obtain ⟨dm, sep, ft, du, ab, ac, h, b, T, et, hp, hr, tr, sys, ht, dimB, pOver, ho,
    a, a', aS, pot, hv⟩ := D'
  change b = D.b at hb
  subst b
  let D₂ : StableMapRelativePOTData Y'.structureMap ((n : ℤ) - 3) M' (g.left.vcomp p)
      q π' ρ' e' L' :=
    ⟨dm, sep, ft, du, ab, ac, h, D.b, T, et, hp, hr, tr, sys, ht, dimB, pOver, ho,
      a, a', aS, pot, hv⟩
  obtain ⟨z, hz, ⟨ι, hfin, A, hA, hj, r₁, r₀, F, w, hpull⟩, hf⟩ :=
    stableMapVfcFromPotOnSlice_formula Y d n β M hm p q π ρ e L sq D
  obtain ⟨z', hz', _, hf'⟩ := stableMapVfcFromPotOnSlice_formula Y' d' n β' M' hm'
    (g.left.vcomp p) q π' ρ' e' L' sq' D₂
  letI : Fintype ι := hfin
  let P : StackOver.Hom M (⟨B, D.b⟩ : StackOver BaseC) :=
    StackOver.Hom.mk' p (fun T x => by
      have hstr := StackOver.Hom.str_app D.pOver T x
      rw [D.hpOver] at hstr
      exact hstr)
  obtain ⟨A', hA', hj', F', w', hpull', hsum⟩ := piecewiseBehrendFantechi_equiv
    hM hM' D.hB_dim P g hg fg dg D.pot D₂.pot hc A hA hj r₁ r₀ F w hpull
  refine ⟨z, z', hz, hz', fun k => ?_⟩
  rw [hf ι A hA hj r₁ r₀ F w hpull k, hf' ι A' hA' hj' r₁ r₀ F' w' hpull' k]
  exact hsum k

end HodgeAtoms.Stack
