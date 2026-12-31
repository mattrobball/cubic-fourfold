module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_and_pure_rel_dim_comp
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.inverse_image_component_comp
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_pullback_length_mul
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Composition of flat pullbacks on rational cycles of separated finite-type
Deligne-Mumford stacks over a field: flat pullback along the composite equals flat
pullback along the second map after flat pullback along the first, up to the degree
reindex `k + (s + r) = (k + s) + r`. This is Stacks 02RD read on cycles (02RG), ported
to Deligne-Mumford stacks; see the sketch in the node file. -/
@[blueprint "stack_rational_flat_pullback_comp.flat_pullback_cycle_map_comp"]
theorem flatPullbackCycleMap_comp
    {K : Type u} [Field K] {X Y Z : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y Z)
    (hf : IsFlatMorphismDMStacks f.left) (hg : IsFlatMorphismDMStacks g.left)
    (r s : ℕ)
    (hfd : IsPureRelativeDimensionDMStacks f.left r)
    (hgd : IsPureRelativeDimensionDMStacks g.left s) (k : ℤ) :
    let fg : StackOver.Hom X Z :=
      Over.homMk (f.left ≫ g.left) (by rw [Category.assoc, Over.w g, Over.w f])
    ∃ (hfg : IsFlatMorphismDMStacks fg.left)
      (hfgd : IsPureRelativeDimensionDMStacks fg.left (s + r)),
      ∀ δ : rationalCycleGroupDMStack Z hZ.1 hZ.2.1 hZ.2.2 k,
        cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2)
            (show k + ((s + r : ℕ) : ℤ) = (k + (s : ℤ)) + (r : ℤ) by omega))
          ((flatPullbackCycleMap hX hZ fg hfg (s + r) hfgd
              (flat_pullback_dimension_over_field K hX hZ fg hfg (s + r) hfgd) k) δ) =
        (flatPullbackCycleMap hX hY f hf r hfd
            (flat_pullback_dimension_over_field K hX hY f hf r hfd) (k + (s : ℤ)))
          ((flatPullbackCycleMap hY hZ g hg s hgd
              (flat_pullback_dimension_over_field K hY hZ g hg s hgd) k) δ) := by
  intro fg
  obtain ⟨hfg, hfgd⟩ := flat_and_pure_rel_dim_comp hX hY hZ f g hf hg r s hfd hgd
  refine ⟨hfg, hfgd, fun δ => ?_⟩
  -- Cast helpers, proved by `subst` on the degree equality.
  have hcast_add : ∀ {d₁ d₂ : ℤ} (h : d₁ = d₂)
      (a b : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d₁),
      cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) h) (a + b) =
        cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) h) a +
          cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) h) b := by
    intro d₁ d₂ h a b
    subst h
    rfl
  have hcast_zero : ∀ {d₁ d₂ : ℤ} (h : d₁ = d₂),
      cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) h)
          (0 : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d₁) =
        0 := by
    intro d₁ d₂ h
    subst h
    rfl
  have hcast_smul : ∀ {d₁ d₂ : ℤ} (h : d₁ = d₂) (c : ℚ)
      (a : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d₁),
      cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) h) (c • a) =
        c • cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) h) a := by
    intro d₁ d₂ h c a
    subst h
    rfl
  have hcast_sum : ∀ {d₁ d₂ : ℤ} (h : d₁ = d₂) {ι : Type (u + 1)} (t : Finset ι)
      (g : ι → rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d₁),
      cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) h) (∑ i ∈ t, g i) =
        ∑ i ∈ t, cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) h) (g i) := by
    intro d₁ d₂ h ι t g
    subst h
    rfl
  have hcast_single : ∀ {d₁ d₂ : ℤ} (h : d₁ = d₂) (W : IntegralClosedSubstack X)
      (hd : W.dimension = WithBot.some (Int.toNat d₁ : ℕ∞)) (hk : 0 ≤ d₁)
      (j : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat d₂ : ℕ∞) ∧ 0 ≤ d₂})
      (hj : j.1 = W) (a : ℚ),
      cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) h)
          (Finsupp.single ⟨W, hd, hk⟩ a) =
        Finsupp.single j a := by
    intro d₁ d₂ h W hd hk j hj a
    subst h
    obtain ⟨W', hd', hk'⟩ := j
    simp only [] at hj
    subst hj
    rfl
  -- The basis-cycle identity, proved below.
  have hbasis_eq : ∀ V : {V : IntegralClosedSubstack Z //
        V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2)
          (show k + ((s + r : ℕ) : ℤ) = (k + (s : ℤ)) + (r : ℤ) by omega))
        (flatPullbackBasisCycle hX hZ fg hfg (s + r) hfgd k V.1 V.2.1 V.2.2
          ((flat_pullback_dimension_over_field K hX hZ fg hfg (s + r) hfgd) k V.1 V.2.1 V.2.2)) =
      (flatPullbackCycleMap hX hY f hf r hfd
          (flat_pullback_dimension_over_field K hX hY f hf r hfd) (k + (s : ℤ)))
        (flatPullbackBasisCycle hY hZ g hg s hgd k V.1 V.2.1 V.2.2
          ((flat_pullback_dimension_over_field K hY hZ g hg s hgd) k V.1 V.2.1 V.2.2)) := by
    intro V
    classical
    have hdeg : k + ((s + r : ℕ) : ℤ) = (k + (s : ℤ)) + (r : ℤ) := by omega
    show cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) hdeg)
        (flatPullbackBasisCycle hX hZ fg hfg (s + r) hfgd k V.1 V.2.1 V.2.2
          ((flat_pullback_dimension_over_field K hX hZ fg hfg (s + r) hfgd) k V.1 V.2.1 V.2.2)) =
      (flatPullbackCycleMap hX hY f hf r hfd
          (flat_pullback_dimension_over_field K hX hY f hf r hfd) (k + (s : ℤ)))
        (flatPullbackBasisCycle hY hZ g hg s hgd k V.1 V.2.1 V.2.2
          ((flat_pullback_dimension_over_field K hY hZ g hg s hgd) k V.1 V.2.1 V.2.2))
    haveI : Finite {W : IntegralClosedSubstack X // IsInverseImageComponent fg V.1 W} :=
      inverse_image_components_finite hX hZ fg hfg V.1
    haveI : Fintype {W : IntegralClosedSubstack X // IsInverseImageComponent fg V.1 W} :=
      Fintype.ofFinite _
    haveI : Finite {U : IntegralClosedSubstack Y // IsInverseImageComponent g V.1 U} :=
      inverse_image_components_finite hY hZ g hg V.1
    haveI : Fintype {U : IntegralClosedSubstack Y // IsInverseImageComponent g V.1 U} :=
      Fintype.ofFinite _
    haveI : ∀ U : IntegralClosedSubstack Y,
        Finite {W : IntegralClosedSubstack X // IsInverseImageComponent f U W} :=
      fun U => inverse_image_components_finite hX hY f hf U
    haveI : ∀ U : IntegralClosedSubstack Y,
        Fintype {W : IntegralClosedSubstack X // IsInverseImageComponent f U W} :=
      fun U => Fintype.ofFinite _
    have hcast_single' : ∀ (W : IntegralClosedSubstack X)
        (hd : W.dimension = WithBot.some (Int.toNat (k + ((s + r : ℕ) : ℤ)) : ℕ∞))
        (hk0 : 0 ≤ k + ((s + r : ℕ) : ℤ)) (a : ℚ),
        cast (congrArg (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2) hdeg)
          (Finsupp.single ⟨W, hd, hk0⟩ a) =
          Finsupp.single ⟨W, by rw [← hdeg]; exact hd, by rw [← hdeg]; exact hk0⟩ a := by
      intro W hd hk0 a
      exact hcast_single hdeg
        W hd hk0 ⟨W, by rw [← hdeg]; exact hd, by rw [← hdeg]; exact hk0⟩ rfl a
    have hsingleF : ∀ (U : {U : IntegralClosedSubstack Y //
          U.dimension = WithBot.some (Int.toNat (k + (s : ℤ)) : ℕ∞) ∧ 0 ≤ k + (s : ℤ)}) (c : ℚ),
        (flatPullbackCycleMap hX hY f hf r hfd
            (flat_pullback_dimension_over_field K hX hY f hf r hfd) (k + (s : ℤ)))
          (Finsupp.single U c) =
          c • flatPullbackBasisCycle hX hY f hf r hfd (k + (s : ℤ)) U.1 U.2.1 U.2.2
            ((flat_pullback_dimension_over_field K hX hY f hf r hfd) (k + (s : ℤ)) U.1 U.2.1
              U.2.2) := by
      intro U c
      rw [flatPullbackCycleMap_apply, Finsupp.linearCombination_single]
    have hbasis_f : ∀ (U : {U : IntegralClosedSubstack Y //
          U.dimension = WithBot.some (Int.toNat (k + (s : ℤ)) : ℕ∞) ∧ 0 ≤ k + (s : ℤ)}) (c : ℚ),
        (flatPullbackCycleMap hX hY f hf r hfd
            (flat_pullback_dimension_over_field K hX hY f hf r hfd) (k + (s : ℤ)))
          (Finsupp.single U c) =
          ∑ W : {W : IntegralClosedSubstack X // IsInverseImageComponent f U.1 W},
            Finsupp.single ⟨W.1,
                (flat_pullback_dimension_over_field K hX hY f hf r hfd) (k + (s : ℤ)) U.1
                  U.2.1 U.2.2 W.1 W.2,
                by have hkk := U.2.2; omega⟩
              (c * Classical.choose (inverse_image_length_exists hX hY f U.1 W.1 W.2)) := by
      intro U c
      rw [hsingleF, flatPullbackBasisCycle_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun W _ => ?_
      rw [Finsupp.smul_single, smul_eq_mul]
    obtain ⟨huniq, hcomp_of_pair⟩ :=
      inverse_image_component_comp hX hY hZ f g hf V.1
    have hex : ∀ W : {W : IntegralClosedSubstack X // IsInverseImageComponent fg V.1 W},
        ∃! U : IntegralClosedSubstack Y,
          IsInverseImageComponent g V.1 U ∧ IsInverseImageComponent f U W.1 :=
      fun W => huniq W.1 W.2
    rw [flatPullbackBasisCycle_apply, flatPullbackBasisCycle_apply]
    simp only [hcast_sum hdeg, map_sum]
    simp only [hbasis_f]
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun W _ => (⟨⟨Classical.choose (hex W),
        (Classical.choose_spec (hex W)).1.1⟩,
      ⟨W.1, (Classical.choose_spec (hex W)).1.2⟩⟩ :
      Σ U : {U : IntegralClosedSubstack Y // IsInverseImageComponent g V.1 U},
        {W : IntegralClosedSubstack X // IsInverseImageComponent f U.1 W})) ?_ ?_ ?_ ?_
    · intro W _
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · intro W₁ _ W₂ _ hWW
      apply Subtype.ext
      exact congrArg (fun p => p.2.1) hWW
    · intro p _
      obtain ⟨⟨U, hU⟩, ⟨W0, hW0⟩⟩ := p
      refine ⟨⟨W0, hcomp_of_pair U W0 hU hW0⟩, Finset.mem_univ _, ?_⟩
      have hUeq : Classical.choose (hex ⟨W0, hcomp_of_pair U W0 hU hW0⟩) = U :=
        ((Classical.choose_spec
          (hex ⟨W0, hcomp_of_pair U W0 hU hW0⟩)).2 U ⟨hU, hW0⟩).symm
      refine Sigma.ext (Subtype.ext hUeq) ?_
      rw [Subtype.heq_iff_coe_eq (fun W => by dsimp only; rw [hUeq])]
    · intro W _
      dsimp only
      have hw : Classical.choose (inverse_image_length_exists hX hZ fg V.1 W.1 W.2) =
          Classical.choose (inverse_image_length_exists hY hZ g V.1
              (Classical.choose (hex W)) (Classical.choose_spec (hex W)).1.1) *
            Classical.choose (inverse_image_length_exists hX hY f
              (Classical.choose (hex W)) W.1 (Classical.choose_spec (hex W)).1.2) := by
        refine flat_pullback_length_mul hX hY hZ f g hf r hfd V.1
          (Classical.choose (hex W)) W.1 ?_ ?_ ?_ _ _ _ ?_ ?_ ?_
        · exact (Classical.choose_spec (hex W)).1.1
        · exact (Classical.choose_spec (hex W)).1.2
        · exact W.2
        · exact Classical.choose_spec _
        · exact Classical.choose_spec _
        · exact Classical.choose_spec _
      rw [hw]
      exact hcast_single' W.1
        ((flat_pullback_dimension_over_field K hX hZ fg hfg (s + r) hfgd) k V.1 V.2.1 V.2.2
          W.1 W.2)
        (add_nonneg V.2.2 (Int.natCast_nonneg (s + r))) _
  have hsingleFG : ∀ (V : {V : IntegralClosedSubstack Z //
        V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) (c : ℚ),
      (flatPullbackCycleMap hX hZ fg hfg (s + r) hfgd
          (flat_pullback_dimension_over_field K hX hZ fg hfg (s + r) hfgd) k)
        (Finsupp.single V c) =
        c • flatPullbackBasisCycle hX hZ fg hfg (s + r) hfgd k V.1 V.2.1 V.2.2
          ((flat_pullback_dimension_over_field K hX hZ fg hfg (s + r) hfgd) k V.1 V.2.1 V.2.2) := by
    intro V c
    rw [flatPullbackCycleMap_apply, Finsupp.linearCombination_single]
  have hsingleG : ∀ (V : {V : IntegralClosedSubstack Z //
        V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) (c : ℚ),
      (flatPullbackCycleMap hY hZ g hg s hgd
          (flat_pullback_dimension_over_field K hY hZ g hg s hgd) k)
        (Finsupp.single V c) =
        c • flatPullbackBasisCycle hY hZ g hg s hgd k V.1 V.2.1 V.2.2
          ((flat_pullback_dimension_over_field K hY hZ g hg s hgd) k V.1 V.2.1 V.2.2) := by
    intro V c
    rw [flatPullbackCycleMap_apply, Finsupp.linearCombination_single]
  induction δ using Finsupp.induction_linear with
  | zero =>
      simp only [map_zero]
      exact hcast_zero (show k + ((s + r : ℕ) : ℤ) = (k + (s : ℤ)) + (r : ℤ) by omega)
  | add x y hx hy =>
      rw [map_add, map_add, map_add,
        hcast_add (show k + ((s + r : ℕ) : ℤ) = (k + (s : ℤ)) + (r : ℤ) by omega), hx, hy]
  | single V c =>
      rw [hsingleFG, hsingleG, map_smul,
        hcast_smul (show k + ((s + r : ℕ) : ℤ) = (k + (s : ℤ)) + (r : ℤ) by omega) c
          (flatPullbackBasisCycle hX hZ fg hfg (s + r) hfgd k V.1 V.2.1 V.2.2
            ((flat_pullback_dimension_over_field K hX hZ fg hfg (s + r) hfgd) k V.1 V.2.1 V.2.2)),
        hbasis_eq]

end HodgeAtoms.Stack
