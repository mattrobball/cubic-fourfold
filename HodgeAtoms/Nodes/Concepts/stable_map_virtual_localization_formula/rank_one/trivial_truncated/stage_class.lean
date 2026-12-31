module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass
public import HodgeAtoms.Nodes.def.chow.trivial_action_mixed_stage_projection
public import HodgeAtoms.Nodes.def.chow.trivial_equivariant_chow_lift_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas

/-!
# The lifted virtual class of a stack with trivial action, stage by stage
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

/-- On a stack with trivial torus action, the lift of the virtual class of an obstruction theory is
the class of any compatible family of theories on the mixed stages whose stage theories are the
pullbacks of the given theory along the projections to the stack. -/
theorem trivialEquivariantChowLift_virtualClass_heq {k : Type} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tor(k, r)) F F
      (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) F.val) (𝟙 _) desc)
    {base : StackOver (Spec (CommRingCat.of k))} (hB : SmoothAlgebraicStackOfDimension base 0)
    (q : StackOver.Hom (OnBase F) base)
    (E : RelativePerfectObstructionTheory q.left hF.1 hB.1) {r₁ r₀ : ℕ}
    (H : BehrendFantechiConeWitness hF hB q E r₁ r₀)
    {v : ℤ} (hv : v = 0 + (r₀ : ℤ) - r₁)
    {D : EdidinGrahamRelativeMixedSpaces (stackActionQuotientForget Tor(k, r) F
      (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) F.val))}
    (A : EdidinGrahamCompatibleObstructionTheories D
      ((trivialEquivariantDMStack F hF r).comparisons v) 0 r₁ r₀)
    (HA : EdidinGrahamVirtualConeHypotheses A)
    (g : ∀ a : EdidinGrahamStablePair (K := k) r v (OnBase F).chowDimension,
      StackOver.Hom (a.mixed D.baseAction) base)
    (cell : ∀ a, ((trivialActionMixedProjection r F hdesc a).left ≫ q.left :
      (a.mixed (stackActionQuotientForget Tor(k, r) F
        (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) F.val))).X.toSchPseudofunctor ⟶
          base.X.toSchPseudofunctor) ≅ (A.diagram.stage a).left ≫ (g a).left)
    (square : ∀ a, IsObstructionBaseChangeSquare q (A.diagram.stage a)
      (trivialActionMixedProjection r F hdesc a) (g a) (cell a))
    (flat : ∀ a, IsRepresentableWith (HoldsViaSome @Flat) (g a).left)
    (pull : ∀ a, E.Pullback (A.stage a) (trivialActionMixedProjection r F hdesc a).left (g a).left
      (cell a)) :
    HEq (trivialEquivariantChowLift r F hF hdesc _ (behrendFantechiVirtualClass hF hB q E H))
      (tequivariantVirtualFundamentalClass hv A HA) := by
  classical
  subst v
  let v : ℤ := 0 + (r₀ : ℤ) - r₁
  let Z := trivialEquivariantDMStack F hF r
  let Q := stackActionQuotientForget Tor(k, r) F
    (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) F.val)
  have he : EquivariantChowGroup Z v = edidinGrahamEquivariantChowGroup (Z.comparisons v) := by
    by_cases hp : Nonempty (GeometricPoint Z.toStackOver.X)
    · exact equivariantChowGroup_eq_of_nonempty Z v hp
    apply Submodule.ext
    intro x
    have hx : x = 0 := by
      funext a
      have hn : ¬ Nonempty (GeometricPoint (a.mixed Q).X) :=
        fun ⟨pt⟩ => hp ⟨pt.K, pt.point ≫ (trivialActionMixedProjection r F hdesc a).left⟩
      have := stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hn
      have hzero := rationalChowGroup_subsingleton_of_isEmpty (a.mixed Q).X (v + a.pair.dimension - r)
      exact @Subsingleton.elim _ hzero _ _
    rw [hx]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  have ext : ∀ {M : Type 1} [AddCommGroup M] [Module ℚ M] {P R : Submodule ℚ M},
      P = R → ∀ (x : P) (y : R), x.val = y.val → HEq x y := by
    intro M _ _ P R h x y e
    subst R
    exact heq_of_eq (Subtype.ext e)
  apply ext he
  funext a
  rw [trivialEquivariantChowLift_evaluation, tequivariantVirtualFundamentalClass_val]
  have proj := trivialActionMixedStageProjection r F hF hdesc a
  by_cases hr : r ≤ a.pair.dimension
  · obtain ⟨sq, hap, hf, hs, hc⟩ := square a
    have bf := behrendFantechiVirtualClass_flatBaseChange hF ((Z.comparisons v).mixedDM a)
      hB (A.stageBase a) q (A.diagram.stage a) (trivialActionMixedProjection r F hdesc a)
      (g a) (cell a) sq hap hf hs hc (flat a) proj.2.1 proj.2.2.1 (by omega) E (A.stage a)
      ⟨(pull a).comparison, (pull a).commutes⟩ H (HA.stage a)
    rw [← bf]
    simp only [trivialMixedStageChowPullback, dite_eq_left hr, LinearMap.comp_apply]
    apply eq_of_heq
    exact (rationalChowReindex_heq _ _).trans
      (((rationalChowReindex_heq _ _).trans (rationalChowReindex_heq _ _)).symm)
  · have hn : ¬ Nonempty (GeometricPoint (a.mixed Q).X) :=
      fun ⟨pt⟩ => (proj.2.2.2 (by omega)).false pt
    have := stackPoints_isEmpty_of_not_nonempty_geometricPoint _ hn
    have hzero := rationalChowGroup_subsingleton_of_isEmpty (a.mixed Q).X (v + a.pair.dimension - r)
    exact @Subsingleton.elim _ hzero _ _

end HodgeAtoms
