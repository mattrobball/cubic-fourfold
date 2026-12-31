module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_pure_relative_dimension
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback.api.rational_chow_flat_pullback_def
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.segre_zero_generator_pullback_cycle
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback to a projective bundle sends the class of an integral closed substack `W` to the
class of an integral closed substack whose objects are exactly those lying over `W`. -/
theorem projectiveBundle_flatPullback_generator {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    {ρ : ℕ} (hρ : 1 ≤ ρ) (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ) :
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY.1 F ρ hF
    let P := stackProjectiveBundleStack Y hY.1 F_et hF_et
    let p := stackProjectiveBundleProj Y hY.1 F_et hF_et
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hY.1 F_et hF_et,
        HodgeAtoms.stackProjectiveBundle_isSeparated hY.1 hY.2.1 F_et hF_et,
        stackProjectiveBundle_isFiniteType hY.1 hY.2.2 F_et hF_et⟩
    let hpFlat : IsFlatMorphismDMStacks p.left :=
      stackProjectiveBundle_isFlat hY.1 F_et hF_et
    let hpDim : IsPureRelativeDimensionDMStacks p.left (ρ - 1) :=
      stackProjectiveBundle_isPureRelativeDimension hY.1 F_et hρ hF_et
    ∀ (m : ℤ)
      (W : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat m : ℕ∞) ∧ 0 ≤ m}),
      ∃ Z : {Z : IntegralClosedSubstack P //
          Z.dimension =
            WithBot.some (Int.toNat (m + ((ρ - 1 : ℕ) : ℤ)) : ℕ∞) ∧
            0 ≤ m + ((ρ - 1 : ℕ) : ℤ)},
        (∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P.X.toSchPseudofunctor.obj S),
          Z.1.W.objects.prop S x ↔ W.1.W.objects.prop S ((p.left.app S).toFunctor.obj x)) ∧
        rationalChowFlatPullback hP hY p hpFlat (ρ - 1) hpDim m
            ((rationalChowQuotientComparison Y hY m).exists.choose
              (Submodule.Quotient.mk (Finsupp.single W 1))) =
          (rationalChowQuotientComparison P hP (m + ((ρ - 1 : ℕ) : ℤ))).exists.choose
            (Submodule.Quotient.mk (Finsupp.single Z 1)) := by
  intro F_et hF_et P p hP hpFlat hpDim m W
  obtain ⟨Z, hZ, hmr, -, -, hpull, huniq⟩ := segreZero_generator_pullback_cycle Y hY hρ F hF m W
  obtain ⟨Z₁, hprop, hcomp, -, -⟩ := projectiveBundleGeometryB_inverseImage Y hY hρ F hF W.1
  have hZ₁ : Z₁ = Z := huniq Z₁ (flat_pullback_dimension_over_field K hP hY p hpFlat (ρ - 1) hpDim m
    W.1 W.2.1 W.2.2 Z₁ hcomp) hcomp
  subst hZ₁
  refine ⟨⟨Z₁, hZ, hmr⟩, fun S x => ?_, ?_⟩
  · exact (iff_of_eq (congrFun (congrFun hprop S) x)).trans
      (inverseImage_prop_iff p.left W.1.W.objects S x)
  · have h1 : FlatPullback K hP hY p hpFlat (ρ - 1) hpDim m
        (Submodule.Quotient.mk (Finsupp.single W 1)) =
        Submodule.Quotient.mk (Finsupp.single ⟨Z₁, hZ, hmr⟩ 1) := by
      rw [FlatPullback_mkQ]
      exact (Submodule.mapQ_apply _ _ _ _).trans (congrArg Submodule.Quotient.mk hpull)
    rw [rationalChowFlatPullback_def]
    exact congrArg (rationalChowQuotientComparison P hP (m + ((ρ - 1 : ℕ) : ℤ))).exists.choose
      ((congrArg (FlatPullback K hP hY p hpFlat (ρ - 1) hpDim m)
        (LinearEquiv.symm_apply_apply (rationalChowQuotientComparison Y hY m).exists.choose
          (Submodule.Quotient.mk (Finsupp.single W 1)))).trans h1)

end HodgeAtoms.Stack
