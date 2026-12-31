module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_test_pullback_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_line_compat_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_line_compat_data

/-!
Pointwise identification of the pulled-back tautological line of a stack projective bundle with
the tautological line of the pulled-back bundle, compatible with the transition isomorphisms.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "pbF" => FiniteLocallyFreeSheaf.pullback
local notation "cgm" => Pseudofunctor.CoGrothendieck.map
local notation "TM" => projectiveBundleTestModule

/-- Given the base-change morphism `gpl` of stack projective bundles, commuting with the
projections and carrying sections to sections through the comparison isomorphisms, the pullback
along `gpl` of the tautological line is pointwise isomorphic to the tautological line of the
pulled-back bundle, compatibly with the transition isomorphisms. -/
theorem projectiveBundlePullback_lineIso_compatible
    {S : Scheme.{u}} (Y Y' : StackOver S)
    (hY : IsDeligneMumford Y.X) (hY' : IsDeligneMumford Y'.X)
    (gl : StackInGroupoids.Hom Y'.X Y.X) (F : StackFiniteLocallyFreeModule Y.X)
    (F_et : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor)) {ρ : ℕ}
    (hF_et : EtaleModuleHasRank F_et ρ)
    (G_et : SheafOfModules.{u + 1} (structureSheaf Y'.X.toSchPseudofunctor))
    (hG_et : EtaleModuleHasRank G_et ρ)
    (gpl : StackInGroupoids.Hom (stackProjectiveBundleStack Y' hY' G_et hG_et).X
      (stackProjectiveBundleStack Y hY F_et hF_et).X)
    (φF : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      TM hY F_et hF_et (projectiveBundlePoint x) ≅ F.pullback x)
    (ψG : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      TM hY' G_et hG_et (projectiveBundlePoint y) ≅
        (stackFiniteLocallyFree_pullback gl F).pullback y)
    (hφF : ∀ {x' x : Y.X.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
      stackProjNativeComparison Y.X hY F_et hF_et a ≪≫ φF x' =
        (pbF a.base).mapIso (φF x) ≪≫ stackFiniteLocallyFree_trans F a)
    (hψG : ∀ {y' y : Y'.X.toSchPseudofunctor.CoGrothendieck} (a : y' ⟶ y),
      stackProjNativeComparison Y'.X hY' G_et hG_et a ≪≫ ψG y' =
        (pbF a.base).mapIso (ψG y) ≪≫
          stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback gl F) a)
    (hfun : cgm gpl ⋙ cgm (stackProjectiveBundleProj Y hY F_et hF_et).left =
      cgm (stackProjectiveBundleProj Y' hY' G_et hG_et).left ⋙ cgm gl)
    (hsec : ∀ b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck,
      HEq (stackProjTestSection Y hY F_et hF_et ((cgm gpl).obj b)).1
        ((stackProjTestSection Y' hY' G_et hG_et b).1 ≫
          (projectiveBundleTestPullbackPoint gl hY' hY G_et F_et hG_et hF_et (stackProjTestPoint Y' hY' G_et hG_et b)
            (ψG (stackProjTestPoint Y' hY' G_et hG_et b) ≪≫ (φF ((cgm gl).obj (stackProjTestPoint Y' hY' G_et hG_et b))).symm)).val.hom)) :
    ∃ φiso : ∀ b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck,
        tautologicalLineObj Y hY F_et hF_et ((cgm gpl).obj b) ≅
          tautologicalLineObj Y' hY' G_et hG_et b,
      ∀ {b' b : (stackProjectiveBundleStack Y' hY' G_et hG_et).X.toSchPseudofunctor.CoGrothendieck} (f : b' ⟶ b),
        (pbF f.base).mapIso (φiso b) ≪≫ tautologicalLineTrans Y' hY' G_et hG_et f =
          tautologicalLineTrans Y hY F_et hF_et ((cgm gpl).map f) ≪≫ φiso b' := by
  have hfib := projectiveBundleLine_fib Y Y' hY hY' gl F_et hF_et G_et hG_et gpl hfun
  obtain ⟨θ, hs, hsq⟩ := projectiveBundleLine_thetaData Y Y' hY hY' gl F F_et hF_et G_et hG_et gpl
    φF ψG hfib (fun b => by rw [hfib b]) hφF hψG hfun hsec
  exact ⟨fun b => projectiveBundleLineIdIso (θ b) _ _ (hs b),
    fun {b' b} f => projectiveBundleLineIdIso_transCompat Y Y' hY hY' F_et hF_et G_et hG_et gpl
      θ hs hsq f⟩

end HodgeAtoms.Stack
