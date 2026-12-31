module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.RelativeDimensionConstancy
public import Hironaka.Scheme.BlowUpSequence.SmoothCenter
public import Hironaka.Resolution.Algebraic.Hir64.SingleCenterTools
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Bound

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- A smooth integral projective complex variety `X` and its blowup along a smooth integral
closed subvariety of codimension `r ≥ 2` both carry an ample invertible sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_components_ample"]
theorem kirwanFixedComponentsAmple
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    (∃ A : InvertibleSheaf X.left, IsAmple X.left A) ∧
      ∃ A : InvertibleSheaf I.blowUp, IsAmple I.blowUp A := by
  have key : ∀ V : SmoothProjectiveComplexVariety,
      ∃ A : InvertibleSheaf V.scheme, IsAmple V.scheme A := by
    intro V
    let _ : V.scheme.Over S := ⟨V.structureMap⟩
    let _ : IsGrothendieckProjective (V.scheme ↘ S) :=
      Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective V
    exact projectiveHasAmpleInvertibleSheaf ℂ V.scheme
  refine ⟨key { scheme := X.left, structureMap := X.hom }, ?_⟩
  obtain ⟨n, hn⟩ := Hironaka.Resolution.exists_smoothOfRelativeDimension_of_irreducibleSpace X.hom
  have hSmooth : SmoothOfRelativeDimension n (I.blowUpπ ≫ X.hom) :=
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.hom n I
  have integralBlowup : AlgebraicGeometry.IsIntegral I.blowUp := by
    have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    have properCenter : I.support ≠ ⊤ := by
      intro h
      have : IsIso I.subschemeι := (Scheme.isIso_subschemeι_iff_eq_bot I).2
        (Scheme.IdealSheafData.support_eq_top_iff.1 h)
      let z : I.subscheme := Classical.choice (inferInstance : Nonempty I.subscheme)
      obtain ⟨m, hm, hmr⟩ := hcodim z
      have hz : Order.coheight (I.subschemeι z) = Order.coheight z :=
        I.subschemeι.homeomorph.isOpenEmbedding.coheight_eq I.subschemeι
      have heq : m + r = m := by exact_mod_cast hmr.trans (hz.trans hm.symm)
      omega
    exact Hironaka.Resolution.isIntegral_last_of_forall_support_ne_top
      (Scheme.BlowUpSequence.cons X.left I (Scheme.BlowUpSequence.nil I.blowUp))
      (fun i => by
        have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.eq_zero i
        subst i
        exact properCenter)
  exact key
    { scheme := I.blowUp
      isIntegral := integralBlowup
      structureMap := I.blowUpπ ≫ X.hom
      smooth := SmoothOfRelativeDimension.smooth n _
      projective := (blowup_projectivity (X := X) I).2 }

end HodgeAtoms
