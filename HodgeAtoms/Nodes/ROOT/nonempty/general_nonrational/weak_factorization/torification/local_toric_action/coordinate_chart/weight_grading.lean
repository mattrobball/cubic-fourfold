module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.RingTheory.GradedAlgebra.Basic
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.quotient_coaction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.cartesian_neighborhood.good_quotient_grading

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- The functions on an affine scheme with an action of the multiplicative group and an affine
good quotient are graded by weight, and the functions of weight zero are those of the quotient. -/
theorem exists_weight_grading (K : Type u) [Field K]
    (V Q : Over (Spec (CommRingCat.of K))) [IsAffine V.left] [IsAffine Q.left]
    [ModObj (multiplicativeGroupScheme K).X V] (q : V ⟶ Q)
    (hinv : (γ[(multiplicativeGroupScheme K).X, V]).left ≫ q.left =
      (snd (multiplicativeGroupScheme K).X V).left ≫ q.left)
    (hgood : affineGoodQuotient (multiplicativeGroupScheme K).X V Q inferInstance q
      (by ext; exact hinv))
    [Algebra Γ(Q.left, ⊤) Γ(V.left, ⊤)]
    (hq : ∀ r, algebraMap Γ(Q.left, ⊤) Γ(V.left, ⊤) r = q.left.appTop r) :
    ∃ (𝒜 : ℤ → Submodule Γ(Q.left, ⊤) Γ(V.left, ⊤)) (_ : GradedRing 𝒜),
      (∀ a, a ∈ 𝒜 0 ↔ ∃ r, q.left.appTop r = a) ∧
      ∀ d a, a ∈ 𝒜 d ↔ IsWeightFunction K V d a := by
  let : Algebra K Γ(V.left, ⊤) := (Spec.preimage (V.left.isoSpec.inv ≫ V.hom)).hom.toAlgebra
  have halg : Spec.map (CommRingCat.ofHom (algebraMap K Γ(V.left, ⊤))) =
      V.left.isoSpec.inv ≫ V.hom := Spec.map_preimage _
  obtain ⟨𝒜, hgr, h0, h𝒜⟩ := exists_gradedRing_of_affineGoodQuotient K V Q q hinv hgood halg hq
  refine ⟨𝒜, hgr, fun a => (h0 a).trans (by simp only [hq]), fun d a => ?_⟩
  rw [h𝒜, isWeightFunction_iff]
  constructor
  · intro h C _ _ t v c hc
    obtain ⟨x, hx⟩ := exists_algHom_of_point V halg v
    rw [h C t v x hx]
    congr 2
    apply (Scheme.ΓSpecIso (CommRingCat.of C)).symm.commRingCatIsoToRingEquiv.injective
    exact (hx a).symm.trans hc
  · intro h C _ _ t v x hx
    exact h C t v (x a) (hx a)

end HodgeAtoms
