module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.invariant_functions
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Hironaka.Scheme.Modules.IdealSheaf
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.balanced_canonical_descent.invariant_range_eq_of_affine_good_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.balanced_canonical_descent.canonical_contraction_of_range_generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal

/-!
# Conditional descent of an invariantly generated ideal to an affine good quotient

On a locally Noetherian target, an ideal generated on affine preimages by its
invariant sections descends uniquely to a coherent ideal on the quotient whose
pullback is the original ideal. The contraction is the canonical kernel contraction.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- Conditional descent: assuming invariant generation, there is a unique coherent
ideal `J` on a locally Noetherian affine good quotient `Q` with the stated chart
description and with pullback `I`. -/
@[blueprint "canonical_descent_of_invariant_generation"]
theorem canonicalDescent_of_invariantGeneration
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {W Q : Scheme.{u}} [IsLocallyNoetherian Q] (w : W ⟶ S) (q : Q ⟶ S)
    (act : ModObj G (Over.mk w)) (pi : Over.mk w ⟶ Over.mk q)
    (invariant : letI := act; γ[G, Over.mk w] ≫ pi = snd G (Over.mk w) ≫ pi)
    (hgood : affineGoodQuotient G (Over.mk w) (Over.mk q) act pi invariant)
    [IsAffineHom pi.left]
    (I : W.IdealSheafData)
    (hgen : ∀ U : Q.affineOpens,
      I.ideal ⟨pi.left ⁻¹ᵁ U.1, U.2.preimage pi.left⟩ =
        Ideal.span {s | s ∈ I.ideal ⟨pi.left ⁻¹ᵁ U.1, U.2.preimage pi.left⟩ ∧
          s ∈ Set.range
            ((invariantFunctions w q act pi invariant).2.2.1.hom.app (op U.1))}) :
    ∃! J : Q.IdealSheafData,
      (∀ U : Q.affineOpens,
        J.ideal U = Ideal.span {g : Γ(Q, U.1) |
          pi.left.app U.1 g ∈ {s | s ∈ I.ideal ⟨pi.left ⁻¹ᵁ U.1, U.2.preimage pi.left⟩ ∧
            s ∈ Set.range
              ((invariantFunctions w q act pi invariant).2.2.1.hom.app (op U.1))}}) ∧
      (∀ U : Q.affineOpens,
        (fun g : Γ(Q, U.1) => pi.left.app U.1 g) '' (J.ideal U : Set Γ(Q, U.1)) =
          {s | s ∈ I.ideal ⟨pi.left ⁻¹ᵁ U.1, U.2.preimage pi.left⟩ ∧
            s ∈ Set.range
              ((invariantFunctions w q act pi invariant).2.2.1.hom.app (op U.1))}) ∧
      SheafOfModules.IsCoherent J.toModules ∧
      J.comap pi.left = I := by
  have hrange := invariantRange_eq_of_affineGoodQuotient w q act pi invariant hgood
  set S : ∀ U : Q.affineOpens, Set Γ(W, pi.left ⁻¹ᵁ U.1) := fun U =>
    {s | s ∈ I.ideal ⟨pi.left ⁻¹ᵁ U.1, U.2.preimage pi.left⟩ ∧
      s ∈ Set.range
        ((invariantFunctions w q act pi invariant).2.2.1.hom.app (op U.1))} with hSdef
  have hS : ∀ U : Q.affineOpens,
      S U = (I.ideal ⟨pi.left ⁻¹ᵁ U.1, U.2.preimage pi.left⟩ :
          Set Γ(W, pi.left ⁻¹ᵁ U.1)) ∩
        Set.range (pi.left.app U.1) := by
    intro U
    simp only [hSdef]
    rw [hrange U.1]
    ext s
    constructor
    · intro h
      exact ⟨h.1, h.2⟩
    · intro h
      exact ⟨h.1, h.2⟩
  have hspan : ∀ U : Q.affineOpens,
      I.ideal ⟨pi.left ⁻¹ᵁ U.1, U.2.preimage pi.left⟩ = Ideal.span (S U) := hgen
  obtain ⟨hJspan, hJimg, hcomap⟩ :=
    canonicalContraction_of_rangeGenerators pi.left I S hS hspan
  refine ⟨(I.subschemeι ≫ pi.left).ker,
    ⟨hJspan, hJimg, (finite_type_ideal _).1, hcomap⟩, ?_⟩
  intro J' hJ'
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top (fun U : Q.affineOpens => U)
  · exact iSup_affineOpens_eq_top Q
  · intro U
    rw [hJ'.1 U]
    exact (hJspan U).symm

end HodgeAtoms
