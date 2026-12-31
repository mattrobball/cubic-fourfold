module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.SmoothConnectedClosedSubvariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import Hironaka.Scheme.BlowUp.Glue.Global
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowup_picard_restriction_from_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowup_picard_exceptional_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_regular.smooth_zero_locus_regular_section.regular_stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.regular_is_normal.regular_local_ring_normal_domain.regular_local_ring_is_ufd
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic


@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

/-- On the blowup of a smooth connected projective complex variety along a smooth connected
closed subvariety of codimension at least two, every line bundle is isomorphic to a pullback
from the original variety tensored with an integral power of the exceptional divisor line bundle. -/
@[blueprint "blowup_picard_generated"]
theorem blowupPicardGenerated
    (Y : SmoothProjectiveComplexVariety) (n r : ℕ)
    [SmoothOfRelativeDimension n Y.structureMap]
    (I : Y.scheme.IdealSheafData)
    (_hZ : SmoothConnectedClosedSubvariety Y.structureMap I.subschemeι
      (I.subschemeι ≫ Y.structureMap))
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.structureMap)]
    (_hr : 2 ≤ r) (_hrn : r ≤ n)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf I.blowUp) :
    ∃ (M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme) (a : ℤ),
      TauCeti.AlgebraicGeometry.LineBundleClass.mk L =
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback I.blowUpπ
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk M)) *
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk
          («ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
            I.exceptionalDivisor
            ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible I.exceptionalDivisor).mpr
              (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I)))) ^ a := by
  let U := I.blowUpπ ⁻¹ᵁ I.support.compl
  haveI : AlgebraicGeometry.IsIntegral Y.scheme := Y.isIntegral
  haveI : IsProjective Y.structureMap := Y.projective
  haveI : AlgebraicGeometry.IsNoetherian Y.scheme :=
    AlgebraicGeometry.isNoetherian_of_isProjective (CategoryTheory.Over.mk Y.structureMap)
  haveI : ∀ x : Y.scheme, IsRegularLocalRing ↑(Y.scheme.presheaf.stalk x) := fun x =>
    HodgeAtoms.isRegularLocalRing_stalk_of_smooth_complex (n := n) Y.structureMap x
  haveI : ∀ x : Y.scheme, UniqueFactorizationMonoid ↑(Y.scheme.presheaf.stalk x) := fun x =>
    (HodgeAtoms.regularLocalRing_isUFD _).2
  obtain ⟨M, hM⟩ := blowupPicardRestrictionFromBase Y.scheme I L
  let B := LineBundleClass.pullback I.blowUpπ (LineBundleClass.mk M)
  let E := LineBundleClass.mk
    («ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.anticanonical_class.curve_degree_additive.effective_cartier_divisor_invertible_sheaf»
      I.exceptionalDivisor
      ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible I.exceptionalDivisor).mpr
        (Scheme.IdealSheafData.blowUp.isInvertible_comap_π I)))
  let A : LineBundleClass I.blowUp := LineBundleClass.mk L * B⁻¹
  have hA : LineBundleClass.pullback U.ι A = 1 := by
    change LineBundleClass.pullback U.ι (LineBundleClass.mk L * B⁻¹) = 1
    rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_inv]
    rw [hM]
    exact mul_inv_cancel _
  obtain ⟨a, hAeq⟩ :=
    blowupPicardExceptionalKernel Y.structureMap n r I _hZ _hr _hrn A hA
  refine ⟨M, a, ?_⟩
  change LineBundleClass.mk L = B * E ^ a
  change LineBundleClass.mk L * B⁻¹ = E ^ a at hAeq
  calc
    LineBundleClass.mk L = (LineBundleClass.mk L * B⁻¹) * B := by group
    _ = E ^ a * B := by rw [hAeq]
    _ = B * E ^ a := mul_comm _ _

end HodgeAtoms
