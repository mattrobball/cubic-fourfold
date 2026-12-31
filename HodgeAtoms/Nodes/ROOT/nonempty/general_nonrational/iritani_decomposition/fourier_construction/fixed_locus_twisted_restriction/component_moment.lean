module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_cap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moment_span.api
public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

/-- Evaluate a single moving component on its coarse space, with all the
earlier marks absorbed into the class and the product of insertions. -/
theorem bigJFixed_component_moment
    (X : AffineEquivariantDMStack ℂ 1) {L : StackOver S}
    (forget : StackOver.Hom L X.toStackOver) (c : ConnectedComponents (StackPoints L.X))
    (I : FixedComponentLocalizationInclusion X forget c) :
    let F := trivialEquivariantDMStack I.stack I.isDM 1
    ∀ M : StackFiniteLocallyFreeModule (stackActionQuotient T F.stack F.action).X,
    (∀ x, ∀ t : x.base, (M.pullback x).rank t = 1) →
    ¬ IsNilpotent (localizedEquivariantChernCap F M 1) →
    ∀ (proper : dmFiniteTypeProperStacks.IsProperStack F.toStackOver)
      {U : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom F.toStackOver (StackOver.ofAlgSpace U))
      (hc : coarseModuliSpaceDMStack F.toStackOver I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left)
      (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
      (χ₀ : ULift.{0} (Fin 1) →₀ ℤ),
      coeff (algebraMap _ (Localization (equivariantChowDenominators.{0} 1))
        (equivariantChowCharacterGenerator (r := 1) χ₀)) = LaurentPolynomial.T 1 →
      ∀ (x : LocalizedEquivariantChow F)
        (p : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj U) ℂ)),
      (fun j : ℕ => bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj U)
        (localizedTrivialActionBettiCycleClass 1 I.stack I.isDM proper π hc coeff
          (((localizedEquivariantChernCap F M 1) ^ j) x)) p *
            LaurentPolynomial.T (-(j : ℤ)-1)) ∈ bigJFixed_moment_span Laur := by
  intro F M hM hn proper U π hc coeff χ₀ hχ₀ x p
  obtain ⟨V,χ,hχ,hV,hN,hcap⟩ := bigJFixed_moving_cap X forget c I M hM hn
  obtain ⟨P,hP⟩ := bigJFixed_component_linear _ p
  let cl := localizedTrivialActionBettiCycleClass 1 I.stack I.isDM proper π hc coeff
  simp only [← hP]
  erw [hcap]
  refine bigJFixed_cap_moment F V χ hχ hV hN coeff χ₀ hχ₀ (P.toAddMonoidHom.comp cl) ?_ x
  intro a z
  change P (cl (a • z)) = coeff a * P (cl z)
  rw [show cl (a • z) = coeff a • cl z from
    localizedTrivialActionBettiCycleClass_smul 1 I.stack I.isDM proper π hc coeff a z,
    map_smul, smul_eq_mul]

end HodgeAtoms
