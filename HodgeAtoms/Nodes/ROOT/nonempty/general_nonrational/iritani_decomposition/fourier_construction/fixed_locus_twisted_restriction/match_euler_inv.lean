module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.match_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_nilpotent
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.pullback_chernClass_isNilpotent
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.match_euler_nil
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_surj.main
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

universe u
variable {k : Type u} [Field k] {r : ℕ}
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators r)
local notation "Cap" X:max => Module.End Λ (LocalizedEquivariantChow X)
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- On a pair of trivial-action stacks the inverse Euler caps belong to
the same algebra as the matched ordinary Chern caps. Both Euler factors
have the same leading scalar, so the pair is invertible inside that algebra. -/
theorem bigJFixed_match_euler_inv
    (F G : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (OnBase F)) (hG : IsSeparatedDMFiniteType (OnBase G))
    {a : _} (ha : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) a)
    {b : _} (hb : IsTorsorQuotientCoconeEvaluation (𝟙 T) G G
      (trivialCoherentAction (yonedaGrp.obj T) G.val) (𝟙 _) b)
    (B : StackFiniteLocallyFreeModule (OnBase F).X)
    (C : StackFiniteLocallyFreeModule (OnBase G).X)
    (d : ℕ) (χ : ULift.{u} (Fin r) →₀ ℤ) (hχ : χ ≠ 0)
    (hB : ∀ x, ∀ t : x.base, (B.pullback x).rank t = d)
    (hC : ∀ x, ∀ t : x.base, (C.pullback x).rank t = d) :
    let X := trivialEquivariantDMStack F hF r
    let Y := trivialEquivariantDMStack G hG r
    let V := stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T F a ha).left B
    let W := stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T G b hb).left C
    ∀ A : Subalgebra Λ (Cap X × Cap Y),
      (∀ j ≤ d, (localizedEquivariantChernCap X V j, localizedEquivariantChernCap Y W j) ∈ A) →
      ∃ (x : (Cap X)ˣ) (y : (Cap Y)ˣ),
        ↑x = localizedEquivariantChowCap X (characterWeightEulerFactor X V d χ) ∧
        ↑y = localizedEquivariantChowCap Y (characterWeightEulerFactor Y W d χ) ∧
        (↑x⁻¹, ↑y⁻¹) ∈ A := by
  have hsurj : ∀ (Y : StackOver (Spec (CommRingCat.of k)))
      (hY : IsSeparatedDMFiniteType Y) (n : ℕ), projProductHyperplanePullbackSurj k Y hY n :=
    fun Y hY n => projProductHyperplanePullbackSurj_holds Y hY n
  dsimp only
  exact bigJFixed_match_euler_of_nilpotent (trivialEquivariantDMStack F hF r)
    (trivialEquivariantDMStack G hG r) _ _ d χ hχ
    (stackFiniteLocallyFree_pullback_rank (trivialActionQuotientProjection T F a ha).left B d hB)
    (stackFiniteLocallyFree_pullback_rank (trivialActionQuotientProjection T G b hb).left C d hC)
    (fun j hj => pullback_chernClass_isNilpotent F hF ha B d hB j hj hsurj)
    (fun j hj => pullback_chernClass_isNilpotent G hG hb C d hC j hj hsurj)

end HodgeAtoms
