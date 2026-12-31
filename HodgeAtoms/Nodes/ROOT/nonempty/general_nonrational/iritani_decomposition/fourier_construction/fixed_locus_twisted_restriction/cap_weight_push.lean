module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_common_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_product_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trivial_push
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.factor_commute
public section
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Classical
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Lloc" => Localization (equivariantChowDenominators.{0} 1)
local notation "Laur" => LaurentPolynomial ℂ

/-- The ordered product of moving Euler caps commutes with proper pushforward
when the quotient projections form a square and the bundles are pulled back. -/
theorem bigJFixed_cap_weight_push
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (Base(F)))
    (G : FppfSliceStack SpecC) (hg : IsSeparatedDMFiniteType (Base(G)))
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) G G
      (trivialCoherentAction (yonedaGrp.obj T) G.val) (𝟙 _) d)
    {dF : _} (hdF : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) dF) :
    let X := trivialEquivariantDMStack G hg 1
    let Z := trivialEquivariantDMStack F hF 1
    let q := (trivialActionQuotientProjection T G d hd).left
    let π := (trivialActionQuotientProjection T F dF hdF).left
    ∀ (f : X.action.action ⟶ Z.action.action) (g : StackOver.Hom (Base(G)) (Base(F))),
    @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp g.left)
      ((equivariantQuotientMap X Z f).vcomp π) →
    ∀ (hf : IsProperMorphismDMStacks X.isDM Z.isDM
        (coherentActionUnderlyingMap T X.stack X.action Z.stack Z.action f))

    (L : List (Fin 1 →₀ ℤ))
    (B : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (Base(F)).X)
    (ρ : (Fin 1 →₀ ℤ) → ℕ) (_hr : ∀ i x, ∀ t : x.base, ((B i).pullback x).rank t = ρ i)
    (y : LocalizedEquivariantChow X),
    let χ := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let push := localizedEquivariantChowPushforward X Z f hf
    let D := fun i => stackFiniteLocallyFree_pullback g.left (B i)
    push ((L.map fun i => localizedEquivariantChowCap X (characterWeightEulerFactor X
      (stackFiniteLocallyFree_pullback q (D i)) (ρ i) (χ i))).prod y) =
      (L.map fun i => localizedEquivariantChowCap Z (characterWeightEulerFactor Z
        (stackFiniteLocallyFree_pullback π (B i)) (ρ i) (χ i))).prod (push y) := by
  intro X Z q π f g cell hf L B ρ hr y χ push D
  let W := fun i : {i // i ∈ L} => B i.val
  let r := fun i : {i // i ∈ L} => ρ i.val
  have h : (L.map fun i => localizedEquivariantChowCap X (characterWeightEulerFactor X
      (stackFiniteLocallyFree_pullback q (D i)) (ρ i) (χ i))).prod =
      localizedEquivariantChernCap X (stackFiniteLocallyFree_pullback
        (equivariantQuotientMap X Z f) (movingWeightBundle Z π L W)) (L.attach.map r).sum := by
    rw [bigJFixed_pulled_weight_product X Z f π L W r (fun i => hr i.val),
      ← localizedEquivariantChowCap_prod_list, ← List.prod_eq_foldr, List.map_map]
    conv_lhs => rw [← List.attach_map_subtype_val L, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    exact congrArg (localizedEquivariantChowCap X)
      (characterWeightEulerFactor_eq_of_carrierIso X _ _ rfl
        (stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso q g.left _ cell (W i)) _)
  rw [h]
  unfold push
  rw [← localizedEquivariantChernCap_pushforward,
    localizedEquivariantChernCap_movingWeightBundle Z π L W r (fun i => hr i.val),
    ← localizedEquivariantChowCap_prod_list, ← List.prod_eq_foldr, List.map_map]
  conv_rhs => rw [← List.attach_map_subtype_val L, List.map_map]
  rfl

end HodgeAtoms
