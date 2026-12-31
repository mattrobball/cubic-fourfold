module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transferred_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projective_tests
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projective_tests
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mapped_cover
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mapped_cover
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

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

set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action

open Opposite
local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
theorem bigJFixed_geometry_of_maps
    (ρ : T ⟶ T) (X₀ : AffineEquivariantDMStack ℂ 1)
    (F : FppfSliceStack S) (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) desc)
    (X : AffineEquivariantDMStack ℂ 1) (inc : (trivialEquivariantDMStack F hF 1).action.action ⟶ X.action.action)
    (hi : IsProperMorphismDMStacks hF X.isDM
      (coherentActionUnderlyingMap T F (trivialEquivariantDMStack F hF 1).action X.stack X.action inc))
    (k0 s : ℕ) (hc : X₀.toStackOver.chowDimension - (k0 : ℤ) < ((s+1 : ℕ) : ℤ))
    {U : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (StackOver.ofSlice F.val F.property.1 F.property.2) (StackOver.ofAlgSpace U))
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    {n : ℕ} (D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
      (borelApproximation Y s) (borelApproximation PUnit.{1} s))
    (dCov : ℕ) (ev : Fin n → C(complexAlgebraicSpaceRealization.obj U,Y))
    (x0 : rationalChowGroup (StackOver.ofSlice F.val F.property.1 F.property.2).X (k0 : ℤ))
    (zD : rationalChowGroup (D.M PUnit.unit).X ((k0+s : ℕ) : ℤ))
    (hm : bigJFixed_mapped_cover ρ X₀ F hF hdesc X inc hi k0 s hc π D dCov ev)
    (hcov : bigJFixed_cover_data ρ X₀ F hF hdesc X inc hi (k0 : ℤ) x0 s hc
      (D.M PUnit.unit) ((k0+s : ℕ) : ℤ) zD dCov) :
    let FF := trivialEquivariantDMStack F hF 1
    let _G := FF.toStackOver
    let a₀ := mkStandardStablePair (k := ℂ) (r := 1) (k0 : ℤ) X₀.toStackOver.chowDimension (s+1) hc
    ∀ _heq : a₀.mixed (qMap X₀) = D.M PUnit.unit,
    let A := complexAlgebraicSpaceRealization.obj U
    letI : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
    letI : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
    ∀ he : ∀ i (t : ℂˣ) (u : A), ev i (t • u) = t • ev i u,
    bigJFixed_projective_tests hF π D k0 dCov x0 zD ev he := by
  intro FF G a₀ heq A he
  let t := k0+s
  obtain ⟨a, hs, hr, g, q, hq, z, hdim, hbase, hgf, hgl, hpos, hg, hsq, hcell, hz, hcycle⟩ := hcov
  unfold bigJFixed_mapped_cover at hm
  have hmaps := hm heq a hs hr g q hq hdim hbase hgf hgl hpos hg hsq hcell
  obtain ⟨gP, pF, hPfin, hPflat, hPrank, hPcomp, tests⟩ := hmaps
  let aF : EdidinGrahamStablePair (K := ℂ) 1 (k0 : ℤ) G.chowDimension :=
    ⟨a.codim, hs, a.pair, a.classifying, a.classifies⟩
  let H := equivariantChow_mixedFunctoriality a.pair a.classifying a.classifies
    F X.stack FF.action X.action hF X.isDM inc
  let MF := aF.mixed (qMap FF)
  let ρF := trivialActionMixedProjection 1 F hdesc aF
  let bF := StackOver.twoFibreProductSnd (qMap FF) aF.classifying
  let f := stackActionMixedQuotientMapAlong T F FF.action a.classifying X.stack X.action inc
  let fP : MF.toOver ⟶ Rep(D.P).toOver :=
    ((f ≫ q) ≫ eqToHom (congrArg StackOver.toOver heq)) ≫ D.ev PUnit.unit
  have hproj := trivialActionMixedStageProjection 1 F hF hdesc aF
  have heD : aF.pair.dimension - 1 = s := by change a.pair.dimension - 1 = s; omega
  have dρ : IsPureRelativeDimensionDMStacks ρF.left s := heD ▸ hproj.2.2.1
  let k := (k0 : ℤ) + (a.pair.dimension : ℤ) - 1
  have hk : k = (t : ℤ) := by dsimp only [k,t]; omega
  let hW := (X₀.comparisons (k0 : ℤ)).mixedDM a₀
  have hfi := H.2.2.2.1 H.1 H.2.1 hi
  obtain ⟨hf, hpush⟩ := bigJFixed_geometry_push H.1 H.2.1 hW (D.hM PUnit.unit) D.hP
    f q heq (D.ev PUnit.unit) hfi hq (D.proper PUnit.unit) k (t : ℤ) hk dCov _
    (rationalChowReindex (Nat.cast_add k0 s).symm (rationalChowFlatPullback H.1 hF ρF hproj.2.1 s dρ k0 x0))
    (bigJFixed_flat_reindex H.1 hF ρF hproj.2.1 _ s heD hproj.2.2.1 dρ k0 k (t : ℤ)
      (by omega) (Nat.cast_add k0 s).symm x0) z zD hz hcycle
  let := D.projective
  obtain ⟨hp, hpr⟩ := bigJFixed_geometry_proper H.1 hF D.P D.hP fP hf ρF
  refine ⟨MF, H.1, hp, a.pair.quotient, gP, ρF, bF, pF, fP, hproj.2.1, dρ, hpr, hf,
    hPfin, hPflat, hPrank, hproj.1, hPcomp, hpush, ?_⟩
  intro Z _ _ _ _ _ _ u
  obtain ⟨m, aZ, l, hm, ha, hl, hv, hlp⟩ := tests Z u
  let : MulAction ℂˣ A := Action.instMulAction (Action.trivial (V := Type) ℂˣ A)
  let : ContinuousSMul ℂˣ A := trivialTorusAction_continuousSMul A
  obtain ⟨r, hrv, hrc⟩ := bigJFixed_test_factor A Y (fun _ _ => rfl)
    (TopCat.of (ComplexPoint Z)) s n ev he (complexAlgebraicSpaceSchemeMap Z aZ).hom
    (complexAnalytification.map m ≫ D.p) (fun j => complexAnalytification.map m ≫ D.pr j) hv
  exact ⟨m, aZ, l, r, hm, ha, hl, hrv, hrc, hlp⟩

end HodgeAtoms
