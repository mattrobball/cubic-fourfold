module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fibre_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_flat_atlas_chart_over_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_generic_pullback_chart_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_pullback_chart_degree_identities
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient_eq_coarse_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_unique
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- A finite flat scheme chart at a generic inverse-image point computes the local
lengths and the unweighted degrees up to one finite étale covering degree. -/
@[blueprint "stack_flat_proper_generic_scheme_chart"]
theorem flatProperBaseChangeGenericSchemeChart {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hg' : IsFlatMorphismDMStacks g'.left)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k l : ℤ)
    (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (hV : (Classical.choose (reducedImageFactorization hX hY p hp W.1)).dimension =
      WithBot.some (Int.toNat k : ℕ∞))
    (T : {T : IntegralClosedSubstack Y' //
      T.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l})
    (hT : IsInverseImageComponent g
      (Classical.choose (reducedImageFactorization hX hY p hp W.1)) T.1)
    (hZ : ∀ Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g),
      IsInverseImageComponent g' W.1 Z → Z.dimension = WithBot.some (Int.toNat l : ℕ∞)) :
    let V := Classical.choose (reducedImageFactorization hX hY p hp W.1)
    let I := {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W.1 Z}
    ∃ (A C : Scheme.{u}) (a : A) (f : C ⟶ A) (_ : IsFinite f) (_ : Flat f)
      (e : ℕ) (branch : f.fiber a → I) (hF : Finite (f.fiber a)),
      0 < e ∧
      HasFlatPullbackLength g V T.1
        ((Module.length (A.presheaf.stalk a) (A.presheaf.stalk a)).toNat : ℚ) ∧
      (∀ x : f.fiber a, HasFlatPullbackLength g' W.1 (branch x).1
        ((Module.length (C.presheaf.stalk (f.fiberι a x))
          (C.presheaf.stalk (f.fiberι a x))).toNat : ℚ)) ∧
      (f.finrank a : ℚ) = (e : ℚ) *
        cyclePushforward hX hY p hp k (Finsupp.single W 1) ⟨V, hV, W.2.2⟩ ∧
      ∀ Z : I, let _ := @Fintype.ofFinite (f.fiber a) hF
        (∑ x : f.fiber a, if branch x = Z then
          ((f.fiberToSpecResidueField a).residueDegree x : ℚ) else 0) =
        (e : ℚ) * cyclePushforward hX' hY' (StackOver.twoFibreProductSnd p g) hp' l
          (Finsupp.single ⟨Z.1, hZ Z.1 Z.2, T.2.2⟩ 1) T := by
  intro V I
  classical
  set R := reducedImageFactorization hX hY p hp W.1 with hR
  set q0 : StackOver.Hom (W.1.W.toStackOver X) (V.W.toStackOver Y) :=
    Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec R))) with hq0def
  set σ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec R))) with hσdef
  obtain ⟨d, F, hFfield, rV, U, hUint, aU, hd, hgen, haU, hgenU, hrepU, hdegU⟩ :=
    flatProperGenericFibreFinite hX hY p hp k W hV
  letI := hFfield
  obtain ⟨U_W, U_V, h, hf, hfl, e, eV, aW, aV, hred, hint, h0e, h0eV, hgenV, hgenW, haV,
      haW, hcommUW, hdegW, hdegV, hfinrankgen, H, aH, ρ, m, hm, he, haH, hdegH, hρ,
      hfull⟩ :=
    flatProperFiniteFlatAtlasChartOverImage hX hY W.1 V q0 σ.1 σ.2.2
      (W.2.1.trans hV.symm) d hd F rV hgen U hUint aU haU hgenU hrepU hdegU
  obtain ⟨A, C, a, f, hfA, hflA, branch, hF, rA, rC, b, φ, ψ, t, pA, pC,
      ht, hpA, hpC, hrA, hrC, hagen, haonly, hUgen, hφ, hfullA, hφa, hpull, hbgen,
      hψgen, hψW, hrCiso, hrAiso, ha, hbranch, hcomm, hdegree, hlenA, hlenC,
      hAdeg, hcover, hrCcoh⟩ :=
    flatProperAtlasGenericPullbackChartData hX hY hY' p hp g hg g' hg'proj hg' hX' hp'
      k l W T V hT q0 σ.2.1 U_W U_V h hf hfl e aW aV hred hint hgenV hgenW haV
      haW hcommUW hdegW h0e H aH ρ m hm haH hdegH hρ hfull
  obtain ⟨d', _hd'coarse, hform⟩ :=
    chartPushCoefficient_eq_coarseDegree hX hY p hp k W.1 ⟨V, hV, W.2.2⟩
  obtain ⟨qT, hqTdeg, _hqTproper, _hqTdense, hqTfac, hcoeff'⟩ :=
    hform.1 ⟨rfl, W.2.1, W.2.2⟩
  obtain ⟨σiso⟩ := σ.2.1
  obtain ⟨qTiso⟩ := hqTfac
  have hdd : d = d' :=
    HasCoarseDegree.unique ⟨σiso.trans qTiso.symm⟩ hd hqTdeg
  have hcoeff : chartPushCoefficient hX hY p hp k W.1 V =
      (d : ℚ) * (genericStabilizerOrder Y V : ℚ) /
        (genericStabilizerOrder X W.1 : ℚ) := by
    rw [hcoeff', ← hdd]
  obtain ⟨hfin, hres⟩ :=
    flatProperAtlasPullbackChartDegreeIdentities hX hY hY' p hp g hg g' hg'proj hg' hX' hp'
      k l W T V hV hT q0 σ.2.1 U_W U_V h hf hfl e aW aV hred hint hgenV hgenW haV
      haW hcommUW hdegW h0e H aH ρ m hm haH hdegH hρ hfull eV h0eV he hdegV d
      hfinrankgen hcoeff A C a f hfA hflA branch hF rA rC b φ ψ t pA pC
      ht hpA hpC hrA hrC hagen haonly hUgen hφ hfullA hφa hpull hbgen
      hψgen hψW hrCiso hrAiso ha hbranch hcomm hrCcoh hdegree hlenA hlenC hAdeg hcover
  refine ⟨A, C, a, f, hfA, hflA, m, branch, hF, hm, hlenA, hlenC, ?_, ?_⟩
  · rw [chartPushCoefficient_eq]
    exact hfin
  · intro Z
    rw [chartPushCoefficient_eq]
    exact hres Z

end HodgeAtoms.Stack
