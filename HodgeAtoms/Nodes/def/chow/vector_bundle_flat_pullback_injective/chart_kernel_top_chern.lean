module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.def.chern_operations_dm_stacks
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphMap
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_complement_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.chow_iso_push_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- On the projective completion `P = P_X(E ⊕ 𝒪_X)` of a vector bundle `V → X`, with
`F = q^*E ⊗ 𝒪(1)` of rank `r`, the top Chern operation `c_r(F) ∩` kills every rational Chow
class of `P` whose flat pullback along the chart embedding `j : V → P` is zero. -/
@[blueprint "projective_completion_chart_kernel_top_chern"]
theorem projectiveCompletionChartKernel_topChern
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    let V : StackOver (Spec (CommRingCat.of K)) := bundleTotalSpace (W := X) hX.1 bundle
    let P : StackOver (Spec (CommRingCat.of K)) :=
      (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
    let q : StackOver.Hom P X := (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).2
    let hP : IsDeligneMumford P.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack P ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
      ⟨stackProjectiveBundle_isDeligneMumford hX.1 _ _,
        HodgeAtoms.stackProjectiveBundle_isSeparated hX.1 hX.2.1 _ _,
        stackProjectiveBundle_isFiniteType hX.1 hX.2.2 _ _⟩
    let taut := projectiveCompletionTaut X hX.1 E bundle.rank_eq
    let F : StackFiniteLocallyFreeModule P.X :=
      stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q.left E) taut.twisting
    let hF : ∀ (x : P.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (F.pullback x).rank t = r :=
      fun x t => by
        change ((stackFiniteLocallyFree_pullback q.left E).pullback x ⊗ taut.twisting.pullback x).rank t = r
        have hrE : ((stackFiniteLocallyFree_pullback q.left E).pullback x).rank t = r :=
          bundle.rank_eq ((Pseudofunctor.CoGrothendieck.map q.left).obj x) t
        rw [FiniteLocallyFreeSheaf.rank_tensor_apply, hrE, taut.twisting_rank_eq x t, mul_one]
    let j : StackOver.Hom V P :=
      CategoryStruct.comp
        (X := StackOver.toOver V)
        (Y := StackOver.toOver (projectiveCompletionAffineChart X hX.1 E bundle.rank_eq))
        (Z := StackOver.toOver P)
        (projectiveCompletionGraphMap X hX.1 E bundle.rank_eq bundle)
        (projectiveCompletionAffineChartIncl X hX.1 E bundle.rank_eq)
    ∀ (hV : IsDeligneMumford V.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
      (hj : IsFlatMorphismDMStacks j.left) (hj0 : IsPureRelativeDimensionDMStacks j.left 0)
      (m : ℤ) (γ : rationalChowGroup P.X m),
        rationalChowFlatPullback hV hP j hj 0 hj0 m γ = 0 →
          chernOperationsDMStacks P hP F r hF r m γ = 0 := by
  intro V P q hP taut F hF j hV hj hj0 m γ hγ
  obtain ⟨H, _hHc, _hUc, eV, _hHcoord, heVEquiv, heVFlat, heVDim, heVProper, heVcomp, ξ, hlf, hξ⟩ :=
    projectiveCompletionChartComplementGeometry X hX r E bundle hV
  obtain ⟨hZ, hU, hi, hjL, hjdimL, _hjopen, allDegrees⟩ := chowLocalizationSequence P H hP
  obtain ⟨_hdesc, _, _, hexact, _⟩ := allDegrees m
  have hres : (cast (congrArg (fun d => rationalChowGroup P.X m →ₗ[ℚ]
        rationalChowGroup (H.openComplement P).1.X d) (Int.add_zero m))
      (rationalChowFlatPullback hU hP (H.openComplement P).2 hjL 0 hjdimL m)) γ = 0 := by
    have castZero : ∀ {a b : ℤ} (e : a = b) (Y : StackInGroupoids.{u}),
        cast (congrArg (rationalChowGroup Y) e) (0 : rationalChowGroup Y a) = 0 := by
      intro a b e Y
      subst e
      rfl
    have hjEq : (Over.homMk (eV.left ≫ (H.openComplement P).2.left)
        (by rw [Category.assoc, Over.w (H.openComplement P).2, Over.w eV]) :
        StackOver.Hom V P) = j := by
      apply Over.OverMorphism.ext
      exact heVcomp
    obtain ⟨hfg, hfgd, hcomp⟩ := rationalChowFlatPullback_comp hV hU hP eV
      (H.openComplement P).2 heVFlat hjL 0 0 heVDim hjdimL m
    have hcompγ := hcomp γ
    have congrPB : ∀ (f g : StackOver.Hom V P) (_ : f = g)
        (hf₁ : IsFlatMorphismDMStacks f.left)
        (hr₁ : IsPureRelativeDimensionDMStacks f.left (0 + 0))
        (hf₂ : IsFlatMorphismDMStacks g.left)
        (hr₂ : IsPureRelativeDimensionDMStacks g.left 0)
        (α : rationalChowGroup P.X m),
        rationalChowFlatPullback hV hP f hf₁ (0 + 0) hr₁ m α =
          rationalChowFlatPullback hV hP g hf₂ 0 hr₂ m α := by
      intro f g e _ _ _ _ α
      subst e
      rfl
    have hγfg : rationalChowFlatPullback hV hP _ hfg (0 + 0) hfgd m γ = 0 :=
      (congrPB _ _ hjEq hfg hfgd hj hj0 γ).trans hγ
    have hcompγ0 : rationalChowFlatPullback hV hU eV heVFlat 0 heVDim (m + ((0 : ℕ) : ℤ))
        (rationalChowFlatPullback hU hP (H.openComplement P).2 hjL 0 hjdimL m γ) = 0 := by
      rw [← hcompγ, hγfg, map_zero]
    have heVProper' : IsProperMorphismDMStacks hV hU eV := heVProper
    have key := chowIso_push_pull hV hU eV heVFlat heVDim heVProper' heVEquiv (m + ((0 : ℕ) : ℤ))
      (rationalChowFlatPullback hU hP (H.openComplement P).2 hjL 0 hjdimL m γ)
    dsimp only at key
    have hincl0 : rationalChowFlatPullback hU hP (H.openComplement P).2 hjL 0 hjdimL m γ = 0 := by
      rw [← key, hcompγ0, map_zero,
        castZero (show m + ((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) = m + ((0 : ℕ) : ℤ) by simp)]
    have hcastApply : ∀ {a b : ℤ} (e : a = b)
        (f : rationalChowGroup P.X m →ₗ[ℚ] rationalChowGroup (H.openComplement P).1.X a)
        (x : rationalChowGroup P.X m),
        cast (congrArg (fun d => rationalChowGroup P.X m →ₗ[ℚ]
          rationalChowGroup (H.openComplement P).1.X d) e) f x =
          cast (congrArg (rationalChowGroup (H.openComplement P).1.X) e) (f x) := by
      intro a b e f x
      subst e
      rfl
    rw [hcastApply (Int.add_zero m), hincl0, castZero (Int.add_zero m)]
  obtain ⟨β, hβ⟩ := (hexact γ).mp hres
  have hβ' : chowProperPushforward K m hZ hP (H.inclusionOver P) hi β = γ := hβ
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf P.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale taut.twisting) :=
    etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hP.1 taut.twisting 1 taut.twisting_rank_eq)
  have hproj := (chernClassOperations_properties.2.2 (K := K) P hP F r hF
    (stackFiniteLocallyFree_toEtale taut.twisting)).2.2.1 m r (H.toStackOver P) hZ
    (H.inclusionOver P) hi β
  have huF : ∀ (x : (H.toStackOver P).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback (H.inclusionOver P).left F).pullback x).rank t = r :=
    fun x t => hF ((Pseudofunctor.CoGrothendieck.map (H.inclusionOver P).left).obj x) t
  have hproj' : chowProperPushforward K (m - (r : ℤ)) hZ hP (H.inclusionOver P) hi
        (chernOperationsDMStacks (H.toStackOver P) hZ
          (stackFiniteLocallyFree_pullback (H.inclusionOver P).left F) r huF r m β) =
      chernOperationsDMStacks P hP F r hF r m
        (chowProperPushforward K m hZ hP (H.inclusionOver P) hi β) := hproj
  have hvan := chernVanishing (K := K) (H.toStackOver P) hZ
    (stackFiniteLocallyFree_pullback (H.inclusionOver P).left F) r huF hlf ξ hξ m β
  rw [← hβ', ← hproj', hvan, map_zero]

end HodgeAtoms.Stack
