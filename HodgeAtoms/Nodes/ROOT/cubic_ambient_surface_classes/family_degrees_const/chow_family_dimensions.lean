module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_family
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.api
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.proper
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.DiagonalGysinClass
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalBundleClassBaseChange
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalSubbundleClass
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalBundleImmersionCounterparts
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalBundleImmersionClass
public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Vanishing
public import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.RelativeDimension
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_pairing_data_public.cubicFiberGeometry
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat.fiber_smooth_iff
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Reflexive.DualMap
import StacksFrontier.AlgebraicGeometry.ReflexiveHullCriterion.Basic
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.ExcessIntersectionFormula
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CapRule
import StacksFrontier.AlgebraicGeometry.Chow.SubbundleTopChern.ZeroSectionFormulaHolds
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.RelativeCycleGysinIntegral
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CapChernDivisor
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.PreconnectedRelativeDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LocallyConstant
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Openness
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.CohenMacaulayRelativeDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteTypePoint
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DescentSheafStalkRationalPoint
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Chow
open Stacks.AlgebraicGeometry.ReflexiveModules

namespace HodgeAtoms

/-- Two virtual normal bundles of the same constant rank `r` for a closed immersion `i : Z ⟶ X`,
both having isomorphisms as their conormal surjections, define the same bivariant Gysin class. -/
theorem virtualNormalBundleClass_eq_of_isIso_surjection
    (C : ChowSituation.{0}) {Z X : Scheme.{0}}
    (sZ : Z ⟶ C.S) [LocallyOfFiniteType sZ] (sX : X ⟶ C.S) [LocallyOfFiniteType sX]
    (i : Z ⟶ X) [IsClosedImmersion i] (hi : i ≫ sX = sZ) (r : ℕ)
    (𝒩 𝒩' : VirtualNormalBundle i)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} 𝒩.bundle r]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} 𝒩'.bundle r]
    [IsIso 𝒩.surjection] [IsIso 𝒩'.surjection] :
    virtualNormalBundleClass C sZ sX i hi 𝒩 r =
      virtualNormalBundleClass C sZ sX i hi 𝒩' r := by
  have : IsIso (toDoubleDual 𝒩.bundle) :=
    toDoubleDual_isIso_of_isFiniteLocallyFree 𝒩.bundle 𝒩.isFiniteLocallyFree
  have : IsIso (toDoubleDual 𝒩'.bundle) :=
    toDoubleDual_isIso_of_isFiniteLocallyFree 𝒩'.bundle 𝒩'.isFiniteLocallyFree
  have : IsIso (toDoubleDual (dualSheaf 𝒩.bundle)) :=
    toDoubleDual_isIso_of_isFiniteLocallyFree (dualSheaf 𝒩.bundle)
      (isFiniteLocallyFree_dualSheaf 𝒩.bundle 𝒩.isFiniteLocallyFree)
  have : IsIso (toDoubleDual (dualSheaf 𝒩'.bundle)) :=
    toDoubleDual_isIso_of_isFiniteLocallyFree (dualSheaf 𝒩'.bundle)
      (isFiniteLocallyFree_dualSheaf 𝒩'.bundle 𝒩'.isFiniteLocallyFree)
  have : IsIso (inv 𝒩'.surjection) :=
    ⟨⟨𝒩'.surjection, IsIso.inv_hom_id _, IsIso.hom_inv_id _⟩⟩
  let ψ : dualSheaf 𝒩.bundle ⟶ dualSheaf 𝒩'.bundle := 𝒩.surjection ≫ inv 𝒩'.surjection
  have hψ : IsIso ψ := IsIso.comp_isIso
  have hdualψ : IsIso (dualMap ψ) :=
    Stacks.AlgebraicGeometry.ReflexiveHullCriterion.isIso_dualMap ψ hψ
  have : IsIso (inv (toDoubleDual 𝒩.bundle)) :=
    ⟨⟨toDoubleDual 𝒩.bundle, IsIso.inv_hom_id _, IsIso.hom_inv_id _⟩⟩
  let inc : 𝒩'.bundle ⟶ 𝒩.bundle :=
    toDoubleDual 𝒩'.bundle ≫ dualMap ψ ≫ inv (toDoubleDual 𝒩.bundle)
  have hinc : IsIso inc := IsIso.comp_isIso
  have hdual_inc : dualMap inc = ψ := by
    have h1 : dualMap inc =
        dualMap (inv (toDoubleDual 𝒩.bundle)) ≫ dualMap (dualMap ψ) ≫
          dualMap (toDoubleDual 𝒩'.bundle) := by
      simp only [inc, dualMap_comp, Category.assoc]
    have hnat : ψ ≫ toDoubleDual (dualSheaf 𝒩'.bundle) =
        toDoubleDual (dualSheaf 𝒩.bundle) ≫ dualMap (dualMap ψ) :=
      toDoubleDual_naturality ψ
    have hinv_dd : dualMap (inv (toDoubleDual 𝒩.bundle)) = toDoubleDual (dualSheaf 𝒩.bundle) := by
      have htri := toDoubleDual_dualMap_comp 𝒩.bundle
      have hcomp : dualMap (toDoubleDual 𝒩.bundle) ≫ dualMap (inv (toDoubleDual 𝒩.bundle)) =
          𝟙 (dualSheaf (dualSheaf (dualSheaf 𝒩.bundle))) := by
        rw [← dualMap_comp, IsIso.inv_hom_id, dualMap_id]
      calc dualMap (inv (toDoubleDual 𝒩.bundle))
          = 𝟙 _ ≫ dualMap (inv (toDoubleDual 𝒩.bundle)) := (Category.id_comp _).symm
        _ = (toDoubleDual (dualSheaf 𝒩.bundle) ≫ dualMap (toDoubleDual 𝒩.bundle)) ≫
              dualMap (inv (toDoubleDual 𝒩.bundle)) := by rw [htri]
        _ = toDoubleDual (dualSheaf 𝒩.bundle) ≫
              (dualMap (toDoubleDual 𝒩.bundle) ≫ dualMap (inv (toDoubleDual 𝒩.bundle))) := by
            rw [Category.assoc]
        _ = toDoubleDual (dualSheaf 𝒩.bundle) := by rw [hcomp, Category.comp_id]
    rw [h1, hinv_dd, ← Category.assoc, ← hnat, Category.assoc,
      toDoubleDual_dualMap_comp 𝒩'.bundle, Category.comp_id]
  have hsigma : dualMap inc ≫ 𝒩'.surjection = 𝒩.surjection := by
    rw [hdual_inc]
    exact (Category.assoc 𝒩.surjection (inv 𝒩'.surjection) 𝒩'.surjection).trans
      ((congrArg (𝒩.surjection ≫ ·) (IsIso.inv_hom_id 𝒩'.surjection)).trans (Category.comp_id _))
  let Eb : Z.Modules := SheafOfModules.free (R := Z.ringCatSheaf) PEmpty.{1}
  have hEb : IsZero Eb :=
    (IsZero.iff_id_eq_zero _).2 <|
      (SheafOfModules.freeHomEquiv _).injective (funext fun i => i.elim)
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} Eb 0 :=
    isFiniteLocallyFreeOfRank_zero_of_isZero Eb hEb
  let pr : 𝒩.bundle ⟶ Eb := 0
  have w : inc ≫ pr = 0 := Limits.comp_zero
  have hseq : (ShortComplex.mk inc pr w).ShortExact := by
    have hker : IsLimit (KernelFork.ofι inc w) :=
      KernelFork.IsLimit.ofι inc w
        (fun {W} u _ => u ≫ inv inc)
        (fun {W} u _ => by simp [Category.assoc])
        (fun {W} u _ m hm => by
          rw [← Category.comp_id m, ← IsIso.hom_inv_id inc, ← Category.assoc, hm])
    have hepi : Epi pr := ⟨fun {W} g₁ g₂ _ => hEb.eq_of_src g₁ g₂⟩
    exact ShortComplex.ShortExact.mk' ((ShortComplex.mk inc pr w).exact_of_f_is_kernel hker)
      inferInstance hepi
  refine BivariantClass.ext C _ sZ sX i hi (r : ℤ) fun {T} g _ k α => ?_
  have hcap := virtualNormalBundleClass_cap_eq_chernCap_comp C sZ sX i hi 𝒩 𝒩' r 0 Eb inc pr
    (gysinSystemOfInvertible C) w hseq hsigma
    (isVirtualNormalBundleClass_virtualNormalBundleClass C sZ sX i hi 𝒩 (r + 0))
    (isVirtualNormalBundleClass_virtualNormalBundleClass C sZ sX i hi 𝒩' r) g k α
  have hzero : subbundleChernClassCap C sZ i r 0 Eb g k
      ((virtualNormalBundleClass C sZ sX i hi 𝒩' r).cap g k α) =
      chowGroupCast C (pullback.fst i g ≫ sZ) (by simp)
        ((virtualNormalBundleClass C sZ sX i hi 𝒩' r).cap g k α) := by
    simpa [subbundleChernClassCap] using
      GenuineChern.chernCap_zero C (pullback.fst i g ≫ sZ)
        (F := (Scheme.Modules.pullback (pullback.fst i g)).obj Eb) (k - (r : ℤ)) (Fin.last 0)
        ((virtualNormalBundleClass C sZ sX i hi 𝒩' r).cap g k α)
  change ((virtualNormalBundleClass C sZ sX i hi 𝒩 (r + 0)).cap g k) α = _
  rw [hcap, hzero]
  exact eq_of_heq ((chowGroupDegreeEquiv_heq C _ _ _).trans (chowGroupCast_heq C _ _ _))

/-- For a separated smooth morphism `g : Y ⟶ Z` of relative dimension `d`, `diagonalGysinClass`
equals the `virtualNormalBundleClass` of the diagonal closed immersion. -/
theorem diagonalGysinClass_eq_virtualNormalBundleClass
    (C : ChowSituation.{0}) {Y Z : Scheme.{0}}
    (sY : Y ⟶ C.S) [LocallyOfFiniteType sY]
    (g : Y ⟶ Z) [Smooth g] [IsSeparated g] {d : ℕ}
    (hd : Stacks.AlgebraicGeometry.RelativeDimension g d) :
    haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
        ((diagonalVirtualNormalBundle g).ofOpenFactor (pullback.diagonal g).liftCoborder_ι).bundle
        d :=
      isFiniteLocallyFreeOfRank_diagonalVirtualNormalBundle g hd
    diagonalGysinClass C sY g hd =
      virtualNormalBundleClass C (pullback.diagonal g ≫ (pullback.fst g g ≫ sY))
        (pullback.fst g g ≫ sY) (pullback.diagonal g) rfl
        ((diagonalVirtualNormalBundle g).ofOpenFactor (pullback.diagonal g).liftCoborder_ι) d := by
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      ((diagonalVirtualNormalBundle g).ofOpenFactor (pullback.diagonal g).liftCoborder_ι).bundle
      d :=
    isFiniteLocallyFreeOfRank_diagonalVirtualNormalBundle g hd
  have h1 := virtualNormalGysinClassOfOpen_eq_immersionVirtualNormalGysinClass C
    (pullback.diagonal g ≫ (pullback.fst g g ≫ sY)) (pullback.fst g g ≫ sY)
    (pullback.diagonal g) rfl
    ((diagonalVirtualNormalBundle g).ofOpenFactor (pullback.diagonal g).liftCoborder_ι) d
    (pullback.diagonal g).coborderRange (pullback.diagonal g).liftCoborder
    (pullback.diagonal g).liftCoborder_ι
  have h2 := virtualNormalGysinClassOfOpen_eq_virtualNormalGysinClass C
    (pullback.diagonal g ≫ (pullback.fst g g ≫ sY)) (pullback.fst g g ≫ sY)
    (pullback.diagonal g) rfl (pullback.diagonal g).coborderRange (pullback.diagonal g).liftCoborder
    (pullback.diagonal g).liftCoborder_ι
    ((diagonalVirtualNormalBundle g).ofOpenFactor (pullback.diagonal g).liftCoborder_ι) d
  exact h1.symm.trans h2

/-- The diagonal of the base change of a morphism forms a cartesian square with the diagonal of
the original morphism. -/
theorem isPullback_diagonal_of_isPullback
    {Y' Y Z' Z : Scheme.{0}} {g' : Y' ⟶ Y} {p' : Y' ⟶ Z'} {p : Y ⟶ Z} {t : Z' ⟶ Z}
    (sq : IsPullback g' p' p t) :
    let f : Limits.pullback p' p' ⟶ Limits.pullback p p :=
      pullback.lift (pullback.fst p' p' ≫ g') (pullback.snd p' p' ≫ g')
        (by rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc, ← Category.assoc,
          pullback.condition])
    IsPullback (pullback.diagonal p') g' f (pullback.diagonal p) := by
  intro f
  have hw : pullback.diagonal p' ≫ f = g' ≫ pullback.diagonal p := by
    apply pullback.hom_ext <;> simp [f]
  refine IsPullback.of_isLimit
    (PullbackCone.isLimitAux' (PullbackCone.mk (pullback.diagonal p') g' hw) fun s => ?_)
  have h1 : s.fst ≫ pullback.fst p' p' ≫ g' = s.snd := by
    have := congrArg (· ≫ pullback.fst p p) s.condition
    simpa [f, Category.assoc] using this
  have h2 : s.fst ≫ pullback.snd p' p' ≫ g' = s.snd := by
    have := congrArg (· ≫ pullback.snd p p) s.condition
    simpa [f, Category.assoc] using this
  have h12 : s.fst ≫ pullback.fst p' p' = s.fst ≫ pullback.snd p' p' := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, h1, h2]
    · rw [Category.assoc, Category.assoc, pullback.condition]
  refine ⟨s.fst ≫ pullback.fst p' p', ?_, ?_, ?_⟩
  · apply pullback.hom_ext
    · simp [Category.assoc]
    · simp [Category.assoc, ← h12]
  · simpa [Category.assoc] using h1
  · intro m hm1 _
    have := congrArg (· ≫ pullback.fst p' p') hm1
    simpa [Category.assoc] using this

/-- Transporting a `virtualNormalBundleClass` along an equality of the target structure
morphism agrees with `bivariantClassCongrBase`. -/
theorem virtualNormalBundleClass_congr_base
    (C : ChowSituation.{0}) {Z X : Scheme.{0}}
    (sZ : Z ⟶ C.S) [LocallyOfFiniteType sZ]
    {sX sX' : X ⟶ C.S} [LocallyOfFiniteType sX] [LocallyOfFiniteType sX']
    (hsX : sX = sX') (i : Z ⟶ X) [IsClosedImmersion i]
    (hi : i ≫ sX = sZ) (hi' : i ≫ sX' = sZ) (r : ℕ)
    (𝒩 : VirtualNormalBundle i)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} 𝒩.bundle r] :
    virtualNormalBundleClass C sZ sX' i hi' 𝒩 r =
      bivariantClassCongrBase C (gysinSystemOfInvertible C) i rfl hsX (hv := hi) (hv' := hi')
        (r : ℤ) (virtualNormalBundleClass C sZ sX i hi 𝒩 r) := by
  subst hsX
  refine BivariantClass.ext C _ _ _ _ _ _ fun {T} t _ k α => eq_of_heq ?_
  exact (bivariantClassCongrBase_cap C (gysinSystemOfInvertible C) i rfl rfl (r : ℤ)
    (virtualNormalBundleClass C sZ sX i hi 𝒩 r) t k α α HEq.rfl).symm

/-- Base-change compatibility of `diagonalGysinClass`: for a cartesian square of separated smooth
morphisms of constant relative dimension `d`, restricting `Δ_p^!` to `Y' ×_{Z'} Y'` and
transporting along the canonical isomorphism `Y ×_{Y ×_Z Y} (Y' ×_{Z'} Y') ≅ Y'` yields `Δ_{p'}^!`. -/
theorem diagonalGysinClass_bivariantRestriction_eq_of_isPullback
    (C : ChowSituation.{0}) {Y' Y Z' Z : Scheme.{0}}
    (sY : Y ⟶ C.S) [LocallyOfFiniteType sY]
    (g' : Y' ⟶ Y) [LocallyOfFiniteType g']
    (p' : Y' ⟶ Z') [Smooth p'] [IsSeparated p']
    (p : Y ⟶ Z) [Smooth p] [IsSeparated p]
    (t : Z' ⟶ Z) [LocallyOfFiniteType t]
    (sq : IsPullback g' p' p t) {d : ℕ}
    (hp : Stacks.AlgebraicGeometry.RelativeDimension p d)
    (hp' : Stacks.AlgebraicGeometry.RelativeDimension p' d) :
    let f : Limits.pullback p' p' ⟶ Limits.pullback p p :=
      pullback.lift (pullback.fst p' p' ≫ g') (pullback.snd p' p' ≫ g')
        (by rw [Category.assoc, Category.assoc, sq.w, ← Category.assoc, ← Category.assoc,
          pullback.condition])
    haveI : LocallyOfFiniteType f := by
      have : LocallyOfFiniteType (f ≫ pullback.fst p p) := by
        rw [pullback.lift_fst]
        infer_instance
      exact AlgebraicGeometry.locallyOfFiniteType_of_comp f (pullback.fst p p)
    let sqDiag := isPullback_diagonal_of_isPullback sq
    have hsW : pullback.fst p' p' ≫ (g' ≫ sY) = f ≫ (pullback.fst p p ≫ sY) := by
      simp only [f, ← Category.assoc, pullback.lift_fst]
    have hsY' : pullback.diagonal p' ≫ (f ≫ (pullback.fst p p ≫ sY)) =
        pullback.diagonal p' ≫ (pullback.fst p' p' ≫ (g' ≫ sY)) := by
      rw [hsW]
    bivariantTransport C (gysinSystemOfInvertible C)
      (pullback.fst (pullback.diagonal p) f ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sY)))
      (pullback.diagonal p' ≫ (pullback.fst p' p' ≫ (g' ≫ sY)))
      (f ≫ (pullback.fst p p ≫ sY))
      (pullback.snd (pullback.diagonal p) f)
      (pullbackSnd_comp_structureMorphism_eq C _ _ (pullback.diagonal p) rfl f)
      (pullback.diagonal p') hsY'
      sqDiag.flip.isoPullback.symm sqDiag.flip.isoPullback_inv_snd (d : ℤ)
      (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C)
      (bivariantRestriction C (gysinSystemOfInvertible C)
        (pullback.diagonal p ≫ (pullback.fst p p ≫ sY)) (pullback.fst p p ≫ sY)
        (pullback.diagonal p) rfl f (d : ℤ)
        (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C)
        (diagonalGysinClass C sY p hp)) =
      bivariantClassCongrBase C (gysinSystemOfInvertible C) (pullback.diagonal p')
        rfl hsW (hv := rfl) (hv' := hsY') (d : ℤ)
        (diagonalGysinClass C (g' ≫ sY) p' hp') := by
  intro f sqDiag hsW hsY'
  have : LocallyOfFiniteType f := by
    have : LocallyOfFiniteType (f ≫ pullback.fst p p) := by
      simp only [f, pullback.lift_fst]
      infer_instance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp f (pullback.fst p p)
  let 𝒩p := (diagonalVirtualNormalBundle p).ofOpenFactor (pullback.diagonal p).liftCoborder_ι
  let 𝒩p' := (diagonalVirtualNormalBundle p').ofOpenFactor (pullback.diagonal p').liftCoborder_ι
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} 𝒩p.bundle d :=
    isFiniteLocallyFreeOfRank_diagonalVirtualNormalBundle p hp
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0} 𝒩p'.bundle d :=
    isFiniteLocallyFreeOfRank_diagonalVirtualNormalBundle p' hp'
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      (𝒩p.baseChange (pullback.diagonal p) (pullback.diagonal p') g' f sqDiag).bundle d :=
    isFiniteLocallyFreeOfRank_modulePullback g' 𝒩p.bundle d inferInstance
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      (dualSheaf (𝒩p.baseChange (pullback.diagonal p) (pullback.diagonal p') g' f sqDiag).bundle) d :=
    isFiniteLocallyFreeOfRank_dualSheaf _ d inferInstance
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
      (Stacks.Thickenings.immersionConormalSheaf (pullback.diagonal p')) d :=
    isFiniteLocallyFreeOfRank_immersionConormalSheaf_diagonal p' hp'
  have : IsIso (𝒩p.baseChange (pullback.diagonal p) (pullback.diagonal p') g' f sqDiag).surjection :=
    isIso_of_epi_of_isFiniteLocallyFreeOfRank _ d
  have : IsIso 𝒩p'.surjection := by
    have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0, 0, 0}
        (dualSheaf 𝒩p'.bundle) d :=
      isFiniteLocallyFreeOfRank_dualSheaf _ d inferInstance
    exact isIso_of_epi_of_isFiniteLocallyFreeOfRank 𝒩p'.surjection d
  have h1 := diagonalGysinClass_eq_virtualNormalBundleClass C sY p hp
  have h2 := bivariantTransport_bivariantRestriction_virtualNormalGysinClass C
    (pullback.diagonal p ≫ (pullback.fst p p ≫ sY)) (pullback.fst p p ≫ sY)
    (pullback.diagonal p) rfl (pullback.diagonal p') g' f sqDiag 𝒩p d
    (pullback.diagonal p' ≫ (pullback.fst p' p' ≫ (g' ≫ sY))) hsY'
  have h3 := virtualNormalBundleClass_eq_of_isIso_surjection C
    (pullback.diagonal p' ≫ (pullback.fst p' p' ≫ (g' ≫ sY)))
    (f ≫ (pullback.fst p p ≫ sY)) (pullback.diagonal p') hsY' d
    (𝒩p.baseChange (pullback.diagonal p) (pullback.diagonal p') g' f sqDiag) 𝒩p'
  have h4 := virtualNormalBundleClass_congr_base C
    (pullback.diagonal p' ≫ (pullback.fst p' p' ≫ (g' ≫ sY))) hsW
    (pullback.diagonal p') rfl hsY' d 𝒩p'
  have h5 := diagonalGysinClass_eq_virtualNormalBundleClass C (g' ≫ sY) p' hp'
  calc
    _ = bivariantTransport C (gysinSystemOfInvertible C)
        (pullback.fst (pullback.diagonal p) f ≫ (pullback.diagonal p ≫ (pullback.fst p p ≫ sY)))
        (pullback.diagonal p' ≫ (pullback.fst p' p' ≫ (g' ≫ sY)))
        (f ≫ (pullback.fst p p ≫ sY))
        (pullback.snd (pullback.diagonal p) f)
        (pullbackSnd_comp_structureMorphism_eq C _ _ (pullback.diagonal p) rfl f)
        (pullback.diagonal p') hsY'
        sqDiag.flip.isoPullback.symm sqDiag.flip.isoPullback_inv_snd (d : ℤ)
        (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C)
        (bivariantRestriction C (gysinSystemOfInvertible C)
          (pullback.diagonal p ≫ (pullback.fst p p ≫ sY)) (pullback.fst p p ≫ sY)
          (pullback.diagonal p) rfl f (d : ℤ)
          (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso C)
          (virtualNormalBundleClass C (pullback.diagonal p ≫ (pullback.fst p p ≫ sY))
            (pullback.fst p p ≫ sY) (pullback.diagonal p) rfl 𝒩p d)) :=
      congrArg _ (congrArg _ h1)
    _ = virtualNormalBundleClass C
        (pullback.diagonal p' ≫ (pullback.fst p' p' ≫ (g' ≫ sY)))
        (f ≫ (pullback.fst p p ≫ sY)) (pullback.diagonal p') hsY'
        (𝒩p.baseChange (pullback.diagonal p) (pullback.diagonal p') g' f sqDiag) d := h2
    _ = virtualNormalBundleClass C
        (pullback.diagonal p' ≫ (pullback.fst p' p' ≫ (g' ≫ sY)))
        (f ≫ (pullback.fst p p ≫ sY)) (pullback.diagonal p') hsY' 𝒩p' d := h3
    _ = bivariantClassCongrBase C (gysinSystemOfInvertible C) (pullback.diagonal p')
        rfl hsW (hv := rfl) (hv' := hsY') (d : ℤ)
        (virtualNormalBundleClass C
          (pullback.diagonal p' ≫ (pullback.fst p' p' ≫ (g' ≫ sY)))
          (pullback.fst p' p' ≫ (g' ≫ sY)) (pullback.diagonal p') rfl 𝒩p' d) := h4
    _ = bivariantClassCongrBase C (gysinSystemOfInvertible C) (pullback.diagonal p')
        rfl hsW (hv := rfl) (hv' := hsY') (d : ℤ)
        (diagonalGysinClass C (g' ≫ sY) p' hp') :=
      congrArg _ h5.symm

/-- For an integral scheme `T` of `δ`-dimension `m` locally of finite type over `C.S`, every
`m`-dimensional Chow class on `T` is an integer multiple of the fundamental class `[T]_m`. -/
theorem topChow_eq_zsmul_fundamentalChowClass (C : ChowSituation.{0}) {T : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral T] (sT : T ⟶ C.S) [LocallyOfFiniteType sT]
    (m : ℤ) (hT : schemeDeltaDimension C sT = (m : EInt))
    (θ : chowGroup C sT m) :
    ∃ c : ℤ, θ = c • fundamentalChowClass C sT m := by
  obtain ⟨α, rfl⟩ := QuotientAddGroup.mk'_surjective (rationalEquivalences C sT m) θ
  refine ⟨α.val (genericPoint T), ?_⟩
  rw [← mk_zsmul_fundamentalCycle]
  congr 1
  ext x
  by_cases hx : x = genericPoint T
  · subst hx
    simp [fundamentalCycle_apply_genericPoint C sT hT]
  · have hlt : relativeDimension C.dimensionFunction sT x < m := by
      have h1 := relativeDimension_lt_of_ne_genericPoint C sT hx
      rwa [relativeDimension_genericPoint_of_schemeDeltaDimension C sT hT] at h1
    let Z : TopologicalSpace.IrreducibleCloseds T :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hZgen : Z.isIrreducible.genericPoint = x :=
      (Z.isIrreducible.isGenericPoint_genericPoint Z.isClosed).eq
        (show IsGenericPoint x (closure {x}) from rfl)
    have hZdim : deltaDimension C sT Z ≠ m := by
      change relativeDimension C.dimensionFunction sT Z.isIrreducible.genericPoint ≠ m
      rw [hZgen]
      exact ne_of_lt hlt
    have hα : α.val x = 0 := by
      by_contra hne
      exact hZdim (α.property Z (by rwa [hZgen]))
    have hf : (fundamentalCycle C sT m).val x = 0 := by
      by_contra hne
      exact hZdim ((fundamentalCycle C sT m).property Z (by rwa [hZgen]))
    simp [hα, hf]

/-- A closed point of a scheme locally of finite type over `Spec ℂ` lifts to a `ℂ`-valued point. -/
theorem exists_complexSection_of_isClosed_singleton {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType sX]
    {x : X} (hx : IsClosed ({x} : Set X)) :
    ∃ σ : Spec (CommRingCat.of ℂ) ⟶ X,
      σ ≫ sX = 𝟙 (Spec (CommRingCat.of ℂ)) ∧
        σ (IsLocalRing.closedPoint ℂ) = x := by
  obtain ⟨_, ⟨U : X.Opens, hU : IsAffineOpen U, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : IsAffine U.toScheme := hU
  let eU : U.toScheme ≅ Spec Γ(X, U) := hU.isoSpec
  let u₀ : Spec Γ(X, U) := eU.hom ⟨x, hxU⟩
  let p₀ : PrimeSpectrum Γ(X, U) := u₀
  have hu₀_cl : IsClosed ({u₀} : Set (Spec Γ(X, U))) := by
    have hsub : IsClosed ({(⟨x, hxU⟩ : U.toScheme)} : Set U.toScheme) := by
      have : ({(⟨x, hxU⟩ : U.toScheme)} : Set U.toScheme) = Subtype.val ⁻¹' {x} := by
        ext y; exact Subtype.ext_iff
      rw [this]
      exact hx.preimage continuous_subtypeVal
    have hset : ({u₀} : Set (Spec Γ(X, U))) =
        (Scheme.homeoOfIso eU) '' {(⟨x, hxU⟩ : U.toScheme)} :=
      (Set.image_singleton (f := Scheme.homeoOfIso eU) (a := (⟨x, hxU⟩ : U.toScheme))).symm
    rw [hset]
    exact (Scheme.homeoOfIso eU).isClosed_image.mpr hsub
  have hu₀_ft : Algebra.FiniteType Γ(X, U) p₀.asIdeal.ResidueField :=
    Stacks.AlgebraicGeometry.finiteType_residueField_of_isClosed_singleton hu₀_cl
  let gA : ℂ →+* Γ(X, U) :=
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (eU.inv ≫ U.ι ≫ sX).appTop ≫
      (Scheme.ΓSpecIso Γ(X, U)).hom).hom
  let : Algebra ℂ Γ(X, U) := gA.toAlgebra
  have hcomp : Spec.map (CommRingCat.ofHom gA) = eU.inv ≫ U.ι ≫ sX := by
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (eU.inv ≫ U.ι ≫ sX)
    rw [← hφ]
    congr 1
    simp [gA, ← hφ]
  have hA_ft : Algebra.FiniteType ℂ Γ(X, U) := by
    have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom gA)) := by
      rw [hcomp]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
  have hK_ft : Algebra.FiniteType ℂ p₀.asIdeal.ResidueField :=
    Algebra.FiniteType.trans hA_ft hu₀_ft
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
      (algebraMap ℂ p₀.asIdeal.ResidueField))) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr hK_ft)
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℂ p₀.asIdeal.ResidueField))) :=
    (AlgebraicGeometry.isFinite_iff_locallyOfFiniteType_of_jacobsonSpace).2 inferInstance
  have hfin : RingHom.Finite (algebraMap ℂ p₀.asIdeal.ResidueField) :=
    (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap ℂ p₀.asIdeal.ResidueField))).mp
      inferInstance
  have : Module.Finite ℂ p₀.asIdeal.ResidueField := RingHom.finite_algebraMap.mp hfin
  have : Algebra.IsIntegral ℂ p₀.asIdeal.ResidueField := Algebra.IsIntegral.of_finite ℂ _
  have hbij : Function.Bijective (algebraMap ℂ p₀.asIdeal.ResidueField) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let eK : ℂ ≃+* p₀.asIdeal.ResidueField := RingEquiv.ofBijective _ hbij
  let σ : Spec (CommRingCat.of ℂ) ⟶ X :=
    Spec.map (CommRingCat.ofHom (eK.symm.toRingHom.comp
      (algebraMap Γ(X, U) p₀.asIdeal.ResidueField))) ≫ eU.inv ≫ U.ι
  refine ⟨σ, ?_, ?_⟩
  · have h1 : σ ≫ sX =
        Spec.map (CommRingCat.ofHom (eK.symm.toRingHom.comp
          (algebraMap Γ(X, U) p₀.asIdeal.ResidueField))) ≫
          Spec.map (CommRingCat.ofHom gA) := by
      simp only [σ, Category.assoc, hcomp]
    rw [h1, ← Spec.map_comp]
    have hid : CommRingCat.ofHom gA ≫
        CommRingCat.ofHom (eK.symm.toRingHom.comp (algebraMap Γ(X, U) p₀.asIdeal.ResidueField)) =
        𝟙 (CommRingCat.of ℂ) := by
      ext z
      have htower : (algebraMap Γ(X, U) p₀.asIdeal.ResidueField) (gA z) =
          algebraMap ℂ p₀.asIdeal.ResidueField z :=
        (IsScalarTower.algebraMap_apply ℂ Γ(X, U) p₀.asIdeal.ResidueField z).symm
      change eK.symm ((algebraMap Γ(X, U) p₀.asIdeal.ResidueField) (gA z)) = z
      rw [htower]
      exact eK.symm_apply_apply z
    rw [hid, Spec.map_id]
  · change U.ι (eU.inv (Spec.map (CommRingCat.ofHom (eK.symm.toRingHom.comp
      (algebraMap Γ(X, U) p₀.asIdeal.ResidueField))) (IsLocalRing.closedPoint ℂ))) = x
    have hsp : Spec.map (CommRingCat.ofHom (eK.symm.toRingHom.comp
        (algebraMap Γ(X, U) p₀.asIdeal.ResidueField))) (IsLocalRing.closedPoint ℂ) = u₀ := by
      have hsplit : Spec.map (CommRingCat.ofHom (eK.symm.toRingHom.comp
          (algebraMap Γ(X, U) p₀.asIdeal.ResidueField))) =
          Spec.map (CommRingCat.ofHom eK.symm.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) p₀.asIdeal.ResidueField)) := by
        rw [← Spec.map_comp]; rfl
      rw [hsplit]
      change Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) p₀.asIdeal.ResidueField))
        (Spec.map (CommRingCat.ofHom eK.symm.toRingHom) (IsLocalRing.closedPoint ℂ)) = u₀
      have hpt : Spec.map (CommRingCat.ofHom eK.symm.toRingHom) (IsLocalRing.closedPoint ℂ) =
          IsLocalRing.closedPoint p₀.asIdeal.ResidueField := Subsingleton.elim _ _
      rw [hpt]
      apply PrimeSpectrum.ext
      change Ideal.comap (algebraMap Γ(X, U) p₀.asIdeal.ResidueField)
        (IsLocalRing.closedPoint p₀.asIdeal.ResidueField).asIdeal = p₀.asIdeal
      have hbot : (IsLocalRing.closedPoint p₀.asIdeal.ResidueField).asIdeal = ⊥ :=
        (Ideal.eq_bot_or_top _).resolve_right (IsLocalRing.closedPoint _).isPrime.ne_top
      rw [hbot]
      exact Ideal.ker_algebraMap_residueField p₀.asIdeal
    rw [hsp]
    have hinv : eU.inv u₀ = ⟨x, hxU⟩ := by
      change (eU.hom ≫ eU.inv) ⟨x, hxU⟩ = ⟨x, hxU⟩
      rw [eU.hom_inv_id]
      rfl
    rw [hinv]
    rfl

/-- For a section `t : Spec ℂ ⟶ Y` of `sY : Y ⟶ Spec ℂ` and any morphism `f : X ⟶ Y`,
the pullback `pullback f t` is isomorphic to the scheme-theoretic fiber `f.fiber (t pt)`. -/
noncomputable def fiberIsoPullbackOfSection {X Y : Scheme.{0}}
    (f : X ⟶ Y) (sY : Y ⟶ Spec (CommRingCat.of ℂ))
    (t : Spec (CommRingCat.of ℂ) ⟶ Y) (ht : t ≫ sY = 𝟙 (Spec (CommRingCat.of ℂ))) :
    pullback f t ≅ f.fiber (t (IsLocalRing.closedPoint ℂ)) := by
  let pt : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ
  let φ : Y.residueField (t pt) ⟶ CommRingCat.of ℂ :=
    Stacks.AlgebraicGeometry.EtaleGaloisCovering.residueFieldToField t
  have hfac : Spec.map φ ≫ Y.fromSpecResidueField (t pt) = t :=
    Stacks.AlgebraicGeometry.EtaleGaloisCovering.spec_residueFieldToField_fromSpecResidueField t
  have hcomp_sY : Spec.map φ ≫ Y.fromSpecResidueField (t pt) ≫ sY =
      𝟙 (Spec (CommRingCat.of ℂ)) := by
    rw [← Category.assoc, hfac, ht]
  let ψ : CommRingCat.of ℂ ⟶ Y.residueField (t pt) :=
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      (Y.fromSpecResidueField (t pt) ≫ sY).appTop ≫
      (Scheme.ΓSpecIso (Y.residueField (t pt))).hom
  have hψφ : ψ ≫ φ = 𝟙 (CommRingCat.of ℂ) := by
    have h := congrArg Scheme.Hom.appTop hcomp_sY
    simp only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h
    have hφ : (Spec.map φ).appTop =
        (Scheme.ΓSpecIso (Y.residueField (t pt))).hom ≫ φ ≫
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact Scheme.ΓSpecIso_naturality φ
    have h2 := congrArg (fun u => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ u ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) h
    rw [hφ] at h2
    simp only [ψ, Scheme.Hom.comp_appTop, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp] at h2 ⊢
    exact h2
  have hφ_surj : Function.Surjective φ.hom := fun z =>
    ⟨ψ.hom z, ConcreteCategory.congr_hom hψφ z⟩
  have hφ_inj : Function.Injective φ.hom := RingHom.injective φ.hom
  haveI hφ_iso : IsIso φ :=
    (ConcreteCategory.isIso_iff_bijective φ).mpr ⟨hφ_inj, hφ_surj⟩
  haveI hSpec_iso : IsIso (Spec.map φ) := inferInstance
  let eFst : pullback (pullback.snd f (Y.fromSpecResidueField (t pt))) (Spec.map φ) ≅
      pullback f (Y.fromSpecResidueField (t pt)) :=
    { hom := pullback.fst (pullback.snd f (Y.fromSpecResidueField (t pt))) (Spec.map φ)
      inv := pullback.lift (𝟙 (pullback f (Y.fromSpecResidueField (t pt))))
        (pullback.snd f (Y.fromSpecResidueField (t pt)) ≫ inv (Spec.map φ))
        (by rw [Category.id_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id])
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.condition,
            Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
      inv_hom_id := by rw [pullback.lift_fst] }
  exact (pullback.congrHom rfl hfac.symm) ≪≫
    (pullbackLeftPullbackSndIso f (Y.fromSpecResidueField (t pt)) (Spec.map φ)).symm ≪≫
    eFst

/-- The restricted universal cubic `π = «def.parameter_space_of_cubics».2.2.2` is smooth. -/
theorem cubicParameterFamily_smooth :
    Smooth «def.parameter_space_of_cubics».2.2.2 := by
  let U := «def.parameter_space_of_cubics.universal_hypersurface»
  let B : «def.parameter_space_of_cubics».1.left.Opens := «def.parameter_space_of_cubics».2.1
  let π := «def.parameter_space_of_cubics».2.2.2
  have hFlatU : Flat U.hom := «def.parameter_space_of_cubics.smooth_fiber_locus.flat»
  have hLfpU : LocallyOfFinitePresentation U.hom :=
    «def.parameter_space_of_cubics.smooth_fiber_locus.proper».2.2.2.2
  have hLfpπ : LocallyOfFinitePresentation π :=
    MorphismProperty.of_isPullback cubicParameterFamily_isPullback hLfpU
  have : LocallyOfFinitePresentation (π ≫ B.ι) := inferInstance
  have hpb := cubicParameterFamily_isPullback
  have hopen_fst : IsOpenImmersion (pullback.fst U.hom B.ι) :=
    MorphismProperty.pullback_fst (P := @IsOpenImmersion) U.hom B.ι
      (AlgebraicGeometry.Scheme.Opens.instIsOpenImmersionι B)
  rw [← Scheme.Hom.smoothLocus_eq_top_iff]
  rw [eq_top_iff]
  rintro x -
  have hx_sm : (pullback.fst U.hom B.ι) x ∈ U.hom.smoothLocus := by
    have hmem : B.ι (π x) ∈ B := (π x).2
    have hfib : Smooth (U.hom.fiberToSpecResidueField (B.ι (π x))) := hmem
    have hiff :=
      «def.parameter_space_of_cubics.smooth_fiber_locus.open_of_proper_flat.fiber_smooth_iff»
        U.hom (B.ι (π x))
    have hcomp_pt : U.hom ((pullback.fst U.hom B.ι) x) = B.ι (π x) := by
      have := congrArg (fun g => g x) hpb.w
      exact this
    exact hiff.mp hfib _ hcomp_pt
  have heq : pullback.fst U.hom B.ι ≫ U.hom = π ≫ B.ι := hpb.w
  have h1 : x ∈ (pullback.fst U.hom B.ι ≫ U.hom).smoothLocus := by
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    exact hx_sm
  have h2 : ((π ≫ B.ι).stalkMap x).hom.FormallySmooth := by
    have h1' : ((pullback.fst U.hom B.ι ≫ U.hom).stalkMap x).hom.FormallySmooth :=
      Scheme.Hom.mem_smoothLocus.mp h1
    have htr : ∀ (g₁ g₂ : «def.parameter_space_of_cubics».2.2.1 ⟶
        «def.parameter_space_of_cubics».1.left), g₁ = g₂ →
        (g₁.stalkMap x).hom.FormallySmooth → (g₂.stalkMap x).hom.FormallySmooth := by
      rintro _ _ rfl h; exact h
    exact htr _ _ heq h1'
  rw [Scheme.Hom.stalkMap_comp] at h2
  rw [Scheme.Hom.mem_smoothLocus]
  exact RingHom.FormallySmooth.respectsIso.cancel_left_isIso
    (B.ι.stalkMap (π x)) (π.stalkMap x) |>.mp h2

/-- The base `F.T` of a `CubicSurfaceFamily` has pure relative dimension `m` over `Spec ℂ`. -/
theorem cubicFamily_relativeDimension_T (F : CubicSurfaceFamily) :
    haveI : Smooth (F.toB ≫ «def.parameter_space_of_cubics».2.1.ι ≫
        «def.parameter_space_of_cubics».1.hom) := F.smooth_T
    ∃ m : ℕ, Stacks.AlgebraicGeometry.RelativeDimension
      (F.toB ≫ «def.parameter_space_of_cubics».2.1.ι ≫
        «def.parameter_space_of_cubics».1.hom) m := by
  have : AlgebraicGeometry.IsIntegral F.T := F.isIntegral_T
  have : Smooth (F.toB ≫ «def.parameter_space_of_cubics».2.1.ι ≫
      «def.parameter_space_of_cubics».1.hom) := F.smooth_T
  exact Stacks.AlgebraicGeometry.exists_relativeDimension_of_smooth_of_preconnectedSpace _

/-- The pulled-back universal cubic `p : pullback F.toB π ⟶ F.T` has relative dimension 4. -/
theorem cubicFamily_relativeDimension_p (F : CubicSurfaceFamily)
    (b₀ : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (t₀ : Spec (CommRingCat.of ℂ) ⟶ F.T) (ht₀ : t₀ ≫ F.toB = b₀.left) :
    let π := «def.parameter_space_of_cubics».2.2.2
    haveI : LocallyOfFinitePresentation π :=
      MorphismProperty.of_isPullback cubicParameterFamily_isPullback
        «def.parameter_space_of_cubics.smooth_fiber_locus.proper».2.2.2.2
    Stacks.AlgebraicGeometry.RelativeDimension (pullback.fst F.toB π) 4 := by
  intro π
  have : IsProper π :=
    MorphismProperty.of_isPullback cubicParameterFamily_isPullback
      «def.parameter_space_of_cubics.smooth_fiber_locus.proper».2.2.2.1
  have : LocallyOfFinitePresentation π :=
    MorphismProperty.of_isPullback cubicParameterFamily_isPullback
      «def.parameter_space_of_cubics.smooth_fiber_locus.proper».2.2.2.2
  have : Smooth π := cubicParameterFamily_smooth
  have : Smooth (pullback.fst F.toB π) := inferInstance
  have : IsProper (pullback.fst F.toB π) := inferInstance
  have : Flat (pullback.fst F.toB π) := inferInstance
  have : Stacks.AlgebraicGeometry.FinitePresentation (pullback.fst F.toB π) :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  have : AlgebraicGeometry.IsIntegral F.T := F.isIntegral_T
  let sT : F.T ⟶ Spec (CommRingCat.of ℂ) :=
    F.toB ≫ «def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom
  have : Smooth sT := F.smooth_T
  have hlc := Stacks.AlgebraicGeometry.isLocallyConstant_fiberDimension (pullback.fst F.toB π)
    ‹_›
  have hfib_dim : ∀ (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
      (t : Spec (CommRingCat.of ℂ) ⟶ F.T) (ht : t ≫ F.toB = b.left),
      Nonempty ((pullback.fst F.toB π).fiber (t (IsLocalRing.closedPoint ℂ)) ≅
        (cubicFiberX b).left) := by
    intro b t ht
    have htC : t ≫ sT = 𝟙 (Spec (CommRingCat.of ℂ)) := by
      simp only [sT, ← Category.assoc, ht]
      exact Over.w b
    have e1 := (fiberIsoPullbackOfSection (pullback.fst F.toB π) sT t htC).symm
    have e2 : pullback (pullback.fst F.toB π) t ≅ pullback π b.left :=
      pullbackSymmetry (pullback.fst F.toB π) t ≪≫
        pullbackRightPullbackFstIso F.toB π t ≪≫
        pullbackSymmetry (t ≫ F.toB) π ≪≫
        pullback.congrHom rfl ht
    exact ⟨e1 ≪≫ e2⟩
  have hdim_t₀ : Stacks.AlgebraicGeometry.Scheme.Hom.fiberDimension (pullback.fst F.toB π)
      (t₀ (IsLocalRing.closedPoint ℂ)) = (4 : WithBot ℕ∞) := by
    obtain ⟨e⟩ := hfib_dim b₀ t₀ ht₀
    have hXdim : topologicalKrullDim (cubicFiberX b₀).left = (4 : WithBot ℕ∞) := by
      have : AlgebraicGeometry.IsIntegral (cubicFiberX b₀).left := (cubicFiberGeometry b₀).2.2.1
      have : SmoothOfRelativeDimension 4 (cubicFiberX b₀).hom :=
        (cubicFiberGeometry b₀).2.2.2.2.2.2.2
      exact Stacks.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
        (cubicFiberX b₀).hom 4
    change topologicalKrullDim ((pullback.fst F.toB π).fiber (t₀ (IsLocalRing.closedPoint ℂ))) = _
    rw [(Scheme.homeoOfIso e).isHomeomorph.topologicalKrullDim_eq, hXdim]
  intro s _
  have hdim_s : topologicalKrullDim ((pullback.fst F.toB π).fiber s) = (4 : WithBot ℕ∞) := by
    have hconst := congrFun (hlc.eq_const s) (t₀ (IsLocalRing.closedPoint ℂ))
    exact hconst.symm.trans hdim_t₀
  refine ⟨?_, hdim_s⟩
  refine Stacks.AlgebraicGeometry.equidimensional_of_constant_fiber_local_dimension
    (F.T.residueField s) ((pullback.fst F.toB π).fiber s)
    ((pullback.fst F.toB π).fiberToSpecResidueField s) (d := 4) fun w => ?_
  have hle : Stacks.topologicalKrullDimAt ((pullback.fst F.toB π).fiber s) w ≤ (4 : WithBot ℕ∞) := by
    rw [← hdim_s]
    obtain ⟨U, _, _, hU⟩ := (Stacks.topologicalKrullDimAt_isLeast _ w).1
    rw [hU]
    exact Topology.IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le
  by_contra hne
  have hlt : Stacks.topologicalKrullDimAt ((pullback.fst F.toB π).fiber s) w < (4 : WithBot ℕ∞) :=
    lt_of_le_of_ne hle hne
  have hle3 : Stacks.topologicalKrullDimAt ((pullback.fst F.toB π).fiber s) w ≤ (3 : WithBot ℕ∞) := by
    have hnb := Stacks.topologicalKrullDimAt_ne_bot w
    cases hd : Stacks.topologicalKrullDimAt ((pullback.fst F.toB π).fiber s) w with
    | bot => exact absurd hd hnb
    | coe d =>
      cases d with
      | top =>
        rw [hd] at hle
        exact absurd (top_le_iff.mp (WithBot.coe_le_coe.mp hle)) (ENat.natCast_ne_top 4)
      | coe n =>
        rw [hd] at hlt
        have hn : n < 4 := ENat.natCast_lt_natCast.mp (WithBot.coe_lt_coe.mp hlt)
        have h3 : n ≤ 3 := by omega
        exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr h3)
  let Xpb : Scheme.{0} := Limits.pullback F.toB π
  let p : Xpb ⟶ F.T := pullback.fst F.toB π
  let U : Set Xpb :=
    {x | Stacks.topologicalKrullDimAt (p.fiber (p x)) (p.asFiber x) ≤ (3 : WithBot ℕ∞)}
  have hUopen : IsOpen U := Stacks.AlgebraicGeometry.isOpen_setOf_fiberDimensionAt_le p 3
  have hUne : U.Nonempty := by
    refine ⟨p.fiberι s w, ?_⟩
    have hps : p (p.fiberι s w) = s := by
      have hcond : p (p.fiberι s w) =
          (F.T.fromSpecResidueField s) (p.fiberToSpecResidueField s w) :=
        congrArg (fun g => g w) (pullback.condition (f := p) (g := F.T.fromSpecResidueField s))
      rw [hcond]
      exact Set.mem_singleton_iff.mp (F.T.range_fromSpecResidueField s ▸ Set.mem_range_self _)
    have htrans : ∀ (s₁ : F.T) (hs₁ : s₁ = s) (w₁ : p.fiber s₁), hs₁ ▸ w₁ = w →
        Stacks.topologicalKrullDimAt (p.fiber s₁) w₁ ≤ (3 : WithBot ℕ∞) := by
      rintro _ rfl _ rfl
      exact hle3
    exact htrans (p (p.fiberι s w)) hps (p.asFiber (p.fiberι s w))
      (Stacks.AlgebraicGeometry.Scheme.Hom.cast_asFiber_fiberι p s w hps)
  have : JacobsonSpace (Spec (CommRingCat.of ℂ)) := inferInstance
  have : LocallyOfFiniteType (p ≫ sT) := inferInstance
  have : JacobsonSpace Xpb := LocallyOfFiniteType.jacobsonSpace (p ≫ sT)
  obtain ⟨y₀, hy₀U, hy₀cl⟩ :=
    (jacobsonSpace_iff_locallyClosed.mp inferInstance) U hUne hUopen.isLocallyClosed
  obtain ⟨σ, hσ1, hσ2⟩ := exists_complexSection_of_isClosed_singleton (p ≫ sT) hy₀cl
  let t₁ : Spec (CommRingCat.of ℂ) ⟶ F.T := σ ≫ p
  let b₁ : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)) :=
    Over.homMk (t₁ ≫ F.toB) (by simpa [t₁, sT, Category.assoc] using hσ1)
  obtain ⟨e₁⟩ := hfib_dim b₁ t₁ rfl
  have hInt1 : AlgebraicGeometry.IsIntegral (cubicFiberX b₁).left := (cubicFiberGeometry b₁).2.2.1
  have hDim1 : topologicalKrullDim (cubicFiberX b₁).left = (4 : WithBot ℕ∞) := by
    have : SmoothOfRelativeDimension 4 (cubicFiberX b₁).hom :=
      (cubicFiberGeometry b₁).2.2.2.2.2.2.2
    exact Stacks.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (cubicFiberX b₁).hom 4
  have ht₁_pt : t₁ (IsLocalRing.closedPoint ℂ) = p y₀ := by
    rw [← hσ2]; rfl
  have hPre_fib : PreirreducibleSpace (p.fiber (p y₀)) := by
    rw [← ht₁_pt]
    exact ⟨fun U V hU hV ⟨u, _, hu⟩ ⟨v, _, hv⟩ => by
      let eH := Scheme.homeoOfIso e₁
      obtain ⟨z, _, hzU, hzV⟩ := PreirreducibleSpace.isPreirreducible_univ
        (eH '' U) (eH '' V) (eH.isOpenMap U hU) (eH.isOpenMap V hV)
        ⟨eH u, trivial, u, hu, rfl⟩ ⟨eH v, trivial, v, hv, rfl⟩
      obtain ⟨u', hu', hzu⟩ := hzU
      obtain ⟨v', hv', hzv⟩ := hzV
      exact ⟨u', trivial, hu', eH.injective (hzu.trans hzv.symm) ▸ hv'⟩⟩
  have hDim_fib : topologicalKrullDim (p.fiber (p y₀)) = (4 : WithBot ℕ∞) := by
    rw [← ht₁_pt, (Scheme.homeoOfIso e₁).isHomeomorph.topologicalKrullDim_eq, hDim1]
  have hloc4 : Stacks.topologicalKrullDimAt (p.fiber (p y₀)) (p.asFiber y₀) = (4 : WithBot ℕ∞) := by
    refine Stacks.AlgebraicGeometry.fiber_local_dimension_eq_of_equidimensional
      (F.T.residueField (p y₀)) (p.fiber (p y₀)) (p.fiberToSpecResidueField (p y₀))
      (Stacks.TopologicalSpace.Equidimensional.of_preirreducibleSpace (p.fiber (p y₀))) hDim_fib _
  have h4le3 : ((4 : ℕ) : WithBot ℕ∞) ≤ ((3 : ℕ) : WithBot ℕ∞) := by
    change (4 : WithBot ℕ∞) ≤ (3 : WithBot ℕ∞)
    rw [← hloc4]
    exact hy₀U
  have h4le3' : (4 : ℕ) ≤ 3 := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp h4le3)
  omega

/-- The flat surface family `a = F.i ≫ pullback.fst F.toB π : F.W ⟶ F.T` has relative
dimension 2. -/
theorem cubicFamily_relativeDimension_a (F : CubicSurfaceFamily)
    (b₀ : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (t₀ : Spec (CommRingCat.of ℂ) ⟶ F.T) (ht₀ : t₀ ≫ F.toB = b₀.left) :
    let π := «def.parameter_space_of_cubics».2.2.2
    let a := F.i ≫ pullback.fst F.toB π
    haveI : LocallyOfFinitePresentation π :=
      MorphismProperty.of_isPullback cubicParameterFamily_isPullback
        «def.parameter_space_of_cubics.smooth_fiber_locus.proper».2.2.2.2
    haveI : IsClosedImmersion F.i := F.isClosedImmersion_i
    Stacks.AlgebraicGeometry.RelativeDimension a 2 := by
  intro π a
  have : IsProper π :=
    MorphismProperty.of_isPullback cubicParameterFamily_isPullback
      «def.parameter_space_of_cubics.smooth_fiber_locus.proper».2.2.2.1
  have : LocallyOfFinitePresentation π :=
    MorphismProperty.of_isPullback cubicParameterFamily_isPullback
      «def.parameter_space_of_cubics.smooth_fiber_locus.proper».2.2.2.2
  have : IsClosedImmersion F.i := F.isClosedImmersion_i
  have : AlgebraicGeometry.IsIntegral F.T := F.isIntegral_T
  let sT : F.T ⟶ Spec (CommRingCat.of ℂ) :=
    F.toB ≫ «def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom
  have : Smooth sT := F.smooth_T
  have : IsLocallyNoetherian F.T := LocallyOfFiniteType.isLocallyNoetherian sT
  have : IsLocallyNoetherian (pullback F.toB π) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst F.toB π)
  have : IsProper a := inferInstanceAs (IsProper (F.i ≫ pullback.fst F.toB π))
  have : Flat a := F.flat
  have : LocallyOfFinitePresentation a :=
    inferInstanceAs (LocallyOfFinitePresentation (F.i ≫ pullback.fst F.toB π))
  have : Stacks.AlgebraicGeometry.FinitePresentation a :=
    ⟨inferInstance, inferInstance, inferInstance⟩
  have hlc := Stacks.AlgebraicGeometry.isLocallyConstant_fiberDimension a ‹_›
  have htC₀ : t₀ ≫ sT = 𝟙 (Spec (CommRingCat.of ℂ)) := by
    simp only [sT, ← Category.assoc, ht₀]
    exact Over.w b₀
  have hdim_t₀ : Stacks.AlgebraicGeometry.Scheme.Hom.fiberDimension a
      (t₀ (IsLocalRing.closedPoint ℂ)) = (2 : WithBot ℕ∞) := by
    have e₀ := fiberIsoPullbackOfSection a sT t₀ htC₀
    change topologicalKrullDim (a.fiber (t₀ (IsLocalRing.closedPoint ℂ))) = _
    rw [← (Scheme.homeoOfIso e₀).isHomeomorph.topologicalKrullDim_eq]
    exact (F.fiber_integral t₀ htC₀).2
  intro s _
  have hdim_s : topologicalKrullDim (a.fiber s) = (2 : WithBot ℕ∞) := by
    have hconst := congrFun (hlc.eq_const s) (t₀ (IsLocalRing.closedPoint ℂ))
    exact hconst.symm.trans hdim_t₀
  refine ⟨?_, hdim_s⟩
  refine Stacks.AlgebraicGeometry.equidimensional_of_constant_fiber_local_dimension
    (F.T.residueField s) (a.fiber s) (a.fiberToSpecResidueField s) (d := 2) fun w => ?_
  have hle : Stacks.topologicalKrullDimAt (a.fiber s) w ≤ (2 : WithBot ℕ∞) := by
    rw [← hdim_s]
    obtain ⟨U, _, _, hU⟩ := (Stacks.topologicalKrullDimAt_isLeast _ w).1
    rw [hU]
    exact Topology.IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le
  by_contra hne
  have hlt : Stacks.topologicalKrullDimAt (a.fiber s) w < (2 : WithBot ℕ∞) :=
    lt_of_le_of_ne hle hne
  have hle1 : Stacks.topologicalKrullDimAt (a.fiber s) w ≤ (1 : WithBot ℕ∞) := by
    have hnb := Stacks.topologicalKrullDimAt_ne_bot w
    cases hd : Stacks.topologicalKrullDimAt (a.fiber s) w with
    | bot => exact absurd hd hnb
    | coe d =>
      cases d with
      | top =>
        rw [hd] at hle
        exact absurd (top_le_iff.mp (WithBot.coe_le_coe.mp hle)) (ENat.natCast_ne_top 2)
      | coe n =>
        rw [hd] at hlt
        have hn : n < 2 := ENat.natCast_lt_natCast.mp (WithBot.coe_lt_coe.mp hlt)
        have h1 : n ≤ 1 := by omega
        exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr h1)
  let U : Set F.W :=
    {x : F.W | Stacks.topologicalKrullDimAt (a.fiber (a x)) (a.asFiber x) ≤ (1 : WithBot ℕ∞)}
  have hUopen : IsOpen U := Stacks.AlgebraicGeometry.isOpen_setOf_fiberDimensionAt_le a 1
  have hUne : U.Nonempty := by
    refine ⟨a.fiberι s w, ?_⟩
    have has : a (a.fiberι s w) = s := by
      have hcond : a (a.fiberι s w) =
          (F.T.fromSpecResidueField s) (a.fiberToSpecResidueField s w) :=
        congrArg (fun g => g w) (pullback.condition (f := a) (g := F.T.fromSpecResidueField s))
      rw [hcond]
      exact Set.mem_singleton_iff.mp (F.T.range_fromSpecResidueField s ▸ Set.mem_range_self _)
    have htrans : ∀ (s₁ : F.T) (hs₁ : s₁ = s) (w₁ : a.fiber s₁), hs₁ ▸ w₁ = w →
        Stacks.topologicalKrullDimAt (a.fiber s₁) w₁ ≤ (1 : WithBot ℕ∞) := by
      rintro _ rfl _ rfl
      exact hle1
    exact htrans (a (a.fiberι s w)) has (a.asFiber (a.fiberι s w))
      (Stacks.AlgebraicGeometry.Scheme.Hom.cast_asFiber_fiberι a s w has)
  have : JacobsonSpace (Spec (CommRingCat.of ℂ)) := inferInstance
  have : LocallyOfFiniteType (a ≫ sT) := inferInstance
  have : JacobsonSpace F.W := LocallyOfFiniteType.jacobsonSpace (a ≫ sT)
  obtain ⟨y₀, hy₀U, hy₀cl⟩ :=
    (jacobsonSpace_iff_locallyClosed.mp inferInstance) U hUne hUopen.isLocallyClosed
  obtain ⟨σ, hσ1, hσ2⟩ := exists_complexSection_of_isClosed_singleton (a ≫ sT) hy₀cl
  let t₁ : Spec (CommRingCat.of ℂ) ⟶ F.T := σ ≫ a
  have ht₁ : t₁ ≫ sT = 𝟙 (Spec (CommRingCat.of ℂ)) := by
    simpa [t₁, Category.assoc] using hσ1
  obtain ⟨hInt1, hDim1⟩ := F.fiber_integral t₁ ht₁
  have ht₁_pt : t₁ (IsLocalRing.closedPoint ℂ) = a y₀ := by
    rw [← hσ2]; rfl
  have e₁ := fiberIsoPullbackOfSection a sT t₁ ht₁
  have hPre_fib : PreirreducibleSpace (a.fiber (a y₀)) := by
    rw [← ht₁_pt]
    exact ⟨fun U V hU hV ⟨u, _, hu⟩ ⟨v, _, hv⟩ => by
      let eH := Scheme.homeoOfIso e₁.symm
      obtain ⟨z, _, hzU, hzV⟩ := PreirreducibleSpace.isPreirreducible_univ
        (eH '' U) (eH '' V) (eH.isOpenMap U hU) (eH.isOpenMap V hV)
        ⟨eH u, trivial, u, hu, rfl⟩ ⟨eH v, trivial, v, hv, rfl⟩
      obtain ⟨u', hu', hzu⟩ := hzU
      obtain ⟨v', hv', hzv⟩ := hzV
      exact ⟨u', trivial, hu', eH.injective (hzu.trans hzv.symm) ▸ hv'⟩⟩
  have hDim_fib : topologicalKrullDim (a.fiber (a y₀)) = (2 : WithBot ℕ∞) := by
    rw [← ht₁_pt, ← (Scheme.homeoOfIso e₁).isHomeomorph.topologicalKrullDim_eq, hDim1]
  have hloc2 : Stacks.topologicalKrullDimAt (a.fiber (a y₀)) (a.asFiber y₀) = (2 : WithBot ℕ∞) :=
    Stacks.AlgebraicGeometry.fiber_local_dimension_eq_of_equidimensional
      (F.T.residueField (a y₀)) (a.fiber (a y₀)) (a.fiberToSpecResidueField (a y₀))
      (Stacks.TopologicalSpace.Equidimensional.of_preirreducibleSpace (a.fiber (a y₀))) hDim_fib _
  have h2le1 : ((2 : ℕ) : WithBot ℕ∞) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
    change (2 : WithBot ℕ∞) ≤ (1 : WithBot ℕ∞)
    rw [← hloc2]
    exact hy₀U
  have h2le1' : (2 : ℕ) ≤ 1 := ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp h2le1)
  omega

end HodgeAtoms
