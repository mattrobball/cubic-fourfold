module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_stable_evaluation
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_good_pair
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_open_bundle
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.equiv_pullback_bijective
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.fiberwise_equiv_flat_zero
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.open_restriction_over_field
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
import HodgeAtoms.Nodes.«def».chow.vector_bundle_homotopy
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_fields
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.two_fibre_product_replace_factor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.equivalence_invariance
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- For a stable good pair `a` whose complement codimension exceeds `dim M - n`, flat pullback
along the projection `a.mixed q → [W/T] → M` (through the fibrewise equivalence `e`) is flat of
pure relative dimension `a.pair.dimension` and bijective on rational Chow groups in degree `n`.
This is the one new fact needed for `equivariantChowTorsorComparison_exists`: the projection
factors, up to equivalence, as an open substack of the associated vector bundle over `M` followed
by the bundle projection, and the complement has no cycles in degree `n + a.pair.dimension` by
the codimension hypothesis. -/
private theorem torsorPullback_bijective
    (W : AffineEquivariantDMStack k r) (M : StackOver S) (hM : IsSeparatedDMFiniteType M)
    (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (e : StackOver.Hom (stackActionQuotient T W.stack W.action) M)
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence) (n : ℤ)
    (a : EdidinGrahamStablePair (K := k) r (n + r) W.toStackOver.chowDimension)
    (hcod : M.chowDimension - n < a.codim) :
    let q := stackActionQuotientForget T W.stack W.action
    let p := @CategoryStruct.comp (Over (schemeStack S)) _
      (a.mixed q).toOver (stackActionQuotient T W.stack W.action).toOver M.toOver
      (a.toQuotient q) e
    ∃ (hf : IsFlatMorphismDMStacks p.left)
      (hd : IsPureRelativeDimensionDMStacks p.left a.pair.dimension),
      Function.Bijective (rationalChowFlatPullback
        ((W.comparisons (n + r)).mixedDM a) hM p hf a.pair.dimension hd n) := by
  intro q p
  classical
  have hReindexBij : ∀ {Z' : StackInGroupoids.{u}} {m₁ m₂ : ℤ} (heq : m₁ = m₂),
      Function.Bijective (rationalChowReindex (X := Z') heq) := by
    intro Z' m₁ m₂ heq; subst heq; exact Function.bijective_id
  have heEquiv : e.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mpr (fun U => he (Opposite.op U))
  obtain ⟨qM, ψ, ψInv, hψEq, hψInvEq, -, ⟨hψ1⟩, ⟨hψ2⟩, ⟨hcellψ⟩⟩ :=
    exists_twoFibreProduct_replace_factor q a.classifying e heEquiv
  have dm_of_equiv : ∀ {Z₁ Z₂ : StackOver S} (f : StackOver.Hom Z₁ Z₂),
      f.left.IsFiberwiseEquiv → IsSeparatedDMFiniteType Z₂ →
      IsSeparatedDMFiniteType Z₁ := by
    intro Z₁ Z₂ f hf hZ₂
    have hEqv := equivalence_invariance f hf
    have hAlg₂ : IsAlgebraicStack Z₂.X := hZ₂.1.isAlgebraicStack
    have hDiag₂ := (dm_etale_atlas_criterion Z₂.X hAlg₂).mpr hZ₂.1
    have hDiag₁ := hEqv.2.1.mpr ⟨hAlg₂, hDiag₂⟩
    exact ⟨(dm_etale_atlas_criterion Z₁.X hDiag₁.1).mp hDiag₁.2,
      hEqv.2.2.1.mpr hZ₂.2.1, hEqv.1.mpr hZ₂.2.2⟩
  have hMixedM : IsSeparatedDMFiniteType (a.mixed qM) :=
    dm_of_equiv ψInv hψInvEq ((W.comparisons (n + r)).mixedDM a)
  obtain ⟨ℳ, bundle, Z₀, em, emInv, ⟨iso1⟩, ⟨iso2⟩, ⟨cellM⟩, noCycles⟩ :=
    torsorOpenBundle_exists hM qM a n hcod
  let V := bundleTotalSpace hM.1 bundle
  let U := (Z₀.openComplement V).1
  let j := (Z₀.openComplement V).2
  let πV := bundleProj hM.1 bundle
  have hV : IsSeparatedDMFiniteType V :=
    bundleTotalSpace_isSeparatedDMFiniteType_overBase M hM a.pair.dimension ℳ bundle
  obtain ⟨hπFlat, hπDim⟩ :=
    bundleProjection_flatPureRelativeDimension_overBase M hM a.pair.dimension ℳ bundle
  have hπBij : ∀ kk : ℤ, Function.Bijective
      (rationalChowFlatPullback hV hM πV hπFlat a.pair.dimension hπDim kk) :=
    fun kk => rationalChowVectorBundleHomotopy M hM a.pair.dimension ℳ bundle
      hV hπFlat hπDim kk
  obtain ⟨hU, hjFlat, hjDim, hjBij⟩ :=
    stackChowOpenRestriction_bijective_overField V hV Z₀ (n + a.pair.dimension) noCycles
  obtain ⟨hemFlat, hemDim, hemBij⟩ :=
    flatPullback_bijective_of_mutualTwoIso hMixedM hU em emInv iso1 iso2
  let jπ : StackOver.Hom U M :=
    Over.homMk (j.left ≫ πV.left) (by rw [Category.assoc, Over.w πV, Over.w j])
  obtain ⟨hjπFlat, hjπDim, hjπComp⟩ := rationalChowFlatPullback_comp_zero
    hU hV hM j πV hjFlat hπFlat a.pair.dimension hjDim hπDim
  let emjπ : StackOver.Hom (a.mixed qM) M :=
    Over.homMk (em.left ≫ jπ.left) (by rw [Category.assoc, Over.w jπ, Over.w em])
  obtain ⟨hemjπFlat, hemjπDim, hemjπComp⟩ := rationalChowFlatPullback_comp_zero
    hMixedM hU hM em jπ hemFlat hjπFlat a.pair.dimension hemDim hjπDim
  have htoFlat : IsFlatMorphismDMStacks (a.toQuotient qM).left :=
    dmStacks_iso_transfer_flat cellM hemjπFlat
  have htoDim : IsPureRelativeDimensionDMStacks (a.toQuotient qM).left a.pair.dimension :=
    dmStacks_iso_transfer_pure cellM hemjπDim
  have htoBij : Function.Bijective
      (rationalChowFlatPullback hMixedM hM (a.toQuotient qM) htoFlat
        a.pair.dimension htoDim n) := by
    have hIsoInv : rationalChowFlatPullback hMixedM hM (a.toQuotient qM) htoFlat
          a.pair.dimension htoDim n =
        rationalChowFlatPullback hMixedM hM emjπ hemjπFlat a.pair.dimension hemjπDim n :=
      dmFlatPullbackIsoInvariance hMixedM hM (a.toQuotient qM) emjπ cellM.symm
        htoFlat hemjπFlat a.pair.dimension htoDim hemjπDim n
    have hfun : (rationalChowFlatPullback hMixedM hM (a.toQuotient qM) htoFlat
          a.pair.dimension htoDim n : rationalChowGroup M.X n → _) =
        (rationalChowReindex (X := (a.mixed qM).X)
          (Int.add_zero (n + (a.pair.dimension : ℤ)))).comp
          ((rationalChowFlatPullback hMixedM hU em hemFlat 0 hemDim
            (n + a.pair.dimension)).comp
            (((rationalChowReindex (X := U.X) (Int.add_zero (n + a.pair.dimension))).comp
              (rationalChowFlatPullback hU hV j hjFlat 0 hjDim
                (n + a.pair.dimension))).comp
              (rationalChowFlatPullback hV hM πV hπFlat a.pair.dimension hπDim n))) := by
      funext z
      rw [hIsoInv]
      change _ = rationalChowReindex (Int.add_zero (n + (a.pair.dimension : ℤ)))
        (rationalChowFlatPullback hMixedM hU em hemFlat 0 hemDim (n + a.pair.dimension)
          (rationalChowReindex (Int.add_zero (n + (a.pair.dimension : ℤ)))
            (rationalChowFlatPullback hU hV j hjFlat 0 hjDim (n + a.pair.dimension)
              (rationalChowFlatPullback hV hM πV hπFlat a.pair.dimension hπDim n z))))
      rw [← hjπComp n z, ← hemjπComp n z]
    rw [hfun]
    exact (hReindexBij (Z' := (a.mixed qM).X) (Int.add_zero (n + (a.pair.dimension : ℤ)))).comp ((hemBij (n + a.pair.dimension)).comp (hjBij.comp (hπBij n)))
  obtain ⟨hψFlat, hψDim⟩ :=
    (fiberwiseEquiv_spaceRep_and_flatZero (a.mixed q).X.isGroupoid (a.mixed qM).X.isGroupoid
      ψ.left (fun b => (StackInGroupoids.Hom.isFiberwiseEquiv_iff ψ.left).mp hψEq
        (Opposite.unop b))).2.2
  obtain ⟨hψBijFlat, hψBijDim, hψBij⟩ :=
    flatPullback_bijective_of_mutualTwoIso ((W.comparisons (n + r)).mixedDM a) hMixedM
      ψ ψInv hψ1 hψ2
  obtain ⟨hψπFlat, hψπDim, hψπComp⟩ := rationalChowFlatPullback_comp
    ((W.comparisons (n + r)).mixedDM a) hMixedM hM ψ (a.toQuotient qM)
    hψFlat htoFlat 0 a.pair.dimension hψDim htoDim n
  let ψtoQM : StackOver.Hom (a.mixed q) M :=
    @CategoryStruct.comp (Over (schemeStack S)) _
      (a.mixed q).toOver (a.mixed qM).toOver M.toOver ψ (a.toQuotient qM)
  have hcellp : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (a.mixed q).X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp ψ.left (a.toQuotient qM).left) p.left :=
    hcellψ
  have hf : IsFlatMorphismDMStacks p.left := dmStacks_iso_transfer_flat hcellp hψπFlat
  have hd : IsPureRelativeDimensionDMStacks p.left a.pair.dimension :=
    dmStacks_iso_transfer_pure hcellp hψπDim
  refine ⟨hf, hd, ?_⟩
  have hIsoInvp : rationalChowFlatPullback ((W.comparisons (n + r)).mixedDM a) hM p hf
        a.pair.dimension hd n =
      rationalChowFlatPullback ((W.comparisons (n + r)).mixedDM a) hM ψtoQM hψπFlat
        a.pair.dimension hψπDim n :=
    dmFlatPullbackIsoInvariance ((W.comparisons (n + r)).mixedDM a) hM p ψtoQM
      hcellp.symm hf hψπFlat a.pair.dimension hd hψπDim n
  rw [hIsoInvp]
  have hfun : (fun z => rationalChowReindex
        (show n + ((a.pair.dimension + 0 : ℕ) : ℤ) =
          (n + (a.pair.dimension : ℤ)) + ((0 : ℕ) : ℤ) by omega)
        (rationalChowFlatPullback ((W.comparisons (n + r)).mixedDM a) hM ψtoQM hψπFlat
          (a.pair.dimension + 0) hψπDim n z)) =
      (fun z => rationalChowFlatPullback ((W.comparisons (n + r)).mixedDM a) hMixedM ψ
        hψBijFlat 0 hψBijDim (n + a.pair.dimension)
        (rationalChowFlatPullback hMixedM hM (a.toQuotient qM) htoFlat
          a.pair.dimension htoDim n z)) := by
    funext z
    exact hψπComp z
  have hbij : Function.Bijective (fun z => rationalChowReindex
        (show n + ((a.pair.dimension + 0 : ℕ) : ℤ) =
          (n + (a.pair.dimension : ℤ)) + ((0 : ℕ) : ℤ) by omega)
        (rationalChowFlatPullback ((W.comparisons (n + r)).mixedDM a) hM ψtoQM hψπFlat
          (a.pair.dimension + 0) hψπDim n z)) := by
    rw [hfun]
    exact (hψBij (n + a.pair.dimension)).comp htoBij
  exact ⟨Function.Injective.of_comp hbij.injective, fun y => by
    obtain ⟨x, hx⟩ := hbij.surjective (rationalChowReindex _ y)
    exact ⟨x, (hReindexBij _).injective hx⟩⟩

/-- When the quotient of a split-torus action is equivalent to a separated finite-type
DM stack (M), flat pullback from (M) identifies its rational Chow groups with the
equivariant groups of the acted-on stack with a shift by the rank of the torus. -/
@[blueprint "equivariant_chow_torsor_comparison"]
theorem equivariantChowTorsorComparison_exists
    (W : AffineEquivariantDMStack k r) (M : StackOver S) (hM : IsSeparatedDMFiniteType M)
    (hW : Nonempty (GeometricPoint W.toStackOver.X))
    (e : StackOver.Hom (stackActionQuotient T W.stack W.action) M)
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence) (n : ℤ) :
    ∃ F : rationalChowGroup M.X n ≃ₗ[ℚ] EquivariantChowGroup W (n + r),
      ∀ a : EdidinGrahamStablePair (K := k) r (n + r) W.toStackOver.chowDimension,
        M.chowDimension - n < a.codim →
        let q := stackActionQuotientForget T W.stack W.action
        let p := @CategoryStruct.comp (Over (schemeStack S)) _
          (a.mixed q).toOver (stackActionQuotient T W.stack W.action).toOver M.toOver
          (a.toQuotient q) e
        ∃ (hf : IsFlatMorphismDMStacks p.left)
          (hd : IsPureRelativeDimensionDMStacks p.left a.pair.dimension),
          let pull := rationalChowFlatPullback
            ((W.comparisons (n + r)).mixedDM a) hM p hf a.pair.dimension hd n
          (equivariantChowEval W (n + r) hW a).toLinearMap.comp F.toLinearMap =
            (rationalChowReindex (by omega :
              n + (a.pair.dimension : ℤ) = (n + r) + a.pair.dimension - r)).comp pull := by
  classical
  have hReindexBij : ∀ {Z' : StackInGroupoids.{u}} {m₁ m₂ : ℤ} (heq : m₁ = m₂),
      Function.Bijective (rationalChowReindex (X := Z') heq) := by
    intro Z' m₁ m₂ heq; subst heq; exact Function.bijective_id
  have hReindexPB : ∀ {P Qd : StackOver S} (hP : IsSeparatedDMFiniteType P)
      (hQd : IsSeparatedDMFiniteType Qd) (f : StackOver.Hom P Qd)
      (hf' : IsFlatMorphismDMStacks f.left) (nn : ℕ)
      (hn : IsPureRelativeDimensionDMStacks f.left nn) {m₁ m₂ : ℤ} (hm : m₁ = m₂)
      (z : rationalChowGroup Qd.X m₁),
      rationalChowFlatPullback hP hQd f hf' nn hn m₂ (rationalChowReindex hm z) =
        rationalChowReindex (congrArg (· + (nn : ℤ)) hm)
          (rationalChowFlatPullback hP hQd f hf' nn hn m₁ z) := by
    intro P Qd hP hQd f hf' nn hn m₁ m₂ hm z
    subst hm
    rfl
  have hDimCastPB : ∀ {P Qd : StackOver S} (hP : IsSeparatedDMFiniteType P)
      (hQd : IsSeparatedDMFiniteType Qd) (f : StackOver.Hom P Qd)
      (hf' : IsFlatMorphismDMStacks f.left) {nn₁ nn₂ : ℕ}
      (hn₂ : IsPureRelativeDimensionDMStacks f.left nn₂)
      (hn₁ : IsPureRelativeDimensionDMStacks f.left nn₁) (hdd : nn₁ = nn₂) (kk : ℤ)
      (z : rationalChowGroup Qd.X kk),
      rationalChowFlatPullback hP hQd f hf' nn₂ hn₂ kk z =
        rationalChowReindex (congrArg (fun nn : ℕ => kk + (nn : ℤ)) hdd)
          (rationalChowFlatPullback hP hQd f hf' nn₁ hn₁ kk z) := by
    intro P Qd hP hQd f hf' nn₁ nn₂ hn₂ hn₁ hdd kk z
    subst hdd
    rfl
  have hReindexComp : ∀ {Z' : StackInGroupoids.{u}} {m₁ m₂ m₃ : ℤ} (h₁ : m₁ = m₂)
      (h₂ : m₂ = m₃) (z : rationalChowGroup Z' m₁),
      rationalChowReindex h₂ (rationalChowReindex h₁ z) =
        rationalChowReindex (h₁.trans h₂) z := by
    intro Z' m₁ m₂ m₃ h₁ h₂ z
    subst h₁; subst h₂; rfl
  -- Choose one stable pair `a₀` in range and define `F` from it.
  obtain ⟨c, hcM, hcSt⟩ : ∃ c : ℕ, M.chowDimension - n < (c : ℤ) ∧
      W.toStackOver.chowDimension - (n + r) < (c : ℤ) :=
    ⟨(max (M.chowDimension - n) (W.toStackOver.chowDimension - (n + r))).toNat + 1,
      by omega, by omega⟩
  obtain ⟨a0pair, a0class, -, a0classifies⟩ :=
    edidinGrahamStandardGoodPair_exists (K := k) r c
  let a0 : EdidinGrahamStablePair (K := k) r (n + r) W.toStackOver.chowDimension :=
    ⟨c, hcSt, a0pair, a0class, a0classifies⟩
  have hcod0 : M.chowDimension - n < a0.codim := hcM
  obtain ⟨hf0, hd0, hbij0⟩ := torsorPullback_bijective W M hM hW e he n a0 hcod0
  let q := stackActionQuotientForget T W.stack W.action
  let p0 : StackOver.Hom (a0.mixed q) M :=
    @CategoryStruct.comp (Over (schemeStack S)) _
      (a0.mixed q).toOver (stackActionQuotient T W.stack W.action).toOver M.toOver
      (a0.toQuotient q) e
  have hm0 : n + (a0.pair.dimension : ℤ) = (n + r) + a0.pair.dimension - r := by omega
  let F0 : rationalChowGroup M.X n ≃ₗ[ℚ] EquivariantChowGroup W (n + r) :=
    (LinearEquiv.ofBijective
      ((rationalChowReindex (X := (a0.mixed q).X) hm0).comp
        (rationalChowFlatPullback ((W.comparisons (n + r)).mixedDM a0) hM p0 hf0
          a0.pair.dimension hd0 n))
      ((hReindexBij (Z' := (a0.mixed q).X) hm0).comp hbij0)).trans
      (equivariantChowEval W (n + r) hW a0).symm
  have hEval_apply : ∀ (m : ℤ) (b : EdidinGrahamStablePair (K := k) r m
        W.toStackOver.chowDimension) (z : EquivariantChowGroup W m),
      equivariantChowEval W m hW b z = z.val b := fun m b z => rfl
  refine ⟨F0, ?_⟩
  intro a hcod
  obtain ⟨hf, hd, -⟩ := torsorPullback_bijective W M hM hW e he n a hcod
  let pa : StackOver.Hom (a.mixed q) M :=
    @CategoryStruct.comp (Over (schemeStack S)) _
      (a.mixed q).toOver (stackActionQuotient T W.stack W.action).toOver M.toOver
      (a.toQuotient q) e
  have hma : n + (a.pair.dimension : ℤ) = (n + r) + a.pair.dimension - r := by omega
  refine ⟨hf, hd, ?_⟩
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  let h := W.comparisons (n + r)
  have hfstBij : ∀ b₁ b₂ : EdidinGrahamStablePair (K := k) r (n + r)
        W.toStackOver.chowDimension, Function.Bijective (h.fstPullback b₁ b₂) := by
    obtain ⟨h₀, hh₀⟩ := equivariantChow_stableEvaluation r W.stack W.action W.isDM (n + r)
    obtain ⟨hfst, -, -⟩ := hh₀ hW
    exact hfst
  let y : EquivariantChowGroup W (n + r) := F0 x
  have hy0 : y.val a0 =
      rationalChowReindex (X := (a0.mixed q).X) hm0
        (rationalChowFlatPullback ((W.comparisons (n + r)).mixedDM a0) hM p0 hf0
          a0.pair.dimension hd0 n x) := by
    have h1 : equivariantChowEval W (n + r) hW a0 y =
        rationalChowReindex (X := (a0.mixed q).X) hm0
          (rationalChowFlatPullback ((W.comparisons (n + r)).mixedDM a0) hM p0 hf0
            a0.pair.dimension hd0 n x) := by
      show equivariantChowEval W (n + r) hW a0
          ((equivariantChowEval W (n + r) hW a0).symm
            (rationalChowReindex (X := (a0.mixed q).X) hm0
              (rationalChowFlatPullback ((W.comparisons (n + r)).mixedDM a0) hM p0 hf0
                a0.pair.dimension hd0 n x))) = _
      rw [LinearEquiv.apply_symm_apply]
    rwa [hEval_apply] at h1
  have hfam : ∀ b₁ b₂ : EdidinGrahamStablePair (K := k) r (n + r)
        W.toStackOver.chowDimension, h.fstPullback b₁ b₂ (y.val b₁) =
      h.sndPullback b₁ b₂ (y.val b₂) := by
    have hy : y.val ∈ edidinGrahamEquivariantChowGroup (W.comparisons (n + r)) := by
      rw [← equivariantChowGroup_eq_of_nonempty W (n + r) hW]
      exact y.property
    exact hy
  show y.val a =
    rationalChowReindex (X := (a.mixed q).X) hma
      (rationalChowFlatPullback ((W.comparisons (n + r)).mixedDM a) hM pa hf
        a.pair.dimension hd n x)
  apply (hfstBij a a0).injective
  rw [hfam a a0, hy0]
  -- Both sides are the pullback from `M` to the common space `a.common a0 q`.
  obtain ⟨hfg1, hfgd1, hcomp1⟩ := rationalChowFlatPullback_comp
    (h.comparisonDM a a0) (h.mixedDM a) hM (a.commonFst a0 q) pa
    (h.fstFlat a a0) hf a0.pair.dimension a.pair.dimension (h.fstDim a a0) hd n
  obtain ⟨hfg2, hfgd2, hcomp2⟩ := rationalChowFlatPullback_comp
    (h.comparisonDM a a0) (h.mixedDM a0) hM (a.commonSnd a0 q) p0
    (h.sndFlat a a0) hf0 a.pair.dimension a0.pair.dimension (h.sndDim a a0) hd0 n
  let F1 : StackOver.Hom (a.common a0 q) M :=
    Over.homMk ((a.commonFst a0 q).left ≫ pa.left)
      (by rw [Category.assoc, Over.w pa, Over.w (a.commonFst a0 q)])
  let F2 : StackOver.Hom (a.common a0 q) M :=
    Over.homMk ((a.commonSnd a0 q).left ≫ p0.left)
      (by rw [Category.assoc, Over.w p0, Over.w (a.commonSnd a0 q)])
  have hfgd2' : IsPureRelativeDimensionDMStacks F2.left
      (a.pair.dimension + a0.pair.dimension) := by
    have h2 := hfgd2
    rwa [add_comm a0.pair.dimension a.pair.dimension] at h2
  have hcell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (a.common a0 q).X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
      F1.left F2.left := by
    let fstA := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (a.toQuotient q).left (a0.toQuotient q).left
    let sndA := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (a.toQuotient q).left (a0.toQuotient q).left
    exact (α_ fstA (a.toQuotient q).left e.left).symm ≪≫
      Bicategory.whiskerRightIso
        (TauCeti.Stack.twoFiberProduct.iso (a.toQuotient q).left (a0.toQuotient q).left)
        e.left ≪≫
      α_ sndA (a0.toQuotient q).left e.left
  have hPBcomm : rationalChowFlatPullback (h.comparisonDM a a0) hM F1 hfg1
        (a.pair.dimension + a0.pair.dimension) hfgd1 n x =
      rationalChowReindex (show n + ((a0.pair.dimension + a.pair.dimension : ℕ) : ℤ) =
        n + ((a.pair.dimension + a0.pair.dimension : ℕ) : ℤ) by omega)
        (rationalChowFlatPullback (h.comparisonDM a a0) hM F2 hfg2
          (a0.pair.dimension + a.pair.dimension) hfgd2 n x) := by
    have hEq := LinearMap.congr_fun
      (dmFlatPullbackIsoInvariance (h.comparisonDM a a0) hM F1 F2 hcell hfg1 hfg2
        (a.pair.dimension + a0.pair.dimension) hfgd1 hfgd2' n) x
    rwa [hDimCastPB (h.comparisonDM a a0) hM F2 hfg2 hfgd2' hfgd2
      (add_comm a0.pair.dimension a.pair.dimension) n x] at hEq
  have hLHS : h.sndPullback a a0
        (rationalChowReindex (X := (a0.mixed q).X) hm0
          (rationalChowFlatPullback ((W.comparisons (n + r)).mixedDM a0) hM p0 hf0
            a0.pair.dimension hd0 n x)) =
      rationalChowReindex (show n + ((a0.pair.dimension + a.pair.dimension : ℕ) : ℤ) =
        (n + r) + a.pair.dimension - r + a0.pair.dimension by omega)
        (rationalChowFlatPullback (h.comparisonDM a a0) hM F2 hfg2
          (a0.pair.dimension + a.pair.dimension) hfgd2 n x) := by
    show rationalChowReindex
        (show (n + r) + a0.pair.dimension - r + a.pair.dimension =
          (n + r) + a.pair.dimension - r + a0.pair.dimension by ring)
        (rationalChowFlatPullback (h.comparisonDM a a0) (h.mixedDM a0) (a.commonSnd a0 q)
          (h.sndFlat a a0) a.pair.dimension (h.sndDim a a0)
          ((n + r) + a0.pair.dimension - r)
          (rationalChowReindex (X := (a0.mixed q).X) hm0
            (rationalChowFlatPullback ((W.comparisons (n + r)).mixedDM a0) hM p0 hf0
              a0.pair.dimension hd0 n x))) =
      rationalChowReindex (show n + ((a0.pair.dimension + a.pair.dimension : ℕ) : ℤ) =
        (n + r) + a.pair.dimension - r + a0.pair.dimension by omega)
        (rationalChowFlatPullback (h.comparisonDM a a0) hM F2 hfg2
          (a0.pair.dimension + a.pair.dimension) hfgd2 n x)
    rw [hReindexPB (h.comparisonDM a a0) (h.mixedDM a0) (a.commonSnd a0 q)
      (h.sndFlat a a0) a.pair.dimension (h.sndDim a a0) hm0
      (rationalChowFlatPullback ((W.comparisons (n + r)).mixedDM a0) hM p0 hf0
        a0.pair.dimension hd0 n x), ← hcomp2 x, hReindexComp, hReindexComp]
  have hRHS : h.fstPullback a a0
        (rationalChowReindex (X := (a.mixed q).X) hma
          (rationalChowFlatPullback ((W.comparisons (n + r)).mixedDM a) hM pa hf
            a.pair.dimension hd n x)) =
      rationalChowReindex (show n + ((a.pair.dimension + a0.pair.dimension : ℕ) : ℤ) =
        (n + r) + a.pair.dimension - r + a0.pair.dimension by omega)
        (rationalChowFlatPullback (h.comparisonDM a a0) hM F1 hfg1
          (a.pair.dimension + a0.pair.dimension) hfgd1 n x) := by
    show rationalChowFlatPullback (h.comparisonDM a a0) (h.mixedDM a) (a.commonFst a0 q)
        (h.fstFlat a a0) a0.pair.dimension (h.fstDim a a0)
        ((n + r) + a.pair.dimension - r)
        (rationalChowReindex (X := (a.mixed q).X) hma
          (rationalChowFlatPullback ((W.comparisons (n + r)).mixedDM a) hM pa hf
            a.pair.dimension hd n x)) =
      rationalChowReindex (show n + ((a.pair.dimension + a0.pair.dimension : ℕ) : ℤ) =
        (n + r) + a.pair.dimension - r + a0.pair.dimension by omega)
        (rationalChowFlatPullback (h.comparisonDM a a0) hM F1 hfg1
          (a.pair.dimension + a0.pair.dimension) hfgd1 n x)
    rw [hReindexPB (h.comparisonDM a a0) (h.mixedDM a) (a.commonFst a0 q)
      (h.fstFlat a a0) a0.pair.dimension (h.fstDim a a0) hma
      (rationalChowFlatPullback ((W.comparisons (n + r)).mixedDM a) hM pa hf
        a.pair.dimension hd n x), ← hcomp1 x, hReindexComp]
  rw [hLHS, hRHS, hPBcomm, hReindexComp]

end HodgeAtoms.Stack
