module

public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.«def».chow.flat_pullback.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_scheme
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.AlgebraicGeometry.Fibers.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Smooth
import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Chow Order
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For any finite locally free sheaf `M` of constant rank `r` on a locally finite-type
scheme `N` over a field `K` (in any universe `u`), the stack-level rational Chow flat
pullback along the total-space projection `T → N` is surjective in every integer degree. -/
theorem schemeTotalSpace_flatPullback_surjective
    {K : Type u} [Field K] (N : Scheme.{u}) (sN : N ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType sN]
    (M : FiniteLocallyFreeSheaf N) (r : ℕ) (hr_rank : ∀ y : N, M.rank y = r) :
    let T : Scheme.{u} :=
      ((MorphismProperty.Over.forget _ _ N).obj ((totalSpaceScheme N).obj M)).left
    let πT : T ⟶ N :=
      ((MorphismProperty.Over.forget _ _ N).obj ((totalSpaceScheme N).obj M)).hom
    let S_T : StackOver (Spec (CommRingCat.of K)) :=
      ⟨schemeStack T, HodgeAtoms.Stack.ofPresheafHom (yoneda.map (πT ≫ sN))⟩
    let S_N : StackOver (Spec (CommRingCat.of K)) :=
      ⟨schemeStack N, HodgeAtoms.Stack.ofPresheafHom (yoneda.map sN)⟩
    ∀ (hS_T : IsDeligneMumford S_T.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack S_T ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S_T)
      (hS_N : IsDeligneMumford S_N.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack S_N ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S_N)
      (gT : StackOver.Hom S_T S_N)
      (_hgT_left : gT.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map πT))
      (hgT_flat : IsFlatMorphismDMStacks gT.left)
      (hgT_pure : IsPureRelativeDimensionDMStacks gT.left r)
      (k : ℤ),
      Function.Surjective (rationalChowFlatPullback hS_T hS_N gT hgT_flat r hgT_pure k) := by
  classical
  intro T πT S_T S_N hS_T hS_N gT hgT_left hgT_flat hgT_pure k
  have : SmoothOfRelativeDimension r πT :=
    totalSpaceScheme_smoothOfRelativeDimension M hr_rank
  have : Smooth πT := SmoothOfRelativeDimension.smooth r πT
  have : Flat πT := inferInstance
  have : PureRelativeDimension r πT := inferInstance
  have : LocallyOfFiniteType πT := inferInstance
  have : LocallyOfFiniteType (πT ≫ sN) := inferInstance
  let _ : N.Over (Spec (.of K)) := ⟨sN⟩
  let _ : T.Over (Spec (.of K)) := ⟨πT ≫ sN⟩
  have : LocallyOfFiniteType (N ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType sN)
  have : LocallyOfFiniteType (T ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType (πT ≫ sN))
  have : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian sN
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (πT ≫ sN)
  have : πT.IsOver (Spec (.of K)) := ⟨rfl⟩
  -- Step 1: `πT` is Zariski-locally an affine-space bundle of rank `r`.
  have hbundle : ∀ y : N, ∃ U : N.Opens, y ∈ U ∧
      ∃ e : (πT ⁻¹ᵁ U).toScheme ≅ 𝔸(ULift.{u} (Fin r); U.toScheme),
        e.hom ≫ (𝔸(ULift.{u} (Fin r); U.toScheme) ↘ U.toScheme) = πT ∣_ U := by
    obtain ⟨𝒰, h𝒰⟩ :=
      (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover M.obj).mp M.property
    intro y
    let i := 𝒰.idx y
    let U : N.Opens := (𝒰.f i).opensRange
    obtain ⟨z, hz⟩ := 𝒰.covers y
    have hyU : y ∈ U := ⟨z, hz⟩
    obtain ⟨I, hI, ⟨triv⟩⟩ := h𝒰 i
    let _ : Finite I := hI
    let isoU : 𝒰.X i ≅ U.toScheme := (𝒰.f i).isoOpensRange
    have hcompU : isoU.inv ≫ 𝒰.f i = U.ι := by
      simp [isoU, U]
    let eEi : (FiniteLocallyFreeSheaf.pullback (𝒰.f i)).obj M ≅
        FiniteLocallyFreeSheaf.free (𝒰.X i) I :=
      ObjectProperty.isoMk _ (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj (𝒰.f i) M) ≪≫
        triv ≪≫ eqToIso (FiniteLocallyFreeSheaf.free_obj (𝒰.X i) I).symm)
    let eE : (FiniteLocallyFreeSheaf.pullback U.ι).obj M ≅
        FiniteLocallyFreeSheaf.free U.toScheme I :=
      eqToIso (congrArg (fun f => (FiniteLocallyFreeSheaf.pullback f).obj M) hcompU.symm) ≪≫
        ((FiniteLocallyFreeSheaf.pullbackComp isoU.inv (𝒰.f i)).app M).symm ≪≫
        (FiniteLocallyFreeSheaf.pullback isoU.inv).mapIso eEi ≪≫
        FiniteLocallyFreeSheaf.pullbackFreeIso isoU.inv I
    let e' := ((totalSpaceSchemeBaseChangeIso U.ι).app M).symm ≪≫
      (totalSpaceScheme U.toScheme).mapIso eE ≪≫ totalSpaceFreeIso U.toScheme I
    let F := MorphismProperty.Over.forget (@IsAffineHom : MorphismProperty Scheme) ⊤ U.toScheme
    let _ : MorphismProperty.IsStableUnderBaseChangeAlong
        (@IsAffineHom : MorphismProperty Scheme) U.ι :=
      ⟨fun h hf => isAffineHom_isStableUnderBaseChange.of_isPullback h hf⟩
    let compare := (MorphismProperty.Over.pullbackCompForgetIso
      (P := @IsAffineHom) (Q := ⊤) U.ι).app ((totalSpaceScheme N).obj M)
    let eOver := compare.symm ≪≫ F.mapIso e'
    let eI : (πT ⁻¹ᵁ U).toScheme ≅ 𝔸(I; U.toScheme) :=
      (pullbackRestrictIsoRestrict πT U).symm ≪≫ (Over.forget _).mapIso eOver
    have heI_w : eI.hom ≫ (𝔸(I; U.toScheme) ↘ U.toScheme) = πT ∣_ U := by
      have hw : eOver.hom.left ≫ (𝔸(I; U.toScheme) ↘ U.toScheme) = pullback.snd πT U.ι :=
        Over.w eOver.hom
      exact (Category.assoc _ _ _).trans <|
        (congrArg ((pullbackRestrictIsoRestrict πT U).inv ≫ ·) hw).trans <| by
          rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict, Iso.inv_hom_id_assoc]
    have hcard : Nat.card I = r := by
      have h1 : (FiniteLocallyFreeSheaf.free (𝒰.X i) I).rank z = Nat.card I :=
        FiniteLocallyFreeSheaf.rank_free_apply I z
      have h2 : ((FiniteLocallyFreeSheaf.pullback (𝒰.f i)).obj M).rank z =
          (FiniteLocallyFreeSheaf.free (𝒰.X i) I).rank z :=
        congrArg (· z) (FiniteLocallyFreeSheaf.rank_eq_of_iso ((ObjectProperty.ι _).mapIso eEi))
      have h3 : ((FiniteLocallyFreeSheaf.pullback (𝒰.f i)).obj M).rank z =
          M.rank (𝒰.f i z) :=
        FiniteLocallyFreeSheaf.rank_pullback_apply (𝒰.f i) M z
      rw [← h1, ← h2, h3, hz]
      exact hr_rank y
    have heqI : Nonempty (I ≃ ULift.{u} (Fin r)) :=
      ⟨(Finite.equivFinOfCardEq hcard).trans Equiv.ulift.symm⟩
    obtain ⟨σ⟩ := heqI
    let eReindex : 𝔸(I; U.toScheme) ≅ 𝔸(ULift.{u} (Fin r); U.toScheme) :=
      { hom := AffineSpace.reindex σ.symm U.toScheme
        inv := AffineSpace.reindex σ U.toScheme
        hom_inv_id := by
          apply AffineSpace.hom_ext
          · simp
          · intro j
            change (AffineSpace.reindex σ.symm U.toScheme).appTop
              ((AffineSpace.reindex σ U.toScheme).appTop (AffineSpace.coord U.toScheme j)) =
              AffineSpace.coord U.toScheme j
            simp
        inv_hom_id := by
          apply AffineSpace.hom_ext
          · simp
          · intro j
            change (AffineSpace.reindex σ U.toScheme).appTop
              ((AffineSpace.reindex σ.symm U.toScheme).appTop (AffineSpace.coord U.toScheme j)) =
              AffineSpace.coord U.toScheme j
            simp }
    refine ⟨U, hyU, eI ≪≫ eReindex, ?_⟩
    rw [Iso.trans_hom, Category.assoc, AffineSpace.reindex_over, heI_w]
  -- Step 2: Surjectivity on integral scheme Chow groups via Stacks 02TT bridge.
  have hsurj_Z : Function.Surjective (HodgeAtoms.Chow.ChowGroup.flatPullback K πT r (n := k)) := by
    intro c
    obtain ⟨α, rfl⟩ := Chow.cycleClass_surjective c
    have hα : ∀ x : T, (α : AlgebraicCycle T ℤ) x ≠ 0 →
        ∃ m : ℕ, Order.height x = (m : ℕ∞) ∧ (m : ℤ) = k + (r : ℤ) :=
      fun x hx => mem_pointsOfDimension.mp (mem_cyclesOfDimension_iff.mp α.property hx)
    have hf_fiber_dim : ∀ (x : T) (m : ℕ),
        Order.height (πT.base x) = (m : ℕ∞) →
        (∀ z, πT.base z = πT.base x → z ⤳ x → z = x) →
        Order.height x = ((m + r : ℕ) : ℕ∞) := by
      intro x m hm hmax
      have hgen : πT.IsFiberGenericPoint x :=
        (πT.isFiberGenericPoint_iff_forall_specializes x).mpr hmax
      rw [TauCeti.AlgebraicGeometry.height_eq_height_add_of_isFiberGenericPoint K πT r hgen, hm]
      norm_cast
    obtain ⟨β, hβ, J, W, i, hi, hInt, hWdim, hLoc, g, hg⟩ :=
      HodgeAtoms.Chow.StacksHomotopyBridge.stacks_affineSpaceBundle_flatPullback_surjective
        K sN πT r hbundle hf_fiber_dim k (α : AlgebraicCycle T ℤ) hα
    let βC : Chow.cyclesOfDimension N k :=
      ⟨β, mem_cyclesOfDimension_iff.mpr fun y hy => mem_pointsOfDimension.mpr (hβ y hy)⟩
    refine ⟨Chow.cycleClass βC, ?_⟩
    have hfl : HodgeAtoms.Chow.ChowGroup.flatPullback K πT r (Chow.cycleClass βC) =
        Chow.cycleClass (cyclesPullback K πT r βC) :=
      HodgeAtoms.Chow.ChowGroup.flatPullback_cycleClass πT r βC
    rw [hfl]
    rw [eq_comm, ← sub_eq_zero, ← map_sub, Chow.cycleClass_eq_zero_iff]
    let F : RatEquivFamily T (k + (r : ℤ)) :=
      { ι := J
        W := W
        i := i
        isClosedImmersion := hi
        isIntegral := hInt
        genericPoint_mem := fun j => mem_pointsOfDimension.mpr (hWdim j)
        r := g
        locallyFinite := hLoc }
    rw [Chow.mem_ratEquiv_iff]
    refine ⟨F, ?_⟩
    apply Function.locallyFinsuppWithin.ext
    intro x
    rw [F.cycle_apply]
    have hgx := hg x
    have hmult : (AlgebraicCycle.pullbackMultiplicity πT x : ℤ) =
        (if ∀ z, πT.base z = πT.base x → z ⤳ x → z = x then
          ((Module.length (T.presheaf.stalk x)
            (T.presheaf.stalk x ⧸
              Ideal.map (πT.stalkMap x).hom
                (IsLocalRing.maximalIdeal (N.presheaf.stalk (πT.base x))))).toNat : ℤ)
        else 0) := by
      by_cases hmax : ∀ z, πT.base z = πT.base x → z ⤳ x → z = x
      · have hgen : πT.IsFiberGenericPoint x :=
          (πT.isFiberGenericPoint_iff_forall_specializes x).mpr hmax
        rw [AlgebraicCycle.pullbackMultiplicity_of_isFiberGenericPoint πT hgen, ite_eq_left hmax]
      · have hnot : ¬ πT.IsFiberGenericPoint x := fun h =>
          hmax ((πT.isFiberGenericPoint_iff_forall_specializes x).mp h)
        rw [AlgebraicCycle.pullbackMultiplicity_of_not_isFiberGenericPoint πT hnot,
          ite_eq_right hmax, Nat.cast_zero]
    change _ = (α : AlgebraicCycle T ℤ) x - (cyclesPullback K πT r βC : AlgebraicCycle T ℤ) x
    rw [cyclesPullback_apply, hmult, hgx]
    refine finsum_congr fun j => ?_
    have := hi j
    have := hInt j
    by_cases hx : x ∈ Set.range (i j)
    · rw [dite_eq_left hx]
      have hchoose : i j hx.choose = x := hx.choose_spec
      conv_lhs => rw [← hchoose]
      by_cases hc : Order.coheight hx.choose = 1
      · rw [ite_eq_left hc]
        exact F.component_apply j hx.choose
      · rw [ite_eq_right hc, F.component_apply j hx.choose]
        have : IsLocallyNoetherian (W j) := LocallyOfFiniteType.isLocallyNoetherian (i j)
        exact AlgebraicGeometry.Scheme.ord_eq_zero_of_coheight_neq_one hc _
    · rw [dite_eq_right hx]
      exact F.component_apply_eq_zero_of_notMem_range j hx
  -- Step 3: Base change to `ℚ` and transfer along `rationalChowFlatPullback_scheme`.
  have hcomp := rationalChowFlatPullback_scheme K πT r k hS_T hS_N gT hgT_left hgT_flat hgT_pure
  let eT := (exists_addEquiv_chowGroup_schemeStack K T (k + (r : ℤ))).choose
  let eN := (exists_addEquiv_chowGroup_schemeStack K N k).choose
  let φT := eT.toIntLinearEquiv.toLinearMap.baseChange ℚ
  let φTinv := eT.symm.toIntLinearEquiv.toLinearMap.baseChange ℚ
  let φN := eN.toIntLinearEquiv.toLinearMap.baseChange ℚ
  have hφT_left : ∀ z, φTinv (φT z) = z := by
    intro z
    have hc : φTinv.comp φT = LinearMap.id := by
      dsimp only [φT, φTinv]
      rw [← LinearMap.baseChange_comp]
      have hid : eT.symm.toIntLinearEquiv.toLinearMap.comp eT.toIntLinearEquiv.toLinearMap =
          LinearMap.id := by
        ext x
        exact eT.symm_apply_apply x
      rw [hid, LinearMap.baseChange_id]
    exact LinearMap.congr_fun hc z
  have hφT_inj : Function.Injective φT := Function.LeftInverse.injective hφT_left
  have hφN_surj : Function.Surjective φN := by
    intro u
    refine ⟨(eN.symm.toIntLinearEquiv.toLinearMap.baseChange ℚ) u, ?_⟩
    have hc : φN.comp (eN.symm.toIntLinearEquiv.toLinearMap.baseChange ℚ) = LinearMap.id := by
      dsimp only [φN]
      rw [← LinearMap.baseChange_comp]
      have hid : eN.toIntLinearEquiv.toLinearMap.comp eN.symm.toIntLinearEquiv.toLinearMap =
          LinearMap.id := by
        ext x
        exact eN.apply_symm_apply x
      rw [hid, LinearMap.baseChange_id]
    exact LinearMap.congr_fun hc u
  have hsurj_Q : Function.Surjective
      ((HodgeAtoms.Chow.ChowGroup.flatPullback K πT r (n := k)).toIntLinearMap.baseChange ℚ) :=
    LinearMap.lTensor_surjective ℚ hsurj_Z
  intro w
  obtain ⟨u, hu⟩ := hsurj_Q (φT w)
  obtain ⟨y, rfl⟩ := hφN_surj u
  refine ⟨y, hφT_inj ?_⟩
  have heq := LinearMap.congr_fun hcomp y
  simp only [LinearMap.comp_apply] at heq
  exact heq.trans hu

end HodgeAtoms.Stack
