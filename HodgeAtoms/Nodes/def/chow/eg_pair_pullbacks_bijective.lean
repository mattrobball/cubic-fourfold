module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.first_chern
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.complement_dimension
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.equiv_pullback_bijective
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.open_restriction_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.swap_pullback
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
import HodgeAtoms.Nodes.«def».chow.vector_bundle_homotopy

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Point" => Over.mk (𝟙 S)
local notation "Tgrp" t => TauCeti.SplitTorus.groupScheme K (ULift (Fin t))
local notation "T" t => Grp.X (Tgrp t)
local notation "BT" t => quotientStackOver (T t) Point

/-- The common first projection is surjective on Chow by localization.
Only injectivity requires a bound on the second complement. -/
theorem egFstPullbackRange (t : ℕ)
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (Tgrp t)) X.val)
    (hX : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2))
    (v v₀ : ℤ) :
    let X₀ := StackOver.ofSlice X.val X.property.1 X.property.2
    let q := stackActionQuotientForget (Tgrp t) X A
    let d : ℤ := sSup {m : ℤ | ∃ x : GeometricPoint X₀.X, HasDimensionAt X₀ x m}
    ∀ (h : EdidinGrahamChowComparisons q v₀ d) (a b : EdidinGrahamStablePair (K := K) t v₀ d),
      let f := rationalChowFlatPullback (h.comparisonDM a b) (h.mixedDM a) (a.commonFst b q)
        (h.fstFlat a b) b.pair.dimension (h.fstDim a b) (v + a.pair.dimension - t)
      Function.Surjective f ∧
        (Nonempty (GeometricPoint X₀.X) → d - v < b.codim → Function.Injective f) := by
    intro X₀ q d h a b f
    have hMa := h.mixedDM a
    have hCab := h.comparisonDM a b
    obtain ⟨ℱ, covE, Z_Ba, ℳ, bundle, toE_Ba, Z₀, e, eInv,
      hsq, _, hZ_preimage, htoE_comm, hZ₀_sub, ⟨he₁⟩, ⟨he₂⟩, ⟨hcomp⟩, hEb_equiv⟩ :=
      commonOpenBundle_exists q a b hMa
    let E_b := bundleTotalSpace hMa.1 bundle
    let p_b := bundleProj hMa.1 bundle
    let U := (Z₀.openComplement E_b).1
    let j := (Z₀.openComplement E_b).2
    have hEb : IsSeparatedDMFiniteType E_b :=
      bundleTotalSpace_isSeparatedDMFiniteType_overBase (a.mixed q) hMa b.pair.dimension ℳ bundle
    obtain ⟨hpFlat, hpDim⟩ :=
      bundleProjection_flatPureRelativeDimension_overBase (a.mixed q) hMa b.pair.dimension ℳ bundle
    let k0 : ℤ := v + a.pair.dimension - t
    let k1 : ℤ := k0 + b.pair.dimension
    have hpBij : Function.Bijective
        (rationalChowFlatPullback hEb hMa p_b hpFlat b.pair.dimension hpDim k0) :=
      rationalChowVectorBundleHomotopy (a.mixed q) hMa b.pair.dimension ℳ bundle hEb hpFlat hpDim k0
    obtain ⟨-, hU, -, hjFlat, hjDim, -, -⟩ := chowLocalizationSequence E_b Z₀ hEb
    obtain ⟨heFlat, heDim, heBij⟩ :=
      flatPullback_bijective_of_mutualTwoIso hCab hU e eInv he₁ he₂
    obtain ⟨hjpFlat, hjpDim, hjp_comp⟩ :=
      rationalChowFlatPullback_comp_zero hU hEb hMa j p_b hjFlat hpFlat b.pair.dimension hjDim hpDim
    let jp : StackOver.Hom U (a.mixed q) :=
      Over.homMk (j.left ≫ p_b.left) (by rw [Category.assoc, Over.w p_b, Over.w j])
    obtain ⟨hejpFlat, hejpDim, hejp_comp⟩ :=
      rationalChowFlatPullback_comp_zero hCab hU hMa e jp heFlat hjpFlat b.pair.dimension heDim hjpDim
    let ejp : StackOver.Hom (a.common b q) (a.mixed q) :=
      Over.homMk (e.left ≫ jp.left) (by rw [Category.assoc, Over.w jp, Over.w e])
    have heq : rationalChowFlatPullback hCab hMa ejp hejpFlat b.pair.dimension hejpDim k0 =
        f :=
      dmFlatPullbackIsoInvariance hCab hMa ejp (a.commonFst b q) hcomp
        hejpFlat (h.fstFlat a b) b.pair.dimension hejpDim (h.fstDim a b) k0
    have hReindexBij : ∀ {Z' : StackInGroupoids.{u}} {m n : ℤ} (he : m = n),
        Function.Bijective (rationalChowReindex (X := Z') he) := by
      intro Z' m n he; subst he; exact Function.bijective_id
    have hfun : (f : _ → _) =
        (rationalChowReindex (X := (a.common b q).X) (Int.add_zero k1)) ∘
        (rationalChowFlatPullback hCab hU e heFlat 0 heDim k1) ∘
        ((rationalChowReindex (X := U.X) (Int.add_zero k1)).comp
          (rationalChowFlatPullback hU hEb j hjFlat 0 hjDim k1)) ∘
        (rationalChowFlatPullback hEb hMa p_b hpFlat b.pair.dimension hpDim k0) := by
      funext z
      rw [← heq, hejp_comp k0 z]
      change _ = rationalChowReindex (Int.add_zero k1)
        (rationalChowFlatPullback hCab hU e heFlat 0 heDim k1
          (rationalChowReindex (Int.add_zero k1)
            (rationalChowFlatPullback hU hEb j hjFlat 0 hjDim k1
              (rationalChowFlatPullback hEb hMa p_b hpFlat b.pair.dimension hpDim k0 z))))
      rw [← hjp_comp k0 z]
    rw [hfun]
    constructor
    · have hjSurj : Function.Surjective ((rationalChowReindex (X := U.X) (Int.add_zero k1)).comp
          (rationalChowFlatPullback hU hEb j hjFlat 0 hjDim k1)) :=
        rationalChow_openComplement_restriction_surjective E_b Z₀ hEb hU hjFlat hjDim k1
      exact (hReindexBij _).2.comp ((heBij _).2.comp (hjSurj.comp hpBij.2))
    · intro hx hcod
      have hnoCycles := commonOpenBundle_complement_no_cycles_of_codim X A hX hx rfl a b hcod hMa
        ℱ covE Z_Ba ℳ bundle toE_Ba Z₀ hsq hZ_preimage htoE_comm hZ₀_sub (hEb_equiv htoE_comm)
      obtain ⟨_, _, _, hjBij⟩ :=
        stackChowOpenRestriction_bijective_overField E_b hEb Z₀ k1 hnoCycles
      exact (hReindexBij _).1.comp ((heBij _).1.comp (hjBij.1.comp hpBij.1))

/-- Stable-range invariance under either mixed-space projection. -/
@[blueprint "eg_pair_pullbacks_bijective"]
theorem egPairPullbacksBijective (t : ℕ)
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (Tgrp t)) X.val)
    (hX : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2))
    (v : ℤ) :
    let X₀ := StackOver.ofSlice X.val X.property.1 X.property.2
    let q := stackActionQuotientForget (Tgrp t) X A
    let d : ℤ := sSup {m : ℤ | ∃ x : GeometricPoint X₀.X, HasDimensionAt X₀ x m}
    ∀ h : EdidinGrahamChowComparisons q v d,
      Nonempty (GeometricPoint X₀.X) →
        let I := EdidinGrahamStablePair (K := K) t v d
        let A_fam : I → Type (u + 1) := fun a =>
          rationalChowGroup (a.mixed q).X (v + a.pair.dimension - t)
        let B_fam : I → I → Type (u + 1) := fun a b =>
          rationalChowGroup (a.common b q).X (v + a.pair.dimension - t + b.pair.dimension)
        let f : ∀ a b, A_fam a → B_fam a b := fun a b => h.fstPullback a b
        let g : ∀ a b, A_fam b → B_fam a b := fun a b => h.sndPullback a b
        (∀ a b, Function.Bijective (f a b)) ∧
        (∀ a b, Function.Bijective (g a b)) := by
  intro X₀ q d h hx
  have hfst : ∀ a b : EdidinGrahamStablePair (K := K) t v d,
      Function.Bijective (h.fstPullback a b) := by
    intro a b
    obtain ⟨hs, hi⟩ := egFstPullbackRange t X A hX v v h a b
    exact ⟨hi hx b.stableRange, hs⟩
  exact ⟨hfst, fun a b => sndPullback_bijective_of_fstPullback h a b (hfst b a)⟩

end HodgeAtoms.Stack
