module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.zero_fibre_atlas
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_closed_substack.generic_components
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.le_of_range_pointsMap_subset
import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent

/-! # The fundamental cycle of the zero fibre of a closed substack, read on an atlas -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The dimension of a point of a scheme over a field. -/
local notation "dimAt[" p "]" =>
  Stacks.Chow.relativeDimension
    (Stacks.Chow.ChowSituation.dimensionFunction (Stacks.Chow.fieldChowSituation _)) p

/-- Let `C` be the zero fibre of a map `t` from `D` to the affine line, let `W` be a closed substack
of `D` with an étale atlas `B`, let `σ` be the function on `B` given by `t` and let `I` be the zero
fibre of `σ`, with all points of dimension at most `b`. The scheme `I` contains every point of `B`
over a point of `C`. Every integral closed substack `R` of dimension `b` of the inverse image of `W`
in `C` has its generic point below a point of dimension `b` of `I`; and if the generic point of `R`
lies below a point `x` of dimension `b` of `I`, then `R` is contained in this inverse image, and the
coefficient of its fundamental cycle at `R` is the length of the local ring of `I` at `x`. -/
theorem zeroFibre_fundamentalCycle_coefficient {K : Type u} [Field K]
    {D : StackOver (Spec (CommRingCat.of K))} (C W : ClosedSubstack D.X)
    (hC : IsSeparatedDMFiniteType (C.toStackOver D))
    (t : StackInGroupoids.Hom D.X (schemeStack 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K))))
    (z : StackInGroupoids.Hom C.toStack (schemeStack (Spec (CommRingCat.of K))))
    (hz : IsTwoCartesian z (C.inclusionOver D).left (HodgeAtoms.schemeStackMap
      (AffineSpace.homOfVector (𝟙 (Spec (CommRingCat.of K))) fun _ => 0)) t)
    {B I : Scheme.{u}} (q : StackInGroupoids.Hom (schemeStack B) W.toStack)
    (pB : B ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType pB]
    (hqE : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hqS : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (σ : B ⟶ 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)))
    (hσ : (q.vcomp (W.inclusionOver D).left).vcomp t = HodgeAtoms.schemeStackMap σ)
    (i₀ : I ⟶ B) [AlgebraicGeometry.IsClosedImmersion i₀] [IsLocallyNoetherian I]
    (v : I ⟶ Spec (CommRingCat.of K))
    (hpb : IsPullback i₀ v σ (AffineSpace.homOfVector (𝟙 (Spec (CommRingCat.of K))) fun _ => 0))
    (b : ℤ) (hdim : ∀ x : I, dimAt[pB] (i₀.base x) ≤ b)
    (R : {R : IntegralClosedSubstack (C.toStackOver D) //
      R.dimension = WithBot.some (Int.toNat b : ℕ∞) ∧ 0 ≤ b}) :
    (∀ y : B, StackPoints.ofScheme (q.vcomp (W.inclusionOver D).left) y ∈
        Set.range (ClosedSubstack.pointsMap C) → y ∈ Set.range i₀.base) ∧
    (R.1.W ≤ W.inverseImage (C.inclusionOver D).left →
      ∃ (c : StackPoints C.toStack) (x : I), dimAt[pB] (i₀.base x) = b ∧
        closure {c} = Set.range (ClosedSubstack.pointsMap R.1.W) ∧
        ClosedSubstack.pointsMap C c =
          StackPoints.ofScheme (q.vcomp (W.inclusionOver D).left) (i₀.base x)) ∧
    ∀ (c : StackPoints C.toStack) (x : I), dimAt[pB] (i₀.base x) = b →
      closure {c} = Set.range (ClosedSubstack.pointsMap R.1.W) →
      ClosedSubstack.pointsMap C c =
        StackPoints.ofScheme (q.vcomp (W.inclusionOver D).left) (i₀.base x) →
      R.1.W ≤ W.inverseImage (C.inclusionOver D).left ∧
      (closedSubstackFundamentalCycle_existsUnique (C.toStackOver D) hC
          (W.inverseImage (C.inclusionOver D).left) b).exists.choose R =
        ((SchemeFundamentalCyclePreparation.genericComponentLengthCycle I x : ℤ) : ℚ) := by
  obtain ⟨q₀, hE, hS, hq₀, hmem⟩ :=
    exists_zeroFibre_atlas D C W t z hz q hqE hqS σ hσ i₀ v hpb
  let W₀ : ClosedSubstack C.toStack := W.inverseImage (C.inclusionOver D).left
  have hpt : ∀ x : I, ClosedSubstack.pointsMap C
      (StackPoints.ofScheme (q₀.vcomp (W₀.inclusionOver (C.toStackOver D)).left) x) =
        StackPoints.ofScheme (q.vcomp (W.inclusionOver D).left) (i₀.base x) := by
    intro x
    exact (ClosedSubstack.pointsMap_ofScheme D C I _ x).trans
      ((congrArg (fun G : StackInGroupoids.Hom (schemeStack I) D.X =>
        StackPoints.ofScheme G x) hq₀).trans (StackPoints.ofScheme_precomp _ i₀ x))
  have hd : ∀ x : I, dimAt[i₀ ≫ pB] x = dimAt[pB] (i₀.base x) := fun x =>
    Stacks.Chow.relativeDimension_comp_closedImmersion _ i₀ pB x
  have hbn : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg R.2.2
  have hinj : Function.Injective (ClosedSubstack.pointsMap C) := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points C.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology C.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points D.X) :=
      dmFiniteTypeProperStacks.pointsTopology D.X
    exact (ClosedSubstack.pointsMap_embedding C).injective
  refine ⟨hmem, fun hR => ?_, fun c x hx hcR hcx => ?_⟩
  · obtain ⟨-, x, hx, hcl⟩ := exists_point_of_dimension_eq hC W₀ q₀ (i₀ ≫ pB) hE hS b.toNat
      (fun x => ((hd x).trans_le (hdim x)).trans hbn.ge) R.1 hR R.2.1
    exact ⟨_, x, (hd x).symm.trans (hx.trans hbn), hcl, hpt x⟩
  · have hc : c = StackPoints.ofScheme
        (q₀.vcomp (W₀.inclusionOver (C.toStackOver D)).left) x :=
      hinj (hcx.trans (hpt x).symm)
    have hR : R.1.W ≤ W₀ := by
      refine integralClosedSubstack_le_of_range_points_subset R.1 W₀ ?_
      rw [← hcR]
      refine closure_minimal (Set.singleton_subset_iff.mpr ?_)
        (ClosedSubstack.pointsMap_isClosed_range W₀)
      rw [hc]
      exact ⟨StackPoints.ofScheme q₀ x,
        ClosedSubstack.pointsMap_ofScheme (C.toStackOver D) W₀ I q₀ x⟩
    refine ⟨hR, ?_⟩
    exact (fundamentalCycle_eq_length_of_dimension hC W₀ q₀ (i₀ ≫ pB) hE hS b
      (fun x => (hd x).trans_le (hdim x)) R hR x ((hd x).trans hx)
      (Eq.mp (congrArg (fun y => y ∈ Set.range (ClosedSubstack.pointsMap R.1.W)) hc)
        (hcR.subset (subset_closure rfl)))).1

end HodgeAtoms.Stack
