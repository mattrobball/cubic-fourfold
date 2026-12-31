module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Restrict
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.RelativeDimensionLocal
import StacksFrontier.AlgebraicGeometry.Stacks.FlatFinitePresentationChartAtPoint
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk

public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

universe u

/-- Generic smoothness in equal dimension over an algebraically closed field of characteristic
zero: a quasi-compact morphism `π : X → Y` over `Spec k` between schemes smooth of the same
relative dimension `d`, with `Y` integral, has a `k`-point fiber `X ×_Y Spec k → Spec k` that
is smooth of relative dimension `0` (possibly empty). -/
@[blueprint "smooth_morphism_exists_etale_fiber"]
theorem smooth_morphism_exists_etale_fiber
    {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    (d : ℕ)
    {X Y : Scheme.{u}}
    (pX : X ⟶ Spec (CommRingCat.of k))
    (pY : Y ⟶ Spec (CommRingCat.of k))
    (π : X ⟶ Y)
    (hcomm : π ≫ pY = pX)
    [AlgebraicGeometry.IsIntegral Y]
    [SmoothOfRelativeDimension d pY]
    [SmoothOfRelativeDimension d pX]
    [QuasiCompact π] :
    ∃ (y : Spec (CommRingCat.of k) ⟶ Y),
      y ≫ pY = 𝟙 (Spec (CommRingCat.of k)) ∧
        SmoothOfRelativeDimension 0 (pullback.snd π y) := by
  have : Smooth pX := SmoothOfRelativeDimension.smooth d pX
  have : Smooth pY := SmoothOfRelativeDimension.smooth d pY
  have : LocallyOfFinitePresentation (π ≫ pY) := by
    rw [hcomm]
    infer_instance
  have : LocallyOfFinitePresentation π :=
    locallyOfFinitePresentation_of_comp π pY
  let U := π.smoothLocus
  let g := U.ι ≫ π
  have : Smooth g := Scheme.Hom.smooth_smoothLocus_ι_comp π
  -- On each relative dimension stratum, the composite with pY has dimensions n + d and d.
  have hdim : SmoothOfRelativeDimension 0 g := by
    refine Stacks.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq g 0 fun x => ?_
    let n := Stacks.AlgebraicGeometry.relativeDimensionFunction g (Stacks.AlgebraicGeometry.isCohenMacaulay_fiber_of_smooth g) x
    let V := Stacks.AlgebraicGeometry.relativeDimensionOpen g (Stacks.AlgebraicGeometry.isCohenMacaulay_fiber_of_smooth g) n
    have hx : x ∈ V := (Stacks.AlgebraicGeometry.mem_relativeDimensionOpen g _ n x).2 rfl
    have : SmoothOfRelativeDimension n (V.ι ≫ g) :=
      Stacks.AlgebraicGeometry.smoothOfRelativeDimension_relativeDimensionOpen g n
    have : SmoothOfRelativeDimension (n + d) ((V.ι ≫ g) ≫ pY) :=
      smoothOfRelativeDimension_comp n d _ _
    have : SmoothOfRelativeDimension d ((V.ι ≫ g) ≫ pY) := by
      dsimp only [g]
      rw [Category.assoc, Category.assoc, hcomm]
      infer_instance
    have heq : n + d = d := Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.eq_of_smoothOfRelativeDimension
      (n := n + d) (m := d) ((V.ι ≫ g) ≫ pY) ⟨x, hx⟩
    have hn : n = 0 := Nat.add_right_cancel (heq.trans (Nat.zero_add d).symm)
    rw [← hn]
    exact Stacks.AlgebraicGeometry.fiberDimensionAt_eq_of_smoothOfRelativeDimension_ι (n := n) g (U := V) ⟨x, hx⟩
  -- The closed complement misses the generic fiber, hence also some rational fiber.
  let Z : TopologicalSpace.Closeds X := ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩
  let I := Scheme.IdealSheafData.vanishingIdeal (X := X) Z
  have hI : Set.range I.subschemeι = (U : Set X)ᶜ :=
    I.range_subschemeι.trans (Scheme.IdealSheafData.coe_support_vanishingIdeal (X := X) Z)
  have hns : ¬ Function.Surjective (I.subschemeι ≫ π) := by
    intro h
    obtain ⟨z, hz⟩ := h (genericPoint Y)
    have := Stacks.Root.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth_over_field pX (I.subschemeι z)
    have hbad : I.subschemeι z ∈ (U : Set X)ᶜ := by
      rw [← hI]
      exact ⟨z, rfl⟩
    exact hbad (π.mem_smoothLocus_of_map_eq_genericPoint pY (I.subschemeι z)
      ((I.subschemeι.comp_apply π z).symm.trans hz))
  rw [Scheme.Hom.surjective_iff_forall_rationalPoint _ pY] at hns
  obtain ⟨y, hny⟩ := not_forall.mp hns
  obtain ⟨hy, havoid⟩ := not_imp.mp hny
  refine ⟨y, hy, ?_⟩
  have h : Set.range (pullback.fst π y) ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨z, rfl⟩
    by_contra hbad
    have hmem : pullback.fst π y z ∈ Set.range I.subschemeι := by
      rw [hI]
      exact hbad
    obtain ⟨w, hw⟩ := hmem
    apply havoid
    apply ((I.subschemeι ≫ π).exists_comp_eq_iff_mem_range y).mpr
    refine ⟨w, ?_⟩
    rw [Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply, pullback.condition,
      Scheme.Hom.comp_apply, Subsingleton.elim (pullback.snd π y z) (IsLocalRing.closedPoint k)]
  -- Restrict the square along the open immersion and base change the dimension-zero map.
  have sq := Stacks.AlgebraicGeometry.isPullback_of_mono_restrict (IsPullback.of_hasPullback π y).flip
    (IsOpenImmersion.lift_fac U.ι (pullback.fst π y) h)
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (self := smoothOfRelativeDimension_isStableUnderBaseChange 0) sq.flip hdim

end HodgeAtoms
