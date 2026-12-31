module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.restrictLineBundleToSubstack
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_independent
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_cap_generator_eq_of_choice
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_order

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

/-- At a codimension-one point of an integral locally Noetherian scheme, a nonzero generator of
the maximal ideal of the local ring is a uniformizer, so its order of vanishing is one. -/
theorem scheme_ord_eq_one_of_maximalIdeal_span {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] {z : X}
    (f : X.presheaf.stalk z) (hf0 : f ≠ 0)
    (hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk z) = Ideal.span {f}) :
    Scheme.ord (algebraMap (X.presheaf.stalk z) X.functionField f) z = 1 := by
  let R := X.presheaf.stalk z
  have hnotfield : ¬ IsField R := by
    intro hfield
    have hbot : IsLocalRing.maximalIdeal R = ⊥ :=
      IsLocalRing.isField_iff_maximalIdeal_eq.mp hfield
    have hmaxR : IsLocalRing.maximalIdeal R = Ideal.span {f} := hmax
    rw [hmaxR, Ideal.span_singleton_eq_bot] at hbot
    exact hf0 hbot
  have hprin : (IsLocalRing.maximalIdeal R).IsPrincipal :=
    ⟨f, by rw [hmax]⟩
  have : IsDiscreteValuationRing R :=
    ((IsDiscreteValuationRing.TFAE R hnotfield).out 1 5).mpr hprin
  have hirr : Irreducible f :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer f).2 hmax
  exact Scheme.ord_algebraMap_irreducible (x := z) hirr

/-- If the rational section of an invertible module on an integral locally Noetherian scheme has,
at a point, reciprocal local coordinate equal to a uniformizer of the local ring, then its divisor
coefficient at that point is one. -/
theorem rationalSectionDivisor_apply_eq_one_of_uniformizer {W : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] (M : W.Modules) [SheafOfModules.isInvertible W M]
    {U : W.Opens} (e : _root_.SheafOfModules.free (R := W.ringCatSheaf.over U) PUnit ≅
      M.over U) (hU : Dense (U : Set W))
    {V : W.Opens} [Nonempty V]
    (t : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V) PUnit ≅ M.over V)
    {x : W} (hxV : x ∈ V)
    (f : W.presheaf.stalk x) (hf0 : f ≠ 0)
    (hmax : IsLocalRing.maximalIdeal (W.presheaf.stalk x) = Ideal.span {f})
    (hgen : ((Scheme.Modules.trivializationGeneratorRationalUnit M e hU t :
        W.functionFieldˣ) : W.functionField)⁻¹ =
      algebraMap (W.presheaf.stalk x) W.functionField f) :
    HodgeAtoms.Chow.rationalSectionDivisor M e hU x = 1 := by
  rw [HodgeAtoms.Chow.rationalSectionDivisor_apply M e hU t hxV]
  rw [Units.val_inv_eq_inv_val, hgen]
  exact scheme_ord_eq_one_of_maximalIdeal_span f hf0 hmax

/-- A section order equals one as soon as one chart trivialization on the chosen étale chart has
scheme divisor coefficient one at the chart point. -/
theorem sectionOrder_eq_one_of_chart_trivialization
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M) (hs : s ≠ zeroRationalSection a.source.X M)
    (D : IntegralClosedSubstack a.source)
    (c : sectionOrderChartEtale Y W a D)
    (t : sectionOrderChartTrivialization Y W a M s hs D c)
    (hcoeff :
      letI : AlgebraicGeometry.IsIntegral c.U := c.hIntegral
      letI : IsLocallyNoetherian c.U := c.hLocallyNoetherian
      letI : SheafOfModules.isInvertible c.U t.Mchart := t.hInvertible
      HodgeAtoms.Chow.rationalSectionDivisor t.Mchart t.e t.hDense c.u = 1) :
    sectionOrder Y W a M s hs D = 1 := by
  classical
  obtain ⟨d0⟩ := sectionOrderChartData_exists Y W a M s hs D
  obtain ⟨p⟩ := sectionOrderChartPulled_exists Y W a M s hs D c t
  let d1 : sectionOrderChartData Y W a M s hs D := ⟨c, t, p⟩
  have h1 := sectionOrderChartData_independent Y W a M s hs D d0 d1
  have h0 := sectionOrder_eq_chart_divisor (B := B) (Y := Y) (W := W) (ν := a) (F := M)
    (hF := inferInstance) (s := s) (hs := hs) (D := D) d0.etale
  obtain ⟨t0, ht0⟩ := h0
  obtain ⟨p0⟩ := sectionOrderChartPulled_exists Y W a M s hs D d0.etale t0
  let d0' : sectionOrderChartData Y W a M s hs D := ⟨d0.etale, t0, p0⟩
  have h0' := sectionOrderChartData_independent Y W a M s hs D d0 d0'
  rw [ht0]
  rw [← h0']
  rw [h1]
  exact hcoeff

/-- If at a chart point the reciprocal local coordinate of the rational section is a unit of the
local ring, the scheme divisor coefficient there vanishes. -/
theorem rationalSectionDivisor_apply_eq_zero_of_isUnit {W : Scheme.{u}} [IsIntegral W]
    [IsLocallyNoetherian W] (M : W.Modules) [SheafOfModules.isInvertible W M]
    {U : W.Opens} (e : _root_.SheafOfModules.free (R := W.ringCatSheaf.over U) PUnit ≅
      M.over U) (hU : Dense (U : Set W))
    {V : W.Opens} [Nonempty V]
    (t : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V) PUnit ≅ M.over V)
    {x : W} (hxV : x ∈ V)
    (f : W.presheaf.stalk x) (hf : IsUnit f)
    (hgen : ((Scheme.Modules.trivializationGeneratorRationalUnit M e hU t :
        W.functionFieldˣ) : W.functionField)⁻¹ =
      algebraMap (W.presheaf.stalk x) W.functionField f) :
    HodgeAtoms.Chow.rationalSectionDivisor M e hU x = 0 := by
  rw [HodgeAtoms.Chow.rationalSectionDivisor_apply M e hU t hxV]
  rw [Units.val_inv_eq_inv_val, hgen, Scheme.ord_algebraMap_eq_zero_of_isUnit hf]

/-- A chart point with reciprocal local coordinate a nonzero generator of the maximal ideal of
the local ring has section order one. -/
theorem sectionOrder_eq_one_of_uniformizer_chart
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M) (hs : s ≠ zeroRationalSection a.source.X M)
    (D : IntegralClosedSubstack a.source)
    (c : sectionOrderChartEtale Y W a D)
    (t : sectionOrderChartTrivialization Y W a M s hs D c)
    {V : c.U.Opens} [Nonempty V]
    (tloc : _root_.SheafOfModules.free (R := c.U.ringCatSheaf.over V) PUnit ≅
      t.Mchart.over V)
    (hxV : c.u ∈ V)
    (f : c.U.presheaf.stalk c.u) (hf0 : f ≠ 0)
    (hmax : IsLocalRing.maximalIdeal (c.U.presheaf.stalk c.u) = Ideal.span {f})
    (hgen :
      letI : AlgebraicGeometry.IsIntegral c.U := c.hIntegral
      letI : SheafOfModules.isInvertible c.U t.Mchart := t.hInvertible
      ((Scheme.Modules.trivializationGeneratorRationalUnit t.Mchart t.e t.hDense tloc :
          c.U.functionFieldˣ) : c.U.functionField)⁻¹ =
        algebraMap (c.U.presheaf.stalk c.u) c.U.functionField f) :
    sectionOrder Y W a M s hs D = 1 := by
  refine sectionOrder_eq_one_of_chart_trivialization Y W a M s hs D c t ?_
  have : IsIntegral c.U := c.hIntegral
  have : IsLocallyNoetherian c.U := c.hLocallyNoetherian
  have : SheafOfModules.isInvertible c.U t.Mchart := t.hInvertible
  exact rationalSectionDivisor_apply_eq_one_of_uniformizer t.Mchart t.e t.hDense tloc hxV
    f hf0 hmax hgen

/-- The first Chern cap generator of an invertible module on an integral closed substack of
dimension `m` can be computed in degree `m - 1` from the normalized section divisor of a nonzero
rational section of the restricted line bundle itself (tensor power `N = 1`). -/
theorem firstChernCapGenerator_eq_of_sectionDivisor
    {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsSeparatedDMFiniteType X)
    (L : SheafOfModules.{u + 1} (structureSheaf X.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf X.X.toSchPseudofunctor) L]
    (V : IntegralClosedSubstack X) (m : ℤ) :
    let hV := wholeIntegralClosedSubstack X V
    let hVDM := hV.isDeligneMumford
    let LV := restrictLineBundleToSubstack
      (ClosedSubstack.inclusionOver X V.W).left hX.1 hVDM L
    let hLVInv := isInvertible_restrictLineBundleToSubstack X hX.1 L V
    let LN_pow := (TauCeti.SheafOfModules.nFoldSheafTensorPower
      (structureSheafCommRing V.W.toStack.toSchPseudofunctor) LV 1).1
    let LN := (SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison V.W.toStack).inv).obj LN_pow
    let hLNInv := isInvertible_restrictScalars_of_isIso
      (structureSheafComparison V.W.toStack).inv LN_pow
      (hM := isInvertible_nFoldSheafTensorPower
        (structureSheafCommRing V.W.toStack.toSchPseudofunctor) LV 1
        (Nat.one_le_iff_ne_zero.mpr (by omega)) (hE := hLVInv))
    ∀ (s : rationalSection V.W.toStack LN)
      (hs : s ≠ zeroRationalSection V.W.toStack LN)
      (a : normalizationDatum X V),
      firstChernCapGenerator X hX L V m =
        (rationalChowQuotientComparison X hX (m - 1)).choose
          (Submodule.Quotient.mk
            (cyclePushforward
              ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated,
                a.sourceWhole.isFiniteType⟩
              hX
              (show a.source.toOver ⟶ X.toOver from
                a.nu ≫ ClosedSubstack.inclusionOver X V.W)
              (normalization_pushforward_proper X V a)
              (m - 1)
              (firstChernNormalizedDivisor X V hVDM LN hLNInv s hs a (m - 1)))) := by
  intro hV hVDM LV hLVInv LN_pow LN hLNInv s hs a
  have hchoice := firstChernCapGenerator_eq_of_choice (K := K) X hX L V m 1
    (Nat.one_le_iff_ne_zero.mpr (by omega)) s hs a
  simpa only [Nat.cast_one, inv_one, one_smul] using hchoice

end HodgeAtoms.Stack
