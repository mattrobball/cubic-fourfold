module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
public import TauCeti.AlgebraicGeometry.IdealSheaf.Regular
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion.stalk_regular_sequence_spreads_out
import Mathlib.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.Regular.RegularSequence
public section

open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)

/-- A closed immersion of smooth complex schemes with relative dimensions differing by two is locally defined by a regular sequence of length two. -/
theorem isLocallyRegular_two_of_smooth {X Z : Scheme.{0}}
    (d : ℕ) (i : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion i]
    (f : X ⟶ Spec (CommRingCat.of ℂ))
    [SmoothOfRelativeDimension (d+2) f] [SmoothOfRelativeDimension d (i ≫ f)] :
    i.ker.IsLocallyRegular 2 := by
  have : Smooth f := SmoothOfRelativeDimension.smooth (d + 2) f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  rw [Scheme.IdealSheafData.isLocallyRegular_iff]
  intro x hx
  have hc : IsClosed (Set.range i.base) :=
    (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding i).isClosedMap.isClosed_range
  have hs := Scheme.Hom.support_ker i
  rw [hc.closure_eq] at hs
  obtain ⟨z,rfl⟩ : x ∈ Set.range i.base := hs ▸ hx
  have : IsRegularLocalRing (X.presheaf.stalk (i.base z)) :=
    isRegularLocalRing_stalk_of_smooth_complex (n := d + 2) f (i.base z)
  have : IsRegularLocalRing (Z.presheaf.stalk z) :=
    isRegularLocalRing_stalk_of_smooth_complex (n := d) (i ≫ f) z
  let e := RingHom.quotientKerEquivOfSurjective (f := (i.stalkMap z).hom)
    (i.stalkMap_surjective z)
  have : IsRegularLocalRing (X.presheaf.stalk (i.base z) ⧸ RingHom.ker (i.stalkMap z).hom) :=
    IsRegularLocalRing.of_ringEquiv e.symm
  obtain ⟨a, ha, hr⟩ := Ideal.exists_isRegular_ofList_eq_of_isRegularLocalRing_quotient
    (RingHom.ker (i.stalkMap z).hom)
  have hl : a.length = 2 := by
    have : SmoothOfRelativeDimension (d + 2 - 2) (i ≫ f) := by
      simpa using (inferInstance : SmoothOfRelativeDimension d (i ≫ f))
    have h₁ := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular a hr
    rw [ha, ringKrullDim_eq_of_ringEquiv e] at h₁
    have h₂ := ringKrullDim_stalk_add_of_smooth_closedImmersion (d + 2) 2 (by omega) i f z
    have h := h₁.trans h₂.symm
    have hbot : ringKrullDim (Z.presheaf.stalk z) ≠ ⊥ := ringKrullDim_ne_bot
    have htop : ringKrullDim (Z.presheaf.stalk z) ≠ ⊤ := ringKrullDim_lt_top.ne
    obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.1 hbot
    have hy' : y ≠ ⊤ := fun hc => htop (by rw [← hy, hc]; rfl)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hy'
    rw [← hy, ← hm] at h
    generalize hk : (2 : ℕ) = k at h
    have he : m + a.length = m + k := by exact_mod_cast h
    omega
  have hg : Ideal.span (Set.range a.get) = RingHom.ker (i.stalkMap z).hom := by
    rw [← Ideal.ofList_ofFn, List.ofFn_get, ha]
  obtain ⟨U, hU, hzU, t, ht, ht'⟩ := stalk_regular_sequence_spreads_out i z
    a.length a.get (by rwa [List.ofFn_get]) hg
  exact ⟨⟨U, hU⟩, hzU, List.ofFn t, by rw [List.length_ofFn, hl], ht,
    ((Ideal.ofList_ofFn t).trans ht').symm⟩

end HodgeAtoms
