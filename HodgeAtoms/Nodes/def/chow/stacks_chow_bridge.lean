module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.RingTheory.Length
public import TauCeti.AlgebraicGeometry.Chow.FlatPullback
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.Base
import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.ProperPushforwardCycles
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisor
import StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension
import StacksFrontier.RingTheory.GeometricallyIntegral.NowhereDenseFibreAux

/-!
# Module-isolated Stacks Chow bridge (Tags 02RG, 0EPH)

Keeps all `StacksFrontier` imports private and exports pure-Mathlib statements of:
* **Stacks 02RG**: flat pullback commutes with proper pushforward on cycles over a field.
* **Stacks 0EPH**: flat pullback of a principal divisor equals the locally finite sum over
  irreducible components of the source of component multiplicity times pushed-forward divisor.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Order Topology TopologicalSpace

namespace HodgeAtoms.Chow.StacksBridge

universe u

/-- Private predicate for a point `x : X` being maximal in its fibre of `f : X ⟶ Y`
(equivalent to TauCeti's `f.IsFiberGenericPoint x`). -/
private def IsFiberMax {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : Prop :=
  ∀ z : X, f.base z = f.base x → z ⤳ x → z = x

private lemma isFiberGenericPoint_iff_isFiberMax {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    f.IsFiberGenericPoint x ↔ IsFiberMax f x :=
  f.isFiberGenericPoint_iff_forall_specializes x

/-- Private pullback multiplicity of `f : X ⟶ Y` at `x : X` (equals TauCeti's
`AlgebraicCycle.pullbackMultiplicity f x`). -/
private def fiberPullbackMult {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) : ℤ :=
  open scoped Classical in
  if IsFiberMax f x then
    ((Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸
      Ideal.map (f.stalkMap x).hom
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.base x))))).toNat : ℤ)
  else 0

private lemma pullbackMultiplicity_eq_fiberPullbackMult {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    (AlgebraicCycle.pullbackMultiplicity f x : ℤ) = fiberPullbackMult f x := by
  classical
  have hiff := isFiberGenericPoint_iff_isFiberMax f x
  by_cases hmax : IsFiberMax f x
  · have hg' : f.IsFiberGenericPoint x := hiff.mpr hmax
    rw [AlgebraicCycle.pullbackMultiplicity_of_isFiberGenericPoint f hg']
    simp [fiberPullbackMult, hmax]
  · have hg' : ¬ f.IsFiberGenericPoint x := fun hx => hmax (hiff.mp hx)
    rw [AlgebraicCycle.pullbackMultiplicity_of_not_isFiberGenericPoint f hg', Nat.cast_zero]
    simp [fiberPullbackMult, hmax]

/-- Order isomorphism between the points of a scheme (in the specialization order, where
`a ≤ b ↔ b ⤳ a`) and its irreducible closed subsets (ordered by inclusion). -/
private def schemePointsOrderIsoIrreducibleCloseds (X : Scheme.{u}) :
    X ≃o IrreducibleCloseds X where
  toFun x := ⟨closure ({x} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩
  invFun Z := Z.isIrreducible.genericPoint
  left_inv x :=
    (isIrreducible_singleton.closure.isGenericPoint_genericPoint isClosed_closure).eq
      isGenericPoint_closure
  right_inv Z := by
    apply SetLike.coe_injective
    exact Z.isIrreducible.isGenericPoint_genericPoint Z.isClosed
  map_rel_iff' {a b} := by
    change closure ({a} : Set X) ⊆ closure ({b} : Set X) ↔ a ≤ b
    rw [← specializes_iff_closure_subset]
    rfl

/-- Over a field `k`, the Stacks relative dimension of `sX : X ⟶ Spec k` at `x : X` agrees with
the specialization-order height `Order.height x : ℕ∞`. -/
private lemma height_eq_relativeDimension_field {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sX] (x : X) :
    Order.height x =
      ((Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation k).dimensionFunction sX x).toNat : ℕ∞) := by
  let W := Stacks.Chow.integralComponentAt x
  have : AlgebraicGeometry.IsIntegral W.subscheme := Stacks.Chow.isIntegral_integralComponentAt x
  have hgen : IsGenericPoint (genericPoint W.subscheme) (Set.univ : Set W.subscheme) :=
    genericPoint_spec W.subscheme
  have htop := Stacks.Chow.topologicalKrullDim_eq_relativeDimension_toNat
    (Stacks.Chow.fieldChowSituation k) (fun _ _ => rfl) sX W.subschemeι
    (genericPoint W.subscheme) hgen
  have hr : Set.range W.subschemeι.base = closure ({x} : Set X) := by
    simp [W]
  have hpt : W.subschemeι (genericPoint W.subscheme) = x := by
    have h1 : IsGenericPoint (W.subschemeι (genericPoint W.subscheme))
        (closure (W.subschemeι '' (Set.univ : Set W.subscheme))) :=
      (genericPoint_spec W.subscheme).image W.subschemeι.continuous
    rw [Set.image_univ, W.subschemeι.isClosedEmbedding.isClosed_range.closure_eq, hr] at h1
    exact h1.eq isGenericPoint_closure
  rw [hpt] at htop
  have hhomeo : W.subscheme ≃ₜ (closure ({x} : Set X) : Set X) :=
    W.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  have hdim_eq : topologicalKrullDim W.subscheme =
      topologicalKrullDim (closure ({x} : Set X) : Set X) :=
    hhomeo.isHomeomorph.topologicalKrullDim_eq
  let Z : IrreducibleCloseds X :=
    ⟨closure ({x} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩
  have hZ : topologicalKrullDim (Z : Set X) = (Order.height Z : WithBot ℕ∞) :=
    Stacks.topologicalKrullDim_irreducibleCloseds_eq_height Z
  have hord : Order.height x = Order.height Z :=
    (Order.height_orderIso (schemePointsOrderIsoIrreducibleCloseds X) x).symm
  rw [hdim_eq, show topologicalKrullDim (closure ({x} : Set X) : Set X) =
      topologicalKrullDim (Z : Set X) from rfl, hZ, ← hord] at htop
  exact WithBot.coe_injective htop

private lemma relativeDimension_field_nonneg {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sX] (x : X) :
    0 ≤ Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation k).dimensionFunction sX x :=
  Stacks.Chow.relativeDimension_nonneg (Stacks.Chow.fieldChowSituation k) (fun _ _ => rfl) sX x

private lemma relativeDimension_field_eq_iff {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sX] (x : X) (n : ℤ) :
    Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation k).dimensionFunction sX x = n ↔
      ∃ m : ℕ, Order.height x = (m : ℕ∞) ∧ (m : ℤ) = n := by
  have hnonneg := relativeDimension_field_nonneg sX x
  have hh := height_eq_relativeDimension_field sX x
  constructor
  · intro h
    refine ⟨(Stacks.Chow.relativeDimension
      (Stacks.Chow.fieldChowSituation k).dimensionFunction sX x).toNat, hh, ?_⟩
    omega
  · rintro ⟨m, hm, rfl⟩
    rw [hm] at hh
    have hm_eq : m = (Stacks.Chow.relativeDimension
        (Stacks.Chow.fieldChowSituation k).dimensionFunction sX x).toNat := by
      exact_mod_cast hh
    omega

/-- In a locally Noetherian scheme, a point with no strict generization is a generic point. -/
private lemma mem_genericPoints_of_maximal {Z : Scheme.{u}} [IsLocallyNoetherian Z] {z : Z}
    (hmax : ∀ w : Z, w ⤳ z → w = z) : z ∈ genericPoints Z := by
  let S : Set Z := irreducibleComponent z
  have hS : S ∈ irreducibleComponents Z := irreducibleComponent_mem_irreducibleComponents z
  have hzS : z ∈ S := mem_irreducibleComponent
  have hclosed : IsClosed S := isClosed_of_mem_irreducibleComponents S hS
  let g := hS.1.genericPoint
  have hg : IsGenericPoint g S := hS.1.isGenericPoint_genericPoint hclosed
  have hgz : g ⤳ z := by
    rw [specializes_iff_mem_closure, hg]
    exact hzS
  have hzeq : g = z := hmax g hgz
  change closure ({z} : Set Z) ∈ irreducibleComponents Z
  rw [← hzeq, hg]
  exact hS

/-- Private pullback of rational functions along a dominant morphism between integral schemes. -/
private def dominantStalkMap {X Y : Scheme.{u}} (g : X ⟶ Y) [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (hgen : g.base (genericPoint X) = genericPoint Y) :
    Y.functionField →+* X.functionField :=
  (Y.presheaf.stalkSpecializes (specializes_of_eq hgen) ≫ g.stalkMap (genericPoint X)).hom

private lemma dominantStalkMap_eq_functionFieldMap {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] [IsDominant g]
    (hgen : g.base (genericPoint X) = genericPoint Y) :
    dominantStalkMap g hgen = (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom := by
  have h1 := Scheme.Hom.stalkCongr_hom_stalkMap_genericPoint g
  rw [TopCat.Presheaf.stalkCongr_hom] at h1
  exact congrArg CommRingCat.Hom.hom h1

private lemma topologicalKrullDim_eq_of_forall_irreducibleComponents {X : Type*}
    [TopologicalSpace X] [Nonempty X] (r : ℕ)
    (hcomp : ∀ Z ∈ irreducibleComponents X, topologicalKrullDim Z = (r : WithBot ℕ∞)) :
    topologicalKrullDim X = (r : WithBot ℕ∞) := by
  apply le_antisymm
  · rw [topologicalKrullDim, Order.krullDim]
    apply iSup_le
    intro p
    obtain ⟨Z, hZ, hpZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ p.last.isIrreducible
    let e : Set.Iic p.last ↪o IrreducibleCloseds (Z : Set X) :=
      OrderEmbedding.ofMapLEIff
        (fun W => ⟨Subtype.val ⁻¹' (W.val : Set X),
          by
            have hsub : (W.val : Set X) ⊆ Z := W.property.trans hpZ
            refine ⟨?_, ?_⟩
            · obtain ⟨x, hx⟩ := W.val.isIrreducible.nonempty
              exact ⟨⟨x, hsub hx⟩, hx⟩
            · intro u v hu hv ⟨⟨x, hxZ⟩, hxW, hxu⟩ ⟨⟨y, hyZ⟩, hyW, hyv⟩
              rw [isOpen_induced_iff] at hu hv
              obtain ⟨U, hU, rfl⟩ := hu
              obtain ⟨V, hV, rfl⟩ := hv
              obtain ⟨z, hzW, hzU, hzV⟩ := W.val.isIrreducible.2 U V hU hV ⟨x, hxW, hxu⟩ ⟨y, hyW, hyv⟩
              exact ⟨⟨z, hsub hzW⟩, hzW, hzU, hzV⟩,
          W.val.isClosed.preimage continuous_subtypeVal⟩)
        (fun A B => ⟨fun h x hx => h (show (⟨x, (A.property.trans hpZ) hx⟩ : (Z : Set X)) ∈ _ from hx),
          fun h _ hx => h hx⟩)
    let p' : LTSeries (IrreducibleCloseds (Z : Set X)) :=
      { length := p.length
        toFun := fun i => e ⟨p i, p.monotone (Fin.le_last i)⟩
        step := fun i => e.strictMono (p.step i) }
    have hle : (p'.length : WithBot ℕ∞) ≤ topologicalKrullDim (Z : Set X) :=
      le_iSup (fun q : LTSeries (IrreducibleCloseds (Z : Set X)) => (q.length : WithBot ℕ∞)) p'
    rw [hcomp Z hZ] at hle
    exact hle
  · obtain ⟨x⟩ := ‹Nonempty X›
    have hZ := irreducibleComponent_mem_irreducibleComponents x
    rw [← hcomp _ hZ]
    let Z := irreducibleComponent x
    have hclosed : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
    let e : IrreducibleCloseds (Z : Set X) ↪o IrreducibleCloseds X :=
      OrderEmbedding.ofMapLEIff
        (fun W => ⟨Subtype.val '' (W : Set Z),
          W.isIrreducible.image _ continuous_subtypeVal.continuousOn,
          hclosed.isClosedEmbedding_subtypeVal.isClosedMap _ W.isClosed⟩)
        (fun A B => by
          change (Subtype.val '' (A : Set Z) ⊆ Subtype.val '' (B : Set Z)) ↔ (A : Set Z) ⊆ B
          exact Set.image_subset_image_iff Subtype.val_injective)
    exact Order.krullDim_le_of_orderEmbedding e

private lemma dominantFunctionFieldMap_eq_dominantStalkMap {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] [IsDominant g]
    (hgen : g.base (genericPoint X) = genericPoint Y) :
    Stacks.AlgebraicGeometry.dominantFunctionFieldMap g = dominantStalkMap g hgen := by
  have hgen' : g (genericPoint X) = genericPoint Y := hgen
  have haux : ∀ (y : Y) (h : g (genericPoint X) = y),
      (h ▸ g.stalkMap (genericPoint X) : Y.presheaf.stalk y ⟶ X.presheaf.stalk (genericPoint X)) =
        Y.presheaf.stalkSpecializes (specializes_of_eq h) ≫ g.stalkMap (genericPoint X) := by
    rintro y rfl
    simp
  exact congrArg CommRingCat.Hom.hom (haux (genericPoint Y) hgen')

/-- Bridge lemma: for a flat morphism `f : X ⟶ Y` over `Spec k`, the Stacks flat-pullback
weight at `x : X` equals `fiberPullbackMult f x` whenever `f x` has relative dimension `m`
and every maximal point in a fibre over a point of dimension `m` has dimension `m + r`. -/
private lemma flatPullbackWeight_eq_fiberPullbackMult {k : Type u} [Field k]
    {X Y : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sX]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [Flat f]
    (r : ℕ) {m : ℤ} {x : X}
    (hdim_max : IsFiberMax f x →
      Stacks.Chow.relativeDimension
        (Stacks.Chow.fieldChowSituation k).dimensionFunction sX x = m + (r : ℤ)) :
    Stacks.Chow.flatPullbackWeight (Stacks.Chow.fieldChowSituation k) sX f (m + (r : ℤ)) x =
      fiberPullbackMult f x := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  let I : X.IdealSheafData :=
    (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({f.base x} : Set Y))).comap f
  have hrange : Set.range I.subschemeι.base = f.base ⁻¹' closure ({f.base x} : Set Y) := by
    have h1 : Set.range I.subschemeι.base = (I.support : Set X) := I.range_subschemeι
    rw [h1]
    change ((Scheme.IdealSheafData.support
      ((Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({f.base x} : Set Y))).comap f)) :
      Set X) = f.base ⁻¹' closure ({f.base x} : Set Y)
    rw [Scheme.IdealSheafData.support_comap]
    simp [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  by_cases hmax : IsFiberMax f x
  · have hdim : Stacks.Chow.relativeDimension
        (Stacks.Chow.fieldChowSituation k).dimensionFunction sX x = m + (r : ℤ) :=
      hdim_max hmax
    have hx_mem : x ∈ Set.range I.subschemeι.base := by
      rw [hrange, Set.mem_preimage]
      exact subset_closure (Set.mem_singleton _)
    obtain ⟨ξ, hξ⟩ := hx_mem
    have : IsLocallyNoetherian I.subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian (I.subschemeι ≫ sX)
    have hξ_gen : ξ ∈ genericPoints I.subscheme := by
      refine mem_genericPoints_of_maximal fun w hw => ?_
      have hwx : I.subschemeι.base w ⤳ x := by
        rw [← hξ]
        exact hw.map I.subschemeι.continuous
      have hfw_spec : f.base (I.subschemeι.base w) ⤳ f.base x := hwx.map f.continuous
      have hfw_mem : f.base (I.subschemeι.base w) ∈ closure ({f.base x} : Set Y) := by
        have hw_range : I.subschemeι.base w ∈ Set.range I.subschemeι.base := ⟨w, rfl⟩
        rwa [hrange, Set.mem_preimage] at hw_range
      have hfx_spec : f.base x ⤳ f.base (I.subschemeι.base w) :=
        specializes_iff_mem_closure.mpr hfw_mem
      have hf_eq : f.base (I.subschemeι.base w) = f.base x :=
        (hfw_spec.antisymm hfx_spec).eq
      have hiw_eq : I.subschemeι.base w = x := hmax (I.subschemeι.base w) hf_eq hwx
      exact I.subschemeι.isClosedEmbedding.injective (hiw_eq.trans hξ.symm)
    have hex : ∃ ξ' : genericPoints I.subscheme, I.subschemeι.base ξ'.val = x :=
      ⟨⟨ξ, hξ_gen⟩, hξ⟩
    rw [Stacks.Chow.flatPullbackWeight_eq_length_quotient_extendedMaximalIdeal
      (Stacks.Chow.fieldChowSituation k) sX f (m + (r : ℤ)) x hex hdim]
    simp [fiberPullbackMult, hmax]
  · simp only [fiberPullbackMult, hmax, ↓reduceIte]
    unfold Stacks.Chow.flatPullbackWeight Stacks.Chow.closedSubschemeCycleCoeff
    split_ifs with hex
    · exfalso
      apply hmax
      obtain ⟨⟨ξ, hξ_gen⟩, hξ_eq, -⟩ := hex
      intro z hfz hzx
      have hz_mem : z ∈ Set.range I.subschemeι.base := by
        rw [hrange, Set.mem_preimage, hfz]
        exact subset_closure (Set.mem_singleton _)
      obtain ⟨w, hw⟩ := hz_mem
      have hwξ : w ⤳ ξ := by
        rw [specializes_iff_mem_closure]
        have himg : I.subschemeι.base ξ ∈ closure ({I.subschemeι.base w} : Set X) := by
          rw [hξ_eq, hw]
          exact specializes_iff_mem_closure.mp hzx
        have hcl := I.subschemeι.isClosedEmbedding.closure_image_eq ({w} : Set I.subscheme)
        rw [Set.image_singleton] at hcl
        rw [hcl] at himg
        obtain ⟨u, hu, hu_eq⟩ := himg
        have := I.subschemeι.isClosedEmbedding.injective hu_eq
        rwa [← this]
      have hS : closure ({ξ} : Set I.subscheme) ∈ irreducibleComponents I.subscheme := hξ_gen
      have hw_eq : w = ξ := by
        have hSw : closure ({ξ} : Set I.subscheme) ⊆ closure ({w} : Set I.subscheme) :=
          closure_minimal (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hwξ))
            isClosed_closure
        have hcl_eq : closure ({w} : Set I.subscheme) = closure ({ξ} : Set I.subscheme) :=
          le_antisymm (hS.2 isIrreducible_singleton.closure hSw) hSw
        exact (isGenericPoint_closure (x := w)).eq (hcl_eq ▸ isGenericPoint_closure (x := ξ))
      rw [← hw, hw_eq, hξ_eq]
    · rfl

/-- Pure-Mathlib Stacks 02RG bridge: flat pullback commutes with proper pushforward on cycles
over a field `k`. -/
public theorem stacks_flatPullback_properPushforward_cycles
    (k : Type u) [Field k] {X Y X' Y' : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sX]
    (sY : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sY]
    (sX' : X' ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sX']
    (sY' : Y' ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sY']
    (p : X ⟶ Y) [IsProper p] (hp : p ≫ sY = sX)
    (g : Y' ⟶ Y) [LocallyOfFiniteType g] [Flat g] (hg : g ≫ sY = sY')
    (p' : X' ⟶ Y') (g' : X' ⟶ X) (hg' : g' ≫ sX = sX')
    (hsq : IsPullback g' p' p g)
    (r : ℕ)
    (hg_dim : ∀ s : Y, Nonempty (g.fiber s) →
      ∀ Z ∈ irreducibleComponents (g.fiber s), topologicalKrullDim Z = (r : WithBot ℕ∞))
    (hg_fiber_dim : ∀ (y' : Y') (m : ℕ), Order.height (g.base y') = (m : ℕ∞) →
      g.IsFiberGenericPoint y' → Order.height y' = ((m + r : ℕ) : ℕ∞))
    (hg'_fiber_dim : ∀ (x' : X') (m : ℕ), Order.height (g'.base x') = (m : ℕ∞) →
      g'.IsFiberGenericPoint x' → Order.height x' = ((m + r : ℕ) : ℕ∞))
    {n : ℤ} (α : AlgebraicCycle X ℤ)
    (hα : ∀ x : X, α x ≠ 0 → ∃ m : ℕ, Order.height x = (m : ℕ∞) ∧ (m : ℤ) = n)
    (y' : Y') :
    letI : IsProper p' := MorphismProperty.of_isPullback hsq inferInstance
    AlgebraicCycle.map p Order.height Order.height α (g.base y') *
        (AlgebraicCycle.pullbackMultiplicity g y' : ℤ) =
      ∑ᶠ x' ∈ p'.base ⁻¹' {y'},
        (α (g'.base x') * (AlgebraicCycle.pullbackMultiplicity g' x' : ℤ)) *
          (if Order.height x' = Order.height (p'.base x')
            then (p'.residueDegree x' : ℤ) else 0) := by
  rw [pullbackMultiplicity_eq_fiberPullbackMult g y']
  simp_rw [pullbackMultiplicity_eq_fiberPullbackMult g']
  have hg_fiber_dim : ∀ (y' : Y') (m : ℕ), Order.height (g.base y') = (m : ℕ∞) →
      IsFiberMax g y' → Order.height y' = ((m + r : ℕ) : ℕ∞) :=
    fun y' m hm hmax => hg_fiber_dim y' m hm ((isFiberGenericPoint_iff_isFiberMax g y').mpr hmax)
  have hg'_fiber_dim : ∀ (x' : X') (m : ℕ), Order.height (g'.base x') = (m : ℕ∞) →
      IsFiberMax g' x' → Order.height x' = ((m + r : ℕ) : ℕ∞) :=
    fun x' m hm hmax => hg'_fiber_dim x' m hm ((isFiberGenericPoint_iff_isFiberMax g' x').mpr hmax)
  have : IsProper p' := MorphismProperty.of_isPullback hsq inferInstance
  have : LocallyOfFiniteType g' := MorphismProperty.of_isPullback hsq.flip inferInstance
  have : Flat g' := MorphismProperty.of_isPullback hsq.flip inferInstance
  let C := Stacks.Chow.fieldChowSituation k
  have hgr : Stacks.AlgebraicGeometry.RelativeDimension g r := by
    intro s hs
    have hcomp := hg_dim s hs
    exact ⟨fun Z hZ W hW => (hcomp Z hZ).trans (hcomp W hW).symm,
      topologicalKrullDim_eq_of_forall_irreducibleComponents r hcomp⟩
  have hα_mem : α ∈ Stacks.Chow.cyclesOfDimension C sX n := by
    rw [Stacks.Chow.mem_cyclesOfDimension_iff_forall_point]
    intro x hx
    exact (relativeDimension_field_eq_iff sX x n).mpr (hα x hx)
  let αC : Stacks.Chow.CycleGroup C sX n := ⟨α, hα_mem⟩
  have hmain := Stacks.Chow.flatPullback_properPushforward_cycles C sX sY sX' sY' p g g' p' hsq
    hp hg hg' r hgr n αC
  have hval := congrArg (fun c => c.val y') hmain
  have hmap_eq : ∀ {A B : Scheme.{u}} (sA : A ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sA]
      (sB : B ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sB]
      (f : A ⟶ B) [IsProper f] (hf : f ≫ sB = sA) (d : ℤ)
      (c : Stacks.Chow.CycleGroup C sA d) (b : B),
      (Stacks.Chow.properPushforward C sA sB f hf d c).val b =
        ∑ᶠ a ∈ f.base ⁻¹' {b}, c.val a *
          (if Order.height a = Order.height (f.base a) then (f.residueDegree a : ℤ) else 0) := by
    intro A B sA _ sB _ f _ hf d c b
    rw [Stacks.Chow.properPushforward_apply]
    refine finsum_congr fun a => ?_
    congr 1
    by_cases h1 : Stacks.Chow.relativeDimension C.dimensionFunction sA a =
        Stacks.Chow.relativeDimension C.dimensionFunction sB (f.base a)
    · have h2 : Order.height a = Order.height (f.base a) := by
        rw [height_eq_relativeDimension_field sA a, height_eq_relativeDimension_field sB (f.base a),
          h1]
      simp [h1, h2]
    · have h2 : Order.height a ≠ Order.height (f.base a) := by
        intro heq
        apply h1
        have hA0 : 0 ≤ Stacks.Chow.relativeDimension C.dimensionFunction sA a :=
          relativeDimension_field_nonneg sA a
        have hB0 : 0 ≤ Stacks.Chow.relativeDimension C.dimensionFunction sB (f.base a) :=
          relativeDimension_field_nonneg sB (f.base a)
        rw [height_eq_relativeDimension_field sA a,
          height_eq_relativeDimension_field sB (f.base a)] at heq
        have htoNat :
            (Stacks.Chow.relativeDimension C.dimensionFunction sA a).toNat =
              (Stacks.Chow.relativeDimension C.dimensionFunction sB (f.base a)).toNat := by
          exact_mod_cast heq
        omega
      simp [h1, h2]
  -- Simplify LHS of `hval`.
  rw [Stacks.Chow.flatPullback_apply] at hval
  have hlhs_eq : (Stacks.Chow.properPushforward C sX sY p hp n αC).val (g.base y') *
      Stacks.Chow.flatPullbackWeight C sY' g (n + (r : ℤ)) y' =
      AlgebraicCycle.map p Order.height Order.height α (g.base y') * fiberPullbackMult g y' := by
    have hp_eq : (Stacks.Chow.properPushforward C sX sY p hp n αC).val (g.base y') =
        AlgebraicCycle.map p Order.height Order.height α (g.base y') := by
      rw [hmap_eq sX sY p hp n αC (g.base y')]
      simp [AlgebraicCycle.map, AlgebraicCycle.mapCoeff, αC]
    rw [hp_eq]
    by_cases hzero : AlgebraicCycle.map p Order.height Order.height α (g.base y') = 0
    · simp [hzero]
    · congr 1
      have hdim_gy : Stacks.Chow.relativeDimension C.dimensionFunction sY (g.base y') = n := by
        have hne : (Stacks.Chow.properPushforward C sX sY p hp n αC).val (g.base y') ≠ 0 := by
          rwa [hp_eq]
        exact (Stacks.Chow.mem_cyclesOfDimension_iff_forall_point C sY n _).mp
          (Stacks.Chow.properPushforward C sX sY p hp n αC).property (g.base y') hne
      refine flatPullbackWeight_eq_fiberPullbackMult sY' g r fun hmax => ?_
      obtain ⟨m, hm_h, hm_eq⟩ := (relativeDimension_field_eq_iff sY (g.base y') n).mp hdim_gy
      exact (relativeDimension_field_eq_iff sY' y' (n + (r : ℤ))).mpr
        ⟨m + r, hg_fiber_dim y' m hm_h hmax, by omega⟩
  -- Simplify RHS of `hval`.
  have hrhs_eq : (Stacks.Chow.properPushforward C sX' sY' p'
      (by rw [← hg, ← Category.assoc, ← hsq.w, Category.assoc, hp, hg']) (n + (r : ℤ))
      (Stacks.Chow.flatPullback C sX' sX g' hg' r
        (Stacks.AlgebraicGeometry.RelativeDimension.of_isPullback hsq.flip hgr) n αC)).val y' =
      ∑ᶠ x' ∈ p'.base ⁻¹' {y'},
        (α (g'.base x') * fiberPullbackMult g' x') *
          (if Order.height x' = Order.height (p'.base x')
            then (p'.residueDegree x' : ℤ) else 0) := by
    rw [hmap_eq sX' sY' p' _ (n + (r : ℤ)) _ y']
    refine finsum_mem_congr rfl fun x' _ => ?_
    rw [Stacks.Chow.flatPullback_apply]
    congr 1
    by_cases hα0 : α (g'.base x') = 0
    · simp [αC, hα0]
    · congr 1
      have hdim_g'x : Stacks.Chow.relativeDimension C.dimensionFunction sX (g'.base x') = n :=
        (Stacks.Chow.mem_cyclesOfDimension_iff_forall_point C sX n α).mp hα_mem
          (g'.base x') hα0
      refine flatPullbackWeight_eq_fiberPullbackMult sX' g' r fun hmax => ?_
      obtain ⟨m, hm_h, hm_eq⟩ := (relativeDimension_field_eq_iff sX (g'.base x') n).mp hdim_g'x
      exact (relativeDimension_field_eq_iff sX' x' (n + (r : ℤ))).mpr
        ⟨m + r, hg'_fiber_dim x' m hm_h hmax, by omega⟩
  rw [← hlhs_eq, ← hrhs_eq]
  exact hval

private lemma length_stalkMap_id (X : Scheme.{u}) (p : X) :
    (letI := (Scheme.Hom.stalkMap (𝟙 X) p).hom.toAlgebra;
      Module.length (X.presheaf.stalk ((𝟙 X : X ⟶ X).base p)) (X.presheaf.stalk p)) =
      Module.length (X.presheaf.stalk p) (X.presheaf.stalk p) := by
  have hgen : ∀ {R : Type u} [CommRing R] (f : R →+* R), f = RingHom.id R →
      @Module.length R R _ _ (@Algebra.toModule R R _ _ f.toAlgebra) = Module.length R R := by
    rintro R _ f rfl
    have hmod : @Algebra.toModule R R _ _ (RingHom.id R).toAlgebra = Semiring.toModule := by
      ext a b; rfl
    exact congrArg (@Module.length R R _ _) hmod
  exact hgen (Scheme.Hom.stalkMap (𝟙 X) p).hom
    (congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_id X p))

/-- Pure-Mathlib Stacks 0EPH bridge: flat pullback of a principal divisor on an integral scheme
`W` over a field `k` equals the locally finite sum over the generic points `η` of `X` of the
length of `𝒪_{X, η}` times the pushforward of the principal divisor of the pulled-back function
on the reduced closure `V(η)`. -/
public theorem stacks_flatPullback_principalDivisor_eq_sum_components
    (k : Type u) [Field k] {X W : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sX]
    (sW : W ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sW]
    [AlgebraicGeometry.IsIntegral W]
    (f : X ⟶ W) [LocallyOfFiniteType f] [Flat f] (hf : f ≫ sW = sX) (r : ℕ)
    (hf_dim : ∀ s : W, Nonempty (f.fiber s) →
      ∀ Z ∈ irreducibleComponents (f.fiber s), topologicalKrullDim Z = (r : WithBot ℕ∞))
    (hf_fiber_dim : ∀ (x : X) (m : ℕ), Order.height (f.base x) = (m : ℕ∞) →
      f.IsFiberGenericPoint x → Order.height x = ((m + r : ℕ) : ℕ∞))
    {n : ℤ} (hW : ∃ m : ℕ, Order.height (genericPoint W) = (m : ℕ∞) ∧ (m : ℤ) = n + 1)
    (hInt : ∀ η : X, AlgebraicGeometry.IsIntegral
      (Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {η}, isClosed_closure⟩).subscheme)
    (hdom : ∀ η : {y : X // y ∈ genericPoints X}, IsDominant
      ((Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {η.1}, isClosed_closure⟩).subschemeι ≫ f))
    (hgen : ∀ η : {y : X // y ∈ genericPoints X},
      haveI := hInt η.1
      ((Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {η.1}, isClosed_closure⟩).subschemeι ≫ f).base
        (genericPoint (Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {η.1}, isClosed_closure⟩).subscheme) =
        genericPoint W)
    (φ : W.functionField) (hφ : φ ≠ 0) (x : X) :
    haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian sW
    W.ord φ (f.base x) * (AlgebraicCycle.pullbackMultiplicity f x : ℤ) =
      ∑ᶠ η : {y : X // y ∈ genericPoints X},
        let Z := (Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {η.1}, isClosed_closure⟩)
        haveI : AlgebraicGeometry.IsIntegral Z.subscheme := hInt η.1
        haveI : IsDominant (Z.subschemeι ≫ f) := hdom η
        haveI : IsLocallyNoetherian Z.subscheme :=
          LocallyOfFiniteType.isLocallyNoetherian (Z.subschemeι ≫ sX)
        ((Module.length (X.presheaf.stalk η.1) (X.presheaf.stalk η.1)).toNat : ℤ) *
          (∑ᶠ z ∈ Z.subschemeι.base ⁻¹' {x},
            Z.subscheme.ord ((AlgebraicGeometry.Scheme.Hom.functionFieldMap (Z.subschemeι ≫ f)).hom φ) z *
              (if Order.height z = Order.height (Z.subschemeι.base z)
                then (Z.subschemeι.residueDegree z : ℤ) else 0)) := by
  rw [pullbackMultiplicity_eq_fiberPullbackMult f x]
  have hf_fiber_dim : ∀ (x : X) (m : ℕ), Order.height (f.base x) = (m : ℕ∞) →
      IsFiberMax f x → Order.height x = ((m + r : ℕ) : ℕ∞) :=
    fun x m hm hmax => hf_fiber_dim x m hm ((isFiberGenericPoint_iff_isFiberMax f x).mpr hmax)
  have hff_eq : ∀ (η : {y : X // y ∈ genericPoints X}),
      let Z := (Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {η.1}, isClosed_closure⟩)
      haveI : AlgebraicGeometry.IsIntegral Z.subscheme := hInt η.1
      haveI : IsDominant (Z.subschemeι ≫ f) := hdom η
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap (Z.subschemeι ≫ f)).hom =
        dominantStalkMap (Z.subschemeι ≫ f) (hgen η) := fun η => by
    haveI : AlgebraicGeometry.IsIntegral (Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {η.1}, isClosed_closure⟩).subscheme := hInt η.1
    haveI : IsDominant ((Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨closure {η.1}, isClosed_closure⟩).subschemeι ≫ f) := hdom η
    exact (dominantStalkMap_eq_functionFieldMap _ (hgen η)).symm
  simp_rw [hff_eq]
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian sX
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian sW
  let C := Stacks.Chow.fieldChowSituation k
  have hfr : Stacks.AlgebraicGeometry.RelativeDimension f r := by
    intro s hs
    have hcomp := hf_dim s hs
    exact ⟨fun Z hZ W' hW' => (hcomp Z hZ).trans (hcomp W' hW').symm,
      topologicalKrullDim_eq_of_forall_irreducibleComponents r hcomp⟩
  have hW_rel : Stacks.Chow.relativeDimension C.dimensionFunction sW (genericPoint W) = n + 1 :=
    (relativeDimension_field_eq_iff sW (genericPoint W) (n + 1)).mpr hW
  have hW_dim : Stacks.Chow.schemeDeltaDimension C sW = ((n + 1 : ℤ) : EInt) := by
    rw [Stacks.Chow.schemeDeltaDimension_eq_genericPoint, hW_rel]
  have hmain := Stacks.Chow.flatPullback_principalDivisor_eq_sum_components C sX sW f hf r hfr
    hW_dim φ hφ x
  -- Rewrite LHS.
  rw [Stacks.Chow.flatPullback_apply, Stacks.Chow.principalDivisorCycle_apply] at hmain
  have hlhs : W.ord φ (f.base x) *
      Stacks.Chow.flatPullbackWeight C sX f (n + 1 - 1 + (r : ℤ)) x =
      W.ord φ (f.base x) * fiberPullbackMult f x := by
    by_cases hord : W.ord φ (f.base x) = 0
    · simp [hord]
    · congr 1
      have hdim_fx : Stacks.Chow.relativeDimension C.dimensionFunction sW (f.base x) = n := by
        have hmem := (Stacks.Chow.mem_cyclesOfDimension_iff_forall_point C sW (n + 1 - 1)
          (Stacks.Chow.principalDivisorCycle C sW hW_dim φ).val).mp
          (Stacks.Chow.principalDivisorCycle C sW hW_dim φ).property (f.base x)
          (by simpa [Stacks.Chow.principalDivisorCycle_apply] using hord)
        omega
      have hcast : n + 1 - 1 + (r : ℤ) = n + (r : ℤ) := by omega
      rw [hcast]
      refine flatPullbackWeight_eq_fiberPullbackMult sX f r fun hmax => ?_
      obtain ⟨m, hm_h, hm_eq⟩ := (relativeDimension_field_eq_iff sW (f.base x) n).mp hdim_fx
      exact (relativeDimension_field_eq_iff sX x (n + (r : ℤ))).mpr
        ⟨m + r, hf_fiber_dim x m hm_h hmax, by omega⟩
  rw [hlhs] at hmain
  -- Reindex RHS from `irreducibleComponents X` to `{y : X // y ∈ genericPoints X}`.
  let eComp : irreducibleComponents X ≃ {y : X // y ∈ genericPoints X} :=
    { toFun := fun S => ⟨S.property.1.genericPoint, by
        change closure ({S.property.1.genericPoint} : Set X) ∈ irreducibleComponents X
        rw [S.property.1.isGenericPoint_genericPoint
          (isClosed_of_mem_irreducibleComponents S.val S.property)]
        exact S.property⟩
      invFun := fun η => ⟨closure ({η.1} : Set X), η.2⟩
      left_inv := fun S => Subtype.ext
        (S.property.1.isGenericPoint_genericPoint
          (isClosed_of_mem_irreducibleComponents S.val S.property))
      right_inv := fun η => Subtype.ext
        ((isIrreducible_singleton.closure.isGenericPoint_genericPoint isClosed_closure).eq
          isGenericPoint_closure) }
  rw [hmain, ← finsum_comp_equiv eComp]
  refine finsum_congr fun S => ?_
  have hS_gen_mem : S.property.1.genericPoint ∈ genericPoints X := (eComp S).2
  have hheight_closed : ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (z : Z),
      Order.height z = Order.height (i.base z) := by
    intro Z i _ z
    have hr : closure ({i.base z} : Set X) = i.base '' closure ({z} : Set Z) := by
      have hcl := i.isClosedEmbedding.closure_image_eq ({z} : Set Z)
      rwa [Set.image_singleton] at hcl
    have hhomeo : (closure ({z} : Set Z) : Set Z) ≃ₜ (closure ({i.base z} : Set X) : Set X) :=
      ((i.isClosedEmbedding.isEmbedding.comp Topology.IsEmbedding.subtypeVal).toHomeomorph).trans
        (Homeomorph.setCongr (by rw [Set.range_comp, Subtype.range_coe, hr]))
    have hdim := hhomeo.isHomeomorph.topologicalKrullDim_eq
    have h1 : topologicalKrullDim (closure ({z} : Set Z) : Set Z) = (Order.height z : WithBot ℕ∞) := by
      rw [show topologicalKrullDim (closure ({z} : Set Z) : Set Z) =
          topologicalKrullDim ((schemePointsOrderIsoIrreducibleCloseds Z z : IrreducibleCloseds Z) : Set Z) from rfl,
        Stacks.topologicalKrullDim_irreducibleCloseds_eq_height,
        Order.height_orderIso (schemePointsOrderIsoIrreducibleCloseds Z) z]
    have h2 : topologicalKrullDim (closure ({i.base z} : Set X) : Set X) =
        (Order.height (i.base z) : WithBot ℕ∞) := by
      rw [show topologicalKrullDim (closure ({i.base z} : Set X) : Set X) =
          topologicalKrullDim ((schemePointsOrderIsoIrreducibleCloseds X (i.base z) : IrreducibleCloseds X) : Set X) from rfl,
        Stacks.topologicalKrullDim_irreducibleCloseds_eq_height,
        Order.height_orderIso (schemePointsOrderIsoIrreducibleCloseds X) (i.base z)]
    rw [h1, h2] at hdim
    exact WithBot.coe_injective hdim
  -- Compare component multiplicity `(cycleAssociatedToClosedSubscheme C sX (𝟙 X) (n + 1 + r)).val`.
  have hmult : (Stacks.Chow.cycleAssociatedToClosedSubscheme C sX (𝟙 X) (n + 1 + (r : ℤ))).val
      S.property.1.genericPoint =
      ((Module.length (X.presheaf.stalk S.property.1.genericPoint)
        (X.presheaf.stalk S.property.1.genericPoint)).toNat : ℤ) := by
    have hdim_comp := Stacks.Chow.schemeDeltaDimension_integralComponentAt_comp C sX sW f hf r hfr
      hW_dim S
    have : AlgebraicGeometry.IsIntegral (Stacks.Chow.integralComponentAt S.property.1.genericPoint).subscheme :=
      hInt S.property.1.genericPoint
    rw [Stacks.Chow.schemeDeltaDimension_eq_genericPoint] at hdim_comp
    have hpt : (Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι.base
        (genericPoint (Stacks.Chow.integralComponentAt S.property.1.genericPoint).subscheme) =
        S.property.1.genericPoint := by
      have hr : Set.range (Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι.base =
          closure ({S.property.1.genericPoint} : Set X) := by
        rw [Scheme.IdealSheafData.range_subschemeι, Stacks.Chow.coe_support_integralComponentAt]
      have hg : IsGenericPoint
          ((Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι.base
            (genericPoint (Stacks.Chow.integralComponentAt S.property.1.genericPoint).subscheme))
          (closure ((Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι.base ''
            (Set.univ : Set _))) :=
        (genericPoint_spec _).image
          (Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι.continuous
      rw [Set.image_univ,
        (Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι.isClosedEmbedding.isClosed_range.closure_eq,
        hr] at hg
      exact hg.eq isGenericPoint_closure
    have hrel : Stacks.Chow.relativeDimension C.dimensionFunction
        ((Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι ≫ sX)
        (genericPoint (Stacks.Chow.integralComponentAt S.property.1.genericPoint).subscheme) =
        Stacks.Chow.relativeDimension C.dimensionFunction sX S.property.1.genericPoint := by
      have hA0 : 0 ≤ Stacks.Chow.relativeDimension C.dimensionFunction
          ((Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι ≫ sX)
          (genericPoint (Stacks.Chow.integralComponentAt S.property.1.genericPoint).subscheme) :=
        relativeDimension_field_nonneg _ _
      have hB0 : 0 ≤ Stacks.Chow.relativeDimension C.dimensionFunction sX S.property.1.genericPoint :=
        relativeDimension_field_nonneg _ _
      have hh := hheight_closed (Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι
        (genericPoint (Stacks.Chow.integralComponentAt S.property.1.genericPoint).subscheme)
      rw [hpt,
        height_eq_relativeDimension_field
          ((Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι ≫ sX) _,
        height_eq_relativeDimension_field sX _] at hh
      have htoNat :
          (Stacks.Chow.relativeDimension C.dimensionFunction
            ((Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι ≫ sX)
            (genericPoint (Stacks.Chow.integralComponentAt S.property.1.genericPoint).subscheme)).toNat =
          (Stacks.Chow.relativeDimension C.dimensionFunction sX S.property.1.genericPoint).toNat := by
        exact_mod_cast hh
      omega
    have hdim_η : Stacks.Chow.relativeDimension C.dimensionFunction sX S.property.1.genericPoint =
        n + 1 + (r : ℤ) := by
      rw [hrel] at hdim_comp
      exact WithBotTop.coe_injective hdim_comp
    have hExists : ∃ ξ : genericPoints X, (𝟙 X : X ⟶ X).base ξ.val = S.property.1.genericPoint ∧
        Stacks.Chow.relativeDimension C.dimensionFunction sX S.property.1.genericPoint =
          n + 1 + (r : ℤ) :=
      ⟨⟨S.property.1.genericPoint, hS_gen_mem⟩, rfl, hdim_η⟩
    change Stacks.Chow.closedSubschemeCycleCoeff C sX (𝟙 X) (n + 1 + (r : ℤ))
      S.property.1.genericPoint = _
    rw [Stacks.Chow.closedSubschemeCycleCoeff, dite_eq_left hExists]
    have hξ_eq : hExists.choose.val = S.property.1.genericPoint := hExists.choose_spec.1
    rw [Stacks.Chow.componentMultiplicity, hξ_eq]
    exact congrArg (fun n : ℕ∞ => (n.toNat : ℤ)) (length_stalkMap_id X S.property.1.genericPoint)
  rw [hmult]
  congr 1
  -- Compare the properPushforward of principalDivisorCycle with AlgebraicCycle.map of ord.
  have : AlgebraicGeometry.IsIntegral (Stacks.Chow.integralComponentAt S.property.1.genericPoint).subscheme :=
    hInt S.property.1.genericPoint
  have : IsLocallyNoetherian (Stacks.Chow.integralComponentAt S.property.1.genericPoint).subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian
      ((Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι ≫ sX)
  have : IsDominant ((Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι ≫ f) :=
    hdom (eComp S)
  rw [Stacks.Chow.properPushforward_apply]
  refine finsum_mem_congr rfl fun z _ => ?_
  rw [Stacks.Chow.principalDivisorCycle_apply]
  congr 1
  · congr 1
    exact congrFun (congrArg DFunLike.coe
      (dominantFunctionFieldMap_eq_dominantStalkMap
        ((Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι ≫ f)
        (hgen (eComp S)))) φ
  · have hA0 : 0 ≤ Stacks.Chow.relativeDimension C.dimensionFunction
        ((Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι ≫ sX) z :=
      relativeDimension_field_nonneg _ z
    have hB0 : 0 ≤ Stacks.Chow.relativeDimension C.dimensionFunction sX
        ((Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι.base z) :=
      relativeDimension_field_nonneg sX _
    have hheq : Order.height z =
        Order.height ((Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι.base z) :=
      hheight_closed (Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι z
    have hrel_eq : Stacks.Chow.relativeDimension C.dimensionFunction
        ((Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι ≫ sX) z =
        Stacks.Chow.relativeDimension C.dimensionFunction sX
          ((Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι.base z) := by
      have hh := hheq
      rw [height_eq_relativeDimension_field
          ((Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι ≫ sX) z,
        height_eq_relativeDimension_field sX _] at hh
      have htoNat :
          (Stacks.Chow.relativeDimension C.dimensionFunction
            ((Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι ≫ sX) z).toNat =
          (Stacks.Chow.relativeDimension C.dimensionFunction sX
            ((Stacks.Chow.integralComponentAt S.property.1.genericPoint).subschemeι.base z)).toNat := by
        exact_mod_cast hh
      omega
    rw [ite_eq_left hrel_eq]
    exact (ite_eq_left hheq).symm

end HodgeAtoms.Chow.StacksBridge
