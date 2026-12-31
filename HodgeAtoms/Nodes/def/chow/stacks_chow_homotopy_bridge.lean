module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.RingTheory.Length
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.Unconditional
public import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.Base
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalenceDefs
public import TauCeti.AlgebraicGeometry.Chow.Basic
import StacksFrontier.AlgebraicGeometry.Chow.ChowToolkit.RationalEquivalenceFinsum
import StacksFrontier.AlgebraicGeometry.Chow.DimensionFunction.PrincipalDivisor
import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicSectionIndependence
import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
import StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension
import StacksFrontier.RingTheory.GeometricallyIntegral.NowhereDenseFibreAux

/-!
# Module-isolated Stacks Chow homotopy bridge (Tags 02TT)

Compares the dimension grading and principal divisor relations over a field with those
on TauCeti cycles. The affine-bundle theorem retains its pure Mathlib interface.
* **Stacks 02TT**: flat pullback along an affine-space bundle over a field is surjective on Chow
  groups in every degree (both nonnegative and negative).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Order Topology TopologicalSpace

namespace HodgeAtoms.Chow.StacksHomotopyBridge

universe u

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

private lemma height_eq_of_isClosedImmersion {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (z : Z) :
    Order.height z = Order.height (i.base z) := by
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

private lemma relativeDimension_eq_of_isClosedImmersion {k : Type u} [Field k]
    {X Z : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sX]
    (i : Z ⟶ X) [IsClosedImmersion i] (z : Z) :
    Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation k).dimensionFunction (i ≫ sX) z =
      Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation k).dimensionFunction sX (i.base z) := by
  have hA0 := relativeDimension_field_nonneg (i ≫ sX) z
  have hB0 := relativeDimension_field_nonneg sX (i.base z)
  have hh := height_eq_of_isClosedImmersion i z
  rw [height_eq_relativeDimension_field (i ≫ sX) z,
    height_eq_relativeDimension_field sX (i.base z)] at hh
  have htoNat :
      (Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation k).dimensionFunction (i ≫ sX) z).toNat =
      (Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation k).dimensionFunction sX (i.base z)).toNat := by
    exact_mod_cast hh
  omega

private lemma flatPullbackWeight_eq_fiberMult {k : Type u} [Field k]
    {X Y : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sX]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [Flat f]
    (r : ℕ) {m : ℤ} {x : X}
    (hdim_max : (∀ z : X, f.base z = f.base x → z ⤳ x → z = x) →
      Stacks.Chow.relativeDimension
        (Stacks.Chow.fieldChowSituation k).dimensionFunction sX x = m + (r : ℤ)) :
    Stacks.Chow.flatPullbackWeight (Stacks.Chow.fieldChowSituation k) sX f (m + (r : ℤ)) x =
      (open scoped Classical in
        if ∀ z : X, f.base z = f.base x → z ⤳ x → z = x then
          ((Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸
            Ideal.map (f.stalkMap x).hom
              (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.base x))))).toNat : ℤ)
        else 0) := by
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
  by_cases hmax : ∀ z : X, f.base z = f.base x → z ⤳ x → z = x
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
      (Stacks.Chow.fieldChowSituation k) sX f (m + (r : ℤ)) x hex hdim, ite_eq_left hmax]
  · rw [ite_eq_right hmax]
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

/-- Pure-Mathlib Stacks 02TT bridge: for an affine-space bundle `f : X ⟶ Y` of rank `r` over a
field `k`, every `(n + r)`-cycle `α` on `X` is rationally equivalent to the flat pullback of an
`n`-cycle `β` on `Y`, for every `n : ℤ`. -/
public theorem stacks_affineSpaceBundle_flatPullback_surjective
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    (sY : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sY]
    (f : X ⟶ Y) [IsLocallyNoetherian X] (r : ℕ)
    (hbundle : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧
      ∃ e : (f ⁻¹ᵁ U).toScheme ≅ 𝔸(ULift.{u} (Fin r); U.toScheme),
        e.hom ≫ (𝔸(ULift.{u} (Fin r); U.toScheme) ↘ U.toScheme) = f ∣_ U)
    (hf_fiber_dim : ∀ (x : X) (m : ℕ), Order.height (f.base x) = (m : ℕ∞) →
      (∀ z : X, f.base z = f.base x → z ⤳ x → z = x) →
      Order.height x = ((m + r : ℕ) : ℕ∞))
    (n : ℤ)
    (α : AlgebraicCycle X ℤ)
    (hα : ∀ x : X, α x ≠ 0 → ∃ m : ℕ, Order.height x = (m : ℕ∞) ∧ (m : ℤ) = n + (r : ℤ)) :
    ∃ (β : AlgebraicCycle Y ℤ),
      (∀ y : Y, β y ≠ 0 → ∃ m : ℕ, Order.height y = (m : ℕ∞) ∧ (m : ℤ) = n) ∧
      ∃ (J : Type u) (W : J → Scheme.{u}) (i : ∀ j, W j ⟶ X)
        (hi : ∀ j, IsClosedImmersion (i j)) (hInt : ∀ j, AlgebraicGeometry.IsIntegral (W j)),
        (∀ j, ∃ m : ℕ, Order.height (genericPoint (W j)) = (m : ℕ∞) ∧ (m : ℤ) = n + (r : ℤ) + 1) ∧
        (LocallyFinite fun j ↦ Set.range (i j)) ∧
        ∃ g : ∀ j, (W j).functionFieldˣ,
          ∀ x : X,
            open scoped Classical in
            α x - β (f.base x) *
              (if ∀ z : X, f.base z = f.base x → z ⤳ x → z = x then
                ((Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸
                  Ideal.map (f.stalkMap x).hom
                    (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.base x))))).toNat : ℤ)
              else 0) =
              ∑ᶠ j : J,
                haveI := hi j
                haveI := hInt j
                haveI : IsLocallyNoetherian (W j) :=
                  LocallyOfFiniteType.isLocallyNoetherian (i j)
                if h : x ∈ Set.range (i j) then
                  if Order.coheight h.choose = 1 then
                    (W j).ord (g j : (W j).functionField) h.choose
                  else 0
                else 0 := by
  classical
  have : LocallyOfFiniteType f :=
    Stacks.Chow.locallyOfFiniteType_of_isAffineSpaceBundle f r hbundle
  have : Flat f := Stacks.Chow.flat_of_isAffineSpaceBundle f r hbundle
  have hf_rel : Stacks.AlgebraicGeometry.RelativeDimension f r :=
    Stacks.Chow.relativeDimension_of_isAffineSpaceBundle f r hbundle
  have : LocallyOfFiniteType (f ≫ sY) := inferInstance
  let C := Stacks.Chow.fieldChowSituation k
  have hα_mem : α ∈ Stacks.Chow.cyclesOfDimension C (f ≫ sY) (n + (r : ℤ)) := by
    rw [Stacks.Chow.mem_cyclesOfDimension_iff_forall_point]
    intro x hx
    exact (relativeDimension_field_eq_iff (f ≫ sY) x (n + (r : ℤ))).mpr (hα x hx)
  let αC : Stacks.Chow.CycleGroup C (f ≫ sY) (n + (r : ℤ)) := ⟨α, hα_mem⟩
  have hsurj := Stacks.Chow.flatPullbackChow_surjective_of_isAffineSpaceBundle_unconditional
    C sY f r hf_rel hbundle n
  obtain ⟨b, hb⟩ := hsurj (QuotientAddGroup.mk' (Stacks.Chow.rationalEquivalences C (f ≫ sY) (n + (r : ℤ))) αC)
  obtain ⟨βC, rfl⟩ := QuotientAddGroup.mk'_surjective _ b
  rw [Stacks.Chow.flatPullbackChow_mk] at hb
  have hdiff : αC - Stacks.Chow.flatPullback C (f ≫ sY) sY f rfl r hf_rel n βC ∈
      Stacks.Chow.rationalEquivalences C (f ≫ sY) (n + (r : ℤ)) := by
    have hsub := QuotientAddGroup.eq.mp hb.symm
    have hneg := (Stacks.Chow.rationalEquivalences C (f ≫ sY) (n + (r : ℤ))).neg_mem hsub
    have heq : -(-αC + Stacks.Chow.flatPullback C (f ≫ sY) sY f rfl r hf_rel n βC) =
        αC - Stacks.Chow.flatPullback C (f ≫ sY) sY f rfl r hf_rel n βC := by abel
    rwa [heq] at hneg
  obtain ⟨J, V, hV, hDimV, hLocalV, g, hg⟩ :=
    (Stacks.Chow.mem_rationalEquivalences C (f ≫ sY) (n + (r : ℤ)) _).mp hdiff
  refine ⟨βC.val, ?_, J, fun j ↦ (V j).subscheme, fun j ↦ (V j).subschemeι,
    fun j ↦ inferInstance, hV, ?_, ?_,
    fun j ↦
      haveI := hV j
      Units.map (Stacks.Chow.rationalFunctionsEquivFunctionField (V j).subscheme).val.toMonoidHom (g j),
    fun x ↦ ?_⟩
  · intro y hy
    exact (relativeDimension_field_eq_iff sY y n).mp
      ((Stacks.Chow.mem_cyclesOfDimension_iff_forall_point C sY n βC.val).mp βC.property y hy)
  · intro j
    have := hV j
    have hdimj := hDimV j
    rw [Stacks.Chow.schemeDeltaDimension_eq_genericPoint] at hdimj
    have hrelj : Stacks.Chow.relativeDimension C.dimensionFunction ((V j).subschemeι ≫ f ≫ sY)
        (genericPoint (V j).subscheme) = n + (r : ℤ) + 1 :=
      WithBotTop.coe_injective hdimj
    exact (relativeDimension_field_eq_iff ((V j).subschemeι ≫ f ≫ sY)
      (genericPoint (V j).subscheme) (n + (r : ℤ) + 1)).mp hrelj
  · have hsets : (fun j ↦ Set.range (V j).subschemeι) = (fun j ↦ ((V j).support : Set X)) :=
      funext fun j ↦ (V j).range_subschemeι
    simpa only [hsets] using hLocalV
  · have hgx := hg x
    change α x - (Stacks.Chow.flatPullback C (f ≫ sY) sY f rfl r hf_rel n βC).val x = _ at hgx
    rw [Stacks.Chow.flatPullback_apply] at hgx
    have hpull : βC.val (f.base x) *
        Stacks.Chow.flatPullbackWeight C (f ≫ sY) f (n + (r : ℤ)) x =
        βC.val (f.base x) *
          (if ∀ z : X, f.base z = f.base x → z ⤳ x → z = x then
            ((Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸
              Ideal.map (f.stalkMap x).hom
                (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.base x))))).toNat : ℤ)
          else 0) := by
      by_cases hβ0 : βC.val (f.base x) = 0
      · simp [hβ0]
      · congr 1
        have hdim_fx : Stacks.Chow.relativeDimension C.dimensionFunction sY (f.base x) = n :=
          (Stacks.Chow.mem_cyclesOfDimension_iff_forall_point C sY n βC.val).mp βC.property
            (f.base x) hβ0
        refine flatPullbackWeight_eq_fiberMult (f ≫ sY) f r fun hmax => ?_
        obtain ⟨m, hm_h, hm_eq⟩ := (relativeDimension_field_eq_iff sY (f.base x) n).mp hdim_fx
        exact (relativeDimension_field_eq_iff (f ≫ sY) x (n + (r : ℤ))).mpr
          ⟨m + r, hf_fiber_dim x m hm_h hmax, by omega⟩
    rw [← hpull, hgx]
    unfold Stacks.Chow.principalDivisorFamilyCoefficient
    refine finsum_congr fun j => ?_
    have := hV j
    have : IsLocallyNoetherian (V j).subscheme :=
      LocallyOfFiniteType.isLocallyNoetherian ((V j).subschemeι ≫ f ≫ sY)
    unfold Stacks.Chow.principalDivisorPushforward
    by_cases hx : x ∈ Set.range (V j).subschemeι
    · rw [dite_eq_left hx]
      simp only [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
      have hpre : (V j).subschemeι.base ⁻¹' {x} = {hx.choose} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h => (V j).subschemeι.isClosedEmbedding.injective (h.trans hx.choose_spec.symm),
          fun h => h ▸ hx.choose_spec⟩
      rw [hpre, finsum_mem_singleton]
      simp only [C, AlgebraicCycle.mapCoeff,
        relativeDimension_eq_of_isClosedImmersion (f ≫ sY) (V j).subschemeι hx.choose,
        ↓reduceIte, Stacks.Chow.residueDegree_eq_one_of_isClosedImmersion, Nat.cast_one, mul_one,
        Stacks.Chow.principalCycle_apply]
      by_cases hc : Order.coheight hx.choose = 1 <;> simp [hc]
    · rw [dite_eq_right hx]
      simp only [AlgebraicCycle.map, Function.locallyFinsupp.map_apply]
      have hpre : (V j).subschemeι.base ⁻¹' {x} = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro h
        exact hx ⟨z, h⟩
      rw [hpre, finsum_mem_empty]


section TauCeti

open TauCeti.AlgebraicGeometry.Chow

variable {k : Type u} [Field k] {X : Scheme.{u}}
  (sX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sX]

/-- Over a field the dimension grading of TauCeti on algebraic cycles is the Stacks grading. -/
theorem tauCeti_cycles_eq (n : ℤ) :
    cyclesOfDimension X n =
      Stacks.Chow.cyclesOfDimension (Stacks.Chow.fieldChowSituation k) sX n := by
  apply SetLike.ext
  intro α
  rw [mem_cyclesOfDimension_iff, Stacks.Chow.mem_cyclesOfDimension_iff_forall_point]
  exact ⟨fun h x hx => (relativeDimension_field_eq_iff sX x n).mpr (mem_pointsOfDimension.mp (h hx)),
    fun h x hx => mem_pointsOfDimension.mpr ((relativeDimension_field_eq_iff sX x n).mp (h x hx))⟩

/-- The two dimension tests for an integral member of a principal divisor family coincide. -/
theorem tauCeti_generic_dimension [AlgebraicGeometry.IsIntegral X] (n : ℤ) :
    genericPoint X ∈ pointsOfDimension X n ↔
      Stacks.Chow.schemeDeltaDimension (Stacks.Chow.fieldChowSituation k) sX = (n : EInt) := by
  rw [Stacks.Chow.schemeDeltaDimension_eq_genericPoint, mem_pointsOfDimension]
  exact ⟨fun h => congrArg (fun z : ℤ => (z : EInt))
      ((relativeDimension_field_eq_iff sX (genericPoint X) n).mpr h),
    fun h => (relativeDimension_field_eq_iff sX (genericPoint X) n).mp
      (WithBotTop.coe_injective h)⟩

/-- Pushforward along a closed immersion has identical coefficients for both weight functions. -/
theorem tauCeti_closed_pushforward_eq {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (c : AlgebraicCycle Z ℤ) :
    AlgebraicCycle.map i height height c =
      AlgebraicCycle.map i
        (Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation k).dimensionFunction (i ≫ sX))
        (Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation k).dimensionFunction sX) c := by
  apply Function.locallyFinsuppWithin.ext
  intro x
  simp only [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, AlgebraicCycle.mapCoeff,
    height_eq_of_isClosedImmersion i, relativeDimension_eq_of_isClosedImmersion sX i, ↓reduceIte]

variable [IsLocallyNoetherian X]

/-- Rational equivalence is unchanged by passing from closed immersions to ideal sheaves.
The comparison is for locally finite families and every integer degree. -/
theorem tauCeti_ratEquiv_iff (n : ℤ) (α : cyclesOfDimension X n) :
    α ∈ RatEquiv X n ↔
      AddEquiv.addSubgroupCongr (tauCeti_cycles_eq sX n) α ∈
        Stacks.Chow.rationalEquivalences (Stacks.Chow.fieldChowSituation k) sX n := by
  let C := Stacks.Chow.fieldChowSituation k
  have hdiv : ∀ {Z : Scheme.{u}} [AlgebraicGeometry.IsIntegral Z] [IsLocallyNoetherian Z] (r : Z.functionFieldˣ),
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div r = Stacks.Chow.principalCycle Z r := by
    intro Z _ _ r
    apply Function.locallyFinsuppWithin.ext
    intro y
    rw [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply, Stacks.Chow.principalCycle_apply]
  rw [mem_ratEquiv_iff, Stacks.Chow.mem_rationalEquivalences]
  constructor
  · rintro ⟨F, hF⟩
    have hd : ∀ j, Stacks.Chow.schemeDeltaDimension C (F.i j ≫ sX) = ((n + 1 : ℤ) : EInt) :=
      fun j => (tauCeti_generic_dimension (F.i j ≫ sX) (n + 1)).mp (F.genericPoint_mem j)
    let a : ∀ j, Stacks.Chow.CycleGroup C (F.i j ≫ sX) n := fun j =>
      ⟨Stacks.Chow.principalCycle (F.W j) (F.r j), by
        simpa only [add_sub_cancel_right] using
          Stacks.Chow.principalCycle_mem_cyclesOfDimension C (F.i j ≫ sX) (hd j) (F.r j)⟩
    have ha : ∀ j, Stacks.Chow.IsRationallyEquivalentToZero C (F.i j ≫ sX) n (a j) :=
      fun j => Stacks.Chow.isRationallyEquivalentToZero_of_eq_principalCycle C
        (F.i j ≫ sX) (hd j) (F.r j).ne_zero (a j) rfl
    refine Stacks.Chow.rationallyEquivalentToZero_finsum_of_isClosedImmersion C sX n
      F.i F.locallyFinite a ha _ ?_
    intro x
    change α.val x = _
    rw [← hF, F.cycle_apply]
    refine finsum_congr fun j => ?_
    rw [F.component_def, tauCeti_closed_pushforward_eq sX, hdiv] <;> rfl
  · rintro ⟨J, V, hV, hdim, hloc, g, hg⟩
    let F : RatEquivFamily X n :=
      { ι := J
        W := fun j => (V j).subscheme
        i := fun j => (V j).subschemeι
        isClosedImmersion := fun _ => inferInstance
        isIntegral := hV
        genericPoint_mem := fun j => by
          have := hV j
          exact (tauCeti_generic_dimension ((V j).subschemeι ≫ sX) (n + 1)).mpr (hdim j)
        r := fun j => by
          have := hV j
          exact Units.map (Stacks.Chow.rationalFunctionsEquivFunctionField
            (V j).subscheme).val.toMonoidHom (g j)
        locallyFinite := by
          simpa only [Scheme.IdealSheafData.range_subschemeι] using hloc }
    refine ⟨F, ?_⟩
    apply Function.locallyFinsuppWithin.ext
    intro x
    refine Eq.trans ?_ (hg x).symm
    rw [F.cycle_apply, Stacks.Chow.principalDivisorFamilyCoefficient]
    refine finsum_congr fun j => ?_
    letI : IsClosedImmersion (F.i j) := F.isClosedImmersion j
    letI : AlgebraicGeometry.IsIntegral (F.W j) := F.isIntegral j
    letI : IsLocallyNoetherian (F.W j) := LocallyOfFiniteType.isLocallyNoetherian (F.i j ≫ sX)
    rw [F.component_def, tauCeti_closed_pushforward_eq sX, hdiv] <;> rfl

/-- The canonical equivalence of Chow groups over a field, induced by the identity on cycles. -/
noncomputable def tauCeti_chowEquiv (n : ℤ) :
    ChowGroup X n ≃+ Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation k) sX n :=
  let e := AddEquiv.addSubgroupCongr (tauCeti_cycles_eq sX n)
  let R := Stacks.Chow.rationalEquivalences (Stacks.Chow.fieldChowSituation k) sX n
  let f := (QuotientAddGroup.mk' R).comp e.toAddMonoidHom
  have hz : ∀ α, f α = 0 ↔ α ∈ RatEquiv X n := by
    intro α
    exact (QuotientAddGroup.eq_zero_iff (e α)).trans (tauCeti_ratEquiv_iff sX n α).symm
  have h : RatEquiv X n ≤ f.ker := fun α hα => (hz α).mpr hα
  let g := ChowGroup.lift f h
  AddEquiv.ofBijective g (by
    constructor
    · intro a b hab
      have hzero : g (a - b) = 0 := by rw [map_sub, hab, sub_self]
      apply sub_eq_zero.mp
      obtain ⟨α, hα⟩ := cycleClass_surjective (a - b)
      rw [← hα] at hzero ⊢
      rw [show g (cycleClass α) = f α from ChowGroup.lift_cycleClass f h α] at hzero
      exact cycleClass_eq_zero_iff.mpr ((hz α).mp hzero)
    · intro b
      obtain ⟨β, rfl⟩ := QuotientAddGroup.mk'_surjective R b
      obtain ⟨α, rfl⟩ := e.surjective β
      exact ⟨cycleClass α, ChowGroup.lift_cycleClass f h α⟩)

end TauCeti

end HodgeAtoms.Chow.StacksHomotopyBridge
