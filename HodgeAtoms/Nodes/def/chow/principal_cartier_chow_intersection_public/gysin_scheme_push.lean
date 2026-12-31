module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.Gysin42.ChernCapGysinCommute
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.ZeroScheme
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.GysinComponentDischarge
public import StacksFrontier.AlgebraicGeometry.Chow.Gysin42.ProperPushforwardInvertible
public import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.CapChernDivisorUnit
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge.api
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Chow.StacksHomotopyBridge

namespace HodgeAtoms.Stack

universe u

/-- The height of a point of a scheme over a field is the (converted) relative dimension for
the field Chow situation. -/
private theorem height_eq_relativeDimension_field {k : Type u} [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType sX] (x : X) :
    Order.height x =
      ((Stacks.Chow.relativeDimension
        (Stacks.Chow.fieldChowSituation k).dimensionFunction sX x).toNat : ℕ∞) := by
  let W := Stacks.Chow.integralComponentAt x
  haveI : AlgebraicGeometry.IsIntegral W.subscheme :=
    Stacks.Chow.isIntegral_integralComponentAt x
  have hgen : IsGenericPoint (genericPoint W.subscheme) (Set.univ : Set W.subscheme) :=
    genericPoint_spec W.subscheme
  have hr : Set.range W.subschemeι.base = closure ({x} : Set X) := by
    simp [W]
  have hpt : W.subschemeι (genericPoint W.subscheme) = x := by
    have h1 : IsGenericPoint (W.subschemeι (genericPoint W.subscheme))
        (closure (W.subschemeι '' (Set.univ : Set W.subscheme))) :=
      (genericPoint_spec W.subscheme).image W.subschemeι.continuous
    rw [Set.image_univ, W.subschemeι.isClosedEmbedding.isClosed_range.closure_eq, hr] at h1
    exact h1.eq isGenericPoint_closure
  have h1 := HodgeAtoms.topologicalKrullDim_eq_height_of_isClosedImmersion W.subschemeι
  rw [hpt] at h1
  have h2 := Stacks.Chow.topologicalKrullDim_eq_relativeDimension_toNat
    (Stacks.Chow.fieldChowSituation k) (fun _ _ => rfl) sX W.subschemeι
    (genericPoint W.subscheme) hgen
  rw [hpt] at h2
  exact WithBot.coe_injective (h1.symm.trans h2)

/-- The transported TauCeti pushforward of a cycle is the Stacks proper pushforward of the
transported cycle. -/
private theorem transported_cyclesMap_eq {K : Type u} [Field K]
    {X Y : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K)) (sY : Y ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] [LocallyOfFiniteType (Y ↘ Spec (.of K))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of K))] [IsProper f] (hf : f ≫ sY = sX) (n : ℤ)
    (α : Chow.cyclesOfDimension X n) :
    AddEquiv.addSubgroupCongr (tauCeti_cycles_eq sY n) (Chow.cyclesMap K f α) =
      Stacks.Chow.properPushforward (Stacks.Chow.fieldChowSituation K) sX sY f hf n
        (AddEquiv.addSubgroupCongr (tauCeti_cycles_eq sX n) α) := by
  classical
  apply Subtype.ext
  apply Function.locallyFinsuppWithin.ext
  intro y
  have hL : (AddEquiv.addSubgroupCongr (tauCeti_cycles_eq sY n) (Chow.cyclesMap K f α) :
      AlgebraicCycle Y ℤ) y =
      ∑ᶠ x ∈ f ⁻¹' {y}, (α : AlgebraicCycle X ℤ) x * f.residueDegree x := by
    exact Chow.cyclesMap_apply f α y
  have hR : (Stacks.Chow.properPushforward (Stacks.Chow.fieldChowSituation K) sX sY f hf n
      (AddEquiv.addSubgroupCongr (tauCeti_cycles_eq sX n) α) : AlgebraicCycle Y ℤ) y =
      ∑ᶠ x ∈ f.base ⁻¹' {y}, (α : AlgebraicCycle X ℤ) x *
        (if Stacks.Chow.relativeDimension
            (Stacks.Chow.fieldChowSituation K).dimensionFunction sX x =
          Stacks.Chow.relativeDimension
            (Stacks.Chow.fieldChowSituation K).dimensionFunction sY (f.base x)
        then (f.residueDegree x : ℤ) else 0) := by
    rw [Stacks.Chow.properPushforward_apply]
    apply finsum_congr
    intro x
    apply finsum_congr
    intro _hx
    rfl
  rw [hL, hR]
  apply finsum_congr
  intro x
  apply finsum_congr
  intro _hx
  by_cases hd : f.residueDegree x = 0
  · simp [hd]
  · have hhh : Order.height x = Order.height (f.base x) := by
      have h := TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero
        K f hd
      exact h.symm
    have hrel : Stacks.Chow.relativeDimension
          (Stacks.Chow.fieldChowSituation K).dimensionFunction sX x =
        Stacks.Chow.relativeDimension
          (Stacks.Chow.fieldChowSituation K).dimensionFunction sY (f.base x) := by
      have hx1 := height_eq_relativeDimension_field sX x
      have hy1 := height_eq_relativeDimension_field sY (f.base x)
      have hnnx := Stacks.Chow.relativeDimension_nonneg
        (Stacks.Chow.fieldChowSituation K) (fun _ _ => rfl) sX x
      have hnny := Stacks.Chow.relativeDimension_nonneg
        (Stacks.Chow.fieldChowSituation K) (fun _ _ => rfl) sY (f.base x)
      rw [hhh] at hx1
      have htoNat : (Stacks.Chow.relativeDimension
            (Stacks.Chow.fieldChowSituation K).dimensionFunction sX x).toNat =
          (Stacks.Chow.relativeDimension
            (Stacks.Chow.fieldChowSituation K).dimensionFunction sY (f.base x)).toNat := by
        exact_mod_cast hx1.symm.trans hy1
      omega
    rw [if_pos hrel]

/-- Under the TauCeti–Stacks comparison, proper pushforward of Chow classes along a proper
morphism of schemes over a field agrees with the Stacks proper pushforward. -/
theorem tauCeti_chowEquiv_map_proper {K : Type u} [Field K]
    {X Y : Over (Spec (.of K))} [IsLocallyNoetherian X.left] [IsLocallyNoetherian Y.left]
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom]
    (f : X ⟶ Y) [IsProper f.left] (n : ℤ) (β : Chow.ChowGroup X.left n) :
    letI : X.left.Over (Spec (.of K)) := ⟨X.hom⟩
    letI : Y.left.Over (Spec (.of K)) := ⟨Y.hom⟩
    letI : f.left.IsOver (Spec (.of K)) := ⟨Over.w f⟩
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of K)) := ‹LocallyOfFiniteType X.hom›
    letI : LocallyOfFiniteType (Y.left ↘ Spec (.of K)) := ‹LocallyOfFiniteType Y.hom›
    tauCeti_chowEquiv Y.hom n (Chow.ChowGroup.map K f.left β) =
      Stacks.Chow.properChowPushforward (Stacks.Chow.fieldChowSituation K) X.hom Y.hom f.left
        (Over.w f) n
        (Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence_of_isProper
          (Stacks.Chow.fieldChowSituation K) X.hom Y.hom f.left (Over.w f) n)
        (tauCeti_chowEquiv X.hom n β) := by
  classical
  letI : X.left.Over (Spec (.of K)) := ⟨X.hom⟩
  letI : Y.left.Over (Spec (.of K)) := ⟨Y.hom⟩
  letI : f.left.IsOver (Spec (.of K)) := ⟨Over.w f⟩
  letI : LocallyOfFiniteType (X.left ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  letI : LocallyOfFiniteType (Y.left ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType Y.hom)
  obtain ⟨α, rfl⟩ := TauCeti.AlgebraicGeometry.Chow.cycleClass_surjective β
  calc tauCeti_chowEquiv Y.hom n (Chow.ChowGroup.map K f.left (Chow.cycleClass α))
      = tauCeti_chowEquiv Y.hom n (Chow.cycleClass (Chow.cyclesMap K f.left α)) :=
        congrArg _ (HodgeAtoms.Chow.ChowGroup.map_cycleClass f.left α)
    _ = QuotientAddGroup.mk' (Stacks.Chow.rationalEquivalences
          (Stacks.Chow.fieldChowSituation K) Y.hom n)
          (AddEquiv.addSubgroupCongr (tauCeti_cycles_eq Y.hom n)
            (Chow.cyclesMap K f.left α)) :=
        tauCeti_chowEquiv_mk Y.hom n _
    _ = QuotientAddGroup.mk' (Stacks.Chow.rationalEquivalences
          (Stacks.Chow.fieldChowSituation K) Y.hom n)
          (Stacks.Chow.properPushforward (Stacks.Chow.fieldChowSituation K) X.hom Y.hom
            f.left (Over.w f) n
            (AddEquiv.addSubgroupCongr (tauCeti_cycles_eq X.hom n) α)) :=
        congrArg _ (transported_cyclesMap_eq X.hom Y.hom f.left (Over.w f) n α)
    _ = Stacks.Chow.properChowPushforward (Stacks.Chow.fieldChowSituation K) X.hom Y.hom
          f.left (Over.w f) n
          (Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence_of_isProper
            (Stacks.Chow.fieldChowSituation K) X.hom Y.hom f.left (Over.w f) n)
          (tauCeti_chowEquiv X.hom n (Chow.cycleClass α)) :=
        (Stacks.Chow.properChowPushforward_mk (Stacks.Chow.fieldChowSituation K) X.hom Y.hom
          f.left (Over.w f) n _ _).symm.trans
          (congrArg _
            (tauCeti_chowEquiv_mk X.hom n α).symm)

/-- **Stacks 02TA in TauCeti terms.** For a proper morphism `f : X' → X` of schemes over a
field, a function `g` on `X` (the coordinate of a map to the affine line) and a class `β` on
`X'`, the Gysin class of the pushforward `f_*β` along the zero scheme of `g` is the pushforward
along the induced map of zero schemes of the Gysin class of `β` for the pulled-back function. -/
theorem gysin_tauCeti_properPushforward {K : Type u} [Field K]
    {X X' : Over (Spec (.of K))} [IsLocallyNoetherian X.left] [IsLocallyNoetherian X'.left]
    [hXft : LocallyOfFiniteType X.hom] [hX'ft : LocallyOfFiniteType X'.hom]
    (f : X' ⟶ X) [IsProper f.left]
    (τ : X.left ⟶ 𝔸(PUnit.{u + 1}; Spec (.of K))) (a : ℤ)
    (β : Chow.ChowGroup X'.left (a + 1)) :
    letI : X.left.Over (Spec (.of K)) := ⟨X.hom⟩
    letI : X'.left.Over (Spec (.of K)) := ⟨X'.hom⟩
    letI : f.left.IsOver (Spec (.of K)) := ⟨Over.w f⟩
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of K)) := hXft
    letI : LocallyOfFiniteType (X'.left ↘ Spec (.of K)) := hX'ft
    let g := τ.appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit)
    letI : IsProper (Stacks.Chow.zeroSchemePullbackHom f.left
      (Stacks.AlgebraicGeometry.Scheme.unitModule X.left) g) :=
      Stacks.Chow.isProper_zeroSchemePullbackHom f.left
        (Stacks.AlgebraicGeometry.Scheme.unitModule X.left) g
    let S := Stacks.Chow.fieldChowSituation K
    Stacks.Chow.gysinChowOfInvertible S X.hom a
        (Stacks.AlgebraicGeometry.Scheme.unitModule X.left) g
        (tauCeti_chowEquiv X.hom (a + 1) (Chow.ChowGroup.map K f.left β)) =
      Stacks.Chow.properChowPushforward S
        ((Stacks.Chow.pullbackZeroScheme f.left
          (Stacks.AlgebraicGeometry.Scheme.unitModule X.left) g).subschemeι ≫ X'.hom)
        ((Stacks.Divisors.zeroScheme X.left
          (Stacks.AlgebraicGeometry.Scheme.unitModule X.left) g).subschemeι ≫ X.hom)
        (Stacks.Chow.zeroSchemePullbackHom f.left
          (Stacks.AlgebraicGeometry.Scheme.unitModule X.left) g)
        (Stacks.Chow.zeroSchemePullbackHom_comp f.left
          (Stacks.AlgebraicGeometry.Scheme.unitModule X.left) g S X.hom X'.hom (Over.w f)) a
        (Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence_of_isProper S
          ((Stacks.Chow.pullbackZeroScheme f.left
            (Stacks.AlgebraicGeometry.Scheme.unitModule X.left) g).subschemeι ≫ X'.hom)
          ((Stacks.Divisors.zeroScheme X.left
            (Stacks.AlgebraicGeometry.Scheme.unitModule X.left) g).subschemeι ≫ X.hom)
          (Stacks.Chow.zeroSchemePullbackHom f.left
            (Stacks.AlgebraicGeometry.Scheme.unitModule X.left) g)
          (Stacks.Chow.zeroSchemePullbackHom_comp f.left
            (Stacks.AlgebraicGeometry.Scheme.unitModule X.left) g S X.hom X'.hom (Over.w f)) a)
        (Stacks.Chow.gysinChowOfInvertible S X'.hom a
          ((AlgebraicGeometry.Scheme.Modules.pullback f.left).obj
            (Stacks.AlgebraicGeometry.Scheme.unitModule X.left))
          (Stacks.AlgebraicGeometry.pullbackGlobalSections f.left
            (Stacks.AlgebraicGeometry.Scheme.unitModule X.left) g)
          (tauCeti_chowEquiv X'.hom (a + 1) β)) := by
  classical
  rw [tauCeti_chowEquiv_map_proper]
  exact Stacks.Chow.gysinChowOfInvertible_properChowPushforward
    (Stacks.Chow.fieldChowSituation K) X.hom X'.hom f.left (Over.w f) a
    (Stacks.AlgebraicGeometry.Scheme.unitModule X.left)
    (τ.appTop (AffineSpace.coord (Spec (.of K)) PUnit.unit))
    (Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence_of_isProper
      (Stacks.Chow.fieldChowSituation K) X'.hom X.hom f.left (Over.w f) (a + 1))
    (tauCeti_chowEquiv X'.hom (a + 1) β)

end HodgeAtoms.Stack
