module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_weil_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.DimensionClassCodimension
public import HodgeAtoms.Nodes.def.chow.closed_subscheme_cycle
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_weil_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolved_cycle_candidate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.resolved_point_cycle
import HodgeAtoms.Nodes.def.chow.cycle_eq_sum_single
import HodgeAtoms.Nodes.def.chow.closed_subscheme_cycle_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.poincare_dual_pushforward_pairing.cup_cap
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
import HodgeAtoms.Nodes.ROOT.rational_fourfold_degree_four_algebraicity.fourfold_cycle_transport_of_iso.poincare_duality_eq_cap
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.fourfold_chern_degree
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.chow_zero_degree_helpers
import HodgeAtoms.Nodes.def.chow.flat_pullback_cycles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing_apply.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.projective_resolution_of_integral_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.rational_fundamental_class.api
import HodgeAtoms.Nodes.def.chow.stacks_chow_homotopy_bridge.api
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.RealizationChowBridge
import StacksFrontier.AlgebraicGeometry.Chow.Intersection.CohenMacaulayIntersectionProduct

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular MonoidalCategory
open Stacks.WeilCohomology Stacks.WeilCohomology.SmoothProjectiveScheme Stacks.Chow
open HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

namespace BettiWeil

/-- The canonical map from Betti cohomology to the twisted graded piece commutes with a change
of the degree index. -/
theorem bettiToTw_cast (X : (SmoothProjectiveScheme ℂ).FullSubcategory) {p q : ℕ} (h : p = q)
    (z : ℤ) (hp : (p : ℤ) = z) (hq : (q : ℤ) = z) (r : ℤ)
    (α : bettiNatPiece X p) :
    bettiToTw X q z hq r (h ▸ α) = bettiToTw X p z hp r α := by
  subst h
  rfl

/-- The Kronecker pairing is unchanged by transporting the cohomology degree. -/
theorem singularKronecker_cohom_cast (T : TopCat.{0}) {n₁ n₂ : ℕ} (h : n₁ = n₂)
    (α : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n₁)
    (z : Homology ℚ T n₂) :
    (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ n₂
        (h ▸ α)).hom z =
      (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ n₁ α).hom
        (cast (congrArg (fun d => (Homology ℚ T d : Type)) h.symm) z) := by
  subst h
  rfl

/-- Evaluating a cup product on a homology class is evaluating the second factor on the cap
product of the first factor, for a total degree not syntactically the sum of the two factors. -/
theorem singularKronecker_singularCup_eq_cap_of_eq (T : TopCat.{0}) (p q n : ℕ)
    (h : p + q = n)
    (a : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
    (b : T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) q)
    (z : Homology ℚ T n) :
    (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ n
        (T.singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          p q n h a b)).hom z =
      (T.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ q b).hom
        (standardCapCohomologyLinear ℚ T p q
          ((cochainModelComparison ℚ T p).symm.toLinearEquiv.toLinearMap a)
          (cast (congrArg (fun i => (Homology ℚ T i : Type)) h.symm) z)) := by
  subst h
  exact singularKronecker_singularCup_eq_cap T p q a b z

/-- The twisted cup product of two Betti classes in `bettiWeil` agrees with the twisted cup
product of their untwisted classes, for any chosen total twist `r` and proof `s + t = r`. -/
theorem bettiToTw_cup_dim (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    (p q : ℕ) (zp zq zn : ℤ) (hp : (p : ℤ) = zp) (hq : (q : ℤ) = zq)
    (hn : ((p + q : ℕ) : ℤ) = zn) (hsum : zp + zq = zn)
    (s t r : ℤ) (hst : s + t = r)
    (α : bettiNatPiece X p) (β : bettiNatPiece X q) :
    bettiWeil.toWeilData.cupTw X zp zq zn hsum s t r hst
        (bettiToTw X p zp hp s α) (bettiToTw X q zq hq t β) =
      bettiToTw X (p + q) zn hn r
        ((bettiSpace X).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q (p + q) rfl α β) := by
  apply (tateTwistCoordinates (V := bettiGrade X zn) bettiCoord r).injective
  refine (bettiUntwist_tateCup
    (bettiWeil.toWeilData.cup X zp zq zn hsum) s t r hst
    (bettiToTw X p zp hp s α) (bettiToTw X q zq hq t β)).trans ?_
  apply Subtype.ext
  change ((tateTwistCoordinates (V := bettiGrade X zp) bettiCoord s (bettiToTw X p zp hp s α) :
      bettiCohomology X) *
      (tateTwistCoordinates (V := bettiGrade X zq) bettiCoord t (bettiToTw X q zq hq t β) :
      bettiCohomology X)) =
    (tateTwistCoordinates (V := bettiGrade X zn) bettiCoord r
      (bettiToTw X (p + q) zn hn r
        ((bettiSpace X).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q (p + q) rfl α β)) : bettiCohomology X)
  rw [tateTwistCoordinates_bettiToTw X p zp hp s α,
    tateTwistCoordinates_bettiToTw X q zq hq t β,
    tateTwistCoordinates_bettiToTw X (p + q) zn hn r
      ((bettiSpace X).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
        (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q (p + q) rfl α β)]
  exact TopCat.of_mul_of_singularCohomology (bettiSpace X) α β

/-- For an integral closed subscheme `j : W ⟶ X` of dimension `k` and a projective birational
resolution `r : Y ⟶ W` with `f = r ≫ j`, the homology class of `[W]` is the pushforward of the
rational fundamental class of `Y`. -/
theorem projectiveCycleClass_closedSubschemeCycle_eq_resolution_general
    (k : ℕ) (X Y : (SmoothProjectiveScheme ℂ).FullSubcategory)
    [AlgebraicGeometry.IsIntegral X.obj.left]
    [AlgebraicGeometry.IsProjective X.obj.hom]
    [AlgebraicGeometry.IsIntegral Y.obj.left]
    [SmoothOfRelativeDimension k Y.obj.hom]
    [AlgebraicGeometry.IsProjective Y.obj.hom]
    (W_sub : Scheme.{0}) [AlgebraicGeometry.IsIntegral W_sub]
    (j : W_sub ⟶ X.obj.left) [IsClosedImmersion j]
    (hWdim : topologicalKrullDim W_sub = (k : WithBot ℕ∞))
    (r : Y.obj.left ⟶ W_sub) [AlgebraicGeometry.IsProjective r]
    (pIso : Scheme.PartialIso Y.obj.left W_sub)
    (hpIso : pIso.iso.hom ≫ pIso.target.ι = pIso.source.ι ≫ r)
    (f : Y ⟶ X) (hf : f.hom.left = r ≫ j) :
    letI : X.obj.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.obj.hom⟩
    haveI : IsLocallyNoetherian X.obj.left :=
      LocallyOfFiniteType.isLocallyNoetherian X.obj.hom
    haveI : LocallyOfFiniteType (X.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType X.obj.hom)
    haveI : ConnectedSpace Y.obj.left := IrreducibleSpace.connectedSpace Y.obj.left
    HodgeAtoms.projectiveCycleClass X.obj (k : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle j (k : ℤ))) =
      AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (bettiMap f)
        (HodgeAtoms.rationalFundamentalClass k Y.obj) := by
  classical
  let : X.obj.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.obj.hom⟩
  have : IsNoetherian X.obj.left := AlgebraicGeometry.isNoetherian_of_isProjective X.obj
  have : IsLocallyNoetherian X.obj.left := inferInstance
  have : LocallyOfFiniteType (X.obj.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType X.obj.hom)
  have : ConnectedSpace Y.obj.left := IrreducibleSpace.connectedSpace Y.obj.left
  have : IsNoetherian Y.obj.left := AlgebraicGeometry.isNoetherian_of_isProjective Y.obj
  have : IsLocallyNoetherian Y.obj.left := inferInstance
  have hWProj : AlgebraicGeometry.IsProjective (j ≫ X.obj.hom) :=
    closedSubscheme_isProjective ℂ X.obj.hom j
  let Wover : Over (Spec (CommRingCat.of ℂ)) := Over.mk (j ≫ X.obj.hom)
  let jOver : Wover ⟶ X.obj := Over.homMk j rfl
  have : AlgebraicGeometry.IsIntegral Wover.left := ‹AlgebraicGeometry.IsIntegral W_sub›
  have : AlgebraicGeometry.IsProjective Wover.hom := hWProj
  have : IsClosedImmersion jOver.left := ‹IsClosedImmersion j›
  have : IsNoetherian W_sub := @AlgebraicGeometry.isNoetherian_of_isProjective Wover hWProj
  have : IsLocallyNoetherian W_sub := inferInstance
  have : IsLocallyNoetherian Wover.left := inferInstanceAs (IsLocallyNoetherian W_sub)
  let : W_sub.Over (Spec (CommRingCat.of ℂ)) := ⟨j ≫ X.obj.hom⟩
  have : LocallyOfFiniteType (W_sub ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (j ≫ X.obj.hom))
  have hrf : r ≫ (j ≫ X.obj.hom) = Y.obj.hom := by
    rw [← Category.assoc, ← hf, Over.w f.hom]
  let rOver : Y.obj ⟶ Wover := Over.homMk r hrf
  have : AlgebraicGeometry.IsProjective rOver.left := ‹AlgebraicGeometry.IsProjective r›
  have hr_bir_over : Scheme.BirationalOver rOver.left (𝟙 Wover.left) := by
    refine ⟨pIso, ?_⟩
    change pIso.iso.hom ≫ pIso.target.ι ≫ 𝟙 W_sub = pIso.source.ι ≫ r
    rw [Category.comp_id]
    exact hpIso
  have hspec := Classical.choose_spec HodgeAtoms.rationalEquivalenceAndProperPushforward
  have hres := (hspec X.obj X.obj k (𝟙 X.obj) 1 0).2 X.obj Wover k jOver hWdim
  have hgW : genericPoint W_sub ∈
      TauCeti.AlgebraicGeometry.Chow.pointsOfDimension W_sub (k : ℤ) := by
    refine TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨k, ?_, rfl⟩
    have hco : Order.coheight (genericPoint W_sub) = 0 :=
      Order.coheight_eq_zero.mpr fun z _ => genericPoint_specializes z
    have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim
      ℂ (genericPoint W_sub)
    simp only [hco, WithBot.coe_zero, zero_add, hWdim] at hsum
    exact WithBot.coe_injective hsum
  let αW : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Wover.left (k : ℤ) :=
    ⟨Function.locallyFinsuppWithin.single (genericPoint W_sub) 1,
      HodgeAtoms.Chow.single_mem_cyclesOfDimension hgW⟩
  have hpush_eq : TauCeti.AlgebraicGeometry.Chow.cyclesPushforward jOver.left αW =
      HodgeAtoms.Chow.closedSubschemeCycle j (k : ℤ) := by
    have hcycW : HodgeAtoms.Chow.closedSubschemeCycle j (k : ℤ) =
        ⟨Function.locallyFinsuppWithin.single (j (genericPoint W_sub)) (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension (by
            rw [TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension]
            refine ⟨k, ?_, rfl⟩
            rw [Scheme.Hom.height_apply_eq_height j (genericPoint W_sub)]
            have hco : Order.coheight (genericPoint W_sub) = 0 :=
              Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y
            have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim
              ℂ (genericPoint W_sub)
            simp only [hco, WithBot.coe_zero, zero_add, hWdim] at hsum
            exact WithBot.coe_injective hsum)⟩ :=
      HodgeAtoms.Chow.closedSubschemeCycle_eq_single_genericPoint j k hWdim
    rw [hcycW]
    apply Subtype.ext
    apply Function.locallyFinsuppWithin.ext
    intro z
    change (TauCeti.AlgebraicGeometry.Chow.cyclesPushforward j αW).1 z = _
    by_cases hz : z ∈ Set.range j
    · obtain ⟨w, rfl⟩ := hz
      rw [TauCeti.AlgebraicGeometry.Chow.cyclesPushforward_apply]
      simp only [αW, Function.locallyFinsuppWithin.single_apply,
        j.isClosedEmbedding.injective.eq_iff]
    · rw [TauCeti.AlgebraicGeometry.Chow.cyclesPushforward_apply_of_notMem_range _ hz]
      have hne : z ≠ j (genericPoint W_sub) := fun h => hz ⟨genericPoint W_sub, h.symm⟩
      simp [Function.locallyFinsuppWithin.single_apply, hne]
  have hres_eq := hres αW rfl Y.obj rOver hr_bir_over
  rw [hpush_eq] at hres_eq
  have hcl : HodgeAtoms.projectiveCycleClass X.obj (k : ℤ)
      ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle j (k : ℤ))) =
      Classical.choose HodgeAtoms.rationalEquivalenceAndProperPushforward X.obj k
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle j (k : ℤ))) :=
    congrFun (congrArg DFunLike.coe (HodgeAtoms.projectiveCycleClass_ofNat X.obj k)) _
  have hcand := HodgeAtoms.resolvedCycleCandidate_single X.obj k Wover jOver
    inferInstance inferInstance hWdim Y.obj rOver ‹AlgebraicGeometry.IsProjective r› hr_bir_over
  have hf_eq : rOver ≫ jOver = f.hom :=
    CategoryTheory.CommaMorphism.ext hf.symm (Subsingleton.elim _ _)
  rw [hcl, hres_eq, hcand, HodgeAtoms.rationalFundamentalClass_eq_analytic_orientation k Y.obj,
    hf_eq]

/-- The class of an integral closed subscheme of dimension `k` in a smooth projective scheme of
dimension `m` equals the pushforward of the fundamental class of a smooth projective birational
resolution. -/
theorem closedSubschemeClass_eq_equidimensionalPushforward_resolution_general
    (m c k : ℕ) (X Y : (SmoothProjectiveScheme ℂ).FullSubcategory)
    [AlgebraicGeometry.IsIntegral X.obj.left]
    [AlgebraicGeometry.IsLocallyNoetherian X.obj.left]
    [AlgebraicGeometry.IsProjective X.obj.hom]
    [AlgebraicGeometry.IsIntegral Y.obj.left]
    [SmoothOfRelativeDimension k Y.obj.hom]
    [AlgebraicGeometry.IsProjective Y.obj.hom]
    (hX : IsNonemptyEquidimensional X m) (hY : IsNonemptyEquidimensional Y k)
    (hcm : k + c = m)
    (W_sub : Scheme.{0}) [AlgebraicGeometry.IsIntegral W_sub]
    (j : W_sub ⟶ X.obj.left) [IsClosedImmersion j]
    (hWdim : topologicalKrullDim W_sub = (k : WithBot ℕ∞))
    (r : Y.obj.left ⟶ W_sub) [IsProper r]
    (hr_bir : Stacks.AlgebraicGeometry.IsBirational r)
    (f : Y ⟶ X) (hf : f.hom.left = r ≫ j) :
    closedSubschemeClass X.obj.hom j (c : ℤ) =
      equidimensionalPushforward f k m 0 (c : ℤ) (by omega) (fundamentalClass Y) := by
  have : Smooth X.obj.hom := X.property.1
  have : Smooth Y.obj.hom := Y.property.1
  have hcmZ : (k : ℤ) + (c : ℤ) = (m : ℤ) := by exact_mod_cast hcm
  have : LocallyOfFiniteType (j ≫ X.obj.hom) := inferInstance
  have hrel : Stacks.AlgebraicGeometry.RelativeDimension (j ≫ X.obj.hom) k :=
    Stacks.Chow.Intersection.relativeDimension_of_isIntegral_of_topologicalKrullDim_eq ℂ
      (j ≫ X.obj.hom) hWdim
  have hleft : closedSubschemeClass X.obj.hom j (c : ℤ) =
      chowGroupToCodimension X.obj.hom (k : ℤ) (c : ℤ)
        (QuotientAddGroup.mk (cycleAssociatedToClosedSubscheme (fieldChowSituation ℂ)
          X.obj.hom j (k : ℤ))) :=
    (Stacks.WeilCohomology.chowGroupToCodimension_mk_cycleAssociatedToClosedSubscheme
      (k := ℂ) X.obj.hom j hrel (k : ℤ) (c : ℤ) rfl).symm
  have hfund : chowGroupToCodimension Y.obj.hom (k : ℤ) (0 : ℤ)
      (fundamentalChowClass (fieldChowSituation ℂ) Y.obj.hom (k : ℤ)) =
      Stacks.WeilCohomology.fundamentalClass Y := by
    funext e
    by_cases he : e = k
    · subst e
      rw [Stacks.WeilCohomology.chowGroupToCodimension_apply_of_eq Y.obj.hom (k : ℤ) 0
        (fundamentalChowClass (fieldChowSituation ℂ) Y.obj.hom (k : ℤ)) k (by omega)]
      simp only [Stacks.WeilCohomology.fundamentalClass]
      rw [Stacks.Chow.chowGroupRestrict_fundamentalChowClass_of_isOpenImmersion]
    · rw [Stacks.WeilCohomology.chowGroupToCodimension_apply_of_ne Y.obj.hom (k : ℤ) 0
        (fundamentalChowClass (fieldChowSituation ℂ) Y.obj.hom (k : ℤ)) e (by omega)]
      simp only [Stacks.WeilCohomology.fundamentalClass]
      haveI : IsEmpty (dimPart Y.obj.hom e).toScheme :=
        isEmpty_dimPart_of_ne Y.obj.hom hY.relativeDimension he
      exact @Subsingleton.elim _ (subsingleton_chowGroup_of_isEmpty (fieldChowSituation ℂ)
        (partBase Y.obj.hom e) ((e : ℤ) - 0)) _ _
  have hrf : r ≫ (j ≫ X.obj.hom) = Y.obj.hom := by
    rw [← Category.assoc, ← hf, Over.w f.hom]
  have hpush_cyc : properChowPushforward (fieldChowSituation ℂ) Y.obj.hom X.obj.hom
      f.hom.left (Over.w f.hom) (k : ℤ)
      (properPushforwardDescends _ _ _ _ _ _)
      (fundamentalChowClass (fieldChowSituation ℂ) Y.obj.hom (k : ℤ)) =
      (↑(cycleAssociatedToClosedSubscheme (fieldChowSituation ℂ) X.obj.hom j (k : ℤ)) :
        chowGroup (fieldChowSituation ℂ) X.obj.hom (k : ℤ)) := by
    have h2 := Stacks.Chow.properChowPushforward_fundamentalChowClass_of_isBirational
      (fieldChowSituation ℂ) Y.obj.hom (j ≫ X.obj.hom) r hrf hr_bir (k : ℤ)
      (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
    have h3 := Stacks.WeilCohomology.properChowPushforward_fundamentalChowClass_eq_mk
      (k := ℂ) X.obj.hom j (k : ℤ)
    have hcomp := properChowPushforward_properChowPushforward (fieldChowSituation ℂ)
      Y.obj.hom (j ≫ X.obj.hom) X.obj.hom r j hrf rfl (k : ℤ)
      (fundamentalChowClass (fieldChowSituation ℂ) Y.obj.hom (k : ℤ))
    rw [h2] at hcomp
    rw [h3] at hcomp
    have hcongr : ∀ (g₁ g₂ : Y.obj.left ⟶ X.obj.left) [IsProper g₁] [IsProper g₂]
        (hg : g₁ = g₂) (h1 : g₁ ≫ X.obj.hom = Y.obj.hom)
        (h2 : g₂ ≫ X.obj.hom = Y.obj.hom)
        (hf1 : ProperPushforwardFactorsThroughRationalEquivalence (fieldChowSituation ℂ)
          Y.obj.hom X.obj.hom g₁ h1 (k : ℤ))
        (hf2 : ProperPushforwardFactorsThroughRationalEquivalence (fieldChowSituation ℂ)
          Y.obj.hom X.obj.hom g₂ h2 (k : ℤ)),
        properChowPushforward (fieldChowSituation ℂ) Y.obj.hom X.obj.hom g₁ h1 (k : ℤ) hf1
          (fundamentalChowClass (fieldChowSituation ℂ) Y.obj.hom (k : ℤ)) =
        properChowPushforward (fieldChowSituation ℂ) Y.obj.hom X.obj.hom g₂ h2 (k : ℤ) hf2
          (fundamentalChowClass (fieldChowSituation ℂ) Y.obj.hom (k : ℤ)) := by
      rintro g₁ _ _ _ rfl _ _ _ _
      rfl
    have hfc := hcongr f.hom.left (r ≫ j) hf (Over.w f.hom) hrf
      (properPushforwardDescends _ _ _ _ _ _)
      (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _)
    rw [hfc]
    exact hcomp.symm
  have hright := Stacks.WeilCohomology.chowGroupToCodimension_properChowPushforward
    (k := ℂ) (M := Y) (N := X) (n := k) (n' := m)
    hY.relativeDimension f (k : ℤ) 0 (c : ℤ) (by omega) (by omega)
    (fundamentalChowClass (fieldChowSituation ℂ) Y.obj.hom (k : ℤ))
  rw [hpush_cyc, hfund] at hright
  rw [hleft, hright]

end BettiWeil

namespace Chow.StacksHomotopyBridge

/-- The comparison of Chow groups sends the cycle class of an integral closed subscheme of
dimension `n` to the Stacks cycle of that closed subscheme. -/
theorem tauCeti_chowEquiv_cycleClass_closedSubschemeCycle
    {X Z : Scheme.{0}} [IsLocallyNoetherian X]
    (sX : X ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType sX]
    [AlgebraicGeometry.IsIntegral Z] [IsLocallyNoetherian Z]
    [Z.Over (Spec (CommRingCat.of ℂ))] [LocallyOfFiniteType (Z ↘ Spec (CommRingCat.of ℂ))]
    (i : Z ⟶ X) [IsClosedImmersion i] (n : ℕ)
    (hZdim : topologicalKrullDim Z = (n : WithBot ℕ∞)) :
    tauCeti_chowEquiv sX (n : ℤ)
        (TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle i (n : ℤ))) =
      QuotientAddGroup.mk'
        (Stacks.Chow.rationalEquivalences (Stacks.Chow.fieldChowSituation ℂ) sX (n : ℤ))
        (Stacks.Chow.cycleAssociatedToClosedSubscheme
          (Stacks.Chow.fieldChowSituation ℂ) sX i (n : ℤ)) := by
  classical
  have hsingle : (HodgeAtoms.Chow.closedSubschemeCycle i (n : ℤ) :
        TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X (n : ℤ)).val =
      Function.locallyFinsuppWithin.single (i (genericPoint Z)) (1 : ℤ) := by
    rw [HodgeAtoms.Chow.closedSubschemeCycle_eq_single_genericPoint i n hZdim]
  have hmemT : Function.locallyFinsuppWithin.single (i (genericPoint Z)) (1 : ℤ) ∈
      TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X (n : ℤ) := by
    rw [← hsingle]
    exact (HodgeAtoms.Chow.closedSubschemeCycle i (n : ℤ)).property
  have hmem : Function.locallyFinsuppWithin.single (i (genericPoint Z)) (1 : ℤ) ∈
      Stacks.Chow.cyclesOfDimension (Stacks.Chow.fieldChowSituation ℂ) sX (n : ℤ) :=
    tauCeti_cycles_eq sX (n : ℤ) ▸ hmemT
  have hk : Stacks.Chow.relativeDimension (Stacks.Chow.fieldChowSituation ℂ).dimensionFunction
      sX (i (genericPoint Z)) = (n : ℤ) :=
    (Stacks.Chow.mem_cyclesOfDimension_iff_forall_point _ _ _ _).mp hmem
      (i (genericPoint Z)) (by simp)
  rw [tauCeti_chowEquiv_mk]
  refine congrArg _ (Subtype.ext ?_)
  change (HodgeAtoms.Chow.closedSubschemeCycle i (n : ℤ) :
      TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X (n : ℤ)).val =
    (Stacks.Chow.cycleAssociatedToClosedSubscheme
      (Stacks.Chow.fieldChowSituation ℂ) sX i (n : ℤ)).val
  rw [hsingle]
  exact (Stacks.Chow.cycleAssociatedToClosedSubscheme_eq_single
    (Stacks.Chow.fieldChowSituation ℂ) sX i (n : ℤ) hk).symm

end Chow.StacksHomotopyBridge

namespace BettiWeil

/-- Pairing the Betti class of a closed subscheme with an arbitrary Betti class is evaluating the
pullback of the latter on the rational fundamental class of a resolution. -/
theorem bettiWeil_pairing_cycleClass_eq_resolution_general
    (m c k : ℕ) (X Y : (SmoothProjectiveScheme ℂ).FullSubcategory)
    [AlgebraicGeometry.IsIntegral X.obj.left]
    [AlgebraicGeometry.IsLocallyNoetherian X.obj.left]
    [AlgebraicGeometry.IsProjective X.obj.hom]
    [AlgebraicGeometry.IsIntegral Y.obj.left]
    [SmoothOfRelativeDimension k Y.obj.hom]
    [AlgebraicGeometry.IsProjective Y.obj.hom]
    (hX : IsNonemptyEquidimensional X m) (hY : IsNonemptyEquidimensional Y k)
    (hcm : k + c = m)
    (W_sub : Scheme.{0}) [AlgebraicGeometry.IsIntegral W_sub]
    (j : W_sub ⟶ X.obj.left) [IsClosedImmersion j]
    (hWdim : topologicalKrullDim W_sub = (k : WithBot ℕ∞))
    (r : Y.obj.left ⟶ W_sub) [IsProper r]
    (hr_bir : Stacks.AlgebraicGeometry.IsBirational r)
    (f : Y ⟶ X) (hf : f.hom.left = r ≫ j)
    (α : bettiNatPiece X (2 * k)) :
    bettiWeil.toWeilData.pairingTw X m hX (2 * k) (2 * c) (by omega)
        (k : ℤ) (c : ℤ) (by omega)
        (bettiToTw X (2 * k) (2 * k) (by push_cast; rfl) (k : ℤ) α)
        (bettiWeil.toWeilData.cycleClass X (c : ℤ)
          (closedSubschemeClass X.obj.hom j (c : ℤ))) =
      ((bettiSpace Y).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * k)
        ((TopCat.singularCohomologyMap (bettiMap f) (2 * k)).hom α)).hom
        (HodgeAtoms.rationalFundamentalClass k Y.obj) := by
  classical
  have : Smooth X.obj.hom := X.property.1
  have : Smooth Y.obj.hom := Y.property.1
  let T := bettiWeil.toWeilCohomologyTheory betti_globalSectionsAxiom
  let W := bettiWeil.toWeilData
  have hfundY : W.cycleClass Y 0 (fundamentalClass Y) =
      bettiToTw Y 0 0 rfl 0 ((bettiSpace Y).singularCohomologyZeroOne (k := ℚ)) := by
    apply (tateTwistCoordinates (V := bettiGrade Y 0) bettiCoord 0).injective
    apply Subtype.ext
    have hsub := congrArg (tateTwistCoordinates (V := bettiCohomology Y) bettiCoord 0)
      (bettiWeil.isCohomologicalChernCharacter.tateTwistMap_toWeilData_cycleClass
        betti_coproductAxiom betti_projectiveBundleAxiom betti_kunnethAxiom bettiWeil.trace
        Y 0 (fundamentalClass Y))
    rw [bettiWeil.isCohomologicalChernCharacter.codimensionCycleClass_fundamentalClass Y,
      FirstChernClassData.unitTw, tateTwistCoordinates_zero, LinearEquiv.apply_symm_apply] at hsub
    refine (tateTwistCoordinates_map bettiCoord 0 (bettiGrade Y 0).subtype _).symm.trans
      (hsub.trans ?_)
    rw [tateTwistCoordinates_bettiToTw]
    exact TopCat.one_singularCohomology (bettiSpace Y)
  have hpf : W.cycleClass X (c : ℤ)
      (equidimensionalPushforward f k m 0 (c : ℤ) (by omega) (fundamentalClass Y)) =
      W.pushforward T.poincareDuality.perfectPairing f hY hX 0 0 (2 * (c : ℤ)) (c : ℤ)
        (by omega) (by omega) (W.cycleClass Y 0 (fundamentalClass Y)) :=
    T.cycleClassAxiom.pushforward f k m hY hX 0 (c : ℤ) (by omega) (fundamentalClass Y)
  rw [closedSubschemeClass_eq_equidimensionalPushforward_resolution_general m c k X Y
      hX hY hcm W_sub j hWdim r hr_bir f hf, hpf]
  have hpt := (W.pushforward_trace T.poincareDuality.perfectPairing f hY hX
    0 0 (2 * (c : ℤ)) (c : ℤ) (by omega) (by omega)
    (bettiToTw X (2 * k) (2 * k) (by push_cast; rfl) (k : ℤ) α)
    (W.cycleClass Y 0 (fundamentalClass Y))).symm
  refine hpt.trans ?_
  rw [hfundY]
  change W.trace Y k hY
    (W.cupTw Y (2 * k) 0 (2 * k) (by omega) (k : ℤ) 0 (k : ℤ) (by omega)
      (W.pullTw f (2 * k) (k : ℤ)
        (bettiToTw X (2 * k) (2 * k) (by push_cast; rfl) (k : ℤ) α))
      (bettiToTw Y 0 0 rfl 0 ((bettiSpace Y).singularCohomologyZeroOne (k := ℚ)))) = _
  rw [bettiToTw_pull f (2 * k) (2 * k) (by push_cast; rfl) (k : ℤ) α]
  have hcupY : W.cupTw Y (2 * k) 0 (2 * k) (by omega) (k : ℤ) 0 (k : ℤ) (by omega)
      (bettiToTw Y (2 * k) (2 * k) (by push_cast; rfl) (k : ℤ)
        ((TopCat.singularCohomologyMap (bettiMap f) (2 * k)).hom α))
      (bettiToTw Y 0 0 rfl 0 ((bettiSpace Y).singularCohomologyZeroOne (k := ℚ))) =
      bettiToTw Y (2 * k) (2 * k) (by push_cast; rfl) (k : ℤ)
        ((bettiSpace Y).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
          (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom (2 * k) 0 (2 * k) rfl
          ((TopCat.singularCohomologyMap (bettiMap f) (2 * k)).hom α)
          ((bettiSpace Y).singularCohomologyZeroOne (k := ℚ))) :=
    bettiToTw_cup_dim Y (2 * k) 0 (2 * k) 0 (2 * k) (by push_cast; rfl) rfl (by push_cast; rfl)
      (by ring) (k : ℤ) 0 ((k : ℕ) : ℤ) (by push_cast; ring) _ _
  rw [hcupY, (bettiSpace Y).singularCup_singularCohomologyZeroOne_right (p := 2 * k) rfl]
  exact bettiWeil_trace_eq_kronecker_fundamentalClass Y k hY _

/-- The cap product of the Poincaré dual of the homological cycle class with the rational
fundamental class is the homological cycle class. -/
theorem singularCap_projectiveCohomologicalClass_eq_projectiveCycleClass
    (m c k : ℕ) (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    [AlgebraicGeometry.IsIntegral X.obj.left]
    [AlgebraicGeometry.IsLocallyNoetherian X.obj.left]
    [AlgebraicGeometry.IsProjective X.obj.hom]
    [LocallyOfFiniteType (X.obj.left ↘ S)]
    [SmoothOfRelativeDimension m X.obj.hom]
    (hcm : k + c = m) (hk : k ≤ m)
    (z : ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup X.obj.left (k : ℤ)) :
    let u : bettiNatPiece X (2 * c) :=
      (show 2 * m - 2 * k = 2 * c by omega) ▸
        ((smoothProjectivePoincareDuality X.obj m k hk).toLinearMap
          (projectiveCycleClass X.obj (k : ℤ) z))
    ((TopCat.of (ComplexPoint X.obj)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
      (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * k) (2 * m) (by omega) u).hom
        (rationalFundamentalClass m X.obj) =
      projectiveCycleClass X.obj (k : ℤ) z := by
  classical
  have : Smooth X.obj.hom := X.property.1
  have : ConnectedSpace X.obj.left := IrreducibleSpace.connectedSpace X.obj.left
  dsimp only
  let u_raw : bettiNatPiece X (2 * m - 2 * k) :=
    (smoothProjectivePoincareDuality X.obj m k hk).toLinearMap
      (projectiveCycleClass X.obj (k : ℤ) z)
  have hNat : 2 * m - 2 * k = 2 * c := by omega
  have hq_h : 2 * m - 2 * k + 2 * k = 2 * m :=
    Nat.sub_add_cancel (Nat.mul_le_mul_left 2 hk)
  have hcap := HodgeAtoms.singularCap_cohom_cast
    (K := ℚ) (X := bettiSpace X) (p₁ := 2 * m - 2 * k) (p₂ := 2 * c) (q := 2 * k) (n := 2 * m)
    hNat hq_h (by omega) u_raw (rationalFundamentalClass m X.obj)
  rw [← hcap]
  have hlin := TopCat.singularCapLinearMap_apply (X := bettiSpace X) (k := ℚ) hq_h
      (rationalFundamentalClass m X.obj) u_raw
  have hcapLin :=
    HodgeAtoms.complexPointRationalCap_eq_singularCapLinearMap X.obj m k hk
  have hcap_eq :=
    (HodgeAtoms.smoothProjectivePoincareDuality_eq_cap X.obj m k hk).symm
  have hpd := (congrArg (fun f => f u_raw) hcap_eq).trans
    ((smoothProjectivePoincareDuality X.obj m k hk).symm_apply_apply
      (projectiveCycleClass X.obj (k : ℤ) z))
  exact hlin.symm.trans ((congrArg (fun f => f u_raw) hcapLin).symm.trans hpd)

/-- Pairing the Poincaré dual of the homological cycle class with an arbitrary Betti class is
evaluating the pullback of the latter on a resolution. -/
theorem bettiWeil_pairing_projectiveCohomologicalClass_eq_resolution_general
    (m c k : ℕ) (X Y : (SmoothProjectiveScheme ℂ).FullSubcategory)
    [AlgebraicGeometry.IsIntegral X.obj.left]
    [AlgebraicGeometry.IsLocallyNoetherian X.obj.left]
    [AlgebraicGeometry.IsProjective X.obj.hom]
    [LocallyOfFiniteType (X.obj.left ↘ S)]
    [SmoothOfRelativeDimension m X.obj.hom]
    [AlgebraicGeometry.IsIntegral Y.obj.left]
    [SmoothOfRelativeDimension k Y.obj.hom]
    [AlgebraicGeometry.IsProjective Y.obj.hom]
    (hX : IsNonemptyEquidimensional X m) (hcm : k + c = m) (hk : k ≤ m)
    (f : Y ⟶ X)
    (z : ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup X.obj.left (k : ℤ))
    (hproj_cyc : HodgeAtoms.projectiveCycleClass X.obj (k : ℤ) z =
      AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (bettiMap f)
        (HodgeAtoms.rationalFundamentalClass k Y.obj))
    (α : bettiNatPiece X (2 * k)) :
    bettiWeil.toWeilData.pairingTw X m hX (2 * k) (2 * c) (by omega)
        (k : ℤ) (c : ℤ) (by omega)
        (bettiToTw X (2 * k) (2 * k) (by push_cast; rfl) (k : ℤ) α)
        (bettiToTw X (2 * m - 2 * k) (2 * c) (by omega) (c : ℤ)
          ((smoothProjectivePoincareDuality X.obj m k hk).toLinearMap
            (projectiveCycleClass X.obj (k : ℤ) z))) =
      ((bettiSpace Y).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ (2 * k)
        ((TopCat.singularCohomologyMap (bettiMap f) (2 * k)).hom α)).hom
        (HodgeAtoms.rationalFundamentalClass k Y.obj) := by
  classical
  have : Smooth X.obj.hom := X.property.1
  have : ConnectedSpace X.obj.left := IrreducibleSpace.connectedSpace X.obj.left
  subst m
  let W := bettiWeil.toWeilData
  let p := 2 * (k + c) - 2 * k
  have hp : p = 2 * c := by omega
  let u_raw : bettiNatPiece X p :=
    (smoothProjectivePoincareDuality X.obj (k + c) k hk).toLinearMap
      (projectiveCycleClass X.obj (k : ℤ) z)
  have hpz : (p : ℤ) = 2 * (c : ℤ) := by exact_mod_cast hp
  let cup : bettiNatPiece X (2 * k + p) :=
    (bettiSpace X).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
      (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom (2 * k) p (2 * k + p) rfl α u_raw
  have hdeg : (2 * k : ℤ) + (2 * c : ℤ) = 2 * ((k + c : ℕ) : ℤ) := by push_cast; ring
  have htw : (k : ℤ) + (c : ℤ) = ((k + c : ℕ) : ℤ) := by push_cast; ring
  change W.pairingTw X (k + c) hX (2 * (k : ℤ)) (2 * (c : ℤ)) hdeg
      (k : ℤ) (c : ℤ) htw
      (bettiToTw X (2 * k) (2 * k) (by push_cast; rfl) (k : ℤ) α)
      (bettiToTw X p (2 * c) hpz (c : ℤ) u_raw) = _
  change W.trace X (k + c) hX
    (W.cupTw X (2 * (k : ℤ)) (2 * (c : ℤ)) (2 * ((k + c : ℕ) : ℤ)) hdeg
      (k : ℤ) (c : ℤ) ((k + c : ℕ) : ℤ) htw
      (bettiToTw X (2 * k) (2 * k) (by push_cast; rfl) (k : ℤ) α)
      (bettiToTw X p (2 * c) hpz (c : ℤ) u_raw)) = _
  have hnat : 2 * k + p = 2 * (k + c) := by omega
  have hnatZ : ((2 * k + p : ℕ) : ℤ) = 2 * ((k + c : ℕ) : ℤ) := by
    exact_mod_cast hnat
  have hsum : 2 * (k : ℤ) + 2 * (c : ℤ) = 2 * ((k + c : ℕ) : ℤ) := by push_cast; ring
  rw [bettiToTw_cup_dim X (2 * k) p (2 * (k : ℤ)) (2 * (c : ℤ)) (2 * ((k + c : ℕ) : ℤ))
    (by push_cast; rfl) hpz hnatZ hsum (k : ℤ) (c : ℤ) ((k + c : ℕ) : ℤ) htw α u_raw]
  have hq : ((2 * (k + c) : ℕ) : ℤ) = 2 * ((k + c : ℕ) : ℤ) := by push_cast; rfl
  rw [← bettiToTw_cast (X := X) (p := 2 * k + p) (q := 2 * (k + c)) hnat
    (2 * ((k + c : ℕ) : ℤ)) hnatZ hq ((k + c : ℕ) : ℤ) cup]
  rw [bettiWeil_trace_eq_kronecker_fundamentalClass X (k + c) hX (hnat ▸ cup)]
  rw [singularKronecker_cohom_cast (T := bettiSpace X) (n₁ := 2 * k + p)
    (n₂ := 2 * (k + c)) hnat cup (rationalFundamentalClass (k + c) X.obj)]
  have hsign : ((-1 : ℤ) ^ ((2 * k) * p)) = 1 := by
    rw [show (2 * k) * p = 2 * (k * p) by ring, pow_mul]
    norm_num
  have hcomm := (bettiSpace X).singularCup_gradedComm_tensorUnit ℚ
    (μ := (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) (by simp [unitors_inv_equal])
    (p := 2 * k) (q := p) (n := 2 * k + p) rfl α u_raw
  rw [hsign, one_smul] at hcomm
  have hswap : cup =
      (bettiSpace X).singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
        (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p (2 * k) (2 * k + p) (by omega) u_raw α :=
    hcomm.symm
  rw [hswap]
  have hkr := singularKronecker_singularCup_eq_cap_of_eq (T := bettiSpace X)
    (p := p) (q := 2 * k) (n := 2 * k + p) (h := by omega)
    (a := u_raw) (b := α)
    (z := cast (congrArg (fun i => (Homology ℚ (bettiSpace X) i : Type)) hnat.symm)
      (rationalFundamentalClass (k + c) X.obj))
  refine hkr.trans ?_
  have hcast2 :
      cast (congrArg (fun i => (Homology ℚ (bettiSpace X) i : Type))
          (by omega : p + 2 * k = 2 * k + p).symm)
        (cast (congrArg (fun i => (Homology ℚ (bettiSpace X) i : Type)) hnat.symm)
          (rationalFundamentalClass (k + c) X.obj)) =
      cast (congrArg (fun i => (Homology ℚ (bettiSpace X) i : Type))
          (by omega : 2 * (k + c) = p + 2 * k))
        (rationalFundamentalClass (k + c) X.obj) := by
    rw [cast_cast]
  rw [hcast2]
  rw [← HodgeAtoms.complexPointRationalCap_eq_standardCap X.obj (k + c) k hk
    (by omega : p + 2 * k = 2 * (k + c)) u_raw]
  have hcapPD : HodgeAtoms.complexPointRationalCap X.obj (k + c) k hk u_raw =
      HodgeAtoms.projectiveCycleClass X.obj (k : ℤ) z := by
    have h := congrArg (fun f => f u_raw)
      (HodgeAtoms.smoothProjectivePoincareDuality_eq_cap X.obj (k + c) k hk)
    exact h.symm.trans
      ((smoothProjectivePoincareDuality X.obj (k + c) k hk).symm_apply_apply
        (projectiveCycleClass X.obj (k : ℤ) z))
  rw [hcapPD, hproj_cyc]
  rw [← HodgeAtoms.mixedKroneckerPairing_rat_apply (bettiSpace X) (2 * k) α
    (AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (bettiMap f)
      (HodgeAtoms.rationalFundamentalClass k Y.obj))]
  rw [← HodgeAtoms.mixedKroneckerPairing_naturality ℚ (bettiMap f) (2 * k) α
    (HodgeAtoms.rationalFundamentalClass k Y.obj)]
  exact HodgeAtoms.mixedKroneckerPairing_rat_apply (bettiSpace Y) (2 * k)
    ((TopCat.singularCohomologyMap (bettiMap f) (2 * k)).hom α)
    (HodgeAtoms.rationalFundamentalClass k Y.obj)

/-- For an integral closed subscheme of dimension `k` in a smooth projective scheme of dimension
`m`, there is a cohomology class whose twisted class is the cycle class and whose cap product with
the fundamental class is the homology class. -/
theorem exists_cycleClass_eq_and_cap_eq_of_resolved_closedSubscheme
    (m c k : ℕ) (X Y : (SmoothProjectiveScheme ℂ).FullSubcategory)
    [AlgebraicGeometry.IsIntegral X.obj.left]
    [AlgebraicGeometry.IsLocallyNoetherian X.obj.left]
    [AlgebraicGeometry.IsProjective X.obj.hom]
    [LocallyOfFiniteType (X.obj.left ↘ S)]
    [SmoothOfRelativeDimension m X.obj.hom]
    [AlgebraicGeometry.IsIntegral Y.obj.left]
    [SmoothOfRelativeDimension k Y.obj.hom]
    [AlgebraicGeometry.IsProjective Y.obj.hom]
    (hX : IsNonemptyEquidimensional X m) (hcm : k + c = m) (hk : k ≤ m)
    (W_sub : Scheme.{0}) [AlgebraicGeometry.IsIntegral W_sub]
    (j : W_sub ⟶ X.obj.left) [IsClosedImmersion j]
    (hWdim : topologicalKrullDim W_sub = (k : WithBot ℕ∞))
    (r : Y.obj.left ⟶ W_sub) [IsProper r]
    (hr_bir : Stacks.AlgebraicGeometry.IsBirational r)
    (f : Y ⟶ X) (hf : f.hom.left = r ≫ j)
    (hproj_cyc : HodgeAtoms.projectiveCycleClass X.obj (k : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle j (k : ℤ))) =
      AlgebraicTopology.Singular.homologyMap ℚ (2 * k) (bettiMap f)
        (HodgeAtoms.rationalFundamentalClass k Y.obj)) :
    ∃ u : bettiNatPiece X (2 * c),
      bettiWeil.toWeilData.cycleClass X (c : ℤ)
          (closedSubschemeClass X.obj.hom j (c : ℤ)) =
        bettiToTw X (2 * c) (2 * c) (by push_cast; rfl) (c : ℤ) u ∧
      ((TopCat.of (ComplexPoint X.obj)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
        (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * k) (2 * m) (by omega) u).hom
          (rationalFundamentalClass m X.obj) =
        HodgeAtoms.projectiveCycleClass X.obj (k : ℤ)
          ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle j (k : ℤ))) := by
  classical
  have : Smooth X.obj.hom := X.property.1
  let W := bettiWeil.toWeilData
  let T := bettiWeil.toWeilCohomologyTheory betti_globalSectionsAxiom
  let hdeg : 2 * m - 2 * k = 2 * c := by omega
  let u_raw : bettiNatPiece X (2 * m - 2 * k) :=
    (smoothProjectivePoincareDuality X.obj m k hk).toLinearMap
      (projectiveCycleClass X.obj (k : ℤ)
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle j (k : ℤ))))
  let u : bettiNatPiece X (2 * c) := hdeg ▸ u_raw
  refine ⟨u, ?_, ?_⟩
  · apply W.eq_of_pairingTw_eq T.poincareDuality.perfectPairing hX
      (2 * (k : ℤ)) (2 * (c : ℤ)) (by omega) (k : ℤ) (c : ℤ) (by omega)
    intro b
    obtain ⟨α, rfl⟩ : ∃ α : bettiNatPiece X (2 * k),
        b = bettiToTw X (2 * k) (2 * k) (by push_cast; rfl) (k : ℤ) α := by
      let v := tateTwistCoordinates (V := bettiGrade X (2 * (k : ℤ))) bettiCoord (k : ℤ) b
      refine ⟨(v : bettiCohomology X) (2 * k), ?_⟩
      apply (tateTwistCoordinates (V := bettiGrade X (2 * (k : ℤ))) bettiCoord (k : ℤ)).injective
      apply Subtype.ext
      rw [tateTwistCoordinates_bettiToTw]
      exact bettiGrade_eq_of X (2 * k) (v : bettiCohomology X) v.property
    rw [bettiWeil_pairing_cycleClass_eq_resolution_general m c k X Y hX
      ⟨inferInstance, Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension k Y.obj.hom⟩
      hcm W_sub j hWdim r hr_bir f hf α]
    have hcast := bettiToTw_cast X (p := 2 * m - 2 * k) (q := 2 * c) hdeg
      (2 * (c : ℤ)) (by omega) (by push_cast; rfl) (c : ℤ) u_raw
    rw [show u = hdeg ▸ u_raw from rfl, hcast]
    exact (bettiWeil_pairing_projectiveCohomologicalClass_eq_resolution_general m c k X Y
      hX hcm hk f _ hproj_cyc α).symm
  · exact singularCap_projectiveCohomologicalClass_eq_projectiveCycleClass m c k X hcm hk _

/-- On a smooth projective complex variety `X` of dimension `m`, the Betti Weil cycle class of a Chow
class `x` of dimension `k` is a cohomology class `u` of degree `2c`, `c + k = m`, whose cap product with
the fundamental class of `X` is the homology class of `x`. -/
theorem exists_cycleClass_eq_and_cap_eq
    (X : (SmoothProjectiveScheme ℂ).FullSubcategory)
    [AlgebraicGeometry.IsIntegral X.obj.left] [IsLocallyNoetherian X.obj.left]
    [AlgebraicGeometry.IsProjective X.obj.hom] [LocallyOfFiniteType (X.obj.left ↘ S)]
    (m : ℕ) [SmoothOfRelativeDimension m X.obj.hom] [Smooth X.obj.hom] (c k : ℕ) (h : 2 * c + 2 * k = 2 * m)
    (x : TauCeti.AlgebraicGeometry.Chow.ChowGroup X.obj.left (k : ℤ)) :
    ∃ u : bettiNatPiece X (2 * c),
      bettiWeil.toWeilData.cycleClass X c
          (chowGroupToCodimension X.obj.hom k c (tauCeti_chowEquiv X.obj.hom k x)) =
        bettiToTw X (2 * c) (2 * c) (by push_cast; rfl) c u ∧
      ((TopCat.of (ComplexPoint X.obj)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
        (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * k) (2 * m) h u).hom
          (rationalFundamentalClass m X.obj) =
        projectiveCycleClass X.obj (k : ℤ) (1 ⊗ₜ x) := by
  classical
  have hcm : k + c = m := by omega
  have hk : k ≤ m := by omega
  have hX : IsNonemptyEquidimensional X m :=
    ⟨inferInstance,
      Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension m X.obj.hom⟩
  haveI : AlgebraicGeometry.IsProper X.obj.hom := inferInstance
  haveI : CompactSpace X.obj.left :=
    (AlgebraicGeometry.Scheme.Hom.isProperMap X.obj.hom).compactSpace
  let G := TauCeti.AlgebraicGeometry.Chow.ChowGroup X.obj.left (k : ℤ)
  let U := bettiNatPiece X (2 * c)
  let T := tateTwist ℚ ℚ (bettiGrade X (2 * (c : ℤ))) (c : ℤ)
  let H := AlgebraicTopology.Singular.Homology ℚ (TopCat.of (ComplexPoint X.obj)) (2 * k)
  let A : G →+ T := (bettiWeil.toWeilData.cycleClass X (c : ℤ)).comp
    ((chowGroupToCodimension X.obj.hom (k : ℤ) (c : ℤ)).comp
      (tauCeti_chowEquiv X.obj.hom (k : ℤ)).toAddMonoidHom)
  let B : U →+ T :=
    { toFun := fun u =>
        bettiToTw X (2 * c) (2 * (c : ℤ)) (by push_cast; rfl) (c : ℤ) u
      map_zero' :=
        map_zero (bettiToTw X (2 * c) (2 * (c : ℤ)) (by push_cast; rfl) (c : ℤ))
      map_add' := fun u v =>
        map_add (bettiToTw X (2 * c) (2 * (c : ℤ)) (by push_cast; rfl) (c : ℤ)) u v }
  let capLinMap : U →ₗ[ℚ] H :=
    (TopCat.of (ComplexPoint X.obj)).singularCapLinearMap ℚ
      (p := 2 * c) (q := 2 * k) (n := 2 * m) h
      (rationalFundamentalClass m X.obj)
  let C : U →+ H :=
    { toFun := fun u => capLinMap u
      map_zero' := map_zero capLinMap
      map_add' := fun u v => map_add capLinMap u v }
  let D : G →+ H :=
    { toFun := fun y => projectiveCycleClass X.obj (k : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] y)
      map_zero' := by
        rw [TensorProduct.tmul_zero, map_zero (projectiveCycleClass X.obj (k : ℤ))]
      map_add' := by
        intro x y
        rw [TensorProduct.tmul_add, map_add (projectiveCycleClass X.obj (k : ℤ))] }
  let P : G → Prop := fun y => ∃ u : U, A y = B u ∧ C u = D y
  have hSingle : ∀ p
      (hp : p ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension X.obj.left (k : ℤ)),
      P (TauCeti.AlgebraicGeometry.Chow.cycleClass
        (⟨Function.locallyFinsuppWithin.single p (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hp⟩ :
            TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.obj.left (k : ℤ))) := by
    intro p hp
    let ph : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.obj.left (k : ℤ) :=
      ⟨Function.locallyFinsuppWithin.single p (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hp⟩
    let x0 : TauCeti.AlgebraicGeometry.Chow.ChowGroup X.obj.left (k : ℤ) :=
      TauCeti.AlgebraicGeometry.Chow.cycleClass ph
    change P x0
    let Wsub : Scheme.{0} := AlgebraicGeometry.cycleComponent X.obj.left p
    let j : Wsub ⟶ X.obj.left := AlgebraicGeometry.cycleComponentι X.obj.left p
    have hheight : Order.height p = (k : ℕ∞) := by
      obtain ⟨r, hr, hcast⟩ := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp hp
      have hrk : r = k := by exact_mod_cast hcast
      rw [hr, hrk]
    have hWdim : topologicalKrullDim Wsub = (k : WithBot ℕ∞) := by
      change topologicalKrullDim (AlgebraicGeometry.cycleComponent X.obj.left p) = _
      rw [AlgebraicGeometry.topologicalKrullDim_cycleComponent X.obj.left p, hheight]
      rfl
    haveI : AlgebraicGeometry.IsProjective (j ≫ X.obj.hom) := inferInstance
    haveI : LocallyOfFiniteType (j ≫ X.obj.hom) := inferInstance
    obtain ⟨Ytilde, r, ⟨hYInt, hYProj⟩, hYSmooth, _hConn, _hYDim, hRProj,
      ⟨pIso, hpIso⟩, _⟩ :=
      projective_resolution_of_integral_variety Wsub (j ≫ X.obj.hom)
        ⟨inferInstance, inferInstance⟩ k hWdim
    haveI : AlgebraicGeometry.IsIntegral Ytilde := hYInt
    haveI : AlgebraicGeometry.IsProjective (r ≫ j ≫ X.obj.hom) := hYProj
    haveI : SmoothOfRelativeDimension k (r ≫ j ≫ X.obj.hom) := hYSmooth
    have hYSmooth' : Smooth (r ≫ j ≫ X.obj.hom) := SmoothOfRelativeDimension.smooth k _
    haveI : AlgebraicGeometry.IsProjective r := hRProj
    haveI : IsProper r := hRProj.isProper
    let Y : (SmoothProjectiveScheme ℂ).FullSubcategory :=
      ⟨Over.mk (r ≫ j ≫ X.obj.hom),
        ⟨hYSmooth', HodgeAtoms.stacksIsProjective_of_isProjective (r ≫ j ≫ X.obj.hom)⟩⟩
    let f : Y ⟶ X :=
      ObjectProperty.homMk (Over.homMk (r ≫ j) (by simp [Y, Category.assoc]))
    haveI : AlgebraicGeometry.IsIntegral Y.obj.left := hYInt
    haveI : SmoothOfRelativeDimension k Y.obj.hom := hYSmooth
    haveI : AlgebraicGeometry.IsProjective Y.obj.hom := hYProj
    have hr_bir : Stacks.AlgebraicGeometry.IsBirational r :=
      isBirational_of_partialIso r pIso hpIso
    have hproj_cyc :=
      projectiveCycleClass_closedSubschemeCycle_eq_resolution_general k X Y
        Wsub j hWdim r pIso hpIso f rfl
    obtain ⟨u, hu1, hu2⟩ :=
      exists_cycleClass_eq_and_cap_eq_of_resolved_closedSubscheme m c k X Y
        hX hcm hk Wsub j hWdim r hr_bir f rfl hproj_cyc
    let : Wsub.Over (Spec (CommRingCat.of ℂ)) := ⟨j ≫ X.obj.hom⟩
    haveI : LocallyOfFiniteType (Wsub ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType (j ≫ X.obj.hom))
    have hgen : j (genericPoint Wsub) = p := by
      change AlgebraicGeometry.cycleComponentι X.obj.left p
        (genericPoint (AlgebraicGeometry.cycleComponent X.obj.left p)) = p
      exact HodgeAtoms.Chow.cycleComponentι_genericPoint p
    have hcyc : HodgeAtoms.Chow.closedSubschemeCycle j (k : ℤ) = ph := by
      apply Subtype.ext
      change (HodgeAtoms.Chow.closedSubschemeCycle j (k : ℤ)).val = ph.val
      rw [HodgeAtoms.Chow.closedSubschemeCycle_eq_single_genericPoint j k hWdim]
      change Function.locallyFinsuppWithin.single (j (genericPoint Wsub)) 1 =
        Function.locallyFinsuppWithin.single p 1
      rw [hgen]
    have htau_eq : tauCeti_chowEquiv X.obj.hom (k : ℤ) x0 =
        QuotientAddGroup.mk'
          (Stacks.Chow.rationalEquivalences (Stacks.Chow.fieldChowSituation ℂ)
            X.obj.hom (k : ℤ))
          (Stacks.Chow.cycleAssociatedToClosedSubscheme (Stacks.Chow.fieldChowSituation ℂ)
            X.obj.hom j (k : ℤ)) := by
      change tauCeti_chowEquiv X.obj.hom (k : ℤ)
        (TauCeti.AlgebraicGeometry.Chow.cycleClass ph) = _
      rw [← hcyc]
      exact HodgeAtoms.Chow.StacksHomotopyBridge.tauCeti_chowEquiv_cycleClass_closedSubschemeCycle
        X.obj.hom j k hWdim
    have hrel : Stacks.AlgebraicGeometry.RelativeDimension (j ≫ X.obj.hom) k :=
      Stacks.Chow.Intersection.relativeDimension_of_isIntegral_of_topologicalKrullDim_eq ℂ
        (j ≫ X.obj.hom) hWdim
    have hcod_eq : chowGroupToCodimension X.obj.hom (k : ℤ) (c : ℤ)
        (tauCeti_chowEquiv X.obj.hom (k : ℤ) x0) =
        Stacks.WeilCohomology.closedSubschemeClass X.obj.hom j (c : ℤ) := by
      rw [htau_eq]
      simpa only [QuotientAddGroup.mk'_apply] using
        Stacks.WeilCohomology.chowGroupToCodimension_mk_cycleAssociatedToClosedSubscheme
          (k := ℂ) X.obj.hom j hrel (k : ℤ) (c : ℤ) rfl
    refine ⟨u, ?_, ?_⟩
    · change bettiWeil.toWeilData.cycleClass X c
          (chowGroupToCodimension X.obj.hom k c (tauCeti_chowEquiv X.obj.hom k x0)) =
        bettiToTw X (2 * c) (2 * c) (by push_cast; rfl) c u
      rw [hcod_eq]
      exact hu1
    · have hx0 : x0 = TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle j (k : ℤ)) := by
        change TauCeti.AlgebraicGeometry.Chow.cycleClass ph = _
        rw [hcyc]
      rw [hx0]
      exact (TopCat.singularCapLinearMap_apply
        (X := TopCat.of (ComplexPoint X.obj)) (k := ℚ)
        (p := 2 * c) (q := 2 * k) (n := 2 * m) h
        (rationalFundamentalClass m X.obj) u).trans hu2
  obtain ⟨γ, hγ⟩ :=
    TauCeti.AlgebraicGeometry.Chow.cycleClass_surjective (X := X.obj.left) (k := (k : ℤ)) x
  have hγP : P (TauCeti.AlgebraicGeometry.Chow.cycleClass γ) := by
    obtain ⟨s, hs, hγeq⟩ := HodgeAtoms.Chow.cyclesOfDimension_eq_sum_single γ
    let ph : {p : X.obj.left // p ∈ s} →
        TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X.obj.left (k : ℤ) :=
      fun p => ⟨Function.locallyFinsuppWithin.single p.1 (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension (hs p.1 p.2)⟩
    have hcycleeq : TauCeti.AlgebraicGeometry.Chow.cycleClass γ =
        ∑ p ∈ s.attach, γ.val p.1 •
          TauCeti.AlgebraicGeometry.Chow.cycleClass (ph p) := by
      conv_lhs => rw [hγeq]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro p _
      exact map_zsmul TauCeti.AlgebraicGeometry.Chow.cycleClass (γ.val p.1) (ph p)
    have hsum : ∀ t : Finset {p : X.obj.left // p ∈ s},
        ∃ u : bettiNatPiece X (2 * c),
          A (∑ p ∈ t, γ.val p.1 • TauCeti.AlgebraicGeometry.Chow.cycleClass (ph p)) = B u ∧
          C u = D (∑ p ∈ t, γ.val p.1 • TauCeti.AlgebraicGeometry.Chow.cycleClass (ph p)) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        refine ⟨0, ?_, ?_⟩
        · rw [Finset.sum_empty, map_zero A, map_zero B]
        · rw [Finset.sum_empty, map_zero C, map_zero D]
      | insert p t hp ih =>
        rw [Finset.sum_insert hp]
        rcases hSingle p.1 (hs p.1 p.2) with ⟨u, hu1, hu2⟩
        rcases ih with ⟨v, hv1, hv2⟩
        refine ⟨γ.val p.1 • u + v, ?_, ?_⟩
        · rw [map_add A, map_zsmul A, map_add B, map_zsmul B, hu1, hv1]
        · rw [map_add C, map_zsmul C, map_add D, map_zsmul D, hu2, hv2]
    have hres := hsum s.attach
    rw [← hcycleeq] at hres
    exact hres
  rw [← hγ]
  rcases hγP with ⟨u, hu1, hu2⟩
  refine ⟨u, ?_, ?_⟩
  · change A (TauCeti.AlgebraicGeometry.Chow.cycleClass γ) = B u
    exact hu1
  · exact (TopCat.singularCapLinearMap_apply
      (X := TopCat.of (ComplexPoint X.obj)) (k := ℚ)
      (p := 2 * c) (q := 2 * k) (n := 2 * m) h
      (rationalFundamentalClass m X.obj) u).symm.trans hu2
end BettiWeil
end HodgeAtoms
