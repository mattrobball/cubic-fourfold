module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.fibre_constancy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.mixed_pairing_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_comp
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.charts
import HodgeAtoms.Nodes.«def».chow.proper_pushforward
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
import HodgeAtoms.Nodes.«def».chow.cycle_eq_sum_single
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.Topology.KrullDimension.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Chow _root_.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum Classical

set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

namespace HodgeAtoms.Stack

/-- Applying `lTensor` to a tensor of a rational number and an integral class acts on the class. -/
theorem lTensor_toIntLinearMap_tmul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (a : ℚ) (x : A) :
    LinearMap.lTensor ℚ f.toIntLinearMap (a ⊗ₜ[ℤ] x) = a ⊗ₜ[ℤ] f x := by
  rw [LinearMap.lTensor_tmul]
  rfl

/-- On `Spec ℂ`, the zero-cycle of the whole scheme is the generator of `CH_0`. -/
theorem equivIntOfUnique_closedSubschemeCycle_specComplex :
    letI : (Spec (.of ℂ)).Over (Spec (.of ℂ)) := ⟨𝟙 _⟩
    TauCeti.AlgebraicGeometry.Chow.ChowGroup.equivIntOfUnique (Spec (.of ℂ))
      (TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Spec (.of ℂ))) (((0 : ℕ) : ℤ)))) = 1 := by
  classical
  letI : DecidableEq (Spec (.of ℂ)) := Classical.decEq _
  letI : (Spec (.of ℂ)).Over (Spec (.of ℂ)) := ⟨𝟙 _⟩
  haveI : LocallyOfFiniteType ((Spec (.of ℂ)) ↘ Spec (.of ℂ)) := inferInstance
  have hdim : topologicalKrullDim (Spec (.of ℂ)) = ((0 : ℕ) : WithBot ℕ∞) := by
    rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec]
    exact ringKrullDim_eq_zero_of_field ℂ
  have hcs := HodgeAtoms.BidegProj.hFundSingle (X := Spec (.of ℂ)) 0 hdim
  rw [hcs, TauCeti.AlgebraicGeometry.Chow.ChowGroup.equivIntOfUnique_cycleClass]
  have hdef : (default : Spec (.of ℂ)) = genericPoint (Spec (.of ℂ)) :=
    Subsingleton.elim _ _
  rw [Function.locallyFinsuppWithin.single_apply, if_pos hdef]

/-- The zero-cycle class of the whole of `Spec ℂ` is the generator of `CH_0(Spec ℂ)`. -/
theorem cycleClass_closedSubschemeCycle_specComplex :
    letI : (Spec (.of ℂ)).Over (Spec (.of ℂ)) := ⟨𝟙 _⟩
    TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Spec (.of ℂ))) (((0 : ℕ) : ℤ))) =
      (TauCeti.AlgebraicGeometry.Chow.ChowGroup.equivIntOfUnique (Spec (.of ℂ))).symm 1 := by
  letI : (Spec (.of ℂ)).Over (Spec (.of ℂ)) := ⟨𝟙 _⟩
  apply (TauCeti.AlgebraicGeometry.Chow.ChowGroup.equivIntOfUnique (Spec (.of ℂ))).injective
  rw [AddEquiv.apply_symm_apply]
  exact equivIntOfUnique_closedSubschemeCycle_specComplex

/-- The closed-subscheme cycle of a rational point is the single-point cycle at that point. -/
theorem closedSubschemeCycle_section_eq_single
    (T : Over (Spec (.of ℂ))) [IsLocallyNoetherian T.left]
    (t : Spec (.of ℂ) ⟶ T.left) (ht : t ≫ T.hom = 𝟙 _)
    (x : T.left) (hx : x ∈ pointsOfDimension T.left 0)
    (htx : t (IsLocalRing.closedPoint ℂ) = x) [AlgebraicGeometry.IsClosedImmersion t] :
    HodgeAtoms.Chow.closedSubschemeCycle t (((0 : ℕ) : ℤ)) =
      ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩ := by
  classical
  letI : DecidableEq (Spec (.of ℂ)) := Classical.decEq _
  letI : (Spec (.of ℂ)).Over (Spec (.of ℂ)) := ⟨𝟙 _⟩
  haveI : LocallyOfFiniteType ((Spec (.of ℂ)) ↘ Spec (.of ℂ)) := inferInstance
  have hdim : topologicalKrullDim (Spec (.of ℂ)) = ((0 : ℕ) : WithBot ℕ∞) := by
    rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_Spec]
    exact ringKrullDim_eq_zero_of_field ℂ
  have hcomp : HodgeAtoms.Chow.closedSubschemeCycle t (((0 : ℕ) : ℤ)) =
      TauCeti.AlgebraicGeometry.Chow.cyclesPushforward t
        (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Spec (.of ℂ))) (((0 : ℕ) : ℤ))) := by
    simpa only [Category.id_comp] using
      HodgeAtoms.Chow.closedSubschemeCycle_comp (𝟙 (Spec (.of ℂ))) t (((0 : ℕ) : ℤ))
  rw [hcomp, HodgeAtoms.BidegProj.hFundSingle (X := Spec (.of ℂ)) 0 hdim]
  apply Subtype.ext
  ext y
  by_cases hy : y ∈ Set.range t
  · obtain ⟨z, rfl⟩ := hy
    rw [TauCeti.AlgebraicGeometry.Chow.cyclesPushforward_apply]
    simp only [Subtype.coe_mk]
    have hz_eq : z = genericPoint (Spec (.of ℂ)) := Subsingleton.elim _ _
    have ht_eq : t (genericPoint (Spec (.of ℂ))) = x := by
      rw [show genericPoint (Spec (.of ℂ)) = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _,
        htx]
    rw [hz_eq, ht_eq]
    rw [Function.locallyFinsuppWithin.single_apply,
      Function.locallyFinsuppWithin.single_apply, if_pos rfl, if_pos rfl]
  · rw [TauCeti.AlgebraicGeometry.Chow.cyclesPushforward_apply_of_notMem_range _ hy]
    have hne : y ≠ x := by
      intro h
      apply hy
      exact ⟨IsLocalRing.closedPoint ℂ, by rw [htx, h]⟩
    simp only [Subtype.coe_mk]
    rw [Function.locallyFinsuppWithin.single_apply]
    simp [hne]

/-- Every zero-dimensional point of a projective complex scheme is the image of a rational
section. -/
theorem exists_section_of_zero_dim_point
    (T : Over (Spec (.of ℂ))) [IsLocallyNoetherian T.left] [IsProjective T.hom]
    [LocallyOfFiniteType T.hom]
    (x : T.left) (hx : x ∈ pointsOfDimension T.left 0) :
    ∃ t : Spec (.of ℂ) ⟶ T.left,
      t ≫ T.hom = 𝟙 _ ∧ t (IsLocalRing.closedPoint ℂ) = x := by
  have hclosed : IsClosed ({x} : Set T.left) := by
    by_contra hnot
    have hpos := TauCeti.height_pos_of_not_isClosed_singleton hnot
    rw [TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension] at hx
    rcases hx with ⟨n, hn, hn0⟩
    have hn_eq : n = 0 := by omega
    subst n
    rw [hn] at hpos
    simp at hpos
  haveI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
  obtain ⟨t, ht, htx⟩ := IsLocallyClosed.exists_rationalPoint_mem (k := ℂ)
    (Y := T.left) hclosed.isLocallyClosed T.hom ⟨x, rfl⟩
  exact ⟨t, ht, by simpa using htx⟩

/-- The degree-zero unit class pairs to `1` with the closed-subscheme cycle of a rational
section of a projective complex scheme. -/
theorem mixedKroneckerPairing_zero_one_closedSubschemeCycle_section
    (T : Over (Spec (.of ℂ)))
    [IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
    [LocallyOfFiniteType (T.left ↘ Spec (.of ℂ))]
    (t : Spec (.of ℂ) ⟶ T.left) (ht : t ≫ T.hom = 𝟙 _)
    [AlgebraicGeometry.IsClosedImmersion t] :
    mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T)) 0
      ((TopCat.of (ComplexPoint T)).singularCohomologyZeroOne (k := ℂ))
      (projectiveCycleClass T 0
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle t (((0 : ℕ) : ℤ))))) = 1 := by
  classical
  letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
  letI : (Spec (.of ℂ)).Over (Spec (.of ℂ)) := ⟨𝟙 _⟩
  let P : Over (Spec (.of ℂ)) := Over.mk (𝟙 (Spec (.of ℂ)))
  letI : P.left.Over (Spec (.of ℂ)) := ⟨P.hom⟩
  haveI : IsIntegral P.left := by
    change IsIntegral (Spec (.of ℂ))
    infer_instance
  haveI : IsLocallyNoetherian P.left := by
    change IsLocallyNoetherian (Spec (.of ℂ))
    infer_instance
  haveI : IsProjective P.hom := by
    change IsProjective (𝟙 (Spec (.of ℂ)))
    exact HodgeAtoms.complexSpecIdentity_isProjective
  haveI : LocallyOfFiniteType (P.left ↘ Spec (.of ℂ)) := by
    change LocallyOfFiniteType (𝟙 (Spec (.of ℂ)))
    infer_instance
  haveI : IsProper (t ≫ T.hom) := by rw [ht]; infer_instance
  haveI : IsSeparated T.hom := inferInstance
  haveI : IsProper t := IsProper.of_comp t T.hom
  let tO : P ⟶ T := Over.homMk t (by
    show t ≫ T.hom = 𝟙 (Spec (.of ℂ))
    exact ht)
  letI : t.IsOver (Spec (.of ℂ)) := ⟨by
    change t ≫ T.hom = 𝟙 (Spec (.of ℂ))
    exact ht⟩
  let z0cycle : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension (Spec (.of ℂ)) 0 :=
    HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (Spec (.of ℂ))) (((0 : ℕ) : ℤ))
  let z0 : TauCeti.AlgebraicGeometry.Chow.ChowGroup (Spec (.of ℂ)) 0 :=
    TauCeti.AlgebraicGeometry.Chow.cycleClass z0cycle
  have hz0 : z0 = (TauCeti.AlgebraicGeometry.Chow.ChowGroup.equivIntOfUnique
      (Spec (.of ℂ))).symm 1 := by
    letI : (Spec (.of ℂ)).Over (Spec (.of ℂ)) := ⟨𝟙 _⟩
    exact cycleClass_closedSubschemeCycle_specComplex
  have hmap_cycle : HodgeAtoms.Chow.ChowGroup.map ℂ t z0 =
      TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle t (((0 : ℕ) : ℤ))) := by
    haveI : LocallyOfFiniteType ((Spec (.of ℂ)) ↘ Spec (.of ℂ)) := inferInstance
    haveI : QuasiCompact t := inferInstance
    dsimp only [z0]
    rw [HodgeAtoms.Chow.ChowGroup.map_cycleClass,
      TauCeti.AlgebraicGeometry.Chow.cyclesMap_eq_cyclesPushforward (k := ℂ) t]
    congr 1
    simpa only [Category.id_comp] using
      (HodgeAtoms.Chow.closedSubschemeCycle_comp (𝟙 (Spec (.of ℂ))) t
        (((0 : ℕ) : ℤ))).symm
  have htmul : TensorProduct.map LinearMap.id
        (HodgeAtoms.Chow.ChowGroup.map ℂ t).toIntLinearMap
        ((1 : ℚ) ⊗ₜ[ℤ] z0) =
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle t (((0 : ℕ) : ℤ))) := by
    rw [TensorProduct.map_tmul]
    simp only [LinearMap.id_apply, AddMonoidHom.coe_toIntLinearMap, hmap_cycle]
  have hpush := HodgeAtoms.projectiveCycleClass_proper_pushforward P T tO 0
    ((1 : ℚ) ⊗ₜ[ℤ] z0)
  have hcl : projectiveCycleClass T 0
        ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
          (HodgeAtoms.Chow.closedSubschemeCycle t (((0 : ℕ) : ℤ)))) =
      homologyMap ℚ 0 (complexAnalytification.map tO)
        (projectiveCycleClass P 0 ((1 : ℚ) ⊗ₜ[ℤ] z0)) := by
    rw [← htmul]
    exact hpush
  have hpair := (HodgeAtoms.mixedKroneckerPairing_naturality ℂ
    (complexAnalytification.map tO) 0
    ((TopCat.of (ComplexPoint T)).singularCohomologyZeroOne (k := ℂ))
    (projectiveCycleClass P 0 ((1 : ℚ) ⊗ₜ[ℤ] z0))).symm
  have hpair' : mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T)) 0
      ((TopCat.of (ComplexPoint T)).singularCohomologyZeroOne (k := ℂ))
      (homologyMap ℚ 0 (complexAnalytification.map tO)
        (projectiveCycleClass P 0 ((1 : ℚ) ⊗ₜ[ℤ] z0))) =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint P)) 0
        (TopCat.singularCohomologyMap (complexAnalytification.map tO) 0
          ((TopCat.of (ComplexPoint T)).singularCohomologyZeroOne (k := ℂ)))
        (projectiveCycleClass P 0 ((1 : ℚ) ⊗ₜ[ℤ] z0)) := hpair
  rw [hcl, hpair']
  have hpullUnit : (TopCat.singularCohomologyMap (complexAnalytification.map tO) 0).hom
        ((TopCat.of (ComplexPoint T)).singularCohomologyZeroOne (k := ℂ)) =
      (TopCat.of (ComplexPoint P)).singularCohomologyZeroOne (k := ℂ) := by
    exact TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := ℂ)
      (complexAnalytification.map tO)
  have hspec : mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint P)) 0
      ((TopCat.of (ComplexPoint P)).singularCohomologyZeroOne (k := ℂ))
      (projectiveCycleClass P 0 ((1 : ℚ) ⊗ₜ[ℤ]
        (TauCeti.AlgebraicGeometry.Chow.ChowGroup.equivIntOfUnique
          (Spec (.of ℂ))).symm 1)) = 1 := by
    simpa [P] using (HodgeAtoms.projectiveCycleClass_specComplex).2.1
  have hz0rat : (1 : ℚ) ⊗ₜ[ℤ] z0 =
      (1 : ℚ) ⊗ₜ[ℤ] (TauCeti.AlgebraicGeometry.Chow.ChowGroup.equivIntOfUnique
        (Spec (.of ℂ))).symm 1 := by rw [hz0]
  have hpairAfter : mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint P)) 0
      ((TopCat.singularCohomologyMap (complexAnalytification.map tO) 0).hom
        ((TopCat.of (ComplexPoint T)).singularCohomologyZeroOne (k := ℂ)))
      (projectiveCycleClass P 0 ((1 : ℚ) ⊗ₜ[ℤ] z0)) =
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint P)) 0
        ((TopCat.of (ComplexPoint P)).singularCohomologyZeroOne (k := ℂ))
        (projectiveCycleClass P 0 ((1 : ℚ) ⊗ₜ[ℤ] z0)) := by
    exact congrArg
      (fun (u : (TopCat.of (ComplexPoint P)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) 0) =>
        (mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint P)) 0 u)
          (projectiveCycleClass P 0 ((1 : ℚ) ⊗ₜ[ℤ] z0))) hpullUnit
  exact hpairAfter.trans (by rw [hz0rat]; exact hspec)

/-- `lam(z)` is proportional to the pairing of the unit class with `cl_T(z)`, with factor
`lam([t₀])`. -/
theorem nodalCurve_lam_eq_mul_zero_one
    (Y W : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral W.left] [IsLocallyNoetherian W.left] [IsProjective W.hom]
    (n : ℕ)
    (T : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
    [SmoothOfRelativeDimension d T.hom]
    [LocallyOfFiniteType (T.left ↘ Spec (.of ℂ))]
    (eta : (markedMapSlicePseudofunctor Y.hom n).obj ⟨op T⟩)
    (φ : Over.mk (eta.of.obj.curve.toBase ≫ T.hom) ⟶ W)
    (t₀ : Spec (.of ℂ) ⟶ T.left) (ht₀ : t₀ ≫ T.hom = 𝟙 _) :
    let TW : TopCat.{0} := TopCat.of (ComplexPoint W)
    let TT : TopCat.{0} := TopCat.of (ComplexPoint T)
    let C : Over (Spec (.of ℂ)) := Over.mk (eta.of.obj.curve.toBase ≫ T.hom)
    let π : C ⟶ T := Over.homMk eta.of.obj.curve.toBase rfl
    letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
    letI : W.left.Over (Spec (.of ℂ)) := ⟨W.hom⟩
    letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩
    letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType T.hom)
    letI : LocallyOfFiniteType (W.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType W.hom)
    letI : PrestableFamily π.left := eta.of.obj.curve.prestableFamily
    letI : IsProper π.left := inferInstance
    letI : LocallyOfFiniteType (C.left ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType (π.left ≫ T.hom))
    letI : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian π.left
    letI : π.left.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
    letI : SyntomicOfRelativeDimension 1 π.left := PrestableFamily.syntomic π.left
    letI : AlgebraicGeometry.Flat π.left := inferInstance
    letI : PureRelativeDimension 1 π.left := inferInstance
    letI : φ.left.IsOver (Spec (.of ℂ)) := ⟨Over.w φ⟩
    letI : IsProper φ.left := by
      have : IsProper (φ.left ≫ W.hom) := by
        rw [Over.w φ]; exact inferInstanceAs (IsProper (π.left ≫ T.hom))
      exact IsProper.of_comp φ.left W.hom
    letI : AlgebraicGeometry.IsClosedImmersion t₀ := isClosedImmersion_of_comp_eq_id T.hom t₀ ht₀
    let tPt₀ : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left ((0 : ℕ) : ℤ)) :=
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle t₀ ((0 : ℕ) : ℤ))
    ∀ (D1 : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
      (z : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left ((0 : ℕ) : ℤ)),
      mixedKroneckerPairing ℂ TW 2 D1
          (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
            (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
              (LinearMap.lTensor ℚ
                (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap
                ((1 : ℚ) ⊗ₜ[ℤ] z)))) =
        mixedKroneckerPairing ℂ TW 2 D1
          (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
            (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
              (LinearMap.lTensor ℚ
                (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tPt₀))) *
        mixedKroneckerPairing ℂ TT 0 (TT.singularCohomologyZeroOne (k := ℂ))
          (projectiveCycleClass T ((0 : ℕ) : ℤ) ((1 : ℚ) ⊗ₜ[ℤ] z)) := by
  intro TW TT C π tPt₀ D1 z
  letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
  letI : W.left.Over (Spec (.of ℂ)) := ⟨W.hom⟩
  letI : C.left.Over (Spec (.of ℂ)) := ⟨C.hom⟩
  letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType T.hom)
  letI : LocallyOfFiniteType (W.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType W.hom)
  letI : PrestableFamily π.left := eta.of.obj.curve.prestableFamily
  letI : IsProper π.left := inferInstance
  letI : LocallyOfFiniteType (C.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (π.left ≫ T.hom))
  letI : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian π.left
  letI : π.left.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  letI : SyntomicOfRelativeDimension 1 π.left := PrestableFamily.syntomic π.left
  letI : AlgebraicGeometry.Flat π.left := inferInstance
  letI : PureRelativeDimension 1 π.left := inferInstance
  letI : φ.left.IsOver (Spec (.of ℂ)) := ⟨Over.w φ⟩
  letI : IsProper φ.left := by
    have : IsProper (φ.left ≫ W.hom) := by
      rw [Over.w φ]; exact inferInstanceAs (IsProper (π.left ≫ T.hom))
    exact IsProper.of_comp φ.left W.hom
  letI : AlgebraicGeometry.IsClosedImmersion t₀ := isClosedImmersion_of_comp_eq_id T.hom t₀ ht₀
  -- Additive maps representing the two sides.
  let flatH : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left 0 →+
      TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left 1 :=
    HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1
  let mapH : TauCeti.AlgebraicGeometry.Chow.ChowGroup C.left 1 →+
      TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left 1 :=
    HodgeAtoms.Chow.ChowGroup.map ℂ φ.left
  let tmulW : TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left 1 →+
      TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left 1) :=
    { toFun := fun c => (1 : ℚ) ⊗ₜ[ℤ] c
      map_zero' := by simp
      map_add' := by intro a b; rw [TensorProduct.tmul_add] }
  let pcW : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup W.left 1) →+
      Homology ℚ TW 2 :=
    AddMonoidHom.mk' (fun v => projectiveCycleClass W ((0 + 1 : ℕ) : ℤ) v)
      (by intro a b; exact map_add (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)) a b)
  let evW : Homology ℚ TW 2 →+ ℂ :=
    AddMonoidHom.mk' (fun h => mixedKroneckerPairing ℂ TW 2 D1 h)
      (by intro a b; simp only [map_add])
  let lamH : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left 0 →+ ℂ :=
    evW.comp (pcW.comp (tmulW.comp (mapH.comp flatH)))
  let tmulT : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left 0 →+
      TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left 0) :=
    { toFun := fun c => (1 : ℚ) ⊗ₜ[ℤ] c
      map_zero' := by simp
      map_add' := by intro a b; rw [TensorProduct.tmul_add] }
  let pcT : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left 0) →+
      Homology ℚ TT 0 :=
    AddMonoidHom.mk' (fun v => projectiveCycleClass T (((0 : ℕ) : ℤ)) v)
      (by intro a b; exact map_add (projectiveCycleClass T (((0 : ℕ) : ℤ))) a b)
  let evT : Homology ℚ TT 0 →+ ℂ :=
    AddMonoidHom.mk' (fun h => mixedKroneckerPairing ℂ TT 0
        (TT.singularCohomologyZeroOne (k := ℂ)) h)
      (by intro a b; simp only [map_add])
  let muH : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left 0 →+ ℂ :=
    evT.comp (pcT.comp tmulT)
  have hlamH : ∀ w : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left 0,
      lamH w = mixedKroneckerPairing ℂ TW 2 D1
        (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
          (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
            (LinearMap.lTensor ℚ
              (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap
              ((1 : ℚ) ⊗ₜ[ℤ] w)))) := by
    intro w
    dsimp only [lamH, evW, pcW, tmulW, mapH, flatH, AddMonoidHom.comp_apply]
    change mixedKroneckerPairing ℂ TW 2 D1
        (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
          ((1 : ℚ) ⊗ₜ[ℤ] (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left
            (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1 w)))) = _
    rw [lTensor_toIntLinearMap_tmul, lTensor_toIntLinearMap_tmul]
  have hmuH : ∀ w : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left 0,
      muH w = mixedKroneckerPairing ℂ TT 0 (TT.singularCohomologyZeroOne (k := ℂ))
        (projectiveCycleClass T (((0 : ℕ) : ℤ)) ((1 : ℚ) ⊗ₜ[ℤ] w)) := by
    intro w
    rfl
  let tPt : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left ((0 : ℕ) : ℤ)) :=
    (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
      (HodgeAtoms.Chow.closedSubschemeCycle t₀ ((0 : ℕ) : ℤ))
  let zt₀ : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left 0 :=
    TauCeti.AlgebraicGeometry.Chow.cycleClass
      (HodgeAtoms.Chow.closedSubschemeCycle t₀ ((0 : ℕ) : ℤ))
  have hlam_zt₀ : lamH zt₀ = mixedKroneckerPairing ℂ TW 2 D1
      (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
        (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
          (LinearMap.lTensor ℚ
            (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tPt₀))) :=
    hlamH zt₀
  -- Single closed point case.
  have hpoint : ∀ (x : T.left) (hx : x ∈ pointsOfDimension T.left 0),
      lamH (TauCeti.AlgebraicGeometry.Chow.cycleClass
        ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩) =
      lamH zt₀ * muH (TauCeti.AlgebraicGeometry.Chow.cycleClass
        ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩) := by
    intro x hx
    obtain ⟨t, ht, htx⟩ := exists_section_of_zero_dim_point T x hx
    haveI : AlgebraicGeometry.IsClosedImmersion t := isClosedImmersion_of_comp_eq_id T.hom t ht
    let zt : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left 0 :=
      TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle t (((0 : ℕ) : ℤ)))
    have hcs := closedSubschemeCycle_section_eq_single T t ht x hx htx
    have hzt_eq : zt = TauCeti.AlgebraicGeometry.Chow.cycleClass
        ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩ := by
      dsimp only [zt]
      rw [hcs]
    have hconst : lamH zt = lamH zt₀ := by
      have hs5 := nodalCurve_fibre_point_constancy (d := d) (Y := Y) (W := W)
        n T eta φ t t₀ ht ht₀ D1
      have htp : HodgeAtoms.Chow.closedSubschemeCycle t (((0 : ℕ) : ℤ)) =
          HodgeAtoms.Chow.closedSubschemeCycle t (((0 : ℕ) : ℤ)) := rfl
      rw [hlamH zt, hlam_zt₀]
      simpa only [zt, zt₀, tPt, tPt₀] using hs5
    have hmu : muH zt = 1 := by
      rw [hmuH zt]
      dsimp only [zt]
      change mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T)) 0
        ((TopCat.of (ComplexPoint T)).singularCohomologyZeroOne (k := ℂ))
        (projectiveCycleClass T 0
          ((1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
            (HodgeAtoms.Chow.closedSubschemeCycle t (((0 : ℕ) : ℤ))))) = 1
      exact mixedKroneckerPairing_zero_one_closedSubschemeCycle_section T t ht
    have hzx_lam : lamH (TauCeti.AlgebraicGeometry.Chow.cycleClass
        ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩) = lamH zt := by
      rw [← hzt_eq]
    have hzx_mu : muH (TauCeti.AlgebraicGeometry.Chow.cycleClass
        ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩) = 1 := by
      rw [← hzt_eq, hmu]
    rw [hzx_lam, hzx_mu, mul_one]
    exact hconst
  let lamR : TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left 0 →+ ℂ :=
    { toFun := fun w => lamH zt₀ * muH w
      map_zero' := by simp
      map_add' := by intro a b; rw [map_add, mul_add] }
  have hcycles : ∀ α : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension T.left 0,
      lamH (TauCeti.AlgebraicGeometry.Chow.cycleClass α) =
        lamR (TauCeti.AlgebraicGeometry.Chow.cycleClass α) := by
    intro α
    haveI : AlgebraicGeometry.IsNoetherian T.left :=
      AlgebraicGeometry.isNoetherian_of_isProjective T
    obtain ⟨s, hs, hα⟩ := HodgeAtoms.Chow.cyclesOfDimension_eq_sum_single α
    have hdecomp : TauCeti.AlgebraicGeometry.Chow.cycleClass α =
        ∑ x ∈ s.attach,
          α.val x.1 • TauCeti.AlgebraicGeometry.Chow.cycleClass
            (⟨Function.locallyFinsuppWithin.single x.1 (1 : ℤ),
              HodgeAtoms.Chow.single_mem_cyclesOfDimension (hs x.1 x.2)⟩ :
                TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension T.left 0) := by
      conv_lhs => rw [hα]
      rw [map_sum]
      exact Finset.sum_congr rfl fun x _ => map_zsmul _ _ _
    rw [hdecomp]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_zsmul, map_zsmul]
    exact congrArg (fun t => α.val x.1 • t) (hpoint x.1 (hs x.1 x.2))
  obtain ⟨α, rfl⟩ := TauCeti.AlgebraicGeometry.Chow.cycleClass_surjective z
  have hfinal : lamH (TauCeti.AlgebraicGeometry.Chow.cycleClass α) =
      lamH zt₀ * muH (TauCeti.AlgebraicGeometry.Chow.cycleClass α) := by
    have h := hcycles α
    dsimp only [lamR] at h
    exact h
  rw [← hlamH (TauCeti.AlgebraicGeometry.Chow.cycleClass α), ← hlam_zt₀,
    ← hmuH (TauCeti.AlgebraicGeometry.Chow.cycleClass α)]
  exact hfinal

end HodgeAtoms.Stack
