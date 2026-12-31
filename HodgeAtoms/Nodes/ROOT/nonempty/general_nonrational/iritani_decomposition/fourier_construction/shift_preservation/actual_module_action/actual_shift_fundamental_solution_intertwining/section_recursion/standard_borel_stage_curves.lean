module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import TauCeti.AlgebraicGeometry.Morphisms.Projective
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_standard_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_pushforward_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.«def».iritani.borel_algebraic_basis
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.associated_bundle_properties
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts
import HodgeAtoms.Nodes.def.chow.good_pair_quotient_smooth

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
open HodgeAtoms.BlowupCoefficientRings
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Pushforward of curve classes along two composites which agree. -/
theorem numericalInclusionPushforward_square {F E V' V : SmoothProjectiveComplexVariety}
    (i : F.over ⟶ V'.over) (G : V'.over ⟶ V.over) (j : F.over ⟶ E.over) (e : E.over ⟶ V.over)
    [AlgebraicGeometry.IsClosedImmersion i.left] [AlgebraicGeometry.IsClosedImmersion G.left]
    [AlgebraicGeometry.IsClosedImmersion j.left] [AlgebraicGeometry.IsClosedImmersion e.left]
    (h : i ≫ G = j ≫ e) (c : effectiveNumericalCurveClasses F.structureMap) :
    numericalInclusionPushforward (Z := V') (Y := V) G.left (Over.w G)
        (numericalInclusionPushforward (Z := F) (Y := V') i.left (Over.w i) c) =
      numericalInclusionPushforward (Z := E) (Y := V) e.left (Over.w e)
        (numericalInclusionPushforward (Z := F) (Y := E) j.left (Over.w j) c) := by
  have aux : ∀ (k k' : F.scheme ⟶ V.scheme) (_ : IsProper k) (_ : IsProper k')
      (hk : k ≫ V.structureMap = F.structureMap) (hk' : k' ≫ V.structureMap = F.structureMap),
      k = k' → properNumericalCurvePushforward k hk c.1 = properNumericalCurvePushforward k' hk' c.1 := by
    rintro k _ _ _ _ _ rfl
    rfl
  apply Subtype.ext
  rw [numericalInclusionPushforward_coe, numericalInclusionPushforward_coe,
    numericalInclusionPushforward_coe, numericalInclusionPushforward_coe,
    properNumericalCurvePushforward_comp_apply, properNumericalCurvePushforward_comp_apply]
  exact aux _ _ inferInstance inferInstance _ _ (congrArg (fun m => m.left) h)

/-- In a family over a base whose fibres are copies of one variety with the same map on curve classes, a curve class
whose image in a larger family is the class of a fibre is the class of the fibre. -/
theorem numericalInclusionPushforward_unique_of_family {F E V' V B : SmoothProjectiveComplexVariety}
    (q : V.over ⟶ B.over) [IsProper q.left]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf B.scheme) (hL : IsAmple B.scheme L)
    (ω : AmpleRealDivisorClass B.scheme)
    (G : V'.over ⟶ V.over) (i : F.over ⟶ V'.over) (j : F.over ⟶ E.over) (e : E.over ⟶ V.over)
    [AlgebraicGeometry.IsClosedImmersion i.left] [AlgebraicGeometry.IsClosedImmersion G.left]
    [AlgebraicGeometry.IsClosedImmersion j.left] [AlgebraicGeometry.IsClosedImmersion e.left]
    (h : i ≫ G = j ≫ e)
    (hj : Function.Injective (numericalInclusionPushforward (Z := F) (Y := E) j.left (Over.w j)))
    (he : Function.Injective (numericalInclusionPushforward (Z := E) (Y := V) e.left (Over.w e)))
    (hc : ∀ x : V'.scheme, IsClosed ({(G ≫ q).left x} : Set B.scheme) →
      ∃ (i' : F.over ⟶ V'.over) (hi' : AlgebraicGeometry.IsClosedImmersion i'.left),
        x ∈ Set.range i'.left ∧ @numericalInclusionPushforward F V' i'.left hi' i'.w =
          numericalInclusionPushforward (Z := F) (Y := V') i.left (Over.w i))
    (u : S₀ ⟶ B.scheme) [IsProper u] (hu : u ≫ B.structureMap = 𝟙 S₀)
    (hi : i.left ≫ (G ≫ q).left = F.structureMap ≫ u)
    (d : effectiveNumericalCurveClasses F.structureMap)
    (δ : effectiveNumericalCurveClasses V'.structureMap)
    (hδ : numericalInclusionPushforward (Z := V') (Y := V) G.left (Over.w G) δ =
      numericalInclusionPushforward (Z := V') (Y := V) G.left (Over.w G)
        (numericalInclusionPushforward (Z := F) (Y := V') i.left (Over.w i) d)) :
    δ = numericalInclusionPushforward (Z := F) (Y := V') i.left (Over.w i) d := by
  have hp : IsProper (G ≫ q).left := inferInstanceAs (IsProper (G.left ≫ q.left))
  have hpush : ∀ x : effectiveNumericalCurveClasses V'.structureMap,
      properNumericalCurvePushforward q.left q.w
        (numericalInclusionPushforward (Z := V') (Y := V) G.left (Over.w G) x).1 =
      properNumericalCurvePushforward (G ≫ q).left (G ≫ q).w x.1 := by
    intro x
    rw [numericalInclusionPushforward_coe, properNumericalCurvePushforward_comp_apply]
    rfl
  have hzero : properNumericalCurvePushforward (G ≫ q).left (G ≫ q).w δ.1 = 0 := by
    rw [← hpush, hδ, hpush]
    exact numericalFibre_projection_zero (W := F) (V := V') (B := B) i (G ≫ q) u hu hi d
  obtain ⟨c, hc'⟩ := effective_kernel_lifts_fibre (W := F) (V := V') (B := B) (G ≫ q) L hL ω _ hc δ hzero
  rw [← hc', numericalInclusionPushforward_square i G j e h,
    numericalInclusionPushforward_square i G j e h] at hδ
  rw [← hc', hj (he hδ)]

/-- The base of the standard free pair as a smooth projective variety. -/
theorem standardBorelPair_quotient_variety (s : ℕ) : ∃ B : SmoothProjectiveComplexVariety,
    B.over = (standardBorelPair s).quotient := by
  let a := mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s + 1) (by omega)
  have : IsIntegral a.pair.quotient.left := mkStandardStablePair_quotient_isIntegral 1 0 (s + 1) (by omega)
  have : AlgebraicGeometry.IsProjective a.pair.quotient.hom :=
    mkStandardStablePair_quotient_isProjective 1 1 0 (s + 1) (by omega)
  have hb := pair_quotient_smoothOfRelativeDimension 1 (k := ℂ) a
  have : Smooth a.pair.quotient.hom := hb.smooth
  exact ⟨{ scheme := a.pair.quotient.left, structureMap := a.pair.quotient.hom, smooth := inferInstance }, rfl⟩

namespace StandardBorelStage

variable {s : ℕ} {b : StandardBorelBase s} {W : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]

/-- A finite model is proper over the complex numbers. -/
instance isProper_structureMap (V : StandardBorelStage b W) : IsProper V.variety.structureMap := by
  have : AlgebraicGeometry.IsProjective V.variety.structureMap := V.isProjective
  infer_instance

/-- The fibres of a finite model are closed subvarieties with one and the same injective map on curve classes. -/
theorem fibre_curveClasses [ContinuousSMul ℂˣ (ComplexPoint W.over)] (hW : IsRankOneTorusAction W)
    (V : StandardBorelStage b W) :
    ∃ inc : effectiveNumericalCurveClasses W.structureMap →+
        effectiveNumericalCurveClasses V.variety.structureMap,
      Function.Injective inc ∧ ∀ w, IsPullback (V.fibre w).left W.structureMap V.bundle.hom
          (w ≫ (standardBorelPair s).torsorObject.π).left ∧
        ∃ hcl : AlgebraicGeometry.IsClosedImmersion (V.fibre w).left,
          @numericalInclusionPushforward W V.variety (V.fibre w).left hcl (V.fibre w).w = inc := by
  have := V.isIntegral
  have := V.isProjective
  have := V.smooth
  obtain ⟨N, bW, degreeW, ⟨j0, -⟩, -⟩ := borelHomogeneousBasis_of_algebraic_action W hW
  cases N with
  | zero => exact absurd j0.isLt (by simp)
  | succ L => exact (associatedBundle_effective_embedding W V.associated V.chart L bW).2.2

/-- Every point of a finite model over a closed point of the base lies on a fibre. -/
theorem exists_mem_fibre (V : StandardBorelStage b W) (x : V.bundle.left)
    (hx : IsClosed ({V.bundle.hom x} : Set (standardBorelPair s).quotient.left)) :
    ∃ w, x ∈ Set.range (V.fibre w).left := by
  have : AlgebraicGeometry.IsProjective (standardBorelPair s).quotient.hom :=
    mkStandardStablePair_quotient_isProjective 1 1 0 (s + 1) (by omega)
  have : LocallyOfFiniteType (standardBorelPair s).quotient.hom := inferInstance
  exact associatedBundle_closed_fibre_cover V.associated V.chart x hx

/-- A curve class of a finite model whose image in a larger finite model is a class of the fibre is itself a class of
the fibre. -/
theorem fibre_curveClass_unique {F E : SmoothProjectiveComplexVariety}
    [ModObj (T₁).X F.over] [MulAction ℂˣ (ComplexPoint F.over)]
    [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    [ModObj (T₁).X E.over] [MulAction ℂˣ (ComplexPoint E.over)]
    [ContinuousSMul ℂˣ (ComplexPoint E.over)]
    (hF : IsRankOneTorusAction F) (hE : IsRankOneTorusAction E)
    (V' : StandardBorelStage b F) (V : StandardBorelStage b E)
    (j : F.over ⟶ E.over) [AlgebraicGeometry.IsClosedImmersion j.left]
    (hinj : Function.Injective (numericalInclusionPushforward (Z := F) (Y := E) j.left (Over.w j)))
    (G : V'.variety.over ⟶ V.variety.over) [AlgebraicGeometry.IsClosedImmersion G.left]
    (hG : ∀ w, V'.fibre w ≫ G = j ≫ V.fibre w) (hb : G.left ≫ V.bundle.hom = V'.bundle.hom)
    (w : ComplexPoint (standardBorelPair s).torsorObject.E)
    [hw : AlgebraicGeometry.IsClosedImmersion (V'.fibre w).left]
    (d : effectiveNumericalCurveClasses F.structureMap)
    (δ : effectiveNumericalCurveClasses V'.variety.structureMap)
    (h : numericalInclusionPushforward (Z := V'.variety) (Y := V.variety) G.left (Over.w G) δ =
      numericalInclusionPushforward (Z := V'.variety) (Y := V.variety) G.left (Over.w G)
        (numericalInclusionPushforward (Z := F) (Y := V'.variety) (V'.fibre w).left (Over.w (V'.fibre w)) d)) :
    δ = numericalInclusionPushforward (Z := F) (Y := V'.variety) (V'.fibre w).left (Over.w (V'.fibre w)) d := by
  obtain ⟨B, hB⟩ := standardBorelPair_quotient_variety s
  obtain ⟨inc', -, hι'⟩ := V'.fibre_curveClasses hF
  obtain ⟨inc, hι, hιw⟩ := V.fibre_curveClasses hE
  obtain ⟨-, hcl, he⟩ := hιw w
  -- The projection of the larger model, with values in the variety `B`.
  let e := eqToHom hB.symm
  let q₀ : V.variety.over ⟶ (standardBorelPair s).quotient := Over.homMk V.bundle.hom rfl
  let q : V.variety.over ⟶ B.over := q₀ ≫ e
  have hGq : G ≫ q₀ = Over.homMk V'.bundle.hom rfl := Over.OverMorphism.ext hb
  have he1 : e ≫ eqToHom hB = 𝟙 _ := by simp [e]
  have hqp : IsProper q.left := by
    have h1 : q.left ≫ B.over.hom = V.variety.over.hom := q.w
    have : IsProper V.variety.over.hom := by
      have : AlgebraicGeometry.IsProjective V.variety.over.hom := V.isProjective
      infer_instance
    have : IsProper B.over.hom := by
      have : AlgebraicGeometry.IsProjective B.over.hom := B.projective
      infer_instance
    have : IsProper (q.left ≫ B.over.hom) := by rw [h1]; infer_instance
    exact IsProper.of_comp q.left B.over.hom
  obtain ⟨L, hL⟩ : ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf B.scheme, IsAmple B.scheme L := by
    let _ : B.scheme.Over S₀ := ⟨B.structureMap⟩
    have hGP : IsGrothendieckProjective (B.scheme ↘ S₀) :=
      smoothProjectiveComplexVariety_isGrothendieckProjective B
    exact projectiveHasAmpleInvertibleSheaf ℂ B.scheme
  let ω : AmpleRealDivisorClass B.scheme :=
    ⟨1, one_pos, fun _ => L, fun _ => hL, fun _ => 1, fun _ => one_pos⟩
  let u : 𝟙_ (Over S₀) ⟶ B.over := (w ≫ (standardBorelPair s).torsorObject.π) ≫ e
  have hu : u.left ≫ B.structureMap = 𝟙 S₀ := u.w
  have hup : IsProper u.left := by
    have : IsProper B.structureMap := by
      have : AlgebraicGeometry.IsProjective B.structureMap := B.projective
      infer_instance
    have hid : IsProper (𝟙 S₀) := inferInstance
    have : IsProper (u.left ≫ B.structureMap) := (congrArg (fun m : S₀ ⟶ S₀ => IsProper m) hu).mpr hid
    exact IsProper.of_comp u.left B.structureMap
  refine numericalInclusionPushforward_unique_of_family (F := F) (E := E) (V' := V'.variety) (V := V.variety)
    (B := B) q L hL ω G (V'.fibre w) j (V.fibre w) (hG w) hinj ?_ ?_ u.left hu ?_ d δ h
  · intro x y hxy
    exact hι ((DFunLike.congr_fun he x).symm.trans (hxy.trans (DFunLike.congr_fun he y)))
  · intro x hx
    have hGq' : (G ≫ q).left = V'.bundle.hom ≫ e.left := by
      have h1 : G ≫ q = (Over.homMk V'.bundle.hom rfl : V'.variety.over ⟶ (standardBorelPair s).quotient) ≫ e :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) hGq)
      rw [h1]
      rfl
    have hx' : IsClosed ({V'.bundle.hom x} : Set (standardBorelPair s).quotient.left) := by
      have hi : IsIso e.left := inferInstance
      have h2 : ({V'.bundle.hom x} : Set (standardBorelPair s).quotient.left) =
          e.left ⁻¹' {(G ≫ q).left x} := by
        ext y
        rw [hGq']
        simp only [Set.mem_singleton_iff, Set.mem_preimage, Scheme.Hom.comp_apply]
        exact ⟨fun h => congrArg _ h, fun h => e.left.injective h⟩
      rw [h2]
      exact hx.preimage e.left.continuous
    obtain ⟨w', hw'⟩ := V'.exists_mem_fibre x hx'
    obtain ⟨-, hcl', he'⟩ := hι' w'
    obtain ⟨-, hcl'', he''⟩ := hι' w
    exact ⟨V'.fibre w', hcl', hw', he'.trans he''.symm⟩
  · have h1 := (hι' w).1.w
    have h2 : (G ≫ q).left = V'.bundle.hom ≫ e.left := by
      have h1 : G ≫ q = (Over.homMk V'.bundle.hom rfl : V'.variety.over ⟶ (standardBorelPair s).quotient) ≫ e :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) hGq)
      rw [h1]
      rfl
    rw [h2]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.left) h1).trans (Category.assoc _ _ _))

end StandardBorelStage

end HodgeAtoms
