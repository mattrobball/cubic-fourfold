module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.finite_type_class_constancy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_locus_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_eq_marked_map_fibre_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.smooth_curve_family_class_locally_constant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.smooth_integral_complex_points_connected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_surj
public import HodgeAtoms.Nodes.def.stack_layer.marked_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».chow.flat_pullback.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  _root_.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped TensorProduct DirectSum

set_option linter.style.haveILetI false

namespace HodgeAtoms.Stack

/-- For a smooth integral complex curve base, the integral fiber class of a marked map to an
arbitrary target is locally constant, hence constant on the connected space of complex points. -/
theorem smoothCurveFamily_class_constancy_anyTarget
    (Y B : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral B.left] [QuasiCompact B.hom]
    [SmoothOfRelativeDimension 1 B.hom]
    (n : ℕ) (ξ : MarkedMapObject Y.hom B.hom n) :
    IsLocallyConstant (HodgeAtoms.complexFiberClass Y B n ξ) ∧
      ∀ b b' : ComplexPoint B,
        HodgeAtoms.complexFiberClass Y B n ξ b = HodgeAtoms.complexFiberClass Y B n ξ b' := by
  haveI : Smooth B.hom := SmoothOfRelativeDimension.smooth 1 B.hom
  haveI : LocallyOfFiniteType B.hom := inferInstance
  have hLocal : IsLocallyConstant (HodgeAtoms.complexFiberClass Y B n ξ) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro b
    exact HodgeAtoms.smoothCurveFamily_class_locally_constant Y B n ξ b
  have hconn : ConnectedSpace (ComplexPoint B) :=
    (HodgeAtoms.smoothIntegralComplexPointsConnected B).2
  exact ⟨hLocal, fun b b' => hLocal.apply_eq_of_preconnectedSpace b b'⟩

/-- The integral fiber class of a marked map with arbitrary target is constant on each connected
component of the base. -/
theorem complexFiberClass_eq_of_connectedComponent
    (Y T : Over (Spec (CommRingCat.of ℂ)))
    [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
    (n : ℕ) (ξ : MarkedMapObject Y.hom T.hom n)
    (t t' : ComplexPoint T)
    (hcomp : connectedComponent t.underlying = connectedComponent t'.underlying) :
    HodgeAtoms.complexFiberClass Y T n ξ t =
      HodgeAtoms.complexFiberClass Y T n ξ t' := by
  haveI : IsLocallyNoetherian T.left :=
    LocallyOfFiniteType.isLocallyNoetherian T.hom
  have hunder : ∀ (A : Over (Spec (CommRingCat.of ℂ))) (z : ComplexPoint A),
      z.underlying = z.left (⊥ : PrimeSpectrum ℂ) := by
    intro A z
    have hclosed : IsLocalRing.closedPoint ℂ = (⊥ : PrimeSpectrum ℂ) :=
      Subsingleton.elim _ _
    change z.left (IsLocalRing.closedPoint ℂ) = z.left (⊥ : PrimeSpectrum ℂ)
    rw [hclosed]
  have hstep : ∀ (B : Over (Spec (CommRingCat.of ℂ)))
      [LocallyOfFiniteType B.hom] [QuasiCompact B.hom] [AlgebraicGeometry.IsIntegral B.left]
      [SmoothOfRelativeDimension 1 B.hom] (h : B ⟶ T)
      (a b : ComplexPoint B),
      HodgeAtoms.complexFiberClass Y T n ξ (a ≫ h) =
        HodgeAtoms.complexFiberClass Y T n ξ (b ≫ h) := by
    intro B _ _ _ _ h a b
    have hpull_a := HodgeAtoms.complexFiberClass_pullback Y T B n h ξ a
    have hpull_b := HodgeAtoms.complexFiberClass_pullback Y T B n h ξ b
    have hsmooth :=
      (smoothCurveFamily_class_constancy_anyTarget Y B n
        ((markedMapPull Y.hom n h).obj ξ)).2 a b
    rw [← hpull_a, hsmooth, hpull_b]
  have hpoint_ext {A : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType A.hom]
      (u v : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ A)
      (huv : u.left (⊥ : PrimeSpectrum ℂ) = v.left (⊥ : PrimeSpectrum ℂ)) : u = v := by
    apply Over.OverMorphism.ext
    exact AlgebraicGeometry.ext_of_apply_closedPoint_eq A.hom
      (by exact u.w) (by exact v.w) (by
        have hcp : IsLocalRing.closedPoint ℂ = (⊥ : PrimeSpectrum ℂ) :=
          Subsingleton.elim _ _
        simpa only [hcp] using huv)
  have hchain : ∀ {p q : T.left}, HodgeAtoms.ConnectedCurveChain.CurveChain T p q →
      ∀ (x : ComplexPoint T), x.underlying = p →
        ∃ (z : ComplexPoint T), z.underlying = q ∧
          HodgeAtoms.complexFiberClass Y T n ξ x =
            HodgeAtoms.complexFiberClass Y T n ξ z := by
    intro p q hc
    induction hc with
    | curve B locallyFiniteType quasiCompact integral smooth map first last =>
        intro x hx
        haveI : LocallyOfFiniteType B.hom := locallyFiniteType
        haveI : QuasiCompact B.hom := quasiCompact
        haveI : AlgebraicGeometry.IsIntegral B.left := integral
        haveI : SmoothOfRelativeDimension 1 B.hom := smooth
        have hcomp_first : Point.underlying (first ≫ map) =
            map.left (first.left (⊥ : PrimeSpectrum ℂ)) := by
          rw [show Point.underlying (first ≫ map) = map.left (Point.underlying first) from
            Point.underlying_map map first, hunder B first]
        have hcomp_last : Point.underlying (last ≫ map) =
            map.left (last.left (⊥ : PrimeSpectrum ℂ)) := by
          rw [show Point.underlying (last ≫ map) = map.left (Point.underlying last) from
            Point.underlying_map map last, hunder B last]
        have hleft : x.left (⊥ : PrimeSpectrum ℂ) =
            (first ≫ map).left (⊥ : PrimeSpectrum ℂ) := by
          rw [← hunder T x, ← hunder T (first ≫ map)]
          exact hx.trans hcomp_first.symm
        have hxe : x = first ≫ map := hpoint_ext x (first ≫ map) hleft
        refine ⟨last ≫ map, hcomp_last, ?_⟩
        rw [hxe]
        exact hstep B map first last
    | trans _ _ ih1 ih2 =>
        intro x hx
        obtain ⟨z, hz, h1⟩ := ih1 x hx
        obtain ⟨w, hw, h2⟩ := ih2 z hz
        exact ⟨w, hw, h1.trans h2⟩
  have hconn : connectedComponent (t.left (⊥ : PrimeSpectrum ℂ)) =
      connectedComponent (t'.left (⊥ : PrimeSpectrum ℂ)) := by
    rw [← hunder T t, ← hunder T t']
    exact hcomp
  have hc := HodgeAtoms.ConnectedCurveChain.curveChain_of_connectedComponent T t t' hconn
  obtain ⟨z, hz, hze⟩ := hchain hc t (hunder T t)
  have hz_eq : z = t' := hpoint_ext z t' ((hunder T z).symm.trans hz)
  rw [hz_eq] at hze
  exact hze

/-- The fibre point pairing is independent of the chosen `ℂ`-point of the base. -/
theorem nodalCurve_fibre_point_constancy
    (Y W : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral W.left] [IsLocallyNoetherian W.left] [IsProjective W.hom]
    (n : ℕ)
    (T : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
    [SmoothOfRelativeDimension d T.hom]
    [LocallyOfFiniteType (T.left ↘ Spec (.of ℂ))]
    (eta : (markedMapSlicePseudofunctor Y.hom n).obj ⟨op T⟩)
    (φ : Over.mk (eta.of.obj.curve.toBase ≫ T.hom) ⟶ W)
    (t t' : Spec (.of ℂ) ⟶ T.left) (ht : t ≫ T.hom = 𝟙 _)
    (ht' : t' ≫ T.hom = 𝟙 _) :
    let TW : TopCat.{0} := TopCat.of (ComplexPoint W)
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
    letI : IsClosedImmersion t := isClosedImmersion_of_comp_eq_id T.hom t ht
    letI : IsClosedImmersion t' := isClosedImmersion_of_comp_eq_id T.hom t' ht'
    let tPt : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left ((0 : ℕ) : ℤ)) :=
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle t ((0 : ℕ) : ℤ))
    let tPt' : TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup T.left ((0 : ℕ) : ℤ)) :=
      (1 : ℚ) ⊗ₜ[ℤ] TauCeti.AlgebraicGeometry.Chow.cycleClass
        (HodgeAtoms.Chow.closedSubschemeCycle t' ((0 : ℕ) : ℤ))
    ∀ D : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2,
      mixedKroneckerPairing ℂ TW 2 D
          (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
            (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
              (LinearMap.lTensor ℚ
                (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tPt))) =
        mixedKroneckerPairing ℂ TW 2 D
          (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
            (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
              (LinearMap.lTensor ℚ
                (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tPt'))) := by
  intro TW C π tPt tPt' D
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
  letI : IsClosedImmersion t := isClosedImmersion_of_comp_eq_id T.hom t ht
  letI : IsClosedImmersion t' := isClosedImmersion_of_comp_eq_id T.hom t' ht'
  haveI : IrreducibleSpace T.left :=
    ((isIntegral_iff_irreducibleSpace_and_isReduced T.left).mp inferInstance).1
  haveI : ConnectedSpace T.left := inferInstance
  haveI : PreconnectedSpace T.left := inferInstance
  have hconn_any : ∀ x y : T.left, connectedComponent x = connectedComponent y := by
    intro x y
    rw [PreconnectedSpace.connectedComponent_eq_univ,
      PreconnectedSpace.connectedComponent_eq_univ]
  -- Retarget the marked map from `Y` to `W` using `φ`.
  let eta' : MarkedMapObject W.hom T.hom n :=
    ⟨⟨{ curve := eta.of.obj.curve,
         map := pullback.lift φ.left eta.of.obj.curve.toBase (Over.w φ),
         w := pullback.lift_snd φ.left eta.of.obj.curve.toBase (Over.w φ) },
       eta.of.property⟩⟩
  have hφ₁ : φ ≫ (𝟙 W) = Over.homMk
      (eta'.of.obj.map ≫ pullback.fst W.hom T.hom) (by
        change (eta'.of.obj.map ≫ pullback.fst W.hom T.hom) ≫ W.hom =
          eta'.of.obj.curve.toBase ≫ T.hom
        rw [Category.assoc, pullback.condition, ← Category.assoc, eta'.of.obj.w]) := by
    apply Over.OverMorphism.ext
    simp only [Category.comp_id, Over.homMk_left]
    dsimp only [eta']
    exact (pullback.lift_fst φ.left eta.of.obj.curve.toBase (Over.w φ)).symm
  let s : ComplexPoint T := Over.homMk t ht
  let s' : ComplexPoint T := Over.homMk t' ht'
  let β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W) :=
    HodgeAtoms.complexFiberClass W T n eta' s
  let βℂ : Homology ℂ TW 2 :=
    HodgeAtoms.integralToComplexHomology (ComplexPoint W) 2
      (HodgeAtoms.IntegralKronecker.homologyComparison TW 2 β)
  have hdeg_t : t (IsLocalRing.closedPoint ℂ) ∈
      markedMapDegreeLocus W.left W.hom n T
        (inferInstance : LocallyOfFiniteType T.hom) eta' β := by
    change ∃ Z : Set T.left, (∃ t₀ : T.left, Z = connectedComponent t₀) ∧
      t (IsLocalRing.closedPoint ℂ) ∈ Z ∧
      ∀ (s1 : ComplexPoint T), s1.underlying ∈ Z →
        markedMapFibreDegree W.left W.hom n
          (((markedMapSlicePseudofunctor W.hom n).map s1.op.toLoc).toFunctor.obj eta') = β
    refine ⟨connectedComponent (t (IsLocalRing.closedPoint ℂ)), ⟨_, rfl⟩,
      mem_connectedComponent, ?_⟩
    intro s1 _
    have hcls := complexFiberClass_eq_of_connectedComponent (Y := W) (T := T)
      n eta' s1 s (hconn_any s1.underlying s.underlying)
    have hmd := HodgeAtoms.complexFiberClass_eq_markedMapFibreDegree
      W.left W.hom T n eta' s1
    exact hmd.symm.trans hcls
  have hdeg_t' : t' (IsLocalRing.closedPoint ℂ) ∈
      markedMapDegreeLocus W.left W.hom n T
        (inferInstance : LocallyOfFiniteType T.hom) eta' β := by
    change ∃ Z : Set T.left, (∃ t₀ : T.left, Z = connectedComponent t₀) ∧
      t' (IsLocalRing.closedPoint ℂ) ∈ Z ∧
      ∀ (s1 : ComplexPoint T), s1.underlying ∈ Z →
        markedMapFibreDegree W.left W.hom n
          (((markedMapSlicePseudofunctor W.hom n).map s1.op.toLoc).toFunctor.obj eta') = β
    refine ⟨connectedComponent (t' (IsLocalRing.closedPoint ℂ)), ⟨_, rfl⟩,
      mem_connectedComponent, ?_⟩
    intro s1 _
    have hcls := complexFiberClass_eq_of_connectedComponent (Y := W) (T := T)
      n eta' s1 s (hconn_any s1.underlying s.underlying)
    have hmd := HodgeAtoms.complexFiberClass_eq_markedMapFibreDegree
      W.left W.hom T n eta' s1
    exact hmd.symm.trans hcls
  have hpull_id : ∀ (D : TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) 2),
      ordinaryCohomologyPullback ℂ (complexAnalytification.map (𝟙 W)).hom
        (DirectSum.lof ℂ ℕ
          (fun r => ↥(TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) r)) 2 D) 2 = D := by
    intro D
    have hmap : complexAnalytification.map (𝟙 W) = 𝟙 TW :=
      complexAnalytification.map_id W
    rw [hmap]
    have h1 := HodgeAtoms.Stack.ordinaryCohomologyPullback_apply ℂ (𝟙 TW)
      (DirectSum.lof ℂ ℕ
        (fun r => ↥(TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) r)) 2 D) 2
    have h2 : TopCat.singularCohomologyMap (𝟙 TW) 2
        ((DirectSum.lof ℂ ℕ
          (fun r => ↥(TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
            (ModuleCat.of ℂ ℂ) r)) 2 D) 2) = D := by
      rw [DirectSum.lof_apply]
      exact HodgeAtoms.singularCohomologyMap_id_apply 2 D
    exact h1.trans h2
  have hpair_t : mixedKroneckerPairing ℂ TW 2 D
      (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
        (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
          (LinearMap.lTensor ℚ
            (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tPt))) =
      (TW.singularKronecker (R := ModuleCat.of ℂ ℂ)
        (M := ModuleCat.of ℂ ℂ) ℂ 2 D).hom βℂ := by
    have h := HodgeAtoms.Stack.nodalCurveFamily_fiberPointDegree
      (Y := W) (W := W) (𝟙 W) n β T eta' φ hφ₁ t ht hdeg_t D
    have h' : mixedKroneckerPairing ℂ TW 2
        (ordinaryCohomologyPullback ℂ (complexAnalytification.map (𝟙 W)).hom
          (DirectSum.lof ℂ ℕ
            (fun r => ↥(TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) r)) 2 D) 2)
        (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
          (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
            (LinearMap.lTensor ℚ
              (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tPt))) =
        (TW.singularKronecker (R := ModuleCat.of ℂ ℂ)
          (M := ModuleCat.of ℂ ℂ) ℂ 2 D).hom βℂ := h
    rw [hpull_id D] at h'
    exact h'
  have hpair_t' : mixedKroneckerPairing ℂ TW 2 D
      (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
        (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
          (LinearMap.lTensor ℚ
            (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tPt'))) =
      (TW.singularKronecker (R := ModuleCat.of ℂ ℂ)
        (M := ModuleCat.of ℂ ℂ) ℂ 2 D).hom βℂ := by
    have h := HodgeAtoms.Stack.nodalCurveFamily_fiberPointDegree
      (Y := W) (W := W) (𝟙 W) n β T eta' φ hφ₁ t' ht' hdeg_t' D
    have h' : mixedKroneckerPairing ℂ TW 2
        (ordinaryCohomologyPullback ℂ (complexAnalytification.map (𝟙 W)).hom
          (DirectSum.lof ℂ ℕ
            (fun r => ↥(TW.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) r)) 2 D) 2)
        (projectiveCycleClass W ((0 + 1 : ℕ) : ℤ)
          (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ φ.left).toIntLinearMap
            (LinearMap.lTensor ℚ
              (HodgeAtoms.Chow.ChowGroup.flatPullback ℂ π.left 1).toIntLinearMap tPt'))) =
        (TW.singularKronecker (R := ModuleCat.of ℂ ℂ)
          (M := ModuleCat.of ℂ ℂ) ℂ 2 D).hom βℂ := h
    rw [hpull_id D] at h'
    exact h'
  exact hpair_t.trans hpair_t'.symm

end HodgeAtoms.Stack
