module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_criterion.degree_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.hodge_type_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_model_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_degree_on_stable_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.nef_degree_raising
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.unipotent_characteristic_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.stable_map_restrict_complex_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.effective_line_class
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.LinearAlgebra.Charpoly.Degree
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.fixed_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
import Mathlib.Algebra.Group.Pointwise.Set.Small
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.Submodule.Order
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Order.CompletePartialOrder
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Artinian.Instances
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Finiteness.Lattice
import Mathlib.RingTheory.GradedAlgebra.Noetherian
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.SimpleModule.Isotypic
import Mathlib.Topology.Order.Separable
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.FiberBundle.Proper
import TauCeti.Topology.FiberBundle.Separation

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory Opposite
open scoped DirectSum TensorProduct Manifold ContDiff Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

private theorem tripleRootProperty_of_v_eq_bot
    (X : SmoothProjectiveComplexVariety)
    (hV : (hodgeClassSpaces X).val.2 = ⊥) :
    TripleRootProperty X := by
  intro A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
  let _ : FiniteDimensional ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n) :=
    Module.Finite.of_basis e
  let R := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
    (↥(effectiveNumericalCurveClasses X.structureMap))
    (energyOnEffectiveNumericalClasses X.structureMap A)
  let V := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint X.over)) n
  have hVtrans : (transportedHodgeSpaces X).2 = ⊥ := by
    change (hodgeClassSpaces X).val.2.map (complexPointULiftToBetti X.over).toLinearMap = ⊥
    rw [hV, Submodule.map_bot]
  have _ : Subsingleton (transportedHodgeSpaces X).2 := by
    rw [hVtrans]
    infer_instance
  have _ : Subsingleton (R ⊗[ℂ] (transportedHodgeSpaces X).2) := by
    refine ⟨fun x y => ?_⟩
    have hx0 : ∀ z : R ⊗[ℂ] (transportedHodgeSpaces X).2, z = 0 := fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul r v => rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [hx0 x, hx0 y]
  have hdeg0 :
      (baseChangeCharpoly (K := ℂ) (R := R) (V := V)
        (transportedHodgeSpaces X).2
        (scalarFirstEulerOperator X A hA s m hms φ deg hφ hunit hdeg2 hdeg L e)
        (scalarFirstEulerOperator_invariant X A hA s m hms φ deg hφ hunit hdeg2 hdeg L e).2).natDegree = 0 := by
    unfold baseChangeCharpoly
    rw [LinearMap.charpoly_eq_one_of_subsingleton, Polynomial.natDegree_one]
  change (baseChangeCharpoly _ _ _ ∣ (baseChangeCharpoly _ _ _) ^
      (baseChangeCharpoly _ _ _).natDegree) ∧
    (baseChangeCharpoly _ _ _ ∣ (Polynomial.derivative (baseChangeCharpoly _ _ _)) ^
      (baseChangeCharpoly _ _ _).natDegree) ∧
    (baseChangeCharpoly _ _ _ ∣ (Polynomial.derivative (Polynomial.derivative
      (baseChangeCharpoly _ _ _))) ^ (baseChangeCharpoly _ _ _).natDegree)
  rw [hdeg0]
  exact HodgeAtoms.triple_root_criterion_degree_zero _ _
    (baseChangeCharpoly_monic _ _ _) (baseChangeCharpoly_monic _ _ _) hdeg0

private theorem hodgeComponentULift_eq_bot_of_dim_lt
    (X : SmoothProjectiveComplexVariety) (p q : ℕ)
    (hpq : TopologicalSpace.dim X.scheme < p ∨ TopologicalSpace.dim X.scheme < q) :
    let d := TopologicalSpace.dim X.scheme
    letI : SmoothOfRelativeDimension d X.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) X.structureMap)
    letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ X.analyticPoint)
    hodgeComponentULift (E := Fin d → ℂ) X.analyticPoint p q = ⊥ := by
  let d := TopologicalSpace.dim X.scheme
  let _ : SmoothOfRelativeDimension d X.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) X.structureMap)
  let _ : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X.analyticPoint :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ X.analyticPoint)
  obtain ⟨Φ, hΦ⟩ := HodgeAtoms.hodgeComponent_hodgePiece_comparison X.over d
  have hpiece : AlgebraicGeometry.ComplexPoint.hodgePiece X.over (p : ℤ) (q : ℤ)
      ((p + q : ℕ) : ℤ) = ⊥ := by
    apply HodgeAtoms.hodgeTypeRange
    rcases hpq with hp | hq
    · left; exact_mod_cast hp
    · right; exact_mod_cast hq
  have hDR : (HodgeAtoms.deRhamClass (E := Fin d → ℂ) X.analyticPoint).2 p q = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have hΦz : Φ (p + q) z ∈ AlgebraicGeometry.ComplexPoint.hodgePiece X.over (p : ℤ) (q : ℤ)
        ((p + q : ℕ) : ℤ) := by
      rw [← hΦ p q]
      exact Submodule.mem_map_of_mem hz
    rw [hpiece, Submodule.mem_bot] at hΦz
    rw [Submodule.mem_bot]
    exact (Φ (p + q)).injective (hΦz.trans (map_zero _).symm)
  let lift :=
    (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (p + q)).mapIso
      (singularCochainULiftIso ℂ (TopCat.of X.analyticPoint)).1).inv.hom)
  exact (congrArg (Submodule.map lift) hDR).trans (Submodule.map_bot lift)

private theorem tripleRootProperty_of_dim_le_one
    (X : SmoothProjectiveComplexVariety)
    (hX : TopologicalSpace.dim X.scheme ≤ 1) :
    TripleRootProperty X := by
  apply tripleRootProperty_of_v_eq_bot X
  rw [(hodgeClassSpaces X).property.2.2.2.2.2]
  rw [eq_bot_iff]
  refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
  let d := TopologicalSpace.dim X.scheme
  let _ : SmoothOfRelativeDimension d X.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) X.structureMap)
  let _ : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X.analyticPoint :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ X.analyticPoint)
  have hcomp := hodgeComponentULift_eq_bot_of_dim_lt X p q (Or.inl (by omega))
  dsimp only at hcomp
  let T := TopCat.of X.analyticPoint
  let HC : ℕ → Type := fun n =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)
  have hmap : Submodule.map (DirectSum.lof ℂ ℕ HC (p + q))
      (hodgeComponentULift (E := Fin d → ℂ) X.analyticPoint p q) = ⊥ :=
    (congrArg (Submodule.map (DirectSum.lof ℂ ℕ HC (p + q))) hcomp).trans (Submodule.map_bot _)
  exact le_of_eq hmap

private theorem nontrivial_unitHom_of_top_section_ne_zero
    {X : Scheme} (F : SheafOfModules X.ringCatSheaf)
    (sec : F.val.obj (Opposite.op (⊤ : X.Opens))) (hsec : sec ≠ 0) :
    Nontrivial ((SheafOfModules.unit X.ringCatSheaf) ⟶ F) := by
  let t : F.sections :=
    { val := fun U =>
        F.val.map (Opposite.op (homOfLE (le_top : Opposite.unop U ≤ ⊤))) sec
      property := fun {U V} f => by
        have hhom : (Opposite.op (homOfLE (le_top : Opposite.unop U ≤ ⊤))) ≫ f =
            Opposite.op (homOfLE (le_top : Opposite.unop V ≤ ⊤)) := Subsingleton.elim _ _
        have hmc := F.val.map_comp (Opposite.op (homOfLE (le_top : Opposite.unop U ≤ ⊤))) f
        rw [hhom] at hmc
        exact (congrArg (fun g => g.hom sec) hmc).symm }
  let t0 : F.sections :=
    { val := fun _ => 0
      property := fun {U V} f => by
        change (F.val.map f).hom 0 = 0
        exact map_zero _ }
  have htne : t ≠ t0 := by
    intro ht0
    have htop := congrArg (fun s : F.sections => s.val (Opposite.op (⊤ : X.Opens))) ht0
    have hid : (Opposite.op (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤))) =
        𝟙 (Opposite.op (⊤ : X.Opens)) := rfl
    have hmapid : (F.val.map (𝟙 (Opposite.op (⊤ : X.Opens)))).hom sec = sec := by
      have h1 := F.val.map_id (Opposite.op (⊤ : X.Opens))
      exact congrArg (fun g => g.hom sec) h1
    dsimp only [t, t0] at htop
    rw [hid, hmapid] at htop
    exact hsec htop
  exact ⟨⟨F.unitHomEquiv.symm t, F.unitHomEquiv.symm t0,
    fun heq => htne (F.unitHomEquiv.symm.injective heq)⟩⟩

private theorem surface_deRham_h20_ne_bot
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    (hV : (hodgeClassSpaces S).val.2 ≠ ⊥) :
    haveI : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ (ComplexPoint S.over) :=
      IsManifold.restrictScalars_of_ne_zero (m := ω) ∞ (by decide)
        (AlgebraicGeometry.ComplexPoint.isManifold_omega S.over 2)
    (HodgeAtoms.deRhamClass (E := Fin 2 → ℂ) (Y := ComplexPoint S.over)).2 2 0 ≠ ⊥ := by
  have hdimS : TopologicalSpace.dim S.scheme = 2 :=
    AlgebraicGeometry.SmoothOfRelativeDimension.dim_eq (f := S.structureMap) 2
  let dS := TopologicalSpace.dim S.scheme
  let _ : SmoothOfRelativeDimension dS S.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim S.scheme) S.structureMap)
  let _ : IsManifold 𝓘(ℝ, Fin dS → ℂ) ∞ S.analyticPoint :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin dS → ℂ) ∞ S.analyticPoint)
  let T := TopCat.of S.analyticPoint
  let HC : ℕ → Type := fun n =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)
  have hComp20Ne : hodgeComponentULift (E := Fin dS → ℂ) S.analyticPoint 2 0 ≠ ⊥ := by
    intro hbot20
    apply hV
    rw [(hodgeClassSpaces S).property.2.2.2.2.2]
    rw [eq_bot_iff]
    refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
    by_cases hq0 : q = 0
    · subst hq0
      have hp2 : p = 2 := hpq
      subst hp2
      exact le_of_eq ((congrArg (Submodule.map (DirectSum.lof ℂ ℕ HC (2 + 0))) hbot20).trans
        (Submodule.map_bot _))
    · have hcomp := hodgeComponentULift_eq_bot_of_dim_lt S p q (Or.inl (by omega))
      dsimp only at hcomp
      exact le_of_eq ((congrArg (Submodule.map (DirectSum.lof ℂ ℕ HC (p + q))) hcomp).trans
        (Submodule.map_bot _))
  have hDRdNe : (HodgeAtoms.deRhamClass (E := Fin dS → ℂ) S.analyticPoint).2 2 0 ≠ ⊥ := by
    intro hbot
    apply hComp20Ne
    let lift :=
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (2 + 0)).mapIso
        (singularCochainULiftIso ℂ T).1).inv.hom)
    exact (congrArg (Submodule.map lift) hbot).trans (Submodule.map_bot lift)
  have hPiece20Ne : AlgebraicGeometry.ComplexPoint.hodgePiece S.over 2 0 2 ≠ ⊥ := by
    obtain ⟨Φd, hΦd⟩ := HodgeAtoms.hodgeComponent_hodgePiece_comparison S.over dS
    have h2 : ((HodgeAtoms.deRhamClass (E := Fin dS → ℂ) (ComplexPoint S.over)).2 2 0).map
        (Φd 2).toLinearMap = AlgebraicGeometry.ComplexPoint.hodgePiece S.over 2 0 2 := by
      simpa using hΦd 2 0
    intro hbot
    apply hDRdNe
    rw [eq_bot_iff]
    intro z hz
    have hΦz : Φd 2 z ∈ AlgebraicGeometry.ComplexPoint.hodgePiece S.over 2 0 2 := by
      rw [← h2]
      exact Submodule.mem_map_of_mem hz
    rw [hbot, Submodule.mem_bot] at hΦz
    rw [Submodule.mem_bot]
    exact (Φd 2).injective (hΦz.trans (map_zero _).symm)
  let _ : IsManifold 𝓘(ℝ, Fin 2 → ℂ) ∞ (ComplexPoint S.over) :=
    IsManifold.restrictScalars_of_ne_zero (m := ω) ∞ (by decide)
      (AlgebraicGeometry.ComplexPoint.isManifold_omega S.over 2)
  obtain ⟨Φ2, hΦ2⟩ := HodgeAtoms.hodgeComponent_hodgePiece_comparison S.over 2
  have h2 : ((HodgeAtoms.deRhamClass (E := Fin 2 → ℂ) (ComplexPoint S.over)).2 2 0).map
      (Φ2 2).toLinearMap = AlgebraicGeometry.ComplexPoint.hodgePiece S.over 2 0 2 := by
    simpa using hΦ2 2 0
  intro hbot
  apply hPiece20Ne
  rw [← h2, hbot, Submodule.map_bot]

private theorem minimalSurface_canonicalClassNef
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    (hV : (hodgeClassSpaces S).val.2 ≠ ⊥)
    (hNo : ∀ (C : Scheme) [AlgebraicGeometry.IsIntegral C] (f : C ⟶ Spec ↧ℂ)
        (j : C ⟶ S.scheme) [IsClosedImmersion j]
        (hOver : j ≫ S.structureMap = f) (hC : topologicalKrullDim C = 1),
        ¬ HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.IsMinusOneCurve
          ℂ S.scheme S.structureMap C f j hOver hC) :
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.canonicalClassNef S := by
  obtain ⟨sec, hsec⟩ := HodgeAtoms.canonicalSection S (by convert surface_deRham_h20_ne_bot S hV)
  have hNontriv : Nontrivial ((SheafOfModules.unit S.scheme.ringCatSheaf) ⟶
      HodgeAtoms.canonicalSheaf S.over 2) :=
    nontrivial_unitHom_of_top_section_ne_zero (HodgeAtoms.canonicalSheaf S.over 2) sec hsec
  exact HodgeAtoms.minimalCanonicalNef S hNontriv hNo

private theorem minimalSurface_stableMap_c1_nonpos
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    (hKnef : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.canonicalClassNef S)
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint S.over))
    (U : Over (Spec (.of ℂ))) [LocallyOfFiniteType U.hom] (x : ComplexPoint U)
    (hF : Nonempty (Stack.GenusZeroStableMap S.over n β U)) :
    (HodgeAtoms.tangentFirstChernClass S.over 2).2.2 β ≤ 0 := by
  obtain ⟨F⟩ := hF
  let _ : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  obtain ⟨F0⟩ := HodgeAtoms.stableMapRestrictComplexPoint S n β U x F
  let z : oneCycleGroup S.scheme := markedMapPointImageCycle S.structureMap F0.toStableMap.obj
  have _ : CompactSpace S.scheme :=
    QuasiCompact.compactSpace_of_compactSpace S.structureMap
  have hzNonneg : ∀ y : S.scheme, 0 ≤ z.1 y := by
    intro y
    let π := F0.toStableMap.obj.of.obj.curve.toBase
    have _ : TauCeti.AlgebraicGeometry.PrestableFamily π :=
      F0.toStableMap.obj.of.obj.curve.prestableFamily
    have _ : IsLocallyNoetherian (Opposite.unop (LocallyDiscrete.mk (Opposite.op (Over.mk (𝟙 (Spec (.of ℂ)))))).as).left :=
      inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
    have _ : CompactSpace (Opposite.unop (LocallyDiscrete.mk (Opposite.op (Over.mk (𝟙 (Spec (.of ℂ)))))).as).left :=
      inferInstanceAs (CompactSpace (Spec (.of ℂ)))
    have _ : AlgebraicGeometry.IsNoetherian F0.toStableMap.obj.of.obj.curve.total :=
      { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian π
        toCompactSpace := QuasiCompact.compactSpace_of_compactSpace π }
    dsimp only [z, markedMapPointImageCycle]
    rw [imageCycle_apply]
    apply finsum_nonneg
    intro w
    apply finsum_nonneg
    intro _
    exact Nat.cast_nonneg _
  have hzEff : QuotientAddGroup.mk z ∈ effectiveNumericalCurveClasses S.structureMap := by
    let c := curveEquivalence S.scheme z
    have hsingle_apply : ∀ (i : {x : S.scheme // Order.height x = 1}) (a : ℤ) (y : S.scheme),
        ((curveEquivalence S.scheme).symm (Finsupp.single i a)).1 y =
          if y = i.1 then a else 0 := by
      intro i a y
      unfold curveEquivalence
      change ((Finsupp.lsum ℤ _ (Finsupp.single i a) : oneCycleGroup S.scheme).1 y) = _
      rw [Finsupp.lsum_single]
      simp [Function.locallyFinsuppWithin.single_apply]
    have hceval : ∀ y : {x : S.scheme // Order.height x = 1}, c y = z.1 y.1 := by
      intro y
      have hzEq : (curveEquivalence S.scheme).symm c = z :=
        (curveEquivalence S.scheme).symm_apply_apply z
      have hval := congrArg (fun w : oneCycleGroup S.scheme => w.1 y.1) hzEq
      rw [← hval]
      have hsum : c = ∑ i ∈ c.support, Finsupp.single i (c i) := (Finsupp.sum_single c).symm
      conv_rhs => rw [hsum]
      rw [map_sum]
      have hev : ∀ (s : Finset {x : S.scheme // Order.height x = 1})
          (g : {x : S.scheme // Order.height x = 1} → oneCycleGroup S.scheme),
          (∑ i ∈ s, g i).1 y.1 = ∑ i ∈ s, (g i).1 y.1 := by
        intro s g
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons a s ha _ => simp
      rw [hev]
      rw [Finset.sum_eq_single y]
      · rw [hsingle_apply y (c y) y.1]
        simp
      · intro i _ hiy
        have hne : y.1 ≠ i.1 := fun h => hiy (Subtype.ext h.symm)
        rw [hsingle_apply i (c i) y.1]
        simp [hne]
      · intro hy
        have hcy : c y = 0 := Finsupp.notMem_support_iff.mp hy
        simp [hcy]
    have hzsum : z = ∑ y ∈ c.support, (c y) •
        (curveEquivalence S.scheme).symm (Finsupp.single y (1 : ℤ)) := by
      have hc : c = ∑ y ∈ c.support, (c y) • Finsupp.single y (1 : ℤ) := by
        conv_lhs => rw [← Finsupp.sum_single c]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      calc z = (curveEquivalence S.scheme).symm c :=
            ((curveEquivalence S.scheme).symm_apply_apply z).symm
        _ = (curveEquivalence S.scheme).symm
              (∑ y ∈ c.support, (c y) • Finsupp.single y (1 : ℤ)) := congrArg _ hc
        _ = ∑ y ∈ c.support, (c y) •
              (curveEquivalence S.scheme).symm (Finsupp.single y (1 : ℤ)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun y _ => map_smul _ _ _
    rw [hzsum]
    change QuotientAddGroup.mk' _ _ ∈ _
    rw [map_sum]
    apply AddSubmonoid.sum_mem
    intro y _
    have hcy0 : 0 ≤ c y := by rw [hceval y]; exact hzNonneg y.1
    have hnat : (c y) = ((c y).toNat : ℤ) := (Int.toNat_of_nonneg hcy0).symm
    rw [hnat, map_zsmul, natCast_zsmul]
    exact AddSubmonoid.nsmul_mem _
      (HodgeAtoms.curveCycle_mem_effectiveNumericalCurveClasses S.structureMap y.1 y.2) _
  let a : effectiveNumericalCurveClasses S.structureMap := ⟨QuotientAddGroup.mk z, hzEff⟩
  have hβ : β ∈ representedStableMapHomologyClasses S.over a := ⟨n, F0, rfl⟩
  exact HodgeAtoms.canonicalDegreeOnStableMaps S hKnef a β hβ

private theorem transportedHodgeSpaces_graded
    (S : SmoothProjectiveComplexVariety) :
    let H₀ : ℕ → Type := fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n
    ((transportedHodgeSpaces S).1 =
        ⨆ n : ℕ, ((transportedHodgeSpaces S).1.comap (DirectSum.lof ℂ ℕ H₀ n)).map
          (DirectSum.lof ℂ ℕ H₀ n)) ∧
    ((transportedHodgeSpaces S).2 =
        ⨆ n : ℕ, ((transportedHodgeSpaces S).2.comap (DirectSum.lof ℂ ℕ H₀ n)).map
          (DirectSum.lof ℂ ℕ H₀ n)) := by
  intro H₀
  let V := ⨁ n : ℕ, H₀ n
  let HC : ℕ → Type := fun n =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op (TopCat.of S.analyticPoint))
  let toX_deg : ∀ r : ℕ, HC r ≃ₗ[ℂ] H₀ r := fun r =>
    (actualComplexPointSingularCohomologyULiftIso S.over ℂ r).toLinearEquiv.trans
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ)
            (TopCat.of (ComplexPoint S.over))))).toLinearEquiv
  let toX : (⨁ r : ℕ, HC r) ≃ₗ[ℂ] V := DirectSum.congrLinearEquiv toX_deg
  have htoLin : toX.toLinearMap = (complexPointULiftToBetti S.over).toLinearMap :=
    LinearMap.ext fun a => ulift_total_comparison_eq S a
  have htoX_lof : ∀ (n : ℕ) (x : HC n),
      toX (DirectSum.lof ℂ ℕ HC n x) = DirectSum.lof ℂ ℕ H₀ n (toX_deg n x) := by
    intro n x
    apply DirectSum.ext
    intro k
    change (DirectSum.congrLinearEquiv toX_deg (DirectSum.of HC n x)) k =
      (DirectSum.of H₀ n (toX_deg n x)) k
    by_cases hkn : k = n
    · subst hkn
      change toX_deg k ((DirectSum.of HC k x) k) = (DirectSum.of H₀ k (toX_deg k x)) k
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne (β := H₀) n k (toX_deg n x) hkn]
      change toX_deg k ((DirectSum.of HC n x) k) = 0
      rw [DirectSum.of_eq_of_ne (β := HC) n k x hkn, map_zero]
  have hGradedOfMap : ∀ (U0 : Submodule ℂ (⨁ r : ℕ, HC r)),
      U0 ≤ ⨆ n : ℕ, (U0.comap (DirectSum.lof ℂ ℕ HC n)).map (DirectSum.lof ℂ ℕ HC n) →
      let U := U0.map (complexPointULiftToBetti S.over).toLinearMap
      U = ⨆ n : ℕ, (U.comap (DirectSum.lof ℂ ℕ H₀ n)).map (DirectSum.lof ℂ ℕ H₀ n) := by
    intro U0 hU0 U
    apply le_antisymm _ (iSup_le fun n => Submodule.map_comap_le _ _)
    have hUeq : U = U0.map toX.toLinearMap := by
      dsimp only [U]
      rw [htoLin]
    rw [hUeq]
    refine (Submodule.map_mono hU0).trans ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun n => ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem n ⟨toX_deg n x, ?_, (htoX_lof n x).symm⟩
    exact ⟨DirectSum.lof ℂ ℕ HC n x, hx, htoX_lof n x⟩
  constructor
  · apply hGradedOfMap
    rw [(hodgeClassSpaces S).property.1]
    refine iSup_le fun p => ?_
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.mem_iSup_of_mem (2 * p) ⟨x, ?_, rfl⟩
    exact Submodule.mem_iSup_of_mem p ⟨x, hx, rfl⟩
  · apply hGradedOfMap
    rw [(hodgeClassSpaces S).property.2.2.2.2.2]
    refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.mem_iSup_of_mem (p + q) ⟨x, ?_, rfl⟩
    exact Submodule.mem_iSup_of_mem p
      (Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem hpq ⟨x, hx, rfl⟩))

private theorem gradedSubspace_baseChangeCharpoly
    {R : Type*} [CommRing R] [Algebra ℂ R]
    {H₀ : ℕ → Type*} [∀ n, AddCommGroup (H₀ n)] [∀ n, Module ℂ (H₀ n)]
    [FiniteDimensional ℂ (⨁ n : ℕ, H₀ n)]
    (K : ℕ)
    (eV : (⨁ n : ℕ, H₀ n) ≃ₗ[ℂ] (⨁ k : Fin (K + 1), H₀ k.val))
    (heV_symm_lof : ∀ (k : Fin (K + 1)) (y : H₀ k.val),
      eV.symm (DirectSum.lof ℂ (Fin (K + 1)) (fun i => H₀ i.val) k y) =
        DirectSum.lof ℂ ℕ H₀ k.val y)
    (heV_apply : ∀ (v : ⨁ n : ℕ, H₀ n) (k : Fin (K + 1)), (eV v) k = v k.val)
    (u : R) (κ : (R ⊗[ℂ] (⨁ n : ℕ, H₀ n)) →ₗ[R] (R ⊗[ℂ] (⨁ n : ℕ, H₀ n)))
    (hRaise :
      let H : Fin (K + 1) → Type _ := fun k => H₀ k.val
      let eRV : (R ⊗[ℂ] (⨁ n : ℕ, H₀ n)) ≃ₗ[R] (⨁ k : Fin (K + 1), R ⊗[ℂ] H k) :=
        (eV.baseChange ℂ R (⨁ n : ℕ, H₀ n) (⨁ k : Fin (K + 1), H k)).trans
          (TensorProduct.directSumRight ℂ R R H)
      ∀ k j : Fin (K + 1), j ≤ k → ∀ x : R ⊗[ℂ] H k,
        (eRV (κ (eRV.symm (DirectSum.lof R (Fin (K + 1)) (fun i => R ⊗[ℂ] H i) k x)))) j =
          (u • DirectSum.lof R (Fin (K + 1)) (fun i => R ⊗[ℂ] H i) k x) j)
    (U : Submodule ℂ (⨁ n : ℕ, H₀ n))
    (hUgrad : U = ⨆ n : ℕ, (U.comap (DirectSum.lof ℂ ℕ H₀ n)).map (DirectSum.lof ℂ ℕ H₀ n))
    (hκU : ∀ x ∈ U.baseChange R, κ x ∈ U.baseChange R) :
    baseChangeCharpoly (K := ℂ) (R := R) (V := ⨁ n : ℕ, H₀ n) U κ hκU =
      (Polynomial.X - Polynomial.C u) ^ Module.finrank ℂ U := by
  let H : Fin (K + 1) → Type _ := fun k => H₀ k.val
  have _ : ∀ k : Fin (K + 1), FiniteDimensional ℂ (H k) := fun k =>
    FiniteDimensional.of_injective (DirectSum.lof ℂ ℕ H₀ k.val) (DirectSum.of_injective k.val)
  let eRV : (R ⊗[ℂ] (⨁ n : ℕ, H₀ n)) ≃ₗ[R] (⨁ k : Fin (K + 1), R ⊗[ℂ] H k) :=
    (eV.baseChange ℂ R (⨁ n : ℕ, H₀ n) (⨁ k : Fin (K + 1), H k)).trans
      (TensorProduct.directSumRight ℂ R R H)
  let φGraded : (⨁ k : Fin (K + 1), R ⊗[ℂ] H k) →ₗ[R] (⨁ k : Fin (K + 1), R ⊗[ℂ] H k) :=
    eRV.toLinearMap.comp (κ.comp eRV.symm.toLinearMap)
  let W : ∀ k : Fin (K + 1), Submodule ℂ (H k) :=
    fun k => U.comap (DirectSum.lof ℂ ℕ H₀ k.val)
  have hmemW : ∀ (v : ⨁ n : ℕ, H₀ n), v ∈ U → ∀ k : Fin (K + 1), v k.val ∈ W k := by
    intro v hv k
    have hle : U ≤ Submodule.comap (DirectSum.component ℂ ℕ H₀ k.val) (W k) := by
      rw [hUgrad]
      refine iSup_le fun n => Submodule.map_le_iff_le_comap.mpr fun y hy => ?_
      change DirectSum.lof ℂ ℕ H₀ k.val ((DirectSum.lof ℂ ℕ H₀ n y) k.val) ∈ U
      by_cases hnk : n = k.val
      · subst hnk; simpa [DirectSum.lof_eq_of, DirectSum.of_eq_same] using hy
      · simp only [DirectSum.lof_eq_of]
        rw [DirectSum.of_eq_of_ne (β := H₀) n k.val y (Ne.symm hnk), map_zero]
        exact U.zero_mem
    exact hle hv
  let coordU (k : Fin (K + 1)) : U →ₗ[ℂ] W k :=
    { toFun := fun v => ⟨v.1 k.val, hmemW v.1 v.2 k⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let toUFin : U →ₗ[ℂ] (⨁ k : Fin (K + 1), W k) :=
    ∑ k : Fin (K + 1), (DirectSum.lof ℂ (Fin (K + 1)) (fun i => W i) k).comp (coordU k)
  have htoUFin_apply : ∀ (v : U) (j : Fin (K + 1)), toUFin v j = coordU j v := by
    intro v j
    change DirectSum.component ℂ (Fin (K + 1)) (fun i => W i) j (toUFin v) = coordU j v
    dsimp only [toUFin]
    rw [LinearMap.sum_apply, map_sum]
    rw [Finset.sum_eq_single j]
    · change (DirectSum.of (fun i => W i) j (coordU j v)) j = coordU j v
      exact DirectSum.of_eq_same (β := fun i => W i) j (coordU j v)
    · intro k _ hkj
      change (DirectSum.of (fun i => W i) k (coordU k v)) j = 0
      exact DirectSum.of_eq_of_ne (β := fun i => W i) k j (coordU k v) (Ne.symm hkj)
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  let ofUFin : (⨁ k : Fin (K + 1), W k) →ₗ[ℂ] U :=
    DirectSum.toModule ℂ (Fin (K + 1)) U fun k =>
      { toFun := fun w => ⟨DirectSum.lof ℂ ℕ H₀ k.val w.1, w.2⟩
        map_add' := fun a b => by ext; simp
        map_smul' := fun c a => by ext; simp }
  let eU : U ≃ₗ[ℂ] (⨁ k : Fin (K + 1), W k) :=
    LinearEquiv.ofLinearMap toUFin ofUFin
      (by
        apply DirectSum.linearMap_ext
        intro k
        refine LinearMap.ext fun w => ?_
        apply DirectSum.ext
        intro j
        change toUFin (ofUFin (DirectSum.lof ℂ (Fin (K + 1)) (fun i => W i) k w)) j =
          (DirectSum.lof ℂ (Fin (K + 1)) (fun i => W i) k w) j
        rw [htoUFin_apply]
        dsimp only [ofUFin, coordU]
        rw [DirectSum.toModule_lof]
        apply Subtype.ext
        by_cases hkj : k = j
        · subst hkj
          change (DirectSum.of H₀ k.val w.1) k.val = ((DirectSum.of (fun i => W i) k w) k).1
          rw [DirectSum.of_eq_same (β := H₀), DirectSum.of_eq_same (β := fun i => W i)]
        · have hne : j.val ≠ k.val := fun h => hkj (Fin.ext h.symm)
          change (DirectSum.of H₀ k.val w.1) j.val =
            ((DirectSum.of (fun i => W i) k w) j).1
          rw [DirectSum.of_eq_of_ne (β := H₀) k.val j.val w.1 hne,
            DirectSum.of_eq_of_ne (β := fun i => W i) k j w (Ne.symm hkj)]
          rfl)
      (by
        refine LinearMap.ext fun v => ?_
        apply Subtype.ext
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        have hcompat : ∀ x : ⨁ k : Fin (K + 1), W k,
            (ofUFin x).1 = eV.symm (DirectSum.lmap (fun k => (W k).subtype) x) := by
          intro x
          induction x using DirectSum.induction_on with
          | zero => simp
          | of k w =>
            change (ofUFin (DirectSum.lof ℂ (Fin (K + 1)) (fun i => W i) k w)).1 =
              eV.symm (DirectSum.lmap (fun k => (W k).subtype)
                (DirectSum.lof ℂ (Fin (K + 1)) (fun i => W i) k w))
            rw [DirectSum.lmap_lof, heV_symm_lof]
            simp [ofUFin]
          | add a b ha hb => simp [ha, hb]
        rw [hcompat]
        have hcomm : DirectSum.lmap (fun k => (W k).subtype) (toUFin v) = eV v.1 := by
          ext k
          change (toUFin v k).1 = (eV v.1) k
          rw [htoUFin_apply, heV_apply]
          rfl
        rw [hcomm, eV.symm_apply_apply])
  have heU_comm : ∀ u' : U,
      DirectSum.lmap (fun k => (W k).subtype) (eU u') = eV u'.1 := by
    intro u'
    ext k
    change (toUFin u' k).1 = (eV u'.1) k
    rw [htoUFin_apply, heV_apply]
    rfl
  let eRU : (R ⊗[ℂ] U) ≃ₗ[R] (⨁ k : Fin (K + 1), R ⊗[ℂ] W k) :=
    (eU.baseChange ℂ R U (⨁ k : Fin (K + 1), W k)).trans
      (TensorProduct.directSumRight ℂ R R (fun k => W k))
  let incl : (⨁ k : Fin (K + 1), R ⊗[ℂ] W k) →ₗ[R] (⨁ k : Fin (K + 1), R ⊗[ℂ] H k) :=
    DirectSum.lmap (fun k => (W k).subtype.baseChange R)
  have hincl_comm : ∀ y : R ⊗[ℂ] U,
      incl (eRU y) = eRV (U.subtype.baseChange R y) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp [map_add, ha, hb]
    | tmul r u' =>
      ext k
      change (W k).subtype.baseChange R ((eRU (r ⊗ₜ[ℂ] u')) k) =
        (eRV (r ⊗ₜ[ℂ] u'.1)) k
      dsimp only [eRU, eRV]
      rw [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
        TensorProduct.directSumRight_tmul, LinearMap.baseChange_tmul,
        LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
        TensorProduct.directSumRight_tmul]
      have hk := congrArg (fun z : ⨁ i : Fin (K + 1), H i => z k) (heU_comm u')
      simpa using congrArg (fun x => r ⊗ₜ[ℂ] x) hk
  have hInv : ∀ x : ⨁ k : Fin (K + 1), R ⊗[ℂ] W k,
      φGraded (incl x) ∈ LinearMap.range incl := by
    intro x
    let y : R ⊗[ℂ] U := eRU.symm x
    have hx : incl x = eRV (U.subtype.baseChange R y) := by
      rw [← hincl_comm y]
      simp [y]
    have hyMem : U.subtype.baseChange R y ∈ U.baseChange R := ⟨y, rfl⟩
    have hκyMem : κ (U.subtype.baseChange R y) ∈ U.baseChange R := hκU _ hyMem
    obtain ⟨y', hy'⟩ := hκyMem
    refine ⟨eRU y', ?_⟩
    rw [hincl_comm y', hy', hx]
    simp [φGraded]
  obtain ⟨⟨ψ, hψcomm, hψchar⟩, _⟩ :=
    unipotent_characteristic_polynomial (R := R) (K := K) (H := H) W u φGraded hInv
      (fun k j hjk x => sub_eq_zero.mpr (hRaise k j hjk x))
  let κU : (R ⊗[ℂ] U) →ₗ[R] (R ⊗[ℂ] U) :=
    (Submodule.toBaseChange.toLinearEquiv R U).symm.toLinearMap ∘ₗ κ.restrict hκU ∘ₗ
      (Submodule.toBaseChange.toLinearEquiv R U).toLinearMap
  have hκU_comm : ∀ y : R ⊗[ℂ] U,
      U.subtype.baseChange R (κU y) = κ (U.subtype.baseChange R y) := by
    intro y
    have h1 := (Submodule.toBaseChange.toLinearEquiv R U).apply_symm_apply
      (κ.restrict hκU ((Submodule.toBaseChange.toLinearEquiv R U) y))
    exact congrArg Subtype.val h1
  have hincl_inj : Function.Injective incl := by
    intro x₁ x₂ hx
    apply eRU.symm.injective
    have h1 : eRV (U.subtype.baseChange R (eRU.symm x₁)) =
        eRV (U.subtype.baseChange R (eRU.symm x₂)) := by
      rw [← hincl_comm, ← hincl_comm, eRU.apply_symm_apply, eRU.apply_symm_apply]
      exact hx
    have h2 := eRV.injective h1
    have h3 : (Submodule.toBaseChange.toLinearEquiv R U) (eRU.symm x₁) =
        (Submodule.toBaseChange.toLinearEquiv R U) (eRU.symm x₂) :=
      Subtype.ext h2
    exact (Submodule.toBaseChange.toLinearEquiv R U).injective h3
  have hcharEq : κU.charpoly = ψ.charpoly := by
    let eRU' : @LinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) _ _
        (R ⊗[ℂ] U) (⨁ k : Fin (K + 1), R ⊗[ℂ] W k)
        AddCommGroup.toAddCommMonoid AddCommGroup.toAddCommMonoid _ _ :=
      { toFun := eRU
        invFun := eRU.symm
        left_inv := eRU.left_inv
        right_inv := eRU.right_inv
        map_add' := eRU.map_add
        map_smul' := eRU.map_smul }
    have hψeq : ψ = eRU'.conj (σ₂'₁' := RingHom.id R) κU := by
      refine LinearMap.ext fun x => ?_
      apply hincl_inj
      rw [hψcomm x]
      change φGraded (incl x) = incl (eRU (κU (eRU.symm x)))
      rw [hincl_comm, hκU_comm]
      have hx : incl x = eRV (U.subtype.baseChange R (eRU.symm x)) := by
        rw [← hincl_comm, eRU.apply_symm_apply]
      rw [hx]
      simp [φGraded]
    rw [hψeq, LinearEquiv.charpoly_conj]
  change κU.charpoly = _
  rw [hcharEq, hψchar, eU.finrank_eq]

private theorem surface_euler_graded_raise
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme)
    (hA : IsAmple S.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces S).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree S p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients S.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of S.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of S.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n))
    (hstable : ∀ (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
        (ComplexPoint S.over)) (U : Over (Spec (.of ℂ))) [LocallyOfFiniteType U.hom]
        (_x : ComplexPoint U),
      Nonempty (Stack.GenusZeroStableMap S.over n β U) →
      (HodgeAtoms.tangentFirstChernClass S.over 2).2.2 β ≤ 0)
    (K : ℕ)
    (eV : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) ≃ₗ[ℂ]
      (⨁ k : Fin (K + 1), Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) k.val))
    (heV_lof : ∀ (k : Fin (K + 1))
        (y : Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) k.val),
      eV (DirectSum.lof ℂ ℕ
          (fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) k.val y) =
        DirectSum.lof ℂ (Fin (K + 1))
          (fun i => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) i.val) k y)
    (heV_apply : ∀ (v : ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n)
        (k : Fin (K + 1)), (eV v) k = v k.val) :
    let H₀ : ℕ → Type := fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n
    let H : Fin (K + 1) → Type := fun k => H₀ k.val
    let R := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
      (↥(effectiveNumericalCurveClasses S.structureMap))
      (energyOnEffectiveNumericalClasses S.structureMap A)
    let u : R := TauCeti.NovikovSeries.single 0 (MvPowerSeries.X none)
    let κ := scalarFirstEulerOperator S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    let eRV : (R ⊗[ℂ] (⨁ n : ℕ, H₀ n)) ≃ₗ[R] (⨁ k : Fin (K + 1), R ⊗[ℂ] H k) :=
      (eV.baseChange ℂ R (⨁ n : ℕ, H₀ n) (⨁ k : Fin (K + 1), H k)).trans
        (TensorProduct.directSumRight ℂ R R H)
    ∀ k j : Fin (K + 1), j ≤ k → ∀ x : R ⊗[ℂ] H k,
      (eRV (κ (eRV.symm (DirectSum.lof R (Fin (K + 1)) (fun i => R ⊗[ℂ] H i) k x)))) j =
        (u • DirectSum.lof R (Fin (K + 1)) (fun i => R ⊗[ℂ] H i) k x) j := by
  intro H₀ H R u κ eRV k j hjk x
  let V := ⨁ n : ℕ, H₀ n
  have hNefRaise := HodgeAtoms.nefDegreeRaising S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e hstable
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add, smul_add, DirectSum.add_apply, ha, hb]
  | tmul r γ =>
    have hr : (r ⊗ₜ[ℂ] γ : R ⊗[ℂ] H k) = r • ((1 : R) ⊗ₜ[ℂ] γ) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hr, map_smul, map_smul, map_smul, map_smul,
      DirectSum.smul_apply, DirectSum.smul_apply, DirectSum.smul_apply,
      smul_smul, mul_comm u r, ← smul_smul]
    congr 1
    let _ : Module R (V ⊗[ℂ] R) := (TensorProduct.comm ℂ R V).symm.toAddEquiv.module R
    let flip : (V ⊗[ℂ] R) ≃ₗ[R] (R ⊗[ℂ] V) :=
      (TensorProduct.comm ℂ R V).symm.toAddEquiv.linearEquiv R
    have hflip_tmul : ∀ (v : V) (w : R), flip (v ⊗ₜ[ℂ] w) = w ⊗ₜ[ℂ] v := fun _ _ => rfl
    have harg : eRV.symm (DirectSum.lof R (Fin (K + 1)) (fun i => R ⊗[ℂ] H i) k
        ((1 : R) ⊗ₜ[ℂ] γ)) =
        (1 : R) ⊗ₜ[ℂ] (DirectSum.lof ℂ ℕ H₀ k.val γ) := by
      apply eRV.injective
      rw [eRV.apply_symm_apply]
      dsimp only [eRV]
      rw [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, heV_lof,
        TensorProduct.directSumRight_tmul_lof]
    have hκapp : κ ((1 : R) ⊗ₜ[ℂ] (DirectSum.lof ℂ ℕ H₀ k.val γ)) =
        flip (restrictedQuantumEulerOperator S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
          ((DirectSum.lof ℂ ℕ H₀ k.val γ) ⊗ₜ[ℂ] (1 : R))) := by
      dsimp only [κ, scalarFirstEulerOperator]
      rw [LinearEquiv.conj_apply_apply]
      rfl
    have hmem := hNefRaise k.val γ
    let Lcomp : (V ⊗[ℂ] R) →ₗ[R] (R ⊗[ℂ] H j) :=
      (DirectSum.component R (Fin (K + 1)) (fun i => R ⊗[ℂ] H i) j).comp
        (eRV.toLinearMap.comp flip.toLinearMap)
    have hL0 : ∀ z ∈ Submodule.span R { x : V ⊗[ℂ] R | ∃ (ξ : V) (w : R),
        (∀ (t : ℕ), t < k.val + 2 →
          DirectSum.component ℂ ℕ H₀ t ξ = 0) ∧ x = ξ ⊗ₜ[ℂ] w }, Lcomp z = 0 := by
      intro z hz
      refine Submodule.span_induction ?_ (map_zero Lcomp)
        (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        (fun r x _ hx => by rw [map_smul, hx, smul_zero]) hz
      rintro _ ⟨ξ, w, hξ, rfl⟩
      change (eRV (w ⊗ₜ[ℂ] ξ)) j = 0
      dsimp only [eRV]
      rw [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
        TensorProduct.directSumRight_tmul, heV_apply]
      have hξj : ξ j.val = 0 := hξ j.val (by omega)
      rw [hξj, TensorProduct.tmul_zero]
    have hdiff0 : Lcomp (
        (restrictedQuantumEulerOperator S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
          ((DirectSum.lof ℂ ℕ H₀ k.val γ) ⊗ₜ[ℂ] (1 : R))) -
        u • ((DirectSum.lof ℂ ℕ H₀ k.val γ) ⊗ₜ[ℂ] (1 : R))) = 0 := hL0 _ hmem
    rw [map_sub] at hdiff0
    have heqL := sub_eq_zero.mp hdiff0
    rw [harg, hκapp]
    change Lcomp (restrictedQuantumEulerOperator S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
      ((DirectSum.lof ℂ ℕ H₀ k.val γ) ⊗ₜ[ℂ] (1 : R))) = _
    rw [heqL]
    change (eRV (flip (u • ((DirectSum.lof ℂ ℕ H₀ k.val γ) ⊗ₜ[ℂ] (1 : R))))) j = _
    rw [map_smul, map_smul, hflip_tmul]
    have hRHS : eRV ((1 : R) ⊗ₜ[ℂ] (DirectSum.lof ℂ ℕ H₀ k.val γ)) =
        DirectSum.lof R (Fin (K + 1)) (fun i => R ⊗[ℂ] H i) k ((1 : R) ⊗ₜ[ℂ] γ) := by
      dsimp only [eRV]
      rw [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, heV_lof,
        TensorProduct.directSumRight_tmul_lof]
    rw [hRHS, DirectSum.smul_apply]

private theorem finite_degree_truncation_equiv
    {H₀ : ℕ → Type*} [∀ n, AddCommGroup (H₀ n)] [∀ n, Module ℂ (H₀ n)]
    {L : ℕ} (e : Module.Basis (Fin (L + 1)) ℂ (⨁ n : ℕ, H₀ n)) :
    ∃ (K : ℕ) (eV : (⨁ n : ℕ, H₀ n) ≃ₗ[ℂ] (⨁ k : Fin (K + 1), H₀ k.val)),
      (∀ (k : Fin (K + 1)) (y : H₀ k.val),
        eV (DirectSum.lof ℂ ℕ H₀ k.val y) =
          DirectSum.lof ℂ (Fin (K + 1)) (fun i => H₀ i.val) k y) ∧
      (∀ (k : Fin (K + 1)) (y : H₀ k.val),
        eV.symm (DirectSum.lof ℂ (Fin (K + 1)) (fun i => H₀ i.val) k y) =
          DirectSum.lof ℂ ℕ H₀ k.val y) ∧
      (∀ (v : ⨁ n : ℕ, H₀ n) (k : Fin (K + 1)), (eV v) k = v k.val) := by
  let V := ⨁ n : ℕ, H₀ n
  let K : ℕ := Finset.univ.sup (fun i : Fin (L + 1) => (e i).support.sup id)
  have hV_zero : ∀ (v : V) (n : ℕ), K < n → v n = 0 := by
    intro v n hn
    have hv : v = ∑ i : Fin (L + 1), e.repr v i • e i := (e.sum_repr v).symm
    change DirectSum.component ℂ ℕ H₀ n v = 0
    rw [hv, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul]
    have hnotmem : n ∉ (e i).support := by
      intro hmem
      have hle1 : n ≤ (e i).support.sup id := Finset.le_sup (f := id) hmem
      have hle2 : (e i).support.sup id ≤ K :=
        Finset.le_sup (f := fun j : Fin (L + 1) => (e j).support.sup id) (Finset.mem_univ i)
      omega
    have h0 : DirectSum.component ℂ ℕ H₀ n (e i) = 0 := by
      change (e i) n = 0
      by_contra hne
      exact hnotmem (DFinsupp.mem_support_iff.mpr hne)
    rw [h0, smul_zero]
  have hH0_zero : ∀ (n : ℕ), K < n → ∀ y : H₀ n, y = 0 := by
    intro n hn y
    have h0 := hV_zero (DirectSum.lof ℂ ℕ H₀ n y) n hn
    simpa [DirectSum.lof_eq_of, DirectSum.of_eq_same] using h0
  let H : Fin (K + 1) → Type _ := fun k => H₀ k.val
  let toFin : V →ₗ[ℂ] (⨁ k : Fin (K + 1), H k) :=
    DirectSum.toModule ℂ ℕ (⨁ k : Fin (K + 1), H k) fun n =>
      if h : n < K + 1 then DirectSum.lof ℂ (Fin (K + 1)) H ⟨n, h⟩ else 0
  let ofFin : (⨁ k : Fin (K + 1), H k) →ₗ[ℂ] V :=
    DirectSum.toModule ℂ (Fin (K + 1)) V fun k => DirectSum.lof ℂ ℕ H₀ k.val
  let eV : V ≃ₗ[ℂ] (⨁ k : Fin (K + 1), H k) :=
    LinearEquiv.ofLinearMap toFin ofFin
      (by
        apply DirectSum.linearMap_ext
        intro k
        refine LinearMap.ext fun y => ?_
        change toFin (ofFin (DirectSum.lof ℂ (Fin (K + 1)) H k y)) =
          DirectSum.lof ℂ (Fin (K + 1)) H k y
        dsimp only [toFin, ofFin]
        rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
        simp [k.isLt])
      (by
        apply DirectSum.linearMap_ext
        intro n
        refine LinearMap.ext fun y => ?_
        change ofFin (toFin (DirectSum.lof ℂ ℕ H₀ n y)) = DirectSum.lof ℂ ℕ H₀ n y
        dsimp only [toFin, ofFin]
        rw [DirectSum.toModule_lof]
        by_cases hn : n < K + 1
        · simp [hn]
        · have hy0 : y = 0 := hH0_zero n (by omega) y
          simp [hn, hy0])
  have heV_lof : ∀ (k : Fin (K + 1)) (y : H k),
      eV (DirectSum.lof ℂ ℕ H₀ k.val y) = DirectSum.lof ℂ (Fin (K + 1)) H k y := by
    intro k y
    change toFin (DirectSum.lof ℂ ℕ H₀ k.val y) = _
    dsimp only [toFin]
    rw [DirectSum.toModule_lof]
    simp [k.isLt]
  have heV_symm_lof : ∀ (k : Fin (K + 1)) (y : H k),
      eV.symm (DirectSum.lof ℂ (Fin (K + 1)) H k y) = DirectSum.lof ℂ ℕ H₀ k.val y := by
    intro k y
    change ofFin (DirectSum.lof ℂ (Fin (K + 1)) H k y) = _
    dsimp only [ofFin]
    rw [DirectSum.toModule_lof]
  have heV_apply : ∀ (v : V) (k : Fin (K + 1)), (eV v) k = v k.val := by
    intro v k
    induction v using DirectSum.induction_on with
    | zero => simp
    | of n y =>
      change (eV (DirectSum.lof ℂ ℕ H₀ n y)) k = (DirectSum.of H₀ n y) k.val
      by_cases hn : n < K + 1
      · have h1 := heV_lof ⟨n, hn⟩ y
        rw [h1, DirectSum.lof_eq_of]
        by_cases heq : (⟨n, hn⟩ : Fin (K + 1)) = k
        · subst heq; simp [DirectSum.of_eq_same]
        · have hne : k.val ≠ n := fun h => heq (Fin.ext h.symm)
          rw [DirectSum.of_eq_of_ne (β := H) (⟨n, hn⟩ : Fin (K + 1)) k y (Ne.symm heq),
            DirectSum.of_eq_of_ne (β := H₀) n k.val y hne]
      · have hy0 : y = 0 := hH0_zero n (by omega) y
        simp [hy0]
    | add x y hx hy => simp [hx, hy]
  exact ⟨K, eV, heV_lof, heV_symm_lof, heV_apply⟩

private theorem starCondition_of_unipotent_charpoly
    {R : Type*} [CommRing R] [Algebra ℂ R] (u : R)
    {f g : Polynomial R} (hf : f.Monic) (hg : g.Monic)
    {a m : ℕ} (ha : 3 ≤ a)
    (hfEq : f = (Polynomial.X - Polynomial.C u) ^ a)
    (hgEq : g = (Polynomial.X - Polynomial.C u) ^ m) :
    StarCondition f g hf hg := by
  by_cases hNontrivR : Nontrivial R
  · have hdiv := (unipotent_characteristic_polynomial (R := R) (K := 0) (H := fun _ => ℂ)
      (fun _ => ⊥) u (u • LinearMap.id)
      (fun x => ⟨u • x, map_smul _ u x⟩) (fun _ _ _ _ => by simp)).2 a m ha
    change (g ∣ f ^ g.natDegree) ∧
      (g ∣ (Polynomial.derivative f) ^ g.natDegree) ∧
      (g ∣ (Polynomial.derivative (Polynomial.derivative f)) ^ g.natDegree)
    have hdegG : ((Polynomial.X - Polynomial.C u) ^ m).natDegree = m := by
      rw [(Polynomial.monic_X_sub_C u).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [hfEq, hgEq, hdegG]
    exact hdiv
  · have _ : Subsingleton R := not_nontrivial_iff_subsingleton.mp hNontrivR
    exact ⟨⟨0, Subsingleton.elim _ _⟩, ⟨0, Subsingleton.elim _ _⟩, ⟨0, Subsingleton.elim _ _⟩⟩

private theorem starCondition_of_graded_raise
    {R : Type*} [CommRing R] [Algebra ℂ R]
    {H₀ : ℕ → Type*} [∀ n, AddCommGroup (H₀ n)] [∀ n, Module ℂ (H₀ n)]
    [FiniteDimensional ℂ (⨁ n : ℕ, H₀ n)]
    (K : ℕ)
    (eV : (⨁ n : ℕ, H₀ n) ≃ₗ[ℂ] (⨁ k : Fin (K + 1), H₀ k.val))
    (heV_symm_lof : ∀ (k : Fin (K + 1)) (y : H₀ k.val),
      eV.symm (DirectSum.lof ℂ (Fin (K + 1)) (fun i => H₀ i.val) k y) =
        DirectSum.lof ℂ ℕ H₀ k.val y)
    (heV_apply : ∀ (v : ⨁ n : ℕ, H₀ n) (k : Fin (K + 1)), (eV v) k = v k.val)
    (u : R) (κ : (R ⊗[ℂ] (⨁ n : ℕ, H₀ n)) →ₗ[R] (R ⊗[ℂ] (⨁ n : ℕ, H₀ n)))
    (hRaise :
      let H : Fin (K + 1) → Type _ := fun k => H₀ k.val
      let eRV : (R ⊗[ℂ] (⨁ n : ℕ, H₀ n)) ≃ₗ[R] (⨁ k : Fin (K + 1), R ⊗[ℂ] H k) :=
        (eV.baseChange ℂ R (⨁ n : ℕ, H₀ n) (⨁ k : Fin (K + 1), H k)).trans
          (TensorProduct.directSumRight ℂ R R H)
      ∀ k j : Fin (K + 1), j ≤ k → ∀ x : R ⊗[ℂ] H k,
        (eRV (κ (eRV.symm (DirectSum.lof R (Fin (K + 1)) (fun i => R ⊗[ℂ] H i) k x)))) j =
          (u • DirectSum.lof R (Fin (K + 1)) (fun i => R ⊗[ℂ] H i) k x) j)
    (U₁ U₂ : Submodule ℂ (⨁ n : ℕ, H₀ n))
    (hU₁ : U₁ = ⨆ n : ℕ, (U₁.comap (DirectSum.lof ℂ ℕ H₀ n)).map (DirectSum.lof ℂ ℕ H₀ n))
    (hU₂ : U₂ = ⨆ n : ℕ, (U₂.comap (DirectSum.lof ℂ ℕ H₀ n)).map (DirectSum.lof ℂ ℕ H₀ n))
    (hκ₁ : ∀ x ∈ U₁.baseChange R, κ x ∈ U₁.baseChange R)
    (hκ₂ : ∀ x ∈ U₂.baseChange R, κ x ∈ U₂.baseChange R)
    (hrank : 3 ≤ Module.finrank ℂ U₁) :
    StarCondition
      (baseChangeCharpoly (K := ℂ) (R := R) (V := ⨁ n : ℕ, H₀ n) U₁ κ hκ₁)
      (baseChangeCharpoly (K := ℂ) (R := R) (V := ⨁ n : ℕ, H₀ n) U₂ κ hκ₂)
      (baseChangeCharpoly_monic (K := ℂ) (R := R) (V := ⨁ n : ℕ, H₀ n) U₁ κ hκ₁)
      (baseChangeCharpoly_monic (K := ℂ) (R := R) (V := ⨁ n : ℕ, H₀ n) U₂ κ hκ₂) := by
  have hfEq := gradedSubspace_baseChangeCharpoly K eV heV_symm_lof heV_apply u κ hRaise U₁ hU₁ hκ₁
  have hgEq := gradedSubspace_baseChangeCharpoly K eV heV_symm_lof heV_apply u κ hRaise U₂ hU₂ hκ₂
  exact starCondition_of_unipotent_charpoly u _ _ hrank hfEq hgEq

private theorem transportedHodgeSpaces_finrank_ge_three
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap] :
    3 ≤ Module.finrank ℂ (transportedHodgeSpaces S).1 := by
  have hdimS : TopologicalSpace.dim S.scheme = 2 :=
    AlgebraicGeometry.SmoothOfRelativeDimension.dim_eq (f := S.structureMap) 2
  have h3 := (HodgeAtoms.surfaceHodgeRank S hdimS).1.2.2.2
  have heqRank : Module.finrank ℂ (hodgeClassSpaces S).1.1 =
      Module.finrank ℂ (transportedHodgeSpaces S).1 :=
    ((complexPointULiftToBetti S.over).submoduleMap (hodgeClassSpaces S).1.1).finrank_eq
  omega

private theorem minimalSurface_tripleRootProperty
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    (hKnef : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.canonicalClassNef S) :
    TripleRootProperty S := by
  intro A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
  let _ : FiniteDimensional ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint S.over)) n) :=
    Module.Finite.of_basis e
  obtain ⟨hU1grad, hU2grad⟩ := transportedHodgeSpaces_graded S
  obtain ⟨K, eV, heV_lof, heV_symm_lof, heV_apply⟩ := finite_degree_truncation_equiv e
  refine starCondition_of_graded_raise K eV heV_symm_lof heV_apply
    (TauCeti.NovikovSeries.single 0 (MvPowerSeries.X none)) _ ?_ _ _ hU1grad hU2grad _ _
    (transportedHodgeSpaces_finrank_ge_three S)
  exact surface_euler_graded_raise S A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    (fun n β U _ x hF => minimalSurface_stableMap_c1_nonpos S hKnef n β U x hF)
    K eV heV_lof heV_apply

private theorem pointBlowup_lift_tripleRootProperty
    (S0 S1 : SmoothProjectiveComplexVariety)
    [ConnectedSpace S1.scheme]
    [SmoothOfRelativeDimension 2 S1.structureMap]
    (p : Spec ↧ℂ ⟶ S1.scheme) (π : S0.scheme ⟶ S1.scheme)
    (hpimm : IsClosedImmersion p)
    (hpover : p ≫ S1.structureMap = 𝟙 _)
    (hπover : π ≫ S1.structureMap = S0.structureMap)
    (eY : S0.scheme ≅ (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup S1.scheme p.ker).1)
    (heY : eY.hom ≫ (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup S1.scheme p.ker).2.1 = π)
    (hS1 : TripleRootProperty S1) :
    TripleRootProperty S0 := by
  have _ : IsClosedImmersion p := hpimm
  have _ : IsProjective (𝟙 (Spec (CommRingCat.of ℂ))) :=
    HodgeAtoms.complexSpecIdentity_isProjective
  let Zv : SmoothProjectiveComplexVariety := ⟨Spec (.of ℂ), 𝟙 (Spec (.of ℂ))⟩
  have hZv : TripleRootProperty Zv := by
    apply tripleRootProperty_of_dim_le_one Zv
    have hdimZ : TopologicalSpace.dim Zv.scheme = 0 := by
      have _ : SmoothOfRelativeDimension 0 Zv.structureMap :=
        inferInstanceAs (SmoothOfRelativeDimension 0 (𝟙 (Spec (.of ℂ))))
      exact AlgebraicGeometry.SmoothOfRelativeDimension.dim_eq (f := Zv.structureMap) 0
    omega
  let eZ : Zv.scheme ≅ p.ker.subscheme := asIso p.toImage
  have heZ : eZ.hom ≫ p.ker.subschemeι ≫ S1.structureMap = Zv.structureMap := by
    calc eZ.hom ≫ p.ker.subschemeι ≫ S1.structureMap
        = (p.toImage ≫ p.imageι) ≫ S1.structureMap := (Category.assoc _ _ _).symm
      _ = p ≫ S1.structureMap := congrArg (· ≫ S1.structureMap) p.toImage_imageι
      _ = Zv.structureMap := hpover
  have heY' : eY.hom ≫ p.ker.blowUpπ ≫ S1.structureMap = S0.structureMap := by
    calc eY.hom ≫ p.ker.blowUpπ ≫ S1.structureMap
        = (eY.hom ≫ p.ker.blowUpπ) ≫ S1.structureMap := (Category.assoc _ _ _).symm
      _ = π ≫ S1.structureMap := congrArg (· ≫ S1.structureMap) heY
      _ = S0.structureMap := hπover
  have hcodim : ∀ z : p.ker.subscheme, ∃ m' r' : ℕ, 2 ≤ r' ∧
      (m' : ℕ∞) = Order.coheight z ∧
      ((m' + r' : ℕ) : ℕ∞) = Order.coheight (p.ker.subschemeι z) := by
    intro z
    have _ : Subsingleton Zv.scheme := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
    have hsubZ : Subsingleton p.ker.subscheme :=
      eZ.schemeIsoToHomeo.symm.injective.subsingleton
    refine ⟨0, 2, le_rfl, ?_, ?_⟩
    · have hmax : IsMax z := fun y _ => le_of_eq (Subsingleton.elim y z)
      exact (Order.coheight_eq_zero.mpr hmax).symm
    · have hzClosed : IsClosed ({z} : Set p.ker.subscheme) := by
        have hset : ({z} : Set p.ker.subscheme) = Set.univ :=
          Set.eq_univ_of_forall fun y => Set.mem_singleton_iff.mpr (Subsingleton.elim y z)
        rw [hset]
        exact isClosed_univ
      have himgClosed : IsClosed ({p.ker.subschemeι z} : Set S1.scheme) := by
        rw [← Set.image_singleton]
        exact p.ker.subschemeι.isClosedEmbedding.isClosedMap {z} hzClosed
      exact (TauCeti.AlgebraicGeometry.coheight_eq_of_isClosed_of_smoothOfRelativeDimension
        S1.structureMap himgClosed).symm
  exact HodgeAtoms.blowupForward S1 Zv S0 p.ker hcodim eZ heZ eY heY' hS1 hZv

/-- Every smooth connected projective variety over `ℂ` of dimension at most `2` has the Euler
triple-root property `P`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property"]
theorem lowDimensionalProperty
    (Y : SmoothProjectiveComplexVariety)
    (hdim : topologicalKrullDim Y.scheme ≤ 2) :
    TripleRootProperty Y := by
  have hDimEq : topologicalKrullDim Y.scheme = (TopologicalSpace.dim Y.scheme : WithBot ℕ∞) := by
    have _ : Nonempty Y.scheme := ⟨genericPoint Y.scheme⟩
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      Y.structureMap
  have hdimNat : TopologicalSpace.dim Y.scheme ≤ 2 := by
    rw [hDimEq] at hdim
    exact_mod_cast hdim
  by_cases h1 : TopologicalSpace.dim Y.scheme ≤ 1
  · exact tripleRootProperty_of_dim_le_one Y h1
  · have hdim2 : TopologicalSpace.dim Y.scheme = 2 := by omega
    have _ : SmoothOfRelativeDimension 2 Y.structureMap := by
      rw [← hdim2]
      exact inferInstance
    obtain ⟨r, T, hTconn, hT0, hTsteps, hTmin⟩ := minimal_model_chain Y
    have hMinimal : TripleRootProperty (T r) := by
      have _ : SmoothOfRelativeDimension 2 (T r).structureMap := (hTconn r le_rfl).2
      by_cases hV : (hodgeClassSpaces (T r)).val.2 = ⊥
      · exact tripleRootProperty_of_v_eq_bot (T r) hV
      · exact minimalSurface_tripleRootProperty (T r)
          (minimalSurface_canonicalClassNef (T r) hV
            (fun C _ f j _ hOver hC => hTmin C f j hOver hC))
    have hLift : ∀ k ≤ r, TripleRootProperty (T (r - k)) := by
      intro k
      induction k with
      | zero =>
        intro _
        simpa using hMinimal
      | succ k ih =>
        intro hk
        have hprev : TripleRootProperty (T (r - k)) := ih (by omega)
        set i := r - (k + 1)
        have hi : i < r := by omega
        have hi1 : i + 1 = r - k := by omega
        rw [← hi1] at hprev
        obtain ⟨p, π, hpimm, hpover, hπover, eY, heY⟩ := hTsteps i hi
        have _ : ConnectedSpace (T (i + 1)).scheme := (hTconn (i + 1) (by omega)).1
        have _ : SmoothOfRelativeDimension 2 (T (i + 1)).structureMap :=
          (hTconn (i + 1) (by omega)).2
        exact pointBlowup_lift_tripleRootProperty (T i) (T (i + 1)) p π hpimm hpover hπover
          eY heY hprev
    have h0 := hLift r le_rfl
    simpa [hT0] using h0

end HodgeAtoms
