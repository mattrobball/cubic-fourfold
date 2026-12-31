module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_local_section_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_hyperplane_section_hypothesis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.analytic_linearization_fixed_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.analytic_pullback_trivialization_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_sigma_pullback_trivial

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bundle
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj Bundle

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "D̂[" X "," I "]" => Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)
local notation "core0[" X "," I "," g "]" => topologicalLineBundleOnPoints D̂[X,I]
  ((InvertibleSheaf.pullback (E[X,I]).subschemeι).obj (g).deformationCartier.toInvertibleSheaf).obj
  (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _)

/-- Along the fixed section `σ`, the pulled-back analytic hyperplane line is the
dual of the weight-one trivial line: it carries a continuous, invariant, perfect
pairing with the trivial line equipped with the weight-one lift. -/
@[blueprint "exceptional_sigma_hyperplane_dual_pairing"]
theorem exceptionalSigmaHyperplaneDualPairing
    {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (σ : Z[X,I] ⟶ D̂[X,I])
    (hσ : σ ≫ masterBlowupExceptionalι X I = g.centerComponent) :
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) := ⟨continuous_snd⟩
    ∀ (hσT : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
      Point.continuousMap σ (t • z) = t • Point.continuousMap σ z),
    ∃ pair : ∀ (z : ComplexPoint Z[X,I]), ℂ →L[ℂ]
        (core0[X,I,g]).Fiber (Point.continuousMap σ z) →L[ℂ] ℂ,
      Continuous (fun q : {p : TotalSpace ℂ (fun _ : ComplexPoint Z[X,I] => ℂ) ×
            TotalSpace ℂ ((⇑(Point.continuousMap σ)) *ᵖ (core0[X,I,g]).Fiber) //
            p.1.1 = p.2.1} =>
          pair q.1.1.1 q.1.1.2
            (cast (congrArg ((⇑(Point.continuousMap σ)) *ᵖ (core0[X,I,g]).Fiber)
              q.2.symm) q.1.2.2)) ∧
      (∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]) (v : ℂ)
        (w : (core0[X,I,g]).Fiber (Point.continuousMap σ z)),
        pair (t • z) ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)
          ((cast (congrArg (fun u => (core0[X,I,g]).Fiber (Point.continuousMap σ z) →L[ℂ]
              (core0[X,I,g]).Fiber u) (hσT t z).symm)
            (h.analyticHyperplane.lift t (Point.continuousMap σ z))) w) =
          pair z v w) ∧
      (∀ (z : ComplexPoint Z[X,I]) (v : ℂ)
        (w : (core0[X,I,g]).Fiber (Point.continuousMap σ z)),
        v ≠ 0 → w ≠ 0 → pair z v w ≠ 0) := by
  intro hσT
  have hφ : Nonempty (((InvertibleSheaf.pullback σ.left).obj
      ((InvertibleSheaf.pullback (E[X,I]).subschemeι).obj
        g.deformationCartier.toInvertibleSheaf)).obj ≅ 𝟙_ (Z[X,I]).left.Modules) := by
    rw [InvertibleSheaf.pullback_obj_obj]
    exact exceptionalSigmaPullbackTrivial g σ hσ
  obtain ⟨e, hecont⟩ := analyticPullbackTrivializationOfIso Z[X,I] D̂[X,I] σ _ hφ
  rw [generalAnalyticLineBundle_eq D̂[X,I]
    ((InvertibleSheaf.pullback (E[X,I]).subschemeι).obj
      g.deformationCartier.toInvertibleSheaf)] at hecont
  refine ⟨fun z => (ContinuousLinearMap.id ℂ ℂ).smulRight (e z).toContinuousLinearMap, ?_, ?_, ?_⟩
  · have hcont2 : Continuous (fun q : {p : TotalSpace ℂ (fun _ : ComplexPoint Z[X,I] => ℂ) ×
            TotalSpace ℂ ((⇑(Point.continuousMap σ)) *ᵖ (core0[X,I,g]).Fiber) //
            p.1.1 = p.2.1} => q.1.1.2 * e q.1.2.1 q.1.2.2) := by
      refine Continuous.mul ?_ ?_
      · have h1 : (fun q : {p : TotalSpace ℂ (fun _ : ComplexPoint Z[X,I] => ℂ) ×
              TotalSpace ℂ ((⇑(Point.continuousMap σ)) *ᵖ (core0[X,I,g]).Fiber) //
              p.1.1 = p.2.1} => q.1.1.2) =
            fun q => (Bundle.Trivial.homeomorphProd (ComplexPoint Z[X,I]) ℂ q.1.1).2 := rfl
        rw [h1]
        exact continuous_snd.comp
          ((Bundle.Trivial.homeomorphProd (ComplexPoint Z[X,I]) ℂ).continuous.comp
            (continuous_fst.comp continuous_subtypeVal))
      · exact hecont.comp (continuous_snd.comp continuous_subtypeVal)
    have hcastE : ∀ {a b : ComplexPoint Z[X,I]} (hh : a = b)
        (w : ((⇑(Point.continuousMap σ)) *ᵖ (core0[X,I,g]).Fiber) b),
        e a (cast (congrArg ((⇑(Point.continuousMap σ)) *ᵖ (core0[X,I,g]).Fiber) hh.symm) w) =
          e b w := by
      intro a b hh w
      cases hh
      rfl
    refine hcont2.congr (fun q => ?_)
    show q.1.1.2 * e q.1.2.1 q.1.2.2 =
      q.1.1.2 • e q.1.1.1
        (cast (congrArg ((⇑(Point.continuousMap σ)) *ᵖ (core0[X,I,g]).Fiber) q.2.symm)
          q.1.2.2)
    rw [hcastE q.2 q.1.2.2, smul_eq_mul]
  · intro t z v w
    obtain ⟨V, s, b, hx, hlaw, heval⟩ := exceptionalLocalSectionScaling g σ hσ t z
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    have hfix : t • Point.continuousMap σ z = Point.continuousMap σ z := (hσT t z).symm
    have hsec := exceptionalHyperplaneSectionHypothesis g h σ hσ t z hfix V s b hx hlaw heval
    have hscalar := analyticLinearization_fixed_scalar (D̂[X,I]).hom g.exceptionalAction _
      h.hyperplaneLinearization h.analyticHyperplane t (Point.continuousMap σ z) hfix
      (t : ℂ) hsec w
    have hcastmap : ∀ {a : ComplexPoint D̂[X,I]} {u v' : ComplexPoint D̂[X,I]} (hh : u = v')
        (F : (core0[X,I,g]).Fiber a →L[ℂ] (core0[X,I,g]).Fiber u)
        (w' : (core0[X,I,g]).Fiber a),
        (cast (congrArg (fun u' => (core0[X,I,g]).Fiber a →L[ℂ] (core0[X,I,g]).Fiber u') hh) F) w' =
          cast (congrArg (core0[X,I,g]).Fiber hh) (F w') := by
      intro a u v' hh F w'
      cases hh
      rfl
    have h2 : (t : ℂ) * e z
        (cast (congrArg (core0[X,I,g]).Fiber (hσT t z).symm)
          (h.analyticHyperplane.lift t (Point.continuousMap σ z) w)) = e z w := by
      have happ := congrArg (fun u => e z u) hscalar
      have hsmul := (e z).map_smul (t : ℂ)
        (cast (congrArg (core0[X,I,g]).Fiber (hσT t z).symm)
          (h.analyticHyperplane.lift t (Point.continuousMap σ z) w))
      rw [← smul_eq_mul]
      exact hsmul.symm.trans happ
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [hcastmap (hσT t z).symm]
    calc ((t : ℂ) * v) * e z
          (cast (congrArg (core0[X,I,g]).Fiber (hσT t z).symm)
            (h.analyticHyperplane.lift t (Point.continuousMap σ z) w))
        = v * ((t : ℂ) * e z
            (cast (congrArg (core0[X,I,g]).Fiber (hσT t z).symm)
              (h.analyticHyperplane.lift t (Point.continuousMap σ z) w))) := by ring
      _ = v * e z w := by rw [h2]
  · intro z v w hv hw
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    refine mul_ne_zero hv (fun h0 => hw ?_)
    have hzw : e z w = e z 0 := by rw [map_zero]; exact h0
    exact (e z).injective hzw

end HodgeAtoms
