module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.localized_pullback_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import Hironaka.Resolution.Algebraic.Hir64.SingleCenterTools
import Hironaka.Scheme.BlowUpSequence.SmoothCenter
import Hironaka.Scheme.BlowUp.Glue.Trivial

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]

/-- The blowup of a smooth projective complex variety along a smooth integral center is a smooth
projective complex variety as soon as it has a complex point. -/
theorem exists_smoothProjective_blowup
    (p : ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :
    ∃ V : SmoothProjectiveComplexVariety, V.over = Over.mk (I.blowUpπ ≫ X.over.hom) := by
  have hI : I.support ≠ ⊤ := by
    intro h
    obtain rfl : I = ⊥ := Scheme.IdealSheafData.support_eq_top_iff.1 h
    haveI := Scheme.IdealSheafData.blowUp.isEmpty_bot (X := X.scheme)
    exact isEmptyElim (α := (⊥ : X.scheme.IdealSheafData).blowUp)
      (p.left (IsLocalRing.closedPoint ℂ))
  let n := TopologicalSpace.dim X.over.left
  letI : SmoothOfRelativeDimension n (I.blowUpπ ≫ X.over.hom) :=
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom n I
  haveI : IsLocallyNoetherian X.scheme := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
  haveI : IsIntegral I.blowUp :=
    Hironaka.Resolution.isIntegral_last_of_forall_support_ne_top
      (Scheme.BlowUpSequence.cons X.scheme I (Scheme.BlowUpSequence.nil I.blowUp))
      (fun i => by
        obtain rfl : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.eq_zero i
        exact hI)
  exact ⟨{ scheme := I.blowUp
           structureMap := I.blowUpπ ≫ X.over.hom
           smooth := SmoothOfRelativeDimension.smooth n _
           projective := (blowup_projectivity (X := X.over) I).2 }, rfl⟩

variable (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "Fc[" g ", " j "]" =>
  seidelMasterComponent g ((![MasterFixedComponent.X, .Z, .Xt] : Fin 3 → MasterFixedComponent) j)

/-- A class supported on one fixed component restricts to zero on each other component that has a
complex point; that component is a smooth projective complex variety. -/
theorem masterComponentSupport_restrict_eq_zero (j ℓ : Fin 3) (hℓj : ℓ ≠ j)
    (p : ComplexPoint Fc[g, ℓ].1) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ b ∈ masterComponentSupport X I g j,
    ∃ (V : SmoothProjectiveComplexVariety) (e : V.over ≅ Fc[g, ℓ].1),
      letI : MulAction ℂˣ (ComplexPoint V.over) :=
        Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint V.over))
      letI : ContinuousSMul ℂˣ (ComplexPoint V.over) :=
        trivialTorusAction_continuousSMul (ComplexPoint V.over)
      ∃ hw : ∀ (t : ℂˣ) (x : ComplexPoint V.over),
          Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ Fc[g, ℓ].2) (t • x) =
            t • Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ Fc[g, ℓ].2) x,
        borelCohomologyRingPullback (R := ℂ)
          (Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ Fc[g, ℓ].2)) hw b = 0 := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro b hb
  have hs := (mem_masterComponentSupport X I g j b).mp hb
  have hr := masterBorelRestrictionHom_apply X.over I g
    ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ))
  have key : ∀ (c : Σ Y : Over S, Y ⟶ masterBlowup X.over I) (V : SmoothProjectiveComplexVariety)
      (i : V.over ⟶ masterBlowup X.over I), c = ⟨V.over, i⟩ →
      letI : MulAction ℂˣ (ComplexPoint V.over) :=
        Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint V.over))
      letI : ContinuousSMul ℂˣ (ComplexPoint V.over) :=
        trivialTorusAction_continuousSMul (ComplexPoint V.over)
      ∀ hi : ∀ (t : ℂˣ) (x : ComplexPoint V.over),
          Point.continuousMap (Y := (W[X, I]).over) i (t • x) =
            t • Point.continuousMap (Y := (W[X, I]).over) i x,
      localizedBorelPullback (R := ℂ) (Point.continuousMap (Y := (W[X, I]).over) i) hi
        ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ)) = 0 →
      ∃ (V : SmoothProjectiveComplexVariety) (e : V.over ≅ c.1),
        letI : MulAction ℂˣ (ComplexPoint V.over) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint V.over))
        letI : ContinuousSMul ℂˣ (ComplexPoint V.over) :=
          trivialTorusAction_continuousSMul (ComplexPoint V.over)
        ∃ hw : ∀ (t : ℂˣ) (x : ComplexPoint V.over),
            Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ c.2) (t • x) =
              t • Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ c.2) x,
          borelCohomologyRingPullback (R := ℂ)
            (Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ c.2)) hw b = 0 := by
    rintro _ V i rfl
    letI : MulAction ℂˣ (ComplexPoint V.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint V.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint V.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint V.over)
    intro hi h
    have hmove : ∀ m : V.over ⟶ masterBlowup X.over I, m = i →
        ∃ hw : ∀ (t : ℂˣ) (x : ComplexPoint V.over),
            Point.continuousMap (Y := (W[X, I]).over) m (t • x) =
              t • Point.continuousMap (Y := (W[X, I]).over) m x,
          borelCohomologyRingPullback (R := ℂ)
            (Point.continuousMap (Y := (W[X, I]).over) m) hw b = 0 := by
      rintro _ rfl
      exact ⟨hi, borelCohomologyRingPullback_eq_zero_of_localized (fun _ _ => rfl) _ hi b h⟩
    exact ⟨V, Iso.refl _, hmove _ (Category.id_comp i)⟩
  fin_cases ℓ
  · have h := hs.1 (fun h0 => hℓj h0.symm)
    rw [hr] at h
    exact key _ X g.infinityComponent (seidelMasterComponent_eq g .X) _ h
  · have h := hs.2.1 (fun h0 => hℓj h0.symm)
    rw [hr] at h
    haveI : IsProjective (I.subschemeι ≫ X.over.hom) :=
      closedSubscheme_isProjective ℂ X.over.hom I.subschemeι
    exact key _ ⟨I.subscheme, I.subschemeι ≫ X.over.hom⟩ g.centerComponent
      (seidelMasterComponent_eq g .Z) _ h
  · have h := hs.2.2 (fun h0 => hℓj h0.symm)
    rw [hr] at h
    obtain ⟨V, hV⟩ := exists_smoothProjective_blowup X I
      (p ≫ eqToHom (seidelMasterComponent_scheme g .Xt))
    have hgen : ∀ (Y : Over S) (hY : V.over = Y) (i : Y ⟶ masterBlowup X.over I),
        letI : MulAction ℂˣ (ComplexPoint Y) :=
          Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Y))
        letI : ContinuousSMul ℂˣ (ComplexPoint Y) :=
          trivialTorusAction_continuousSMul (ComplexPoint Y)
        ∀ hi : ∀ (t : ℂˣ) (x : ComplexPoint Y),
          Point.continuousMap (Y := (W[X, I]).over) i (t • x) =
            t • Point.continuousMap (Y := (W[X, I]).over) i x,
        localizedBorelPullback (R := ℂ) (Point.continuousMap (Y := (W[X, I]).over) i) hi
          ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ)) = 0 →
        ∃ (i' : V.over ⟶ masterBlowup X.over I), (⟨Y, i⟩ : Σ Y : Over S, Y ⟶ masterBlowup X.over I) =
            ⟨V.over, i'⟩ ∧
          letI : MulAction ℂˣ (ComplexPoint V.over) :=
            Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint V.over))
          letI : ContinuousSMul ℂˣ (ComplexPoint V.over) :=
            trivialTorusAction_continuousSMul (ComplexPoint V.over)
          ∃ hi' : ∀ (t : ℂˣ) (x : ComplexPoint V.over),
              Point.continuousMap (Y := (W[X, I]).over) i' (t • x) =
                t • Point.continuousMap (Y := (W[X, I]).over) i' x,
            localizedBorelPullback (R := ℂ) (Point.continuousMap (Y := (W[X, I]).over) i') hi'
              ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ)) = 0 := by
      rintro _ rfl i
      exact fun hi h => ⟨i, rfl, hi, h⟩
    obtain ⟨i', hi', hi'', h'⟩ := hgen _ hV g.special _ h
    exact key _ V i' ((seidelMasterComponent_eq g .Xt).trans hi') hi'' h'

end HodgeAtoms
