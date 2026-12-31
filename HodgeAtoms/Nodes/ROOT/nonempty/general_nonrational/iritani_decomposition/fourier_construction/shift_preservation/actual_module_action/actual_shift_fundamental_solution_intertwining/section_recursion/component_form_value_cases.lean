module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_value_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_value_factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_value_assemble
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_value_forms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_value_divisor
import HodgeAtoms.Nodes.def.iritani.seidel_section_factor_shift_comparison.eulerFactorComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.xt_eval.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_x_weight.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterFixedNormalZ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterFixedNormalXt_normal
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.centerFactor
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.normalFactorValues
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.unit_val
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.change.bf02a1598ebfa9f7b92ec05b.shift_module_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.smoothCenterBlowupVariety_over

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over

-- `ν` is the rational image of a scalar plus a nilpotent class, and specialises at `(c₁, c₂)` to
-- the Euler value of `U` at `a c₁ + c c₂`.
local notation "Fac[" F "," h "," ν "," U "," a "," c "]" =>
  ∃ (nu tau : BorelLoopCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over F)) ℂ)
    (d : MvPolynomial Bool ℂ) (N : ℕ),
    ν = borelLoopToRational (ComplexPoint (SmoothProjectiveComplexVariety.over F)) nu ∧
    nu = algebraMap (MvPolynomial Bool ℂ)
      (BorelLoopCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over F)) ℂ) d + tau ∧
    tau ^ N = 0 ∧ d ≠ 0 ∧ (∃ m : ℕ, d.IsHomogeneous m) ∧
    ∀ c₁ c₂ : ℤ, seidelSpecHom (ComplexPoint (SmoothProjectiveComplexVariety.over F)) h c₁ c₂ nu =
      seidelEulerVal F U (((a * c₁ + c * c₂ : ℤ)) : ℂ)
local notation "Hc[" F "]" => fun n : ℕ =>
  ((TopCat.of (ComplexPoint (SmoothProjectiveComplexVariety.over F))).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)
local notation "ZF[" X "," I "," hp "]" =>
  ({ scheme := (Scheme.IdealSheafData.subscheme I)
     isIntegral := inferInstance
     structureMap := (Scheme.IdealSheafData.subschemeι I) ≫
       (Comma.hom (SmoothProjectiveComplexVariety.over X))
     smooth := inferInstance
     projective := hp } : SmoothProjectiveComplexVariety)
local notation "BF[" X "," I "," hi "," hs "," hp "]" =>
  ({ scheme := (Scheme.IdealSheafData.blowUp I)
     isIntegral := hi
     structureMap := (Scheme.IdealSheafData.blowUpπ I) ≫
       (Comma.hom (SmoothProjectiveComplexVariety.over X))
     smooth := hs
     projective := hp } : SmoothProjectiveComplexVariety)

/-- A combination of `λ` and `z` as a line factor with zero divisor. -/
theorem seidelLineFactor_zero (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (htriv : ∀ (t : ℂˣ) (x : Y), t • x = x) (a c : ℤ) :
    (a : ℂ) • localizedLambda Y + (c : ℂ) • localizedZ Y =
      -(trivialActionLocalizedHom Y htriv ((1 : A) ⊗ₜ[ℂ]
          (DirectSum.of (fun n : ℕ => ((TopCat.of Y).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2 0 : OrdinaryCohomologyRing Y ℂ))) +
        (a : ℂ) • localizedLambda Y + (c : ℂ) • localizedZ Y := by
  rw [map_zero, TensorProduct.tmul_zero, map_zero, neg_zero, zero_add]

/-- The infinity normal factor belongs to the trivial line. -/
theorem seidelFactor_X (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    Fac[X, (fun _ _ => rfl), (seidelNormalFactorXUnit X.over I r hr hcodim g c).val.val,
      (FiniteLocallyFreeSheaf.free X.scheme PUnit), (-1), c] := by
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  obtain ⟨nu, tau, d, N, h, rest⟩ := seidelFactor_line X (fun _ _ => rfl)
    (FiniteLocallyFreeSheaf.free X.scheme PUnit) 0
    (fun t => by rw [seidelEulerVal_free_punit, map_zero, sub_zero]) (-1) c (by norm_num)
  refine ⟨nu, tau, d, N, Eq.trans ?_ h, rest⟩
  refine ((seidelNormalFactorXUnit_val X.over I r hr hcodim g c).trans
    (masterNormalFactorX_def X.over c)).trans
    (Eq.trans ?_ (seidelLineFactor_zero (ComplexPoint X.over) (fun _ _ => rfl) (-1) c))
  rw [Int.cast_neg, Int.cast_one]
  exact congrArg (· + (c : ℂ) • localizedZ (ComplexPoint X.over))
    ((zero_sub _).trans (neg_one_smul ℂ _).symm)

/-- The positive centre normal factor belongs to the trivial line. -/
theorem seidelFactor_ZPos (hp : IsProjective (I.subschemeι ≫ X.over.hom)) (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint ZF[X,I,hp].over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint ZF[X,I,hp].over))
    letI : ContinuousSMul ℂˣ (ComplexPoint ZF[X,I,hp].over) :=
      trivialTorusAction_continuousSMul (ComplexPoint ZF[X,I,hp].over)
    Fac[ZF[X,I,hp], (fun _ _ => rfl),
      (seidelNormalFactorZPosUnit X.over I r hr hcodim g c).val.val,
      (FiniteLocallyFreeSheaf.free I.subscheme PUnit), 1, c] := by
  letI : MulAction ℂˣ (ComplexPoint ZF[X,I,hp].over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint ZF[X,I,hp].over))
  letI : ContinuousSMul ℂˣ (ComplexPoint ZF[X,I,hp].over) :=
    trivialTorusAction_continuousSMul (ComplexPoint ZF[X,I,hp].over)
  obtain ⟨nu, tau, d, N, h, rest⟩ := seidelFactor_line ZF[X,I,hp] (fun _ _ => rfl)
    (FiniteLocallyFreeSheaf.free I.subscheme PUnit) 0
    (fun t => by rw [map_zero, sub_zero]; exact seidelEulerVal_free_punit ZF[X,I,hp] t)
    1 c (by norm_num)
  refine ⟨nu, tau, d, N, Eq.trans ?_ h, rest⟩
  refine ((seidelNormalFactorZPosUnit_val X.over I r hr hcodim g c).trans
    (masterNormalFactorZPos_def X.over I c)).trans
    (Eq.trans ?_ (seidelLineFactor_zero (ComplexPoint ZF[X,I,hp].over) (fun _ _ => rfl) 1 c))
  rw [Int.cast_one, one_smul]

/-- The negative centre normal factor belongs to the normal bundle of the centre. -/
theorem seidelFactor_ZNeg (hp : IsProjective (I.subschemeι ≫ X.over.hom))
    (N : FiniteLocallyFreeSheaf.FixedRank I.subscheme r)
    (e : N.obj.obj ≅ SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj) (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint ZF[X,I,hp].over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint ZF[X,I,hp].over))
    letI : ContinuousSMul ℂˣ (ComplexPoint ZF[X,I,hp].over) :=
      trivialTorusAction_continuousSMul (ComplexPoint ZF[X,I,hp].over)
    Fac[ZF[X,I,hp], (fun _ _ => rfl),
      (seidelNormalFactorZNegUnit X.over I r hr hcodim g c).val.val, N.1, (-1), c] := by
  letI : MulAction ℂˣ (ComplexPoint ZF[X,I,hp].over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint ZF[X,I,hp].over))
  letI : ContinuousSMul ℂˣ (ComplexPoint ZF[X,I,hp].over) :=
    trivialTorusAction_continuousSMul (ComplexPoint ZF[X,I,hp].over)
  obtain ⟨nu, tau, d, n, h, rest⟩ := seidelFactor_neg ZF[X,I,hp] (fun _ _ => rfl) r N c
  refine ⟨nu, tau, d, n, Eq.trans ?_ h, rest⟩
  exact ((seidelNormalFactorZNegUnit_val_of_iso X.over I r hr hcodim g c N e).trans
    (masterNormalFactorZNeg_singular_eq_algebraic ZF[X,I,hp] r N c).symm).trans
    (seidelNormalFactorZNeg_eq (ComplexPoint ZF[X,I,hp].over) r _ c)

/-- The special normal factor belongs to the exceptional Cartier line. -/
theorem seidelFactor_Xt (hi : IsIntegral I.blowUp) (hs : Smooth (I.blowUpπ ≫ X.over.hom))
    (hp : IsProjective (I.blowUpπ ≫ X.over.hom)) (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint BF[X,I,hi,hs,hp].over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint BF[X,I,hi,hs,hp].over))
    letI : ContinuousSMul ℂˣ (ComplexPoint BF[X,I,hi,hs,hp].over) :=
      trivialTorusAction_continuousSMul (ComplexPoint BF[X,I,hi,hs,hp].over)
    Fac[BF[X,I,hi,hs,hp], (fun _ _ => rfl),
      (seidelNormalFactorXtUnit X.over I r hr hcodim g c).val.val,
      ((InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj
        g.ordinaryCartier.toInvertibleSheaf), 1, c] := by
  letI : MulAction ℂˣ (ComplexPoint BF[X,I,hi,hs,hp].over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint BF[X,I,hi,hs,hp].over))
  letI : ContinuousSMul ℂˣ (ComplexPoint BF[X,I,hi,hs,hp].over) :=
    trivialTorusAction_continuousSMul (ComplexPoint BF[X,I,hi,hs,hp].over)
  obtain ⟨nu, tau, d, N, h, rest⟩ := seidelFactor_line BF[X,I,hi,hs,hp] (fun _ _ => rfl)
    ((InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj g.ordinaryCartier.toInvertibleSheaf)
    (masterExceptionalDivisorClass X.over I g)
    (fun t => by
      rw [seidelExceptionalDivisorClass_eq BF[X,I,hi,hs,hp] X.over I rfl g]
      exact seidelEulerVal_line BF[X,I,hi,hs,hp] g.ordinaryCartier.toInvertibleSheaf t)
    1 c (by norm_num)
  refine ⟨nu, tau, d, N, Eq.trans ?_ h, rest⟩
  refine ((seidelNormalFactorXtUnit_val X.over I r hr hcodim g c).trans
    (embedOrdinaryToLocalized_spec.2.2 X.over I g c)).trans ?_
  rw [Int.cast_one, one_smul]
  exact congrArg (fun z => -z + _ + _) (embedOrdinaryToLocalized_spec.1 _ _)

include hr hcodim in
/-- The centre as a smooth projective variety with its normal weight decomposition. -/
theorem seidelCenter_normal :
    ∃ (hp : IsProjective (I.subschemeι ≫ X.over.hom))
      (N : FiniteLocallyFreeSheaf.FixedRank I.subscheme r)
      (_ : N.obj.obj ≅ SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj),
      letI : ModObj (T).X (W[X, I]).over := g.action
      IsNormalWeightDecomposition W[X, I] ZF[X,I,hp] g.centerComponent {-1, 1}
        (fun α => if α.1 = -1 then N.1 else FiniteLocallyFreeSheaf.free I.subscheme PUnit) := by
  letI : ModObj (T).X (W[X, I]).over := g.action
  have h := (masterFixedNormalZ X I r hr hcodim g).2
  refine ⟨(masterCenterNormalData X I r hr hcodim).1.projective,
    (masterCenterNormalData X I r hr hcodim).2.2.2.2.2.2.1,
    (masterCenterNormalData X I r hr hcodim).2.2.2.2.2.2.2.1, ?_⟩
  have key : ∀ (i : (masterCenterNormalData X I r hr hcodim).1.over ⟶ (W[X, I]).over)
      (_ : i = g.centerComponent),
      IsNormalWeightDecomposition W[X, I] (masterCenterNormalData X I r hr hcodim).1 i {-1, 1}
        (fun α => if α.1 = -1 then (masterCenterNormalData X I r hr hcodim).2.2.2.2.2.2.1.1
          else FiniteLocallyFreeSheaf.free _ PUnit) →
      IsNormalWeightDecomposition W[X, I] (masterCenterNormalData X I r hr hcodim).1
        g.centerComponent {-1, 1}
        (fun α => if α.1 = -1 then (masterCenterNormalData X I r hr hcodim).2.2.2.2.2.2.1.1
          else FiniteLocallyFreeSheaf.free _ PUnit) := by
    rintro _ rfl h
    exact h
  exact key _ (Category.id_comp _) h

include hr hcodim in
/-- The special component as a smooth projective variety with its normal weight decomposition. -/
theorem seidelSpecial_normal :
    ∃ (hi : IsIntegral I.blowUp) (hs : Smooth (I.blowUpπ ≫ X.over.hom))
      (hp : IsProjective (I.blowUpπ ≫ X.over.hom)),
      letI : ModObj (T).X (W[X, I]).over := g.action
      IsNormalWeightDecomposition W[X, I] BF[X,I,hi,hs,hp] g.special {1}
        (fun _ => (InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj
          g.ordinaryCartier.toInvertibleSheaf) :=
  ⟨(smoothCenterBlowupVariety X I r hr hcodim).isIntegral,
    (smoothCenterBlowupVariety X I r hr hcodim).smooth,
    (smoothCenterBlowupVariety X I r hr hcodim).projective,
    masterFixedNormalXt_normal X I r hr hcodim g⟩

/-- The infinity component case of `seidelComponentForm_value`. -/
theorem seidelComponentForm_value_X (k : ℤ) (hk : k = -1 ∨ k = 1) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃ (F₁ : SmoothProjectiveComplexVariety) (e : F₁.over ≅ X.over)
      (Wt : Finset ℤ) (_ : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F₁.scheme),
    (letI : ModObj (T).X (W[X, I]).over := g.action;
      IsNormalWeightDecomposition W[X, I] F₁ (e.hom ≫ g.infinityComponent) Wt V) ∧
    letI : MulAction ℂˣ (ComplexPoint F₁.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F₁.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F₁.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F₁.over)
    ∃ hw : ∀ (t : ℂˣ) (x : ComplexPoint F₁.over),
        Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ g.infinityComponent) (t • x) =
          t • Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ g.infinityComponent) x,
    let res := fun a : BorelCohomologyRing F[X, I] ℂ =>
      (borelTrivialActionPolynomialEquiv (ComplexPoint F₁.over) (fun _ _ => rfl)).symm
        (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ g.infinityComponent)) hw a)
    ∀ a b : BorelCohomologyRing F[X, I] ℂ,
    ∃ den num exc : P, exc ≠ 0 ∧ IsUnit (algebraMap P A den) ∧
      algebraMap P A den * seidelComponentForm X I r hr hcodim g k
        ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))
        ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ)) 0 =
        algebraMap P A num ∧
      ∀ c₁ c₂ : ℤ,
      let ev := MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ))
      ev exc ≠ 0 →
      ∀ q : Polynomial (QRR.CohomologyRing F₁),
        q.toLaurent = gradedBundleEquivariantEulerClass F₁ (seidelSectionWeightSet k c₁ c₂)
          (seidelSectionBundle V k c₁ c₂) →
      ∃ u : QRR.CohomologyRing F₁,
        u * q.eval 1 =
          ((c₂ : ℂ) • (res a).eval (algebraMap ℂ _ (c₁ : ℂ))) *
            ((-c₂ : ℂ) • (res b).eval (algebraMap ℂ _ ((c₁ - k * c₂ : ℤ) : ℂ))) ∧
        ev den * QRR.cohomologyForm F₁ u = ev num := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  have hw : ∀ (t : ℂˣ) (x : ComplexPoint X.over),
      Point.continuousMap (Y := (W[X, I]).over) g.infinityComponent (t • x) =
        t • Point.continuousMap (Y := (W[X, I]).over) g.infinityComponent x :=
    masterFixedInclusion_equivariant g (Limits.coprod.inl ≫ Limits.coprod.inl) (iF := g.infinityComponent) (by simp)
  have hN := masterFixedNormalX_weightDecomposition X I r hr hcodim g
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  have hINT : ∀ (s : A) (x : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ),
      masterComponentIntegralX X (trivialActionLocalizedHom (ComplexPoint X.over) (fun _ _ => rfl) (s ⊗ₜ[ℂ] x)) =
        s * algebraMap ℂ A (QRR.cohomologyForm X x) := fun s x =>
    (masterComponentIntegralX_trivialAction X s x).trans (congrArg (fun t => s * algebraMap ℂ A t)
      (seidelCohomologyForm_eq_ordinaryIntegral X (TopologicalSpace.dim X.scheme) x).symm)
  have hone : Ring.inverse ((1 : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ) * 1) =
      Ring.inverse 1 * Ring.inverse 1 := by simp
  have hone' : (1 : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ) =
      Ring.inverse (1 * 1) := by simp
  rcases hk with rfl | rfl
  · exact seidelComponentForm_value_of_factors X I r hr hcodim g (-1) (Or.inl rfl) 0
      X {-1} (by simp) (fun _ => FiniteLocallyFreeSheaf.free X.scheme PUnit)
      (FiniteLocallyFreeSheaf.free X.scheme PUnit) (Or.inl ⟨by simp, rfl⟩) g.infinityComponent
      (masterComponentIntegralX X) 
      (seidelNormalFactorXUnit X.over I r hr hcodim g 0).val.val
      (seidelNormalFactorXUnit X.over I r hr hcodim g (-1)).val.val
      hN hw hINT ((seidelCentralUnits_inverse _ _).2) (seidelFactor_X X I r hr hcodim g 0) (seidelFactor_X X I r hr hcodim g (-1))
      (fun a b => (seidelComponentForm_const_X X I r hr hcodim g (-1) hw a b).trans
        (congrArg (fun z => masterComponentIntegralX X (_ * z * _)) ((if_pos rfl).trans (seidelCentralUnits_inverse _ _).1)))
  · exact seidelComponentForm_value_of_factors X I r hr hcodim g 1 (Or.inr rfl) 0
      X {-1} (by simp) (fun _ => FiniteLocallyFreeSheaf.free X.scheme PUnit)
      (FiniteLocallyFreeSheaf.free X.scheme PEmpty) (Or.inr ⟨by simp, rfl⟩) g.infinityComponent
      (masterComponentIntegralX X) (1 : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ) (1 : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)
      hN hw hINT (hone) (seidelFactor_one X (fun _ _ => rfl) 1 0) (seidelFactor_one X (fun _ _ => rfl) 1 (-1))
      (fun a b => (seidelComponentForm_const_X X I r hr hcodim g 1 hw a b).trans
        (congrArg (fun z => masterComponentIntegralX X (_ * z * _)) ((if_neg (by norm_num)).trans hone')))

/-- The centre component case of `seidelComponentForm_value`. -/
theorem seidelComponentForm_value_Z (k : ℤ) (hk : k = -1 ∨ k = 1) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃ (F₁ : SmoothProjectiveComplexVariety) (e : F₁.over ≅ (Over.mk (I.subschemeι ≫ X.over.hom)))
      (Wt : Finset ℤ) (_ : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F₁.scheme),
    (letI : ModObj (T).X (W[X, I]).over := g.action;
      IsNormalWeightDecomposition W[X, I] F₁ (e.hom ≫ g.centerComponent) Wt V) ∧
    letI : MulAction ℂˣ (ComplexPoint F₁.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F₁.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F₁.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F₁.over)
    ∃ hw : ∀ (t : ℂˣ) (x : ComplexPoint F₁.over),
        Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ g.centerComponent) (t • x) =
          t • Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ g.centerComponent) x,
    let res := fun a : BorelCohomologyRing F[X, I] ℂ =>
      (borelTrivialActionPolynomialEquiv (ComplexPoint F₁.over) (fun _ _ => rfl)).symm
        (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ g.centerComponent)) hw a)
    ∀ a b : BorelCohomologyRing F[X, I] ℂ,
    ∃ den num exc : P, exc ≠ 0 ∧ IsUnit (algebraMap P A den) ∧
      algebraMap P A den * seidelComponentForm X I r hr hcodim g k
        ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))
        ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ)) 1 =
        algebraMap P A num ∧
      ∀ c₁ c₂ : ℤ,
      let ev := MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ))
      ev exc ≠ 0 →
      ∀ q : Polynomial (QRR.CohomologyRing F₁),
        q.toLaurent = gradedBundleEquivariantEulerClass F₁ (seidelSectionWeightSet k c₁ c₂)
          (seidelSectionBundle V k c₁ c₂) →
      ∃ u : QRR.CohomologyRing F₁,
        u * q.eval 1 =
          ((c₂ : ℂ) • (res a).eval (algebraMap ℂ _ (c₁ : ℂ))) *
            ((-c₂ : ℂ) • (res b).eval (algebraMap ℂ _ ((c₁ - k * c₂ : ℤ) : ℂ))) ∧
        ev den * QRR.cohomologyForm F₁ u = ev num := by
  obtain ⟨hp, N, e, hN⟩ := seidelCenter_normal X I r hr hcodim g
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint ZF[X,I,hp].over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint ZF[X,I,hp].over))
  letI : ContinuousSMul ℂˣ (ComplexPoint ZF[X,I,hp].over) :=
    trivialTorusAction_continuousSMul (ComplexPoint ZF[X,I,hp].over)
  have hw : ∀ (t : ℂˣ) (x : ComplexPoint ZF[X,I,hp].over),
      Point.continuousMap (Y := (W[X, I]).over) g.centerComponent (t • x) =
        t • Point.continuousMap (Y := (W[X, I]).over) g.centerComponent x :=
    masterFixedInclusion_equivariant g (Limits.coprod.inr) (iF := g.centerComponent) (by simp)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) ZF[X,I,hp].over.hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  have hINT : ∀ (s : A) (x : OrdinaryCohomologyRing (ComplexPoint ZF[X,I,hp].over) ℂ),
      masterComponentIntegralZ X I (trivialActionLocalizedHom (ComplexPoint ZF[X,I,hp].over) (fun _ _ => rfl) (s ⊗ₜ[ℂ] x)) =
        s * algebraMap ℂ A (QRR.cohomologyForm ZF[X,I,hp] x) := fun s x =>
    (masterComponentIntegralZ_trivialAction X I s x).trans (congrArg (fun t => s * algebraMap ℂ A t)
      (seidelCohomologyForm_eq_ordinaryIntegral ZF[X,I,hp] (TopologicalSpace.dim I.subscheme) x).symm)
  have hone : Ring.inverse ((1 : LocalizedBorelLoopCohomology (ComplexPoint ZF[X,I,hp].over) ℂ) * 1) =
      Ring.inverse 1 * Ring.inverse 1 := by simp
  have hone' : (1 : LocalizedBorelLoopCohomology (ComplexPoint ZF[X,I,hp].over) ℂ) =
      Ring.inverse (1 * 1) := by simp
  rcases hk with rfl | rfl
  · exact seidelComponentForm_value_of_factors X I r hr hcodim g (-1) (Or.inl rfl) 1
      ZF[X,I,hp] {-1, 1} (Finset.Subset.refl _) (fun α => if α.1 = -1 then N.1 else FiniteLocallyFreeSheaf.free I.subscheme PUnit)
      N.1 (Or.inl ⟨by simp, if_pos rfl⟩) g.centerComponent
      (masterComponentIntegralZ X I) 
      (seidelNormalFactorZNegUnit X.over I r hr hcodim g 0).val.val
      (seidelNormalFactorZNegUnit X.over I r hr hcodim g (-1)).val.val
      hN hw hINT ((seidelCentralUnits_inverse _ _).2) (seidelFactor_ZNeg X I r hr hcodim g hp N e 0) (seidelFactor_ZNeg X I r hr hcodim g hp N e (-1))
      (fun a b => (seidelComponentForm_const_Z X I r hr hcodim g (-1) hw a b).trans
        (congrArg (fun z => masterComponentIntegralZ X I (_ * z * _)) ((if_pos rfl).trans (seidelCentralUnits_inverse _ _).1)))
  · exact seidelComponentForm_value_of_factors X I r hr hcodim g 1 (Or.inr rfl) 1
      ZF[X,I,hp] {-1, 1} (Finset.Subset.refl _) (fun α => if α.1 = -1 then N.1 else FiniteLocallyFreeSheaf.free I.subscheme PUnit)
      (FiniteLocallyFreeSheaf.free I.subscheme PUnit) (Or.inl ⟨by simp, if_neg (by norm_num)⟩) g.centerComponent
      (masterComponentIntegralZ X I) 
      (seidelNormalFactorZPosUnit X.over I r hr hcodim g 0).val.val
      (seidelNormalFactorZPosUnit X.over I r hr hcodim g (-1)).val.val
      hN hw hINT ((seidelCentralUnits_inverse _ _).2) (seidelFactor_ZPos X I r hr hcodim g hp 0) (seidelFactor_ZPos X I r hr hcodim g hp (-1))
      (fun a b => (seidelComponentForm_const_Z X I r hr hcodim g 1 hw a b).trans
        (congrArg (fun z => masterComponentIntegralZ X I (_ * z * _)) ((if_neg (by norm_num)).trans (seidelCentralUnits_inverse _ _).1)))

/-- The special component case of `seidelComponentForm_value`. -/
theorem seidelComponentForm_value_Xt (k : ℤ) (hk : k = -1 ∨ k = 1) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃ (F₁ : SmoothProjectiveComplexVariety) (e : F₁.over ≅ (Over.mk (I.blowUpπ ≫ X.over.hom)))
      (Wt : Finset ℤ) (_ : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F₁.scheme),
    (letI : ModObj (T).X (W[X, I]).over := g.action;
      IsNormalWeightDecomposition W[X, I] F₁ (e.hom ≫ g.special) Wt V) ∧
    letI : MulAction ℂˣ (ComplexPoint F₁.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F₁.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F₁.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F₁.over)
    ∃ hw : ∀ (t : ℂˣ) (x : ComplexPoint F₁.over),
        Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ g.special) (t • x) =
          t • Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ g.special) x,
    let res := fun a : BorelCohomologyRing F[X, I] ℂ =>
      (borelTrivialActionPolynomialEquiv (ComplexPoint F₁.over) (fun _ _ => rfl)).symm
        (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ g.special)) hw a)
    ∀ a b : BorelCohomologyRing F[X, I] ℂ,
    ∃ den num exc : P, exc ≠ 0 ∧ IsUnit (algebraMap P A den) ∧
      algebraMap P A den * seidelComponentForm X I r hr hcodim g k
        ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))
        ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ)) 2 =
        algebraMap P A num ∧
      ∀ c₁ c₂ : ℤ,
      let ev := MvPolynomial.eval (fun i : Bool => if i then (c₁ : ℂ) else (c₂ : ℂ))
      ev exc ≠ 0 →
      ∀ q : Polynomial (QRR.CohomologyRing F₁),
        q.toLaurent = gradedBundleEquivariantEulerClass F₁ (seidelSectionWeightSet k c₁ c₂)
          (seidelSectionBundle V k c₁ c₂) →
      ∃ u : QRR.CohomologyRing F₁,
        u * q.eval 1 =
          ((c₂ : ℂ) • (res a).eval (algebraMap ℂ _ (c₁ : ℂ))) *
            ((-c₂ : ℂ) • (res b).eval (algebraMap ℂ _ ((c₁ - k * c₂ : ℤ) : ℂ))) ∧
        ev den * QRR.cohomologyForm F₁ u = ev num := by
  obtain ⟨hi, hs, hp, hN⟩ := seidelSpecial_normal X I r hr hcodim g
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint BF[X,I,hi,hs,hp].over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint BF[X,I,hi,hs,hp].over))
  letI : ContinuousSMul ℂˣ (ComplexPoint BF[X,I,hi,hs,hp].over) :=
    trivialTorusAction_continuousSMul (ComplexPoint BF[X,I,hi,hs,hp].over)
  have hw : ∀ (t : ℂˣ) (x : ComplexPoint BF[X,I,hi,hs,hp].over),
      Point.continuousMap (Y := (W[X, I]).over) g.special (t • x) =
        t • Point.continuousMap (Y := (W[X, I]).over) g.special x :=
    masterFixedInclusion_equivariant g (Limits.coprod.inr ≫ Limits.coprod.inl) (iF := g.special) (by simp)
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) BF[X,I,hi,hs,hp].over.hom :=
    haveI : SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) X.over.hom :=
      SmoothOfRelativeDimension.of_isIntegral X.over.hom
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom (TopologicalSpace.dim X.scheme) I
  have hINT : ∀ (s : A) (x : OrdinaryCohomologyRing (ComplexPoint BF[X,I,hi,hs,hp].over) ℂ),
      masterComponentIntegralXt X I (trivialActionLocalizedHom (ComplexPoint BF[X,I,hi,hs,hp].over) (fun _ _ => rfl) (s ⊗ₜ[ℂ] x)) =
        s * algebraMap ℂ A (QRR.cohomologyForm BF[X,I,hi,hs,hp] x) := fun s x =>
    (masterComponentIntegralXt_trivialAction X I s x).trans (congrArg (fun t => s * algebraMap ℂ A t)
      (seidelCohomologyForm_eq_ordinaryIntegral BF[X,I,hi,hs,hp] (TopologicalSpace.dim X.scheme) x).symm)
  have hone : Ring.inverse ((1 : LocalizedBorelLoopCohomology (ComplexPoint BF[X,I,hi,hs,hp].over) ℂ) * 1) =
      Ring.inverse 1 * Ring.inverse 1 := by simp
  have hone' : (1 : LocalizedBorelLoopCohomology (ComplexPoint BF[X,I,hi,hs,hp].over) ℂ) =
      Ring.inverse (1 * 1) := by simp
  rcases hk with rfl | rfl
  · exact seidelComponentForm_value_of_factors X I r hr hcodim g (-1) (Or.inl rfl) 2
      BF[X,I,hi,hs,hp] {1} (by simp) (fun _ => (InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj
        g.ordinaryCartier.toInvertibleSheaf)
      (FiniteLocallyFreeSheaf.free I.blowUp PEmpty) (Or.inr ⟨by simp, rfl⟩) g.special
      (masterComponentIntegralXt X I) (1 : LocalizedBorelLoopCohomology (ComplexPoint BF[X,I,hi,hs,hp].over) ℂ) (1 : LocalizedBorelLoopCohomology (ComplexPoint BF[X,I,hi,hs,hp].over) ℂ)
      hN hw hINT (hone) (seidelFactor_one BF[X,I,hi,hs,hp] (fun _ _ => rfl) (-1) 0) (seidelFactor_one BF[X,I,hi,hs,hp] (fun _ _ => rfl) (-1) (-1))
      (fun a b => (seidelComponentForm_const_Xt X I r hr hcodim g (-1) hw a b).trans
        (congrArg (fun z => masterComponentIntegralXt X I (_ * z * _)) ((if_pos rfl).trans hone')))
  · exact seidelComponentForm_value_of_factors X I r hr hcodim g 1 (Or.inr rfl) 2
      BF[X,I,hi,hs,hp] {1} (by simp) (fun _ => (InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj
        g.ordinaryCartier.toInvertibleSheaf)
      ((InvertibleSheaf.toFiniteLocallyFree I.blowUp).obj g.ordinaryCartier.toInvertibleSheaf) (Or.inl ⟨by simp, rfl⟩) g.special
      (masterComponentIntegralXt X I) 
      (seidelNormalFactorXtUnit X.over I r hr hcodim g 0).val.val
      (seidelNormalFactorXtUnit X.over I r hr hcodim g (-1)).val.val
      hN hw hINT ((seidelCentralUnits_inverse _ _).2) (seidelFactor_Xt X I r hr hcodim g hi hs hp 0) (seidelFactor_Xt X I r hr hcodim g hi hs hp (-1))
      (fun a b => (seidelComponentForm_const_Xt X I r hr hcodim g 1 hw a b).trans
        (congrArg (fun z => masterComponentIntegralXt X I (_ * z * _)) ((if_neg (by norm_num)).trans (seidelCentralUnits_inverse _ _).1)))

end HodgeAtoms
