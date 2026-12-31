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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_value_key
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.change.bf02a1598ebfa9f7b92ec05b.shift_module_action.api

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

/-- Euler values are central. -/
theorem seidelEulerVal_commute (F : SmoothProjectiveComplexVariety)
    (U : FiniteLocallyFreeSheaf F.scheme) (t : ℂ)
    (x : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) :
    seidelEulerVal F U t * x = x * seidelEulerVal F U t := by
  rw [seidelEulerVal_eq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, seidelOrdinary_even_commute F i _ x]

/-- The value of a component form from its two normal factors, both belonging to the normal
summand of weight `k`. -/
theorem seidelComponentForm_value_of_factors (k : ℤ) (hk : k = -1 ∨ k = 1) (j : Fin 3)
    (F : SmoothProjectiveComplexVariety) (Wt : Finset ℤ) (hWt : Wt ⊆ {-1, 1})
    (V : Wt → FiniteLocallyFreeSheaf F.scheme) (U : FiniteLocallyFreeSheaf F.scheme)
    (hU : (∃ h : k ∈ Wt, V ⟨k, h⟩ = U) ∨
      (k ∉ Wt ∧ FiniteLocallyFreeSheaf.free F.scheme PEmpty = U))
    (i : F.over ⟶ (W[X, I]).over) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    ∀ (INT : LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ →ₗ[A] A)
      (ν₀ ν₁ : LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ)
      (hN : letI : ModObj (T).X (W[X, I]).over := g.action;
        IsNormalWeightDecomposition W[X, I] F i Wt V)
      (hw : ∀ (t : ℂˣ) (x : ComplexPoint F.over),
        Point.continuousMap (Y := (W[X, I]).over) i (t • x) =
          t • Point.continuousMap (Y := (W[X, I]).over) i x)
      (hINT : ∀ (s : A) (x : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ),
        INT (trivialActionLocalizedHom (ComplexPoint F.over) (fun _ _ => rfl) (s ⊗ₜ[ℂ] x)) =
          s * algebraMap ℂ A (QRR.cohomologyForm F x))
      (hν : Ring.inverse (ν₀ * ν₁) = Ring.inverse ν₀ * Ring.inverse ν₁)
      (h₀ : Fac[F, (fun _ _ => rfl), ν₀, U, k, 0])
      (h₁ : Fac[F, (fun _ _ => rfl), ν₁, U, k, (-1)])
      (hform : ∀ a b : BorelCohomologyRing F[X, I] ℂ,
        seidelComponentForm X I r hr hcodim g k
            ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))
            ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ)) j =
          INT (borelLoopToRational (ComplexPoint F.over) (Polynomial.C (borelCohomologyRingPullback
              (Point.continuousMap (Y := (W[X, I]).over) i) hw a)) *
            Ring.inverse (ν₀ * ν₁) *
            localizedBorelTranslate (ComplexPoint F.over) (fun _ _ => rfl) k
              (localizedBorelLoopFlip (ComplexPoint F.over)
                (borelLoopToRational (ComplexPoint F.over) (Polynomial.C
                  (borelCohomologyRingPullback
                    (Point.continuousMap (Y := (W[X, I]).over) i) hw b)))))),
    ∃ (F₁ : SmoothProjectiveComplexVariety) (e : F₁.over ≅ F.over)
      (Wt : Finset ℤ) (_ : Wt ⊆ {-1, 1}) (V : Wt → FiniteLocallyFreeSheaf F₁.scheme),
    (letI : ModObj (T).X (W[X, I]).over := g.action;
      IsNormalWeightDecomposition W[X, I] F₁ (e.hom ≫ i) Wt V) ∧
    letI : MulAction ℂˣ (ComplexPoint F₁.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F₁.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F₁.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F₁.over)
    ∃ hw : ∀ (t : ℂˣ) (x : ComplexPoint F₁.over),
        Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ i) (t • x) =
          t • Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ i) x,
    let res := fun a : BorelCohomologyRing F[X, I] ℂ =>
      (borelTrivialActionPolynomialEquiv (ComplexPoint F₁.over) (fun _ _ => rfl)).symm
        (borelCohomologyRingPullback (R := ℂ) (Point.continuousMap (Y := (W[X, I]).over) (e.hom ≫ i)) hw a)
    ∀ a b : BorelCohomologyRing F[X, I] ℂ,
    ∃ den num exc : P, exc ≠ 0 ∧ IsUnit (algebraMap P A den) ∧
      algebraMap P A den * seidelComponentForm X I r hr hcodim g k
        ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))
        ((1 : A) ⊗ₜ[P] (Polynomial.C b : BorelLoopCohomologyRing F[X, I] ℂ)) j =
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
  letI : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro INT ν₀ ν₁ hN hw hINT hν h₀ h₁ hform
  obtain ⟨nu₀, tau₀, d₀, N₀, hν₀, hnu₀, htau₀, hd₀, hh₀, hE₀⟩ := h₀
  obtain ⟨nu₁, tau₁, d₁, N₁, hν₁, hnu₁, htau₁, hd₁, hh₁, hE₁⟩ := h₁
  obtain ⟨Tk, hTkOrd, hTkLam, hTk⟩ :=
    seidelTranslateFlip_exists (ComplexPoint F.over) (fun _ _ => rfl) k hk
  have hU' : ∀ (c₁ c₂ : ℤ) (w : seidelSectionWeightSet k c₁ c₂),
      ¬(w.val = c₂ ∨ w.val = -c₂) → seidelSectionBundle V k c₁ c₂ w = U := by
    intro c₁ c₂ w hw'
    rcases hU with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact seidelSectionBundle_normal V k c₁ c₂ w hw' h
    · exact seidelSectionBundle_zero V k c₁ c₂ w hw' h
  have hE₀' : ∀ c₁ c₂ : ℤ, seidelSpecHom (ComplexPoint F.over) (fun _ _ => rfl) c₁ c₂ nu₀ =
      seidelEulerVal F U (((k * c₁ : ℤ)) : ℂ) := fun c₁ c₂ =>
    (hE₀ c₁ c₂).trans (congrArg (fun n : ℤ => seidelEulerVal F U (n : ℂ)) (by ring))
  have hE₁' : ∀ c₁ c₂ : ℤ, seidelSpecHom (ComplexPoint F.over) (fun _ _ => rfl) c₁ c₂ nu₁ =
      seidelEulerVal F U (((k * c₁ - c₂ : ℤ)) : ℂ) := fun c₁ c₂ =>
    (hE₁ c₁ c₂).trans (congrArg (fun n : ℤ => seidelEulerVal F U (n : ℂ)) (by ring))
  have hunit : ∀ c₁ c₂ : ℤ, c₁ ≠ 0 → c₁ - k * c₂ ≠ 0 →
      IsUnit (seidelEulerVal F U (((k * c₁ : ℤ)) : ℂ) *
        seidelEulerVal F U (((k * c₁ - c₂ : ℤ)) : ℂ)) := by
    intro c₁ c₂ h1 h2
    refine (seidelEulerVal_isUnit F U (Int.cast_ne_zero.mpr ?_)).mul
      (seidelEulerVal_isUnit F U (Int.cast_ne_zero.mpr ?_)) <;>
    rcases hk with rfl | rfl <;> omega
  have hq : ∀ c₁ c₂ : ℤ, c₁ ≠ 0 → c₂ ≠ 0 → c₁ - k * c₂ ≠ 0 → c₁ - 2 * k * c₂ ≠ 0 →
      c₁ + k * c₂ ≠ 0 → ∀ q : Polynomial (QRR.CohomologyRing F),
        q.toLaurent = gradedBundleEquivariantEulerClass F (seidelSectionWeightSet k c₁ c₂)
          (seidelSectionBundle V k c₁ c₂) →
        q.eval 1 = ((c₂ : ℂ) • 1) * (((-c₂ : ℤ) : ℂ) • 1) *
          (seidelEulerVal F U (((k * c₁ : ℤ)) : ℂ) *
            seidelEulerVal F U (((k * c₁ - c₂ : ℤ)) : ℂ)) := by
    intro c₁ c₂ h1 h2 h3 h4 h5 q hq
    have h := seidelComponentForm_value_hqgen F Wt V k c₁ c₂ hk h1 h2 h3 h4 h5 q hq
    rw [hU' c₁ c₂ _ (by rcases hk with rfl | rfl <;> dsimp only <;> omega),
      hU' c₁ c₂ _ (by rcases hk with rfl | rfl <;> dsimp only <;> omega)] at h
    exact h
  have main := seidelComponentForm_value_key X I r hr hcodim g k F Wt V (fun _ _ => rfl)
    INT (QRR.cohomologyForm F) hINT (fun _ => rfl) i hw Tk hTkOrd hTkLam
    (fun a => borelLoopToRational (ComplexPoint F.over) (Polynomial.C (borelCohomologyRingPullback
      (Point.continuousMap (Y := (W[X, I]).over) i) hw a)))
    (fun b => borelLoopToRational (ComplexPoint F.over) (Tk (Polynomial.C
      (borelCohomologyRingPullback (Point.continuousMap (Y := (W[X, I]).over) i) hw b))))
    (fun _ => rfl) (fun _ => rfl) ν₀ ν₁ hν j
    (fun a b => (hform a b).trans (congrArg (fun z => INT (_ * _ * z)) (hTk _)))
    nu₀ nu₁ d₀ d₁ N₀ N₁ tau₀ tau₁ hν₀ hν₁ hnu₀ hnu₁ htau₀ htau₁ hd₀ hd₁ hh₀ hh₁
    (fun c₁ _ => seidelEulerVal F U (((k * c₁ : ℤ)) : ℂ))
    (fun c₁ c₂ => seidelEulerVal F U (((k * c₁ - c₂ : ℤ)) : ℂ))
    hE₀' hE₁' (fun _ _ => seidelEulerVal_commute F U _) (fun _ _ => seidelEulerVal_commute F U _)
    hunit hq
  refine ⟨F, Iso.refl _, Wt, hWt, V, ?_⟩
  have hid : (Iso.refl F.over).hom ≫ i = i := Category.id_comp i
  generalize (Iso.refl F.over).hom ≫ i = i' at hid ⊢
  subst hid
  exact ⟨hN, hw, main⟩

end HodgeAtoms
