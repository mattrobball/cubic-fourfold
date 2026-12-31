module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_images
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_rho.api
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.linear
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.ordinary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_A_initial_limit.raw_discrete_fourier_limit.child2_finsum_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_A_initial_limit.raw_discrete_fourier_limit.child2_mode_zero

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- If the restriction to the component at infinity of the slice at curve class zero is an ordinary
class, the source Fourier image at exponent zero is that class in loop degree zero. -/
@[blueprint "master_fourier_images_source_zero_exponent"]
theorem masterFourierImages_source_zero_exponent
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {M : Type} :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
      complexPoint_continuousSMul W[X.over,I]
    ∀ (f : effectiveNumericalCurveClasses (W[X.over,I]).hom → M →
        LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ)
      (bx : N₁[X.over] × (Fin 3 → ℤ) → M → ℤ → OrdinaryCohomologyRing (ComplexPoint X.over) ℂ)
      (bt : N₁[X.over] × (Fin 3 → ℤ) → M → ℤ → OrdinaryCohomologyRing
        (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ)
      (cz : Fin (r - 1) → (N₁[X.over] × (Fin 3 → ℤ)) × ℤ → M → ℤ → OrdinaryCohomologyRing
        (ComplexPoint Z[X.over,I]) ℂ),
      MasterFourierImages X I r hr codimension g M f bx bt cz →
      ∀ (m : M) (φ : OrdinaryCohomologyRing (ComplexPoint X.over) ℂ),
        (masterBorelRestrictionHom X.over I g (f 0 m)).1 =
          embedOrdinaryToLocalized (ComplexPoint X.over) φ →
        ∀ n : ℤ, bx 0 m n = if n = 0 then φ else 0 := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  intro f bx bt cz hImg m φ hφ n
  classical
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension
    ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  let coord : effectiveNumericalCurveClasses (W[X.over,I]).hom → N₁[X.over] × (Fin 3 → ℤ) :=
    fun d => lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
  have hcoord2 : ∀ d, (coord d).2 2 = 0 := fun d =>
    masterFourierBaseOrder_qw_snd_two X I r hr codimension g (coord d)
      ⟨masterBlowupCurveEquiv X.over I d.val,
        masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩
  have hcoord0 : coord 0 = 0 := by
    change lat.1.2.1 (masterBlowupCurveEquiv X.over I 0) = 0
    rw [map_zero, map_zero]
  have hcoordinj : ∀ d, coord d = 0 → d = 0 := by
    intro d hd
    refine Subtype.ext ((masterBlowupCurveEquiv X.over I).injective ?_)
    refine HodgeAtoms.BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr
      codimension ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g ?_
    exact hd.trans hcoord0.symm
  have hcond : ∀ u : effectiveNumericalCurveClasses (W[X.over,I]).hom × ℤ,
      coord u.1 + u.2 • ((0, ![-1, 0, 1]) : N₁[X.over] × (Fin 3 → ℤ)) = 0 → u = (0, 0) := by
    rintro ⟨d, k⟩ hu
    have hk : k = 0 := by
      have h2 := congrArg (fun y : N₁[X.over] × (Fin 3 → ℤ) => y.2 2) hu
      simp [hcoord2 d] at h2
      exact h2
    subst hk
    dsimp only at hu
    rw [zero_zsmul, add_zero] at hu
    rw [hcoordinj d hu]
  rw [masterFourierImages_def X I r hr codimension g M] at hImg
  obtain ⟨-, -, hX, -, -⟩ := hImg
  obtain ⟨units, mode, -, hmode, hsum⟩ := (fixedDivisorFourierImage_def (ComplexPoint X.over)
    coord (0, ![-1, 0, 1]) true 0 (masterNormalFactorX X.over)
    (fun d m => (masterBorelRestrictionHom X.over I g (f d m)).1) bx).mp hX
  have hbx : bx 0 m n = (mode 0 m 0).coeff n := by
    rw [(hsum 0 m n).2]
    exact finsum_ite_coord_add_smul_eq_zero coord (0, ![-1, 0, 1]) mode
      (fun a => a.coeff n) m hcoord0 hcond
  have h0 := hmode 0 m 0
  simp only [ite_true, neg_zero] at h0
  rw [iritaniChernMultiplier_zero_mul_localizedBorelTranslate_zero (ComplexPoint X.over)
    (fun _ _ => rfl) units, hφ] at h0
  rw [hbx, regularFixedDivisorKirwanValue_unique (ComplexPoint X.over) 0 h0
    (regularFixedDivisorKirwanValue_ordinary (ComplexPoint X.over) 0 φ),
    ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

end HodgeAtoms
