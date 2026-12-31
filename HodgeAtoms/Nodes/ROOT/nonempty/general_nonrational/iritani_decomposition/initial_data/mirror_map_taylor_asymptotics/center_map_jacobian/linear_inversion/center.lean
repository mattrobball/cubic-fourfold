module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.center_zero
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.cone_finite
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.base_fourier_columns.source_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_cz_gaussian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

/-- A frame sum, with frame coordinates polynomials in `λ` read by their coefficients, is a finite
sum over one-letter bulk indices. -/
theorem exists_finsupp_frame_sum {N : ℕ} (w : Fin N →₀ Polynomial ℂ) :
    ∃ x : (Fin N ×ₗ ℕ) →₀ ℂ, ∀ (M : Type) [AddCommGroup M] [Module ℂ M]
      (φ : Fin N ×ₗ ℕ → M),
      (w.sum fun i p => p.sum fun n a => a • φ (toLex (i, n))) = x.sum fun j c => c • φ j := by
  refine ⟨w.sum fun i p => p.sum fun n a => Finsupp.single (toLex (i, n)) a, ?_⟩
  intro M _ _ φ
  rw [← Finsupp.linearCombination_apply, map_finsuppSum]
  refine Finsupp.sum_congr fun i _ => ?_
  rw [Polynomial.sum_def, Polynomial.sum_def, map_sum]
  exact Finset.sum_congr rfl fun n _ => (Finsupp.linearCombination_single ℂ _ _).symm

/-- Linear inversion on a center branch. Take a finite frame sum `w` and a `w`-exponent `K` such
that the center Chern Gaussian on branch `j` of the center restriction of the same frame sum of
the dressed unit vanishes at all exponents below `K`, at every loop exponent. Then at all
exponents `(0, k)` with `k ≤ K` the frame sum of the one-letter bulk coefficients of the center
primary factor is the frame sum of the solution values at loop exponent `z = -1`. -/
@[blueprint "center_factor_linear_inversion"]
theorem centerFactor_linearInversion
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let Z := (masterCenterNormalData X I r hr codimension).1
    let centerEx := (masterFourierNovikovExponents X I r hr codimension g).2.2
    let Λ := (oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) × (Fin 3 → ℤ)
    let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
    letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
    letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ)
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree)),
      GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
      ∀ (j : Fin (r - 1)) (w : Fin N →₀ Polynomial ℂ) (K : ℤ),
        (∀ f, MasterFourierDressedSeries X I g N b degree
            (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0) f →
          ∃ s : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ)),
            CenterInverseLambdaExpansion FZ
              (w.sum fun i p => p.sum fun n a => a • (masterBorelRestrictionHom X.over I g
                (f 0 (Finsupp.single (i, n) (1 : ℕ) : J →₀ ℕ))).2.1) s ∧
            ∀ k : ℤ, k < K →
              (masterCenterChernGaussian X I r hr codimension j s).coeff k = 0) →
        ∀ (cz : (Λ × ℤ) → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ),
          OrdinaryFourierSolutionValue Z (bulk degree) centerEx
            (fun d => Complex.exp (hScalar r j.val * ((centerEx d).2 : ℂ)))
            (P.center j).primary (P.center j).regular cz →
          ∀ k : ℤ, k ≤ K →
            (w.sum fun i p => p.sum fun n a =>
              a • (P.center j).primary (0, k) (Finsupp.single (i, n) 1)) =
            (w.sum fun i p => p.sum fun n a => a • cz (0, k) (Finsupp.single (i, n) 1) (-1)) := by
  intro F A H J bulk Z centerEx Λ FZ b one degree P hP j w K hG cz hcz k hk
  obtain ⟨f, bx, bt, cz', hD, hI, -, -, hC⟩ :=
    geometricFourierUnitFactorization_images X I r hr codimension g N b one degree P hP
  obtain ⟨series, hExp, hval⟩ :=
    centerMapJacobian_child2_czGaussian X I r hr codimension g N f bx bt cz' hI
  obtain ⟨s, hs, hs0⟩ := hG f hD
  have hseq := centerInverseLambdaExpansion_unique _ _ _ _
    (centerInverseLambdaExpansion_finsuppSum _ N w
      (fun i n => (masterBorelRestrictionHom X.over I g (f 0 (Finsupp.single (i, n) 1))).2.1)
      (fun i n => series 0 (Finsupp.single (i, n) 1)) (fun i n => hExp 0 _)) hs
  obtain ⟨x, hx⟩ := exists_finsupp_frame_sum w
  have hvan : ∀ k < K, ∀ z : ℤ,
      x.sum (fun a c => c • cz' j (0, k) (Finsupp.single a 1) z) = 0 := by
    intro k hk z
    refine (hx _ fun a => cz' j (0, k) (Finsupp.single a 1) z).symm.trans ?_
    refine (hval w j k z).trans ?_
    refine (congrArg (fun s => ((masterCenterChernGaussian X I r hr codimension j s).coeff
      k).coeff z) hseq).trans ?_
    exact (congrArg (fun y => y.coeff z) (hs0 k hk)).trans rfl
  obtain ⟨bound, -, -, hbd, h0⟩ :=
    geometricFourierUnitFactorization_center X I r hr codimension g N b one degree P hP j
  obtain ⟨hex0, hexinj⟩ := masterFourierNovikovExponents_center_eq_zero X I r hr codimension g
  obtain ⟨ω⟩ := (masterBlowup_exists_ample X.over I).2
  have hQW : (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ≤
      (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.1 := by
    refine le_trans ?_ (fourierInputCX_eq X I r hr codimension g).ge
    exact le_sup_left.trans le_sup_left
  have hQ : ∀ a ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
      ∀ c ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
        a + c = 0 → a = 0 ∧ c = 0 := fun a ha c hc hac =>
    masterSourceCone_add_eq_zero X I r hr codimension g ω a (hQW ha) c (hQW hc) hac
  have hexQ := (masterFourierNovikovExponents_mem_cones X I r hr codimension g).2.2
  have hsupp : ∀ (l : Λ) (k : ℤ) (m : J →₀ ℕ),
      l ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 →
      (P.center j).primary (l, k) m = 0 ∧ (P.center j).regular (l, k) m = 0 :=
    fun l k m hl => (P.center j).support (l, k) m (Or.inl fun h => hl h.1)
  have hchar : Complex.exp (hScalar r j.val * ((centerEx 0).2 : ℂ)) = 1 := by
    rw [show centerEx 0 = 0 from hex0]; simp
  have hzero := ordinaryFourierSolution_linear_vanishing Z (bulk degree) centerEx _
    (P.center j).primary (P.center j).regular (cz' j) (hC j) _ hQ hexQ hexinj hex0 hchar hsupp
    (fun a => ⟨bound 0 (Finsupp.single a 1), fun k hk => hbd 0 _ k hk⟩) h0 x K hvan
  have hlow := ordinaryFourierSolution_lowest_value Z (bulk degree) centerEx _
    (P.center j).primary (P.center j).regular cz hcz _ hQ hexQ hexinj hex0 hchar hsupp h0 x k
    (fun k' hk' => hzero k' (by omega)) (-1) le_rfl
  refine (hx _ fun a => (P.center j).primary (0, k) (Finsupp.single a 1)).trans ?_
  refine Eq.trans ?_ (hx _ fun a => cz (0, k) (Finsupp.single a 1) (-1)).symm
  rw [hlow, ite_eq_right (by omega), ite_eq_left rfl, zero_add]

end HodgeAtoms
