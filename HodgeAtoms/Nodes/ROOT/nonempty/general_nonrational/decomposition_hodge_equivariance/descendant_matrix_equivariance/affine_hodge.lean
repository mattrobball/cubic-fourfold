module

public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Data.Matrix.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.loop_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.affine_block
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.normalized_hodge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.offset_block
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.embedded_columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.degree_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.betti_unit

public section
open AlgebraicTopology
open scoped DirectSum TensorProduct
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Restrict a Hodge action to a block of homogeneous basis vectors. A
fixed Laurent offset, including the two center corrections, gives an affine
parameter for which the normalized descendant matrix is equivariant. -/
theorem descendant_equivariance_of_embedded_block
    {J K Λ : Type} [Fintype J] [decJ : DecidableEq J] [Fintype K] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : K → ℤ) (p : K → ZMod 2) (hp : ∀ i, Odd (degree i) ↔ p i = 1)
    (D : AddSubmonoid Λ) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ C : ℝ, {d | e d < C}.Finite)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (U : Matrix K K ℂ) (hU : ∀ i j, U i j ≠ 0 → p i = p j)
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (v : K → V) (hv : LinearIndependent ℂ v) (L : V →ₗ[ℂ] V)
    (hact : ∀ i, L (v i) = ∑ j, U j i • v j)
    (ι : J → K) (hi : Function.Injective ι)
    (W : Matrix J J ℂ) (hW : IsUnit W)
    (hb : ∀ i j, U (ι i) (ι j) = W i j)
    (hz : ∀ i j, j ∉ Set.range ι → U (ι i) j = 0)
    (δ : J → ℕ) (hδ : ∀ i, ∃ x, b i = DirectSum.of _ (δ i) x)
    (hd : ∀ i j, W i j ≠ 0 → δ i = δ j)
    (f : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ] V)
    (hf : ∀ i, f (b i) = v (ι i))
    (c₀ : K → LaurentSeries ℂ) (a b₀ : J → ℂ) (k : ℤ)
    (ha : ∀ i, ∑ j, W i j * a j = a i)
    (hb₀ : ∀ i, ∑ j, W i j * b₀ j = b₀ i)
    (M : Matrix J J (𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))) :
    let H : Type := ⨁ r : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r : Type)
    letI : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
    let Hdg : RationalHodgeStructure H := TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over
    let E := eulerBettiComparison Y
    let c := complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
    ∀ pt, let g : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ := (c.symm.trans ((E.symm.trans
      (hodgeGroupComplexPointActionHom H Hdg pt)).trans E)).trans c
    let scalar (x : LaurentSeries ℂ) : 𝒮(p,e,LaurentSeries ℂ) :=
      TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.C p _ x)
    let gen (i : K) : 𝒮(p,e,LaurentSeries ℂ) :=
      TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.X p _ i)
    let lin (i : K) := ∑ j, scalar (HahnSeries.C (U i j)) * gen j
    let off (i : J) := c₀ (ι i) + HahnSeries.single k (a i) - HahnSeries.single 0 (b₀ i)
    let u (i : J) := gen (ι i) + scalar (off i)
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let origin (x : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((x.coeff 0).coeff 0))
    let N := Ring.inverse (M.map origin) * M
    let lift (x : ℂ) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C x)))
    (∀ x, L (f x) = f (g x)) →
    (∀ i, ∑ j, scalar (HahnSeries.C (U i j)) * scalar (c₀ j) = scalar (c₀ i)) →
    IsDescendantMatrixEvaluation Y b degree p D e exponent character u M →
    IsUnit (M.map origin) →
    ∀ i j, IsLoopBulkSubstitution p e lin (N i j)
      ((W.map lift * N * (Ring.inverse W).map lift) i j) := by
  intro H Hdg E c pt g scalar gen lin off u R origin N lift hg hc hM hO
  have hcol := action_columns_of_embedded_basis v hv b ι hi f hf L U hact W
    (fun i j => (hb i j).symm) g hg
  have hdeg := homogeneous_action_of_basis_matrix b δ hδ g W hd hcol
  let φ : LaurentSeries ℂ →+* 𝒮(p,e,LaurentSeries ℂ) :=
    { toFun := scalar
      map_zero' := by simp only [scalar, map_zero, TauCeti.NovikovSeries.single_zero]
      map_one' := by
        unfold scalar
        rw [map_one, TauCeti.NovikovSeries.single_zero_one]
      map_add' := fun x y => by
        unfold scalar
        rw [map_add, TauCeti.NovikovSeries.single_add]
      map_mul' := fun x y => by
        unfold scalar
        rw [map_mul, TauCeti.NovikovSeries.single_mul_single, zero_add] }
  have hoff := fixed_embedded_affine_block ι hi U W hb hz φ c₀ hc a b₀ k ha hb₀
  have hu := novikovSuperSubstitution_affine_block p e hpos hfin U hU ι hi W hb hz off hoff
  have hdec : decJ = Classical.typeDecidableEq J := Subsingleton.elim _ _
  unfold N
  rw [hdec] at hW hO ⊢
  have hS := isDescendantMatrixEvaluation_normalized_hodge Y b degree p hp D e
    hpos hfin exponent character U hU u M hM W hW pt (eulerBetti_action_one Y pt)
    (fun n x hx => (hdeg n x hx).1) (fun n x hx => (hdeg n x hx).2) hcol
    (by simpa only [loopConstS_apply] using hu) hO
  have hlift : (loopConstR p e : ℂ → R) = lift := funext (loopConstR_apply p e)
  simp only [hlift, loopConstS_apply] at hS
  exact hS

end HodgeAtoms
