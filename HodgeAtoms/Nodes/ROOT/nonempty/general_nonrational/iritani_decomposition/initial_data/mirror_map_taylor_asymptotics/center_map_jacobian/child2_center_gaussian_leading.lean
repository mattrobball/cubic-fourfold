module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.slice_restrictions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.gaussian_leading_of_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

open scoped Classical in
/-- The center Gaussian of the restricted slice class. Let `f` be the dressed series of
the unit input in the frame `b`. For a finite-slice center class `c_{l,m}` written in the
frame (each coordinate a polynomial in `λ`, read by its coefficients at `λ^n`), the same
combination of the center restrictions of the degree-`0`, singleton-bulk coefficients
`f 0 (single (i, n) 1)` (this is `z⁻¹` times the center restriction
`i_Z^* c_{l,m} = -(σ^* p)^(l+1) ∪ φ_{Z,m}` of the slice class) has an expansion `s` at
inverse `λ = 0` whose center Chern Gaussian on branch `j` vanishes at every `w`-exponent
`k < -(l+1)`, at all loop exponents, and at `w`-exponent `-(l+1)` and loop exponent `z = -1` is
`(-1)^l (lambdaPhase r j)^(l+1) • φ_{Z,m}`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_center_gaussian_leading"]
theorem centerMapJacobian_child2_centerGaussianLeading
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint Z[X.over,I])))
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
    let slice := finiteSliceBasis X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
      g h bX bZ
      (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
      (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    let FZ := ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))
    letI : MulAction ℂˣ FZ := Action.instMulAction (Action.trivial (V := Type) ℂˣ FZ)
    letI : ContinuousSMul ℂˣ FZ := trivialTorusAction_continuousSMul FZ
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
      ∀ f, MasterFourierDressedSeries X I g N b degree
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0) f →
        ∀ (j : Fin (r - 1)) (q : ℕ) (l : Fin (r - 1)) (m : ιZ q),
          ∃ s : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing FZ ℂ)),
            CenterInverseLambdaExpansion FZ
              ((b.repr (slice.1 (Sum.inr ⟨q, l, m⟩)).val).sum fun i p => p.sum fun n a =>
                a • (masterBorelRestrictionHom X.over I g
                  (f 0 (Finsupp.single (i, n) (1 : ℕ) : J →₀ ℕ))).2.1) s ∧
            (∀ k : ℤ, k < -((l.val : ℤ) + 1) →
              (masterCenterChernGaussian X I r hr codimension j s).coeff k = 0) ∧
            ((masterCenterChernGaussian X I r hr codimension j s).coeff
                (-((l.val : ℤ) + 1))).coeff (-1) =
              ((-1 : ℂ) ^ l.val * lambdaPhase r j.val ^ (l.val + 1)) •
                DirectSum.lof ℂ ℕ
                  (fun n => ((TopCat.of
                    (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)).singularCohomology
                      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) q (bZ q m) := by
  dsimp only
  intro b one degree hb1 hdeg f hf j q l m
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : ConnectedSpace X.over.left := inferInstance
  letI : Smooth X.over.hom := X.smooth
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X.over,I])
  obtain ⟨eZ, hX, hC, -, hexc⟩ := iritaniColumns_slice_restrictions X I r hr codimension g h bX bZ
    hUnitX hUnitZ
  let φ : OrdinaryCohomologyRing (ComplexPoint Z[X.over,I]) ℂ :=
    DirectSum.of (fun d => (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) d : Type)) q (bZ q m)
  have hval := finiteSliceBasis_val X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension g h bX bZ
    (hUnitX.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _))
    (hUnitZ.imp fun _ e => e.trans (TopCat.singularCohomologyZeroOne_def _)) (Sum.inr ⟨q, l, m⟩)
  have hres := (hexc ⟨q, l, m⟩).2
  have hφ : eZ (((-1 : ℂ) ^ l.val) • (Polynomial.C φ * Polynomial.X ^ (l.val + 1))) =
      ordinaryToBorelCohomology (ComplexPoint Z[X.over,I]) (fun _ _ => rfl) (((-1 : ℂ) ^ l.val) • φ) *
        borelLambda (ComplexPoint Z[X.over,I]) ℂ ^ (l.val + 1) := by
    rw [← smul_mul_assoc, Polynomial.smul_C, map_mul, hC, map_pow, hX]
  obtain ⟨s, hs, hlow, hlead⟩ := centerGaussianLeading_of_restriction X I r hr codimension g N
    b one degree hb1 hdeg f hf _ (((-1 : ℂ) ^ l.val) • φ) (l.val + 1)
    ((congrArg (fun c => (masterBorelRestriction (R := ℂ) X.over I g c).2.1) hval).trans
      (hres.trans hφ)) j
  refine ⟨s, hs, fun k hk => hlow k (by push_cast; exact hk), ?_⟩
  have hcast : (-((l.val : ℤ) + 1)) = -((l.val + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast]
  refine hlead.trans ?_
  rw [smul_smul, mul_comm]
  rfl

end HodgeAtoms
