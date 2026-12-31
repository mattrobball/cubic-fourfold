module

public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Basic.Complex.Basic
public import TauCeti.RingTheory.NovikovSeries.Multiplication
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_origin_matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
import Mathlib.Algebra.GroupWithZero.Units.Basic

public noncomputable section
open TauCeti
namespace HodgeAtoms

local notation "Series[" p "," e "," A "]" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The origin of the projected comparison loop is the origin of the numerator when
the denominator is normalized and the inverse coordinate family fixes the origin. -/
theorem reconstructedLoop_origin
    {D W K : Type} [AddCommMonoid D] [AddCommMonoid W] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ) (w : W →+ ℝ)
    (hw : ∀ d, d ≠ 0 → 0 < w d)
    (curve : D → W) (hc : curve 0 = 0)
    (V : K → Series[p, w, LaurentSeries ℂ])
    (hV : ∀ i, ((V i).coeff 0).coeff 0 = 0)
    (A Φ ΨW : Matrix K K (Series[p, w, LaurentSeries (LaurentPolynomial ℂ)]))
    (Ψ : Matrix K K (Series[p, e, LaurentSeries (LaurentPolynomial ℂ)]))
    (hA : IsUnit A)
    (hA0 : A.map (fun a => NovikovSeries.single (N := w) 0
      (SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
        (LaurentSeries (LaurentPolynomial ℂ))) ((a.coeff 0).coeff 0))) = 1)
    (hsub : ∀ i j, IsLoopBulkSubstitution p w V ((Φ * Ring.inverse A) i j) (ΨW i j))
    (hproj : ∀ i j d m k z, ((((Ψ i j).coeff d).coeff m).coeff k).coeff z =
      ((((ΨW i j).coeff (curve d)).coeff m).coeff k).coeff z) :
    ∀ i j, ((Ψ i j).coeff 0).coeff 0 = ((Φ i j).coeff 0).coeff 0 := by
  let origin (a : Series[p, w, LaurentSeries (LaurentPolynomial ℂ)]) :
      Series[p, w, LaurentSeries (LaurentPolynomial ℂ)] :=
    NovikovSeries.single 0 (SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
  have hmap := origin_ringHom_matrix (A := LaurentSeries (LaurentPolynomial ℂ)) p w hw
  have hinv : (Ring.inverse A).map origin = 1 :=
    (hmap.2.2.2 A hA).2.trans ((congrArg Ring.inverse hA0).trans (Ring.inverse_one _))
  have hW : ΨW.map origin = Φ.map origin := by
    calc
      _ = (Φ * Ring.inverse A).map origin :=
        loopBulkSubstitution_matrix_origin p w hw V hV _ ΨW hsub
      _ = Φ.map origin * (Ring.inverse A).map origin := hmap.2.1 _ _
      _ = _ := by rw [hinv, mul_one]
  intro i j
  have he : origin (ΨW i j) = origin (Φ i j) := congrArg (fun M => M i j) hW
  have hcoeff := congrArg (fun a => (a.coeff 0).coeff 0) he
  simp only [origin, NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_C,
    ite_true] at hcoeff
  refine Eq.trans ?_ hcoeff
  apply HahnSeries.ext
  funext k
  apply LaurentPolynomial.ext
  intro z
  simpa only [hc] using hproj i j 0 0 k z

end HodgeAtoms
