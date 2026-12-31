module

public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
import all HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Lie.Prod
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.Rat.Denumerable
public import Mathlib.Data.Sigma.Interval
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Algebra.Algebra.Rat
public import Mathlib.Topology.Instances.RatLemmas
public import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.Topology.Separation.Sigma

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
/-- The defining equation of `masterCenterLogPrefactor`. -/
theorem masterCenterLogPrefactor_def (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (c : ℂ)  :
    masterCenterLogPrefactor X I r hr codimension c =
    let H := OrdinaryCohomologyRing (ComplexPoint Zover[X.over,I]) ℂ
    let rho : H := DirectSum.of _ 2
      (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.2.2.2.2.2.2
    letI : Module ℚ (LaurentPolynomial H) := Module.compHom _ (algebraMap ℚ ℂ)
    IsNilpotent.exp (Polynomial.C ((-c / ((r : ℂ) - 1)) •
      (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) * Polynomial.X) := by
  rfl

/-- The defining equation of `masterCenterBranchShift`. -/
theorem masterCenterBranchShift_def (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (j : Fin (r - 1))  :
    masterCenterBranchShift X I r hr codimension j =
    let cn := masterCenterNormalData X I r hr codimension
    letI : SmoothOfRelativeDimension cn.2.2.1 (Zover[X.over,I]).hom := cn.2.2.2.1
    letI : T2Space (ComplexPoint Zover[X.over,I]) := cn.2.2.2.2.2.2.2.2.1
    letI : SecondCountableTopology (ComplexPoint Zover[X.over,I]) := cn.2.2.2.2.2.2.2.2.2.1
    DirectSum.of _ 2
      (fourierInitialConstants X.over I cn.2.2.1 r j.val hr cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2 := by
  rfl

/-- The defining equation of `masterCenterBranchTransform`. -/
theorem masterCenterBranchTransform_def (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (j : Fin (r - 1)) {L M : Type}
    (out : L × ℤ → M →
      LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Zover[X.over,I]) ℂ)) :
    masterCenterBranchTransform X I r hr codimension j out =
    letI : Module ℚ (LaurentPolynomial
        (OrdinaryCohomologyRing (ComplexPoint Zover[X.over,I]) ℂ)) :=
      Module.compHom _ (algebraMap ℚ ℂ)
    centerRamifiedReindex r hr (centerAmplitudePower r hr) (fun (x : L × ℤ) (m : M) =>
      masterCenterLogPrefactor X I r hr codimension (-1) *
        Polynomial.C ((Complex.ofReal (qAmplitude r) * qPhase r j.val) • (IsNilpotent.exp
          (LaurentPolynomial.C (masterCenterBranchShift X I r hr codimension j) *
            LaurentPolynomial.T (-1)) * out x m))) := by
  rfl

end HodgeAtoms
