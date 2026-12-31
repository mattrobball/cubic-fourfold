module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex
public import Mathlib.RingTheory.Nilpotent.Exp
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_type.pushforward_finite_type_for_coherent_module.local_finite_type_from_open_cover_public.instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.Graded
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Order.Ring.Prod
import Mathlib.Algebra.Order.Star.Prod
import Mathlib.Algebra.Order.Star.Rat
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Preadditive.Comma
import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Sigma.Interval
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.FreeProduct.Basic
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Artinian.Instances
public import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Algebra.Algebra.Rat
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Separation.CompletelyRegular
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.CategoryTheory.Sites.CommRingCat
import TauCeti.Topology.Separation.Sigma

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
/-- The formal factor `𝔮^(c ρ / ((r-1) z))` at the center. The polynomial variable is
`log S_Z = -log 𝔮`. -/
def masterCenterLogPrefactor (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (c : ℂ) :
    Polynomial (LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint Zover[X.over,I]) ℂ)) := by
  let H := OrdinaryCohomologyRing (ComplexPoint Zover[X.over,I]) ℂ
  let rho : H := DirectSum.of _ 2
    (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.2.2.2.2.2.2
  letI : Module ℚ (LaurentPolynomial H) := Module.compHom _ (algebraMap ℚ ℂ)
  exact IsNilpotent.exp (Polynomial.C ((-c / ((r : ℂ) - 1)) •
    (LaurentPolynomial.C rho * LaurentPolynomial.T (-1))) * Polynomial.X)

/-- The branch constant `h_j = 2 π i (j + 1/2) ρ / (r - 1)` of the master data, in the
cohomology ring of the center. -/
def masterCenterBranchShift (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (j : Fin (r - 1)) : OrdinaryCohomologyRing (ComplexPoint Zover[X.over,I]) ℂ :=
  let cn := masterCenterNormalData X I r hr codimension
  letI : SmoothOfRelativeDimension cn.2.2.1 (Zover[X.over,I]).hom := cn.2.2.2.1
  letI : T2Space (ComplexPoint Zover[X.over,I]) := cn.2.2.2.2.2.2.2.2.1
  letI : SecondCountableTopology (ComplexPoint Zover[X.over,I]) := cn.2.2.2.2.2.2.2.2.2.1
  DirectSum.of _ 2
    (fourierInitialConstants X.over I cn.2.2.1 r j.val hr cn.2.2.2.2.1 cn.2.2.2.2.2.1).2.2

/-- The full center branch transform `F_j = q_j exp(h_j/z) 𝔮^(-ρ/((r-1)z)) N_j`, in powers
of `𝔮^(-1/𝔰)` and as a polynomial in `log S_Z`. -/
@[blueprint "master_center_branch_transform"]
def masterCenterBranchTransform (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (j : Fin (r - 1)) {L M : Type} :
    let H := OrdinaryCohomologyRing (ComplexPoint Zover[X.over,I]) ℂ
    (L × ℤ → M → LaurentPolynomial H) → (L × ℤ → M → Polynomial (LaurentPolynomial H)) := by
  let H := OrdinaryCohomologyRing (ComplexPoint Zover[X.over,I]) ℂ
  let h : H := masterCenterBranchShift X I r hr codimension j
  letI : Module ℚ (LaurentPolynomial H) := Module.compHom _ (algebraMap ℚ ℂ)
  let scalar : ℂ := Complex.ofReal (qAmplitude r) * qPhase r j.val
  exact fun out => centerRamifiedReindex r hr (centerAmplitudePower r hr) (fun x m =>
    masterCenterLogPrefactor X I r hr codimension (-1) *
      Polynomial.C (scalar • (IsNilpotent.exp
        (LaurentPolynomial.C h * LaurentPolynomial.T (-1)) * out x m)))

end HodgeAtoms
