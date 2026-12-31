module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.DirectSum.Internal
import HodgeAtoms.Nodes.«def».singular_chern_character
import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.canonical_poincare_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.Topology.VectorBundle.Coordinates
public import Mathlib.Analysis.CStarAlgebra.Classes
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety)

/-- The total cohomology ring `H^*(F) = H^*(F(ℂ), ℂ)`. -/
abbrev CohomologyRing : Type := OrdinaryCohomologyRing (ComplexPoint F.over) ℂ

/-- The cohomology group `H^n(F(ℂ), ℂ)`, a summand of the total cohomology ring. -/
abbrev cohomologyPart (n : ℕ) : Type :=
  (TopCat.of (ComplexPoint F.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n

theorem exists_isConstantRank (V : FiniteLocallyFreeSheaf F.scheme) :
    ∃ r : ℕ, FiniteLocallyFreeSheaf.isConstantRank F.scheme r V := by
  obtain ⟨r, hr⟩ := LocallyConstant.exists_eq_const V.rank
  exact ⟨r, (FiniteLocallyFreeSheaf.isConstantRank_iff V r).mpr fun x => by rw [hr]; rfl⟩


/-- The Chern character classes `ch_l(V) ∈ H^{2l}(F)` of the topological complex vector bundle of
`V` on the complex points of `F`. -/
def bundleChernCharacter (V : FiniteLocallyFreeSheaf F.scheme) (l : ℕ) : CohomologyRing F :=
  let r := (exists_isConstantRank F V).choose
  let V' : FiniteLocallyFreeSheaf.FixedRank F.over.left r :=
    ⟨V, (exists_isConstantRank F V).choose_spec⟩
  DirectSum.of (fun n : ℕ => ((TopCat.of (ComplexPoint F.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) (2 * l)
    ((algebraicBundleSingularChernCharacter F.over r V' ℂ).2 l)

theorem bundleChernCharacter_mem (V : FiniteLocallyFreeSheaf F.scheme) (l : ℕ) :
    bundleChernCharacter F V l ∈ DirectSum.summand ℂ (cohomologyPart F) (2 * l) :=
  DirectSum.of_mem_summand (2 * l) _



/-- The classes `φ^i` with `∫_F φ_j ∪ φ^i = δ_{ij}` for a basis `φ` of the total cohomology: the dual
basis for the flipped Poincaré pairing. -/
def dualVectors {I : Type} [Fintype I] [DecidableEq I]
    (φ : Module.Basis I ℂ (CohomologyRing F)) (i : I) : CohomologyRing F :=
  complexBettiToTauCeti (TopCat.of (ComplexPoint F.over))
    (LinearMap.BilinForm.dualBasis (LinearMap.flip (canonicalPoincarePairing F).1)
      ((canonicalPoincarePairing F).2.flip)
      (φ.map (complexBettiToTauCeti (TopCat.of (ComplexPoint F.over))).symm) i)


end HodgeAtoms.QRR
