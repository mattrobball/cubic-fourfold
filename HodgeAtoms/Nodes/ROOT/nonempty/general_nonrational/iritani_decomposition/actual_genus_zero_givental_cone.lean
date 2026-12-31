module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_ordinary_potential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.formal_germ_graph
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_descendant_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.ordinary_loop_pairing
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.potential_graph_data
public import HodgeAtoms.Nodes.«def».complete_separated_homogeneous_filtered_supercommutative_k_algebra
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.AlgebraicTopology.SimplicialSet.RegularEpi
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.CategoryTheory.Adhesive.Over
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Functor.RegularEpi
public import Mathlib.CategoryTheory.Presentable.Comma
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import Mathlib.CategoryTheory.Presentable.«Type»
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import Mathlib.CategoryTheory.Topos.Sheaf
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Topology.Filter
public import Mathlib.Topology.Instances.ZMod

@[expose] public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.FormalLoop
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped DirectSum

namespace HodgeAtoms

section Data

variable (Y : SmoothProjectiveComplexVariety) (A : InvertibleSheaf Y.scheme)
  {L : ℕ} [NeZero L]
  (φ : Module.Basis (Fin L) ℂ (⨁ j, OrdinaryPiece (ComplexPoint Y.over) j))
  (degree : Fin L → ℕ) (cls : ∀ i, OrdinaryPiece (ComplexPoint Y.over) (degree i))
  (hcls : ∀ i, φ i =
    DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint Y.over)) (degree i) (cls i))

/-- A smooth projective complex variety is smooth over `ℂ` of relative dimension its dimension. -/
theorem smoothOfRelativeDimension_dim :
    SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom :=
  inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)

/-- The descendant coordinates `t_k^i` of `Y` for an ordered homogeneous basis of `H^*(Y; ℂ)`,
enumerated by `k` and then by `i`. -/
@[no_expose] def ordinaryCoordinates : DescendantCoordinates (OrdinaryPiece (ComplexPoint Y.over)) :=
  basisDescendantCoordinates φ degree cls hcls

/-- The coefficients of the ordinary descendant potential in the enumerated descendant
coordinates. -/
@[no_expose] def ordinaryPotential (d : effectiveNumericalCurveClasses Y.structureMap)
    (e : {a : ℕ // 0 < a} →₀ ℕ) : ⨁ j, ScalarPiece j :=
  let co := ordinaryCoordinates Y φ degree cls hcls
  scalarInclusion (complexOrdinaryPotentialCoefficient Y
    (fun a => DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint Y.over)) (co.deg a) (co.cls a))
    co.power (fun a => decide (co.deg a % 2 = 1)) d
    e)

/-- The ordinary Givental cone over the super-coordinate ring: the polarized loop module, the graded
completion of `H[z, z⁻¹] ⊗ ℂ[M_Y] ⊗ P` for the joint energy and coordinate filtration with powers of
`z` not truncated; the shifted universal coordinate `z · 1 + t(z)`; the covector pairings
`Ω(φ_i z^k, ·)`; the left superderivatives `∂F_Y/∂t_k^i`; and the graph, the loops whose nonnegative
part is the shifted coordinate and whose covector is `dF_Y`. -/
@[no_expose] def ordinaryUniversalCone (unitIndex : Fin L) (hunit : degree unitIndex = 0)
    (_hone : φ unitIndex = (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) :
    letI := smoothOfRelativeDimension_dim Y
    PolarizedGraphData (V := OrdinaryPiece (ComplexPoint Y.over)) ScalarPiece
      (ordinaryCoordinates Y φ degree cls hcls)
      (novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left))
      (energyOnEffectiveNumericalClasses Y.structureMap A) fun _ => 0 :=
  letI := smoothOfRelativeDimension_dim Y
  potentialGraphData (V := OrdinaryPiece (ComplexPoint Y.over)) (U := ScalarPiece)
    (ordinaryGradedPairing Y) (-(2 * (TopologicalSpace.dim Y.over.left : ℤ)))
    (ordinaryGradedPairing_shiftsDegree Y) (ordinaryCoordinates Y φ degree cls hcls)
    (novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left))
    (energyOnEffectiveNumericalClasses Y.structureMap A) (fun _ => 0)
    (hunit ▸ cls unitIndex) (ordinaryPotential Y φ degree cls hcls)

end Data

/-- The coordinates in a basis `φ` of the right-dual basis `φ^a` for a nondegenerate
bilinear form `B`, characterised by `B φ_b φ^a = δ_(b,a)`: the `b`-th coordinate of `φ^a`. -/
@[no_expose] def ordinaryDualCoordinates {K V ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [DecidableEq ι] [Finite ι] (B : LinearMap.BilinForm K V)
    (hB : B.Nondegenerate) (φ : Module.Basis ι K V) (a b : ι) : K :=
  φ.repr (LinearMap.BilinForm.dualBasis (LinearMap.flip B) hB.flip φ a) b

/-- The ordinary genus-zero Givental cone of `Y`: the trivial-group case of the construction behind
`equivariantGiventalCone`. The first component is the universal formal graph of the differential of
the ordinary descendant potential over the super-coordinate ring, with the polarized loop module,
shifted coordinate, covector pairing and differential that cut it out. The second gives, for every
continuous degree- and parity-preserving extension of the graded Novikov
ring to a coefficient ring complete in every bidegree, with stages of a specified ideal
filtration cofinal among neighbourhoods of zero, the points of the extended graph: those obtained by
evaluating the descendant coordinates at topologically nilpotent elements of which only finitely
many are nonzero modulo any open ideal. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone", no_expose]
def actualGenusZeroGiventalCone (Y : SmoothProjectiveComplexVariety)
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (⨁ j, OrdinaryPiece (ComplexPoint Y.over) j))
    (degree : Fin L → ℕ) (cls : ∀ i, OrdinaryPiece (ComplexPoint Y.over) (degree i))
    (hcls : ∀ i, φ i =
      DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint Y.over)) (degree i) (cls i))
    (unitIndex : Fin L) (hunit : degree unitIndex = 0)
    (hone : φ unitIndex = (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) :
    letI := smoothOfRelativeDimension_dim Y
    let R : Type := ↥(novikovRing ℂ Y.over (TopologicalSpace.dim Y.over.left) A hA)
    PolarizedGraphData (V := OrdinaryPiece (ComplexPoint Y.over)) ScalarPiece
      (ordinaryCoordinates Y φ degree cls hcls)
      (novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left))
      (energyOnEffectiveNumericalClasses Y.structureMap A) (fun _ => 0) ×
      (∀ (A' : Type) [Ring A'] [Algebra ℂ A'] [_hA' : SupercommutativeRing A']
        [UniformSpace A'] [IsUniformAddGroup A'] [IsTopologicalRing A'] [T2Space A']
        (F : ℕ → Ideal A'),
        ((∀ w, IsComplete (SupercommutativeRing.grading (A := A') w : Set A')) ∧
          (∀ U ∈ nhds (0 : A'), ∃ n, (F n : Set A') ⊆ U)) →
        ∀ f : R →A[ℂ] A', Continuous f →
        (∀ w r, (∀ d, r.val.coeff d ≠ 0 →
            novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) d = w) →
          f r ∈ SupercommutativeRing.grading (A := A') (w, 0)) →
        Set (ℤ → Fin L → A')) := by
  letI := smoothOfRelativeDimension_dim Y
  exact ⟨ordinaryUniversalCone Y A φ degree cls hcls unitIndex hunit hone,
    fun A' _ _ _ _ _ _ _ F _ f _ _ =>
      formalGermGraph degree unitIndex
        (ordinaryDualCoordinates (ordinaryPoincarePairing Y)
          (ordinaryPoincarePairing_nondegenerate Y) φ)
      fun m => f (complexOrdinaryNovikovPotential Y (fun j : ℕ ×ₗ Fin L => φ (ofLex j).2)
        (fun j => (ofLex j).1) (fun j => decide (degree (ofLex j).2 % 2 = 1))
        (TopologicalSpace.dim Y.over.left) A hA (fun j => degree (ofLex j).2)
        (fun j => ⟨cls (ofLex j).2, hcls (ofLex j).2⟩)
        m)⟩

end HodgeAtoms

end

public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.FormalLoop
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped DirectSum

namespace HodgeAtoms

/-- `ordinaryUniversalCone` is the potential graph of the ordinary descendant potential. -/
theorem ordinaryUniversalCone_eq_potentialGraphData
    (Y : SmoothProjectiveComplexVariety) (A : InvertibleSheaf Y.scheme)
    {L : ℕ} [NeZero L]
    (φ : Module.Basis (Fin L) ℂ (⨁ j, OrdinaryPiece (ComplexPoint Y.over) j))
    (degree : Fin L → ℕ) (cls : ∀ i, OrdinaryPiece (ComplexPoint Y.over) (degree i))
    (hcls : ∀ i, φ i =
      DirectSum.lof ℂ ℕ (OrdinaryPiece (ComplexPoint Y.over)) (degree i) (cls i))
    (unitIndex : Fin L) (hunit : degree unitIndex = 0)
    (_hone : φ unitIndex = (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) :
    letI := smoothOfRelativeDimension_dim Y
    ordinaryUniversalCone Y A φ degree cls hcls unitIndex hunit _hone =
      potentialGraphData (V := OrdinaryPiece (ComplexPoint Y.over)) (U := ScalarPiece)
        (ordinaryGradedPairing Y) (-(2 * (TopologicalSpace.dim Y.over.left : ℤ)))
        (ordinaryGradedPairing_shiftsDegree Y) (ordinaryCoordinates Y φ degree cls hcls)
        (novikov_ring.actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left))
        (energyOnEffectiveNumericalClasses Y.structureMap A) (fun _ => 0)
        (hunit ▸ cls unitIndex) (ordinaryPotential Y φ degree cls hcls) := by
  rfl

end HodgeAtoms
