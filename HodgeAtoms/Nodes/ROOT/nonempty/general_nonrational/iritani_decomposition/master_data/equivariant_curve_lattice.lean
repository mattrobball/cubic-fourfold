module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.actual_effective_monoid_and_cones
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
public import TauCeti.CategoryTheory.Sites.CommRingCat

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

universe v

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The abstract curve lattice `L = N₁(X) ⊕ ℤ³`, formal monomials `Q^d x^k y^l S^m` in `R[L]`,
coordinate homomorphism `N₁(W) →+ L` (`δ ↦ (pr₁_* φ̂_* δ, [X] · δ, -[D̂] · δ, 0)`),
curve monomials `Q_W^δ`, lattice grading `deg : L →+ ℤ`, effective monoid image `Q_W`
and dual cones `C_X`, `C_X̃` in `L`, distinguished monomial `𝔮 = y S⁻¹`, ramification
index `𝔰(r)`, and scalar bidegree (degree and even parity on lattice monomials, `z`, `λ`,
and the ramified root `𝔮^(1/𝔰(r))`) for the degeneration blowup `W = Bl_{Z × {0}}(X × ℙ¹_K)` over a field `K`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice"]
noncomputable def equivariantCurveLattice
    {K : Type} [Field K] (R : Type v) [Semiring R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model) :
    let XP1 : Over S[K] := X ⊗ Pline[S[K]]
    let pr1 := (fst X Pline[S[K]]).left
    let hpr1 : IsProper pr1 := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
      infer_instance
    let hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X Pline[S[K]])]
      infer_instance
    let phiHat := C[X,I].blowUpπ
    let hphiHat : IsProper phiHat := by
      let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let w := phiHat ≫ XP1.hom
    let hw : IsProper w := inferInstance
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    let NW := oneCycleGroup (C[X,I].blowUp) ⧸
      (⨅ L : InvertibleSheaf (C[X,I].blowUp), (oneCyclePairing w L).ker)
    let hrZ : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    (((NX × (Fin 3 → ℤ)) → AbstractLatticeAlgebra R NX) ×
      (NW →+ NX × (Fin 3 → ℤ)) ×
      (NW → AbstractLatticeAlgebra R NX) ×
      ((NX × (Fin 3 → ℤ)) →+ ℤ)) ×
      (AddSubmonoid (NX × (Fin 3 → ℤ)) ×
        AddSubmonoid (NX × (Fin 3 → ℤ)) ×
        AddSubmonoid (NX × (Fin 3 → ℤ))) ×
      AbstractLatticeAlgebra R NX ×
      ℕ ×
      (ScalarVariable NX (r : ℤ) hrZ → ℤ × ZMod 2) := by
  intro XP1 pr1 hpr1 hXP1 phiHat hphiHat w hw NX NW hrZ
  let coords := coordinatesAndCurveMonomials (K := K) R X I r hr hcodim model g
  let MW : AddSubmonoid NW := effectiveNumericalCurveClasses w
  let cones := actualEffectiveMonoidAndCones coords.2.1 MW
  have hq : coords.2.2.2 (qExponent NX) = 2 * ((r : ℤ) - 1) := by
    let : X.left.Over S[K] := ⟨X.hom⟩
    have : IsProper (X.left ↘ S[K]) := by
      change IsProper X.hom
      infer_instance
    change 2 * degreeOnNumericalQuotient (X.left ↘ S[K]) _ 0 +
      4 * 0 + 2 * (r : ℤ) * 1 + 2 * (-1) = 2 * ((r : ℤ) - 1)
    rw [map_zero]
    ring
  exact (coords, cones, qMonomial NX R, ramificationIndex (r : ℤ) hrZ,
    scalarBidegree (A := NX) (r : ℤ) hrZ coords.2.2.2 hq)

/-- The degree map of the equivariant curve lattice is even-valued. -/
theorem equivariantCurveLattice_degree_even
    {K : Type} [Field K] (R : Type v) [Semiring R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]])
    (g : degenerationGeometry X I model) :
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    ∀ v : NX × (Fin 3 → ℤ),
      Even ((equivariantCurveLattice R X I r hr hcodim model g).1.2.2.2 v) := by
  intro NX v
  exact coordinatesAndCurveMonomials_degree_even R X I r hr hcodim model g v

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
