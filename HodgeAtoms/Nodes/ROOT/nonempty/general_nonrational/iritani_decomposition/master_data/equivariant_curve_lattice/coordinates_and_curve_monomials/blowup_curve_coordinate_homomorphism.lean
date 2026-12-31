module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.degeneration_infinity_divisor_effective_cartier
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import Mathlib.Data.Fin.VecNotation
public import Hironaka.Scheme.BlowUp.Glue.BlowUp
public import TauCeti.RingTheory.Nagata
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import TauCeti.CategoryTheory.EquivalenceRelation

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (degreeOnNumericalQuotient)

universe v

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The numerical curve coordinate homomorphism `c : N₁(W) →+ N₁(X) × (Fin 3 → ℤ)` and
the associated formal curve monomial map `δ ↦ Q_W^δ = AddMonoidAlgebra.single (c δ) 1`
in `R[N₁(X) ⊕ ℤ³]`, for the deformation-to-the-normal-cone blowup `W = Bl_{Z × {0}}(X × ℙ¹)`
supplied by `degenerationGeometry`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism"]
noncomputable def blowupCurveCoordinateHomomorphism
    {K : Type} [Field K] (R : Type v) [Semiring R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (_hr : 2 ≤ r)
    (_hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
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
    (NW →+ NX × (Fin 3 → ℤ)) × (NW → AbstractLatticeAlgebra R NX) := by
  intro XP1 pr1 hpr1 hXP1 phiHat hphiHat w hw NX NW
  let push : NW →+ NX :=
    (properNumericalCurvePushforward pr1 (Over.w (fst X Pline[S[K]]))).comp
      (properNumericalCurvePushforward phiHat rfl)
  have hXinf_cartier := HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model g
  let degXinf : NW →+ ℤ := degreeOnNumericalQuotient w hXinf_cartier.toInvertibleSheaf.dual
  let degDhat : NW →+ ℤ := degreeOnNumericalQuotient w g.deformationCartier.toInvertibleSheaf.dual
  let c : NW →+ NX × (Fin 3 → ℤ) :=
    { toFun := fun δ => (push δ, ![degXinf δ, -degDhat δ, 0])
      map_zero' := by
        apply Prod.ext
        · simp
        · funext i; fin_cases i <;> simp
      map_add' := fun δ₁ δ₂ => by
        apply Prod.ext
        · simp
        · funext i; fin_cases i <;> simp; ring }
  exact (c, fun δ => AddMonoidAlgebra.single (c δ) (1 : R))

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
