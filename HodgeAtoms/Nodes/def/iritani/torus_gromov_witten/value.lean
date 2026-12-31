module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.predicate
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.matrix_integral.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.graph
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.orthant
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.uniqueness_and_point
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.lambda_power

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)

/-- The rank-two equivariant genus-zero primary integrals exist and are unique. -/
@[blueprint "torus_gromov_witten_exists_unique"]
theorem torusGromovWitten_existsUnique (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
    [MulAction (Bool → ℂˣ) (ComplexPoint V.over)] [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (action : IsLoopTorusAction V) (n : ℕ) (δ : effectiveNumericalCurveClasses V.structureMap)
    (v : Fin n → torusBorelCohomology Bool (ComplexPoint V.over)) :
    ∃! p : MvPolynomial Bool ℂ, IsTorusGromovWittenValue V n δ v p := by
  let F : ℤ → ℤ → Polynomial ℂ → Prop := fun a b p =>
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X V.over :=
      Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom V.over
    letI := loopCocharacterAction a b (ComplexPoint V.over)
    letI := loopCocharacterAction_continuousSMul a b (ComplexPoint V.over)
    IsGeometricBorelDescendantValue V n δ
      (fun i => torusBorelOneParameterRestriction a b (ComplexPoint V.over) (v i)) (fun _ => 0) p
  have single : ∀ a b p q, F a b p → F a b q → p = q := by
    intro a b p q h k
    unfold F at h k
    obtain ⟨st,m,c,hp⟩ := h.1
    have he := hp.trans (k.2 st m c).symm
    apply sub_eq_zero.mp
    ext r
    rw [Polynomial.coeff_zero]
    by_contra hn
    apply aeval_borelLambda_punit_component_ne_zero (p-q) r hn
    rw [map_sub, he, sub_self, DirectSum.zero_apply]
  have mat (a b c d : ℤ) : ∃ p : MvPolynomial Bool ℂ, ∀ i j : ℕ, i = 1 ∨ j = 1 →
      F (a*i+c*j) (b*i+d*j) (MvPolynomial.aeval (fun k : Bool =>
        if k then Polynomial.C (i : ℂ)*Polynomial.X else Polynomial.C (j : ℂ)*Polynomial.X) p) :=
    torusGromovWitten_matrix_of_singletons V action n δ v a b c d
  obtain ⟨p,hp⟩ := mat 1 0 0 1
  suffices hv : IsTorusGromovWittenValue V n δ v p from
    ⟨p,hv,fun q hq => torusGromovWitten_unique V n δ v q p hq hv⟩
  apply (isTorusGromovWittenValue_iff V n δ v p).mpr
  apply torusGromovWitten_interpolation F single p
  · apply torusGromovWitten_graph F single p
    · intro k
      simpa using hp 1 k (Or.inl rfl)
    · intro b
      obtain ⟨q,hq⟩ := mat 1 0 0 b
      exact ⟨q, fun k => by simpa using hq 1 k (Or.inl rfl),
        fun k => by simpa using hq k 1 (Or.inr rfl)⟩
  · intro a b
    obtain ⟨q,hq⟩ := mat a b 1 1
    exact ⟨q, fun k => by simpa using hq 1 k (Or.inl rfl)⟩

/-- The rank-two equivariant genus-zero primary Gromov–Witten invariant of a smooth projective
variety with an algebraic action of a rank-two torus, in a numerical class. -/
@[blueprint "torus_gromov_witten", no_expose]
def torusGromovWitten (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
    [MulAction (Bool → ℂˣ) (ComplexPoint V.over)] [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (action : IsLoopTorusAction V) (n : ℕ) (δ : effectiveNumericalCurveClasses V.structureMap)
    (v : Fin n → torusBorelCohomology Bool (ComplexPoint V.over)) : MvPolynomial Bool ℂ :=
  (torusGromovWitten_existsUnique V action n δ v).choose

end HodgeAtoms
