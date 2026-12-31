module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.graph_singleton
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.rank_two_coordinates.matrix
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_lift
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.parameter
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.action_restrict
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.uniqueness_and_point
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.independent
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.pairing_stage.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.comp.api
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The two graph families for one integer matrix come from a common polynomial. -/
theorem torusGromovWitten_matrix_of_singletons
    (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
    [act : MulAction (Bool → ℂˣ) (ComplexPoint V.over)]
    [cont : ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
    (action : IsLoopTorusAction V) (n : ℕ) (δ : effectiveNumericalCurveClasses V.structureMap)
    (v : Fin n → torusBorelCohomology Bool (ComplexPoint V.over))
    (a b c d : ℤ) :
    ∃ p : MvPolynomial Bool ℂ, ∀ i j : ℕ, i = 1 ∨ j = 1 →
      let u := a*i+c*j
      let t := b*i+d*j
      letI : ModObj (T₁).X V.over := Mod.scalarRestriction (loopTorusCocharacter u t).hom.hom V.over
      letI := loopCocharacterAction u t (ComplexPoint V.over)
      letI := loopCocharacterAction_continuousSMul u t (ComplexPoint V.over)
      IsGeometricBorelDescendantValue V n δ
        (fun l => torusBorelOneParameterRestriction u t (ComplexPoint V.over) (v l)) (fun _ => 0)
        (MvPolynomial.aeval (fun k : Bool => if k then Polynomial.C (i : ℂ)*Polynomial.X
          else Polynomial.C (j : ℂ)*Polynomial.X) p) := by
  classical
  obtain ⟨φ,ψ,hψ,hφ,hcomp⟩ := torusMatrixRestriction a b c d
  have hex := rankTwo_graph_singleton V action n δ v a b c d φ ψ hψ hφ hcomp
  dsimp only at hex
  choose D hd using hex
  let hsmul : Continuous (fun p : (Bool → ℂˣ) × ComplexPoint V.over => ψ p.1 • p.2) :=
    (hψ.comp continuous_fst).smul continuous_snd
  let newAct := MulAction.compHom (ComplexPoint V.over) ψ
  let newCont : @ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over) newAct.toSMul _ _ :=
    ⟨hsmul⟩
  let w := fun l : Fin n => @torusBorelPullback Bool Bool (ComplexPoint V.over) (ComplexPoint V.over)
    _ newAct _ act _ _ newCont cont ψ hψ (ContinuousMap.id _) (fun _ _ => rfl) (v l)
  let x := fun (β : representedStableMapNumericalFiber V δ) (s q : ℕ) =>
    (HomologicalComplex.homologyMap
      ((betti_hc_cochain_comparison ℂ).choose (torusBorelApproximation Bool PUnit.{1} s)).inv q).hom
      (finiteBorelDescendantCoefficient δ (Finset.univ : Finset PUnit.{1})
        (fun _ => δ) (fun _ => True) (by intro l; simp)
        ((D β s).reindex Subtype.val) (fun l => (w l).val s) (fun _ => 0) q)
  have bound (β : representedStableMapNumericalFiber V δ) :
      ∃ N : ℕ, ∀ s q : ℕ, N < q → x β s q = 0 := by
    letI : MulAction (Bool → ℂˣ) (ComplexPoint V.over) := newAct
    obtain ⟨N,h⟩ := rankTwo_finiteBorelDescendantCoefficient_degree_bound δ
      (Finset.univ : Finset PUnit.{1}) (fun _ => δ) (fun _ => True) (by intro l; simp)
      (fun _ => gwVirtualDimension V n β.val.2) (fun s => (D β s).reindex Subtype.val)
      (fun s _ => (hd β s).1) w
    exact ⟨N, fun s q hq => by unfold x; rw [h s q hq, map_zero]⟩
  choose N hN using bound
  let B := fun β : representedStableMapNumericalFiber V δ =>
    max (N β) (-(gwVirtualDimension V n β.val.2)).toNat
  let S := Finset.univ.sup B
  have hS (β : representedStableMapNumericalFiber V δ) : B β ≤ S :=
    Finset.le_sup (f := B) (Finset.mem_univ β)
  choose z hz using fun β => torusBorelCohomology_lift_stage S S (by omega) (x β S)
  obtain ⟨p,hp⟩ := torusBorelParameterHom_punit_bijective.surjective (∑ β, z β)
  refine ⟨p, ?_⟩
  intro i j hij u t
  letI : MulAction (Bool → ℂˣ) (ComplexPoint V.over) := act
  letI : ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over) := cont
  letI : ModObj (T₁).X V.over := Mod.scalarRestriction (loopTorusCocharacter u t).hom.hom V.over
  letI := loopCocharacterAction u t (ComplexPoint V.over)
  letI := loopCocharacterAction_continuousSMul u t (ComplexPoint V.over)
  let ins := fun l => torusBorelOneParameterRestriction u t (ComplexPoint V.over) (v l)
  obtain ⟨st, mark, compat⟩ := exists_compatible_geometricBorelStages V
    (isLoopTorusAction_restrict V action u t) n δ ins (fun _ => 0)
  have eq : Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ)
      (MvPolynomial.aeval (fun k : Bool => if k then Polynomial.C (i : ℂ)*Polynomial.X
        else Polynomial.C (j : ℂ)*Polynomial.X) p) =
      geometricBorelDescendantIntegral V n δ ins (fun _ => 0) st mark compat := by
    have e := torusBorelOneParameterRestriction_parameterHom i j PUnit.{1} p
    simp only [Int.cast_natCast,hp] at e
    rw [← e, map_sum]
    apply DirectSum.ext
    intro q
    let s := max q S
    have hq : q ≤ s := le_max_left _ _
    rw [geometricBorelDescendantIntegral_component_of_le V n δ ins (fun _ => 0) st mark compat q s hq,
      finiteBorelDescendantCoefficient_eq_sum_singleton_reindex, DFinsupp.finsetSum_apply,
      DFinsupp.finsetSum_apply, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro β _
    have hb := hS β
    unfold B at hb
    have hx : (z β).val s q = x β s q := by
      by_cases h : q ≤ S
      · rw [show s = S from max_eq_right h]
        exact (hz β).1 q h
      · rw [(hz β).2 s q (by omega), hN β s q (by omega)]
    have hh := (hd β s).2 (by unfold s; omega) i j hij
      ((st s).reindex (fun _ : PUnit.{1} => β)) (mark s β) q hq (z β) hx
    simpa only [FiniteBorelDescendantStage.reindex_reindex] using hh
  exact ⟨⟨st, mark, compat, eq⟩, fun st' mark' compat' => eq.trans
    (geometricBorelDescendantIntegral_independent V n δ ins (fun _ => 0)
      st st' mark mark' compat compat')⟩

end HodgeAtoms
