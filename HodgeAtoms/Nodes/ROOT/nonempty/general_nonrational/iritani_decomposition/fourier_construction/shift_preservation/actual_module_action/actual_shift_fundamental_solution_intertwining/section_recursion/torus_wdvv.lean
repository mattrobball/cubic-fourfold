module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_split_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.word_wdvv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_wdvv_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.torus_split_value.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_add
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_smul
import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.correlator_slot
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing
import Mathlib.Algebra.MvPolynomial.Equiv
import TauCeti.Algebra.MvPolynomial.Equiv
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "P" => MvPolynomial Bool ℂ

variable (V : SmoothProjectiveComplexVariety) [ModObj (T₂).X V.over]
  [MulAction (Bool → ℂˣ) (ComplexPoint V.over)] [ContinuousSMul (Bool → ℂˣ) (ComplexPoint V.over)]
  (action : IsLoopTorusAction V)

local notation "H₂[" V "]" => torusBorelCohomology Bool (ComplexPoint (V).over)
local notation "GW[" V ", " a "]" => fun (δ : effectiveNumericalCurveClasses (V).structureMap)
  (v : List H₂[V]) => torusGromovWitten V a v.length δ v.get

/-- Associativity for the invariants of a variety with an action of the rank-two torus, with an
ordered word of further insertions. -/
@[blueprint "HodgeAtoms.torusGromovWitten_word_wdvv"]
theorem torusGromovWitten_word_wdvv
    [Finset.HasAntidiagonal (effectiveNumericalCurveClasses V.structureMap)]
    {J : Type} [LinearOrder J] (cls : J → H₂[V]) (deg : J → ℕ)
    (hcls : ∀ j, cls j ∈ torusBorelDegree Bool (ComplexPoint V.over) (deg j : ℤ))
    (b c e a : H₂[V]) (nb nc ne : ℕ)
    (hb : b ∈ torusBorelDegree Bool (ComplexPoint V.over) (nb : ℤ))
    (hc : c ∈ torusBorelDegree Bool (ComplexPoint V.over) (nc : ℤ))
    (he : e ∈ torusBorelDegree Bool (ComplexPoint V.over) (ne : ℤ))
    (δ : effectiveNumericalCurveClasses V.structureMap) (w : List J)
    (q q' : effectiveNumericalCurveClasses V.structureMap ×
      effectiveNumericalCurveClasses V.structureMap → Finset (Fin w.length) → P)
    (hq : ∀ p ∈ Finset.antidiagonal δ, ∀ U : Finset (Fin w.length),
      IsTorusSplitValue V action p.1 p.2
        (b :: c :: ((U.sort (· ≤ ·)).map w.get).map cls)
        (e :: ((Uᶜ.sort (· ≤ ·)).map w.get).map cls ++ [a]) (q p U))
    (hq' : ∀ p ∈ Finset.antidiagonal δ, ∀ U : Finset (Fin w.length),
      IsTorusSplitValue V action p.1 p.2
        (b :: e :: ((U.sort (· ≤ ·)).map w.get).map cls)
        (c :: ((Uᶜ.sort (· ≤ ·)).map w.get).map cls ++ [a]) (q' p U)) :
    let sg (U : Finset (Fin w.length)) : P :=
      (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
        (U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get : P)
    let sz (U : Finset (Fin w.length)) : ℕ := (((U.sort (· ≤ ·)).map w.get).map deg).sum
    ∑ p ∈ Finset.antidiagonal δ, ∑ U : Finset (Fin w.length),
        (-1 : P) ^ (ne * sz U) * sg U * q p U =
      (-1 : P) ^ (nc * ne) * ∑ p ∈ Finset.antidiagonal δ, ∑ U : Finset (Fin w.length),
        (-1 : P) ^ (nc * sz U) * sg U * q' p U := by
  classical
  show (∑ p ∈ Finset.antidiagonal δ, ∑ U : Finset (Fin w.length),
        (-1 : P) ^ (ne * (((U.sort (· ≤ ·)).map w.get).map deg).sum) *
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : P) * q p U) =
      (-1 : P) ^ (nc * ne) * ∑ p ∈ Finset.antidiagonal δ, ∑ U : Finset (Fin w.length),
        (-1 : P) ^ (nc * (((U.sort (· ≤ ·)).map w.get).map deg).sum) *
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : P) * q' p U
  set L : P := ∑ p ∈ Finset.antidiagonal δ, ∑ U : Finset (Fin w.length),
        (-1 : P) ^ (ne * (((U.sort (· ≤ ·)).map w.get).map deg).sum) *
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : P) * q p U with hL
  set R : P := (-1 : P) ^ (nc * ne) * ∑ p ∈ Finset.antidiagonal δ, ∑ U : Finset (Fin w.length),
        (-1 : P) ^ (nc * (((U.sort (· ≤ ·)).map w.get).map deg).sum) *
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : P) * q' p U with hR
  have hspec : ∀ a b : ℤ,
      MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
        else Polynomial.C (b : ℂ) * Polynomial.X) L =
      MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
        else Polynomial.C (b : ℂ) * Polynomial.X) R := by
    intro u v
    letI : ModObj (T₁).X V.over :=
      Mod.scalarRestriction (loopTorusCocharacter u v).hom.hom V.over
    letI := loopCocharacterAction u v (ComplexPoint V.over)
    letI := loopCocharacterAction_continuousSMul u v (ComplexPoint V.over)
    letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint V.over) ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ)
        (borelLambda (ComplexPoint V.over) ℂ)).toRingHom
    have hact1 : IsRankOneTorusAction V := by
      letI : MulAction (𝟙_ (Over S) ⟶ (T₁).X) (ComplexPoint V.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction (𝟙_ (Over S) ⟶ (T₂).X) (ComplexPoint V.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      intro g x
      have hscalar : g • x = (g ≫ (loopTorusCocharacter u v).hom.hom) • x := by
        change CategoryStruct.comp (lift g x)
            (CategoryStruct.comp ((loopTorusCocharacter u v).hom.hom ▷ V.over)
              (ModObj.smul (M := (T₂).X) (X := V.over))) =
          CategoryStruct.comp (lift (g ≫ (loopTorusCocharacter u v).hom.hom) x)
            (ModObj.smul (M := (T₂).X) (X := V.over))
        rw [← Category.assoc, lift_whiskerRight]
      have hpoint : ∀ i : Bool, TauCeti.SplitTorus.schemePointsMulEquiv
            (ClosedPointAction.baseIso.hom ≫ (g ≫ (loopTorusCocharacter u v).hom.hom)) ⟨i⟩ =
          loopCocharacter u v (TauCeti.SplitTorus.schemePointsMulEquiv
            (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) i := by
        intro i
        have hcomp : ClosedPointAction.baseIso.hom ≫ (g ≫ (loopTorusCocharacter u v).hom.hom) =
            ((ClosedPointAction.baseIso.hom ≫ g) ≫
              (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
                (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))).hom.hom) ≫
            (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} Bool)
              (AddMonoidHom.toMultiplicative
                (u • Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) +
                  v • Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool)))).hom.hom := by
          rw [loopTorusCocharacter_eq]
          simp only [Category.assoc]
          rfl
        rw [hcomp, TauCeti.SplitTorus.schemePointsMulEquiv_cocharacterGroupSchemeMap,
          TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap]
        cases i <;>
          simp [loopCocharacter, Finsupp.prod_single_index,
            TauCeti.SplitTorus.cocharEquiv_apply, AddMonoidHom.smul_apply,
            Finsupp.applyAddHom_apply, toAdd_ofAdd]
      have h2 := action (g ≫ (loopTorusCocharacter u v).hom.hom) x
      calc (TauCeti.SplitTorus.schemePointsMulEquiv
              (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x =
            (loopCocharacter u v (TauCeti.SplitTorus.schemePointsMulEquiv
              (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩)) • x := rfl
        _ = (fun i : Bool => TauCeti.SplitTorus.schemePointsMulEquiv
              (ClosedPointAction.baseIso.hom ≫ (g ≫ (loopTorusCocharacter u v).hom.hom))
              ⟨i⟩) • x := by
            congr 1
            funext i
            exact (hpoint i).symm
        _ = (g ≫ (loopTorusCocharacter u v).hom.hom) • x := h2
        _ = g • x := hscalar.symm
    obtain ⟨-, B, cor, hInputs⟩ := geometricBorelFundamentalSolutionRealization V hact1
    have hdeg : ∀ j q, q ≠ deg j →
        (torusBorelOneParameterRestriction u v (ComplexPoint V.over) (cls j)) q = 0 := by
      intro j q hq
      by_contra hne
      exact hq (torusBorelOneParameterRestriction_mem_degree u v (ComplexPoint V.over) (deg j)
        (cls j) (hcls j) q hne)
    have hb' : ∀ q, q ≠ nb →
        (torusBorelOneParameterRestriction u v (ComplexPoint V.over) b) q = 0 := by
      intro q hq
      by_contra hne
      exact hq (torusBorelOneParameterRestriction_mem_degree u v (ComplexPoint V.over) nb b hb q hne)
    have hc' : ∀ q, q ≠ nc →
        (torusBorelOneParameterRestriction u v (ComplexPoint V.over) c) q = 0 := by
      intro q hq
      by_contra hne
      exact hq (torusBorelOneParameterRestriction_mem_degree u v (ComplexPoint V.over) nc c hc q hne)
    have he' : ∀ q, q ≠ ne →
        (torusBorelOneParameterRestriction u v (ComplexPoint V.over) e) q = 0 := by
      intro q hq
      by_contra hne
      exact hq (torusBorelOneParameterRestriction_mem_degree u v (ComplexPoint V.over) ne e he q hne)
    have hwdvv := geometricBorel_word_wdvv V hact1 B cor hInputs
      (fun j => torusBorelOneParameterRestriction u v (ComplexPoint V.over) (cls j)) deg hdeg
      (torusBorelOneParameterRestriction u v (ComplexPoint V.over) b)
      (torusBorelOneParameterRestriction u v (ComplexPoint V.over) c)
      (torusBorelOneParameterRestriction u v (ComplexPoint V.over) e)
      (torusBorelOneParameterRestriction u v (ComplexPoint V.over) a)
      nb nc ne hb' hc' he' δ w
    have hspan : Submodule.span (Polynomial ℂ)
        (Set.range (torusBorelOneParameterRestriction u v (ComplexPoint V.over))) = ⊤ :=
      torusBorelOneParameterRestriction_span V action u v
    have hGWcor : ∀ (d : effectiveNumericalCurveClasses V.structureMap) (xs : List H₂[V])
        (b : H₂[V]),
        MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (u : ℂ) * Polynomial.X
            else Polynomial.C (v : ℂ) * Polynomial.X)
            (torusGromovWitten V action (xs ++ [b]).length d (xs ++ [b]).get)
          = cor d 0 (xs.map (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) b) := by
      intro d xs b
      have h1 := (isTorusGromovWittenValue_iff V (xs ++ [b]).length d (xs ++ [b]).get _).mp
        (isTorusGromovWittenValue_torusGromovWitten V action (xs ++ [b]).length d
          (xs ++ [b]).get) u v
      have h2 := hInputs.2 d 0
        (xs.map (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))
        (torusBorelOneParameterRestriction u v (ComplexPoint V.over) b)
      have hlen : (xs ++ [b]).length =
          ((xs.map (torusBorelOneParameterRestriction u v (ComplexPoint V.over))) ++
            [torusBorelOneParameterRestriction u v (ComplexPoint V.over) b]).length := by
        simp
      have h1' := IsGeometricBorelDescendantValue.cast_fin (Y := V) hlen d _ _ _ h1
      have hin : (fun i => (fun j => torusBorelOneParameterRestriction u v (ComplexPoint V.over)
            ((xs ++ [b]).get j)) (Fin.cast hlen.symm i)) =
          (((xs.map (torusBorelOneParameterRestriction u v (ComplexPoint V.over))) ++
            [torusBorelOneParameterRestriction u v (ComplexPoint V.over) b]).get) := by
        funext i
        have hcast : (Fin.cast hlen.symm i).val = i.val := rfl
        have hiL : i.val < xs.length + 1 := by
          have h := i.isLt
          simp only [List.length_append, List.length_map, List.length_singleton] at h
          omega
        by_cases hi : i.val < xs.length
        · simp only [hcast, List.get_eq_getElem, List.getElem_append_left hi,
            List.getElem_append_left (show i.val <
              (xs.map (torusBorelOneParameterRestriction u v (ComplexPoint V.over))).length by
              simpa using hi), List.getElem_map]
        · have hieq : i.val = xs.length := by omega
          simp only [hcast, List.get_eq_getElem,
            List.getElem_append_right (show xs.length ≤ xs.length from Nat.le_refl _),
            List.getElem_append_right (show
              (xs.map (torusBorelOneParameterRestriction u v (ComplexPoint V.over))).length
                ≤ xs.length by simp),
            List.length_map, hieq, Nat.sub_self, List.getElem_cons_zero]
      rw [hin] at h1'
      have hdesc : (fun i : Fin (((xs.map (torusBorelOneParameterRestriction u v
              (ComplexPoint V.over))) ++
            [torusBorelOneParameterRestriction u v (ComplexPoint V.over) b]).length) =>
          if i.val =
            (xs.map (torusBorelOneParameterRestriction u v (ComplexPoint V.over))).length
            then (0 : ℕ) else 0) = (fun _ => 0) := by
        funext i
        by_cases h : i.val =
            (xs.map (torusBorelOneParameterRestriction u v (ComplexPoint V.over))).length <;>
          simp [h]
      dsimp only at h2
      rw [hdesc] at h2
      exact geometricBorelDescendantValue_unique V borelLambda_aeval_punit_injective _ _ _ _ _ _
        h1' h2
    have hGWB : ∀ x y : H₂[V],
        MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (u : ℂ) * Polynomial.X
            else Polynomial.C (v : ℂ) * Polynomial.X)
            (torusGromovWitten V action ([x, y, 1] : List H₂[V]).length 0
              ([x, y, 1] : List H₂[V]).get)
          = B (torusBorelOneParameterRestriction u v (ComplexPoint V.over) x)
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) y) := by
      intro x y
      have h1 := (isTorusGromovWittenValue_iff V ([x, y, 1] : List H₂[V]).length 0
          ([x, y, 1] : List H₂[V]).get _).mp
        (isTorusGromovWittenValue_torusGromovWitten V action ([x, y, 1] : List H₂[V]).length 0
          ([x, y, 1] : List H₂[V]).get) u v
      have h2 := hInputs.1 (torusBorelOneParameterRestriction u v (ComplexPoint V.over) x)
        (torusBorelOneParameterRestriction u v (ComplexPoint V.over) y)
      have hlen3 : ([x, y, 1] : List H₂[V]).length = 3 := rfl
      have h1' := IsGeometricBorelDescendantValue.cast_fin (Y := V) hlen3 0 _ _ _ h1
      have hin : (fun i => (fun j => torusBorelOneParameterRestriction u v (ComplexPoint V.over)
            (([x, y, 1] : List H₂[V]).get j)) (Fin.cast hlen3.symm i)) =
          ![torusBorelOneParameterRestriction u v (ComplexPoint V.over) x,
            torusBorelOneParameterRestriction u v (ComplexPoint V.over) y, 1] := by
        funext i
        fin_cases i <;> simp [map_one]
      rw [hin] at h1'
      exact geometricBorelDescendantValue_unique V borelLambda_aeval_punit_injective _ _ _ _ _ _
        h1' h2
    have hcorlin : ∀ (d : effectiveNumericalCurveClasses V.structureMap)
        (tail : List (BorelCohomologyRing (ComplexPoint V.over) ℂ))
        (b : BorelCohomologyRing (ComplexPoint V.over) ℂ),
        (∀ z₁ z₂ : BorelCohomologyRing (ComplexPoint V.over) ℂ,
          cor d 0 ((z₁ + z₂) :: tail) b = cor d 0 (z₁ :: tail) b + cor d 0 (z₂ :: tail) b) ∧
        ∀ (r : Polynomial ℂ) (z : BorelCohomologyRing (ComplexPoint V.over) ℂ),
          cor d 0 ((r • z) :: tail) b = r * cor d 0 (z :: tail) b := by
      intro d tail b
      have hdesc : ∀ (xs : List (BorelCohomologyRing (ComplexPoint V.over) ℂ)),
          (fun i : Fin ((xs ++ [b]).length) => if i.val = xs.length then (0 : ℕ) else 0) =
            (fun _ => 0) := by
        intro xs
        funext i
        by_cases h : i.val = xs.length <;> simp [h]
      have hval : ∀ xs : List (BorelCohomologyRing (ComplexPoint V.over) ℂ),
          IsGeometricBorelDescendantValue V (xs ++ [b]).length d (xs ++ [b]).get (fun _ => 0)
            (cor d 0 xs b) := by
        intro xs
        have h := hInputs.2 d 0 xs b
        dsimp only at h
        rwa [hdesc xs] at h
      constructor
      · intro z₁ z₂
        have hw : ∀ j : Fin (((z₁ :: tail) ++ [b]).length),
            j ≠ ⟨0, by simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil]; omega⟩ →
            (((z₂ :: tail) ++ [b]).get) j = (((z₁ :: tail) ++ [b]).get) j := by
          intro j hj
          have hj0 : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
          obtain ⟨m, hm⟩ : ∃ m, j.val = m + 1 := Nat.exists_eq_succ_of_ne_zero hj0
          have hmlt : m < tail.length + 1 := by
            have h := j.isLt
            simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at h
            omega
          simp only [List.get_eq_getElem, hm, List.getElem_append]
          split_ifs with h1 h2 h2
          · simp only [List.getElem_cons_succ]
          · simp only [List.length_cons] at h1 h2; exact (h2 h1).elim
          · simp only [List.length_cons] at h1 h2; exact (h1 h2).elim
          · have hm_eq : m = tail.length := by
              simp only [List.length_cons] at h1
              omega
            simp only [List.length_cons, hm_eq, Nat.sub_self, List.getElem_cons_zero]
        have hadd := geometricBorelDescendantValue_add V _ d _ _ (fun _ => 0)
          ⟨0, by simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil]; omega⟩
          _ _ (hval (z₁ :: tail)) (hval (z₂ :: tail)) hw
        have hupd : Function.update (((z₁ :: tail) ++ [b]).get)
            ⟨0, by simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil]; omega⟩
            ((((z₁ :: tail) ++ [b]).get)
              ⟨0, by simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil]; omega⟩ +
              (((z₂ :: tail) ++ [b]).get)
              ⟨0, by simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil]; omega⟩) =
            (((z₁ + z₂) :: tail) ++ [b]).get := by
          funext j
          by_cases hj : j = ⟨0, by simp only [List.length_append, List.length_cons,
            List.length_singleton, List.length_nil]; omega⟩
          · subst hj
            rw [Function.update_self]
            simp [List.get_eq_getElem]
          · rw [Function.update_of_ne hj]
            have hj0 : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
            obtain ⟨m, hm⟩ : ∃ m, j.val = m + 1 := Nat.exists_eq_succ_of_ne_zero hj0
            have hmlt : m < tail.length + 1 := by
              have h := j.isLt
              simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at h
              omega
            simp only [List.get_eq_getElem, hm, List.getElem_append]
            split_ifs with h1 h2 h2
            · simp only [List.getElem_cons_succ]
            · simp only [List.length_cons] at h1 h2; exact (h2 h1).elim
            · simp only [List.length_cons] at h1 h2; exact (h1 h2).elim
            · have hm_eq : m = tail.length := by
                simp only [List.length_cons] at h1
                omega
              simp only [List.length_cons, hm_eq, Nat.sub_self, List.getElem_cons_zero]
        rw [hupd] at hadd
        exact geometricBorelDescendantValue_unique V borelLambda_aeval_punit_injective _ _ _ _ _ _
          (hval ((z₁ + z₂) :: tail)) hadd
      · intro r z
        have hsmul := geometricBorelDescendantValue_smul V _ d _ (fun _ => 0)
          ⟨0, by simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil]; omega⟩
          r _ (hval (z :: tail))
        have hupd : Function.update (((z :: tail) ++ [b]).get)
            ⟨0, by simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil]; omega⟩
            (r • (((z :: tail) ++ [b]).get)
              ⟨0, by simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil]; omega⟩) =
            (((r • z) :: tail) ++ [b]).get := by
          funext j
          by_cases hj : j = ⟨0, by simp only [List.length_append, List.length_cons,
            List.length_singleton, List.length_nil]; omega⟩
          · subst hj
            rw [Function.update_self]
            simp [List.get_eq_getElem]
          · rw [Function.update_of_ne hj]
            have hj0 : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
            obtain ⟨m, hm⟩ : ∃ m, j.val = m + 1 := Nat.exists_eq_succ_of_ne_zero hj0
            have hmlt : m < tail.length + 1 := by
              have h := j.isLt
              simp only [List.length_append, List.length_cons, List.length_singleton, List.length_nil] at h
              omega
            simp only [List.get_eq_getElem, hm, List.getElem_append]
            split_ifs with h1 h2 h2
            · simp only [List.getElem_cons_succ]
            · simp only [List.length_cons] at h1 h2; exact (h2 h1).elim
            · simp only [List.length_cons] at h1 h2; exact (h1 h2).elim
            · have hm_eq : m = tail.length := by
                simp only [List.length_cons] at h1
                omega
              simp only [List.length_cons, hm_eq, Nat.sub_self, List.getElem_cons_zero]
        rw [hupd] at hsmul
        exact geometricBorelDescendantValue_unique V borelLambda_aeval_punit_injective _ _ _ _ _ _
          (hval ((r • z) :: tail)) hsmul
    have hlist : ∀ l : List (Fin w.length), (((l.map w.get).map cls).map
        (torusBorelOneParameterRestriction u v (ComplexPoint V.over))) =
        ((l.map w.get).map (fun j => torusBorelOneParameterRestriction u v (ComplexPoint V.over) (cls j))) := by
      intro l
      exact List.map_map
    have hterm : ∀ p ∈ Finset.antidiagonal δ, ∀ U : Finset (Fin w.length),
        MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (u : ℂ) * Polynomial.X
            else Polynomial.C (v : ℂ) * Polynomial.X) (q p U)
          = cor p.2 0 (B.symm (cor p.1 0
              ((torusBorelOneParameterRestriction u v (ComplexPoint V.over) b) ::
                (torusBorelOneParameterRestriction u v (ComplexPoint V.over) c) ::
                ((U.sort (· ≤ ·)).map w.get).map
                  (fun j => torusBorelOneParameterRestriction u v (ComplexPoint V.over) (cls j)))) ::
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) e) ::
              (((Uᶜ.sort (· ≤ ·)).map w.get).map
                (fun j => torusBorelOneParameterRestriction u v (ComplexPoint V.over) (cls j))))
            (torusBorelOneParameterRestriction u v (ComplexPoint V.over) a) := by
      intro p hp U
      obtain (⟨x, hxdual, hxval⟩ | ⟨x, hxdual, hxval⟩) :=
        (isTorusSplitValue_iff V action p.1 p.2 _ _ _).mp (hq p hp U)
      · have hBx : ∀ y : H₂[V],
            B (torusBorelOneParameterRestriction u v (ComplexPoint V.over) x)
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) y)
            = cor p.1 0 ((b :: c :: ((U.sort (· ≤ ·)).map w.get).map cls).map
                (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) y) := by
          intro y
          have h3 := congrArg (MvPolynomial.aeval (fun i : Bool =>
            if i then Polynomial.C (u : ℂ) * Polynomial.X
            else Polynomial.C (v : ℂ) * Polynomial.X)) (hxdual y)
          rw [hGWB x y, hGWcor p.1 _ y] at h3
          exact h3
        have hBxF : B (torusBorelOneParameterRestriction u v (ComplexPoint V.over) x) =
            cor p.1 0 ((b :: c :: ((U.sort (· ≤ ·)).map w.get).map cls).map
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over))) := by
          apply LinearMap.ext_on_range hspan
          intro y
          exact hBx y
        have hxbar : torusBorelOneParameterRestriction u v (ComplexPoint V.over) x =
            B.symm (cor p.1 0 ((b :: c :: ((U.sort (· ≤ ·)).map w.get).map cls).map
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))) := by
          apply B.injective
          rw [hBxF, LinearEquiv.apply_symm_apply]
        have h2 := hGWcor p.2 (x :: e :: ((Uᶜ.sort (· ≤ ·)).map w.get).map cls) a
        simp only [List.map_cons] at h2
        have h3 : MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (u : ℂ) * Polynomial.X
              else Polynomial.C (v : ℂ) * Polynomial.X) (q p U)
            = cor p.2 0 (torusBorelOneParameterRestriction u v (ComplexPoint V.over) x ::
                torusBorelOneParameterRestriction u v (ComplexPoint V.over) e ::
                (((Uᶜ.sort (· ≤ ·)).map w.get).map cls).map
                  (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) a) := by
          rw [← hxval]
          exact h2
        rw [hxbar] at h3
        simp only [List.map_cons] at h3
        rw [hlist, hlist] at h3
        exact h3
      · have hB : ∀ y : H₂[V],
            B (torusBorelOneParameterRestriction u v (ComplexPoint V.over) y)
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) x)
            = cor p.2 0 (torusBorelOneParameterRestriction u v (ComplexPoint V.over) y ::
                torusBorelOneParameterRestriction u v (ComplexPoint V.over) e ::
                (((Uᶜ.sort (· ≤ ·)).map w.get).map cls).map
                  (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) a) := by
          intro y
          have h3 := congrArg (MvPolynomial.aeval (fun i : Bool =>
            if i then Polynomial.C (u : ℂ) * Polynomial.X
            else Polynomial.C (v : ℂ) * Polynomial.X)) (hxdual y)
          rw [hGWB y x] at h3
          have h2 := hGWcor p.2 (y :: e :: ((Uᶜ.sort (· ≤ ·)).map w.get).map cls) a
          simp only [List.map_cons] at h2
          rw [h3]
          exact h2
        have hlin : ∀ z : BorelCohomologyRing (ComplexPoint V.over) ℂ,
            B z (torusBorelOneParameterRestriction u v (ComplexPoint V.over) x)
              = cor p.2 0 (z :: torusBorelOneParameterRestriction u v (ComplexPoint V.over) e ::
                  (((Uᶜ.sort (· ≤ ·)).map w.get).map cls).map
                    (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))
                (torusBorelOneParameterRestriction u v (ComplexPoint V.over) a) := by
          let Lb : BorelCohomologyRing (ComplexPoint V.over) ℂ →ₗ[Polynomial ℂ]
              Polynomial ℂ :=
            { toFun := fun z => B z (torusBorelOneParameterRestriction u v
                (ComplexPoint V.over) x)
              map_add' := fun z₁ z₂ => by simp [map_add]
              map_smul' := fun r z => by simp [map_smul] }
          let Lc : BorelCohomologyRing (ComplexPoint V.over) ℂ →ₗ[Polynomial ℂ]
              Polynomial ℂ :=
            { toFun := fun z => cor p.2 0 (z :: torusBorelOneParameterRestriction u v
                  (ComplexPoint V.over) e ::
                  (((Uᶜ.sort (· ≤ ·)).map w.get).map cls).map
                    (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))
                (torusBorelOneParameterRestriction u v (ComplexPoint V.over) a)
              map_add' := by intro z₁ z₂; exact (hcorlin p.2 _ _).1 z₁ z₂
              map_smul' := by intro r z; simp only [RingHom.id_apply, smul_eq_mul]; exact (hcorlin p.2 _ _).2 r z }
          have hLL : Lb = Lc := LinearMap.ext_on_range hspan (fun y => hB y)
          intro z
          exact LinearMap.congr_fun hLL z
        have h2 := hGWcor p.1 (b :: c :: ((U.sort (· ≤ ·)).map w.get).map cls) x
        have hφq : MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (u : ℂ) * Polynomial.X
              else Polynomial.C (v : ℂ) * Polynomial.X) (q p U)
            = cor p.1 0 ((b :: c :: ((U.sort (· ≤ ·)).map w.get).map cls).map
                (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) x) := by
          rw [← hxval]
          exact h2
        have h3 := hlin (B.symm (cor p.1 0
          ((b :: c :: ((U.sort (· ≤ ·)).map w.get).map cls).map
            (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))))
        rw [LinearEquiv.apply_symm_apply] at h3
        have hqq := hφq.trans h3
        simp only [List.map_cons] at hqq
        rw [hlist, hlist] at hqq
        exact hqq
    have hterm' : ∀ p ∈ Finset.antidiagonal δ, ∀ U : Finset (Fin w.length),
        MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (u : ℂ) * Polynomial.X
            else Polynomial.C (v : ℂ) * Polynomial.X) (q' p U)
          = cor p.2 0 (B.symm (cor p.1 0
              ((torusBorelOneParameterRestriction u v (ComplexPoint V.over) b) ::
                (torusBorelOneParameterRestriction u v (ComplexPoint V.over) e) ::
                ((U.sort (· ≤ ·)).map w.get).map
                  (fun j => torusBorelOneParameterRestriction u v (ComplexPoint V.over) (cls j)))) ::
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) c) ::
              (((Uᶜ.sort (· ≤ ·)).map w.get).map
                (fun j => torusBorelOneParameterRestriction u v (ComplexPoint V.over) (cls j))))
            (torusBorelOneParameterRestriction u v (ComplexPoint V.over) a) := by
      intro p hp U
      obtain (⟨x, hxdual, hxval⟩ | ⟨x, hxdual, hxval⟩) :=
        (isTorusSplitValue_iff V action p.1 p.2 _ _ _).mp (hq' p hp U)
      · have hBx : ∀ y : H₂[V],
            B (torusBorelOneParameterRestriction u v (ComplexPoint V.over) x)
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) y)
            = cor p.1 0 ((b :: e :: ((U.sort (· ≤ ·)).map w.get).map cls).map
                (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) y) := by
          intro y
          have h3 := congrArg (MvPolynomial.aeval (fun i : Bool =>
            if i then Polynomial.C (u : ℂ) * Polynomial.X
            else Polynomial.C (v : ℂ) * Polynomial.X)) (hxdual y)
          rw [hGWB x y, hGWcor p.1 _ y] at h3
          exact h3
        have hBxF : B (torusBorelOneParameterRestriction u v (ComplexPoint V.over) x) =
            cor p.1 0 ((b :: e :: ((U.sort (· ≤ ·)).map w.get).map cls).map
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over))) := by
          apply LinearMap.ext_on_range hspan
          intro y
          exact hBx y
        have hxbar : torusBorelOneParameterRestriction u v (ComplexPoint V.over) x =
            B.symm (cor p.1 0 ((b :: e :: ((U.sort (· ≤ ·)).map w.get).map cls).map
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))) := by
          apply B.injective
          rw [hBxF, LinearEquiv.apply_symm_apply]
        have h2 := hGWcor p.2 (x :: c :: ((Uᶜ.sort (· ≤ ·)).map w.get).map cls) a
        simp only [List.map_cons] at h2
        have h3 : MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (u : ℂ) * Polynomial.X
              else Polynomial.C (v : ℂ) * Polynomial.X) (q' p U)
            = cor p.2 0 (torusBorelOneParameterRestriction u v (ComplexPoint V.over) x ::
                torusBorelOneParameterRestriction u v (ComplexPoint V.over) c ::
                (((Uᶜ.sort (· ≤ ·)).map w.get).map cls).map
                  (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) a) := by
          rw [← hxval]
          exact h2
        rw [hxbar] at h3
        simp only [List.map_cons] at h3
        rw [hlist, hlist] at h3
        exact h3
      · have hB : ∀ y : H₂[V],
            B (torusBorelOneParameterRestriction u v (ComplexPoint V.over) y)
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) x)
            = cor p.2 0 (torusBorelOneParameterRestriction u v (ComplexPoint V.over) y ::
                torusBorelOneParameterRestriction u v (ComplexPoint V.over) c ::
                (((Uᶜ.sort (· ≤ ·)).map w.get).map cls).map
                  (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) a) := by
          intro y
          have h3 := congrArg (MvPolynomial.aeval (fun i : Bool =>
            if i then Polynomial.C (u : ℂ) * Polynomial.X
            else Polynomial.C (v : ℂ) * Polynomial.X)) (hxdual y)
          rw [hGWB y x] at h3
          have h2 := hGWcor p.2 (y :: c :: ((Uᶜ.sort (· ≤ ·)).map w.get).map cls) a
          simp only [List.map_cons] at h2
          rw [h3]
          exact h2
        have hlin : ∀ z : BorelCohomologyRing (ComplexPoint V.over) ℂ,
            B z (torusBorelOneParameterRestriction u v (ComplexPoint V.over) x)
              = cor p.2 0 (z :: torusBorelOneParameterRestriction u v (ComplexPoint V.over) c ::
                  (((Uᶜ.sort (· ≤ ·)).map w.get).map cls).map
                    (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))
                (torusBorelOneParameterRestriction u v (ComplexPoint V.over) a) := by
          let Lb : BorelCohomologyRing (ComplexPoint V.over) ℂ →ₗ[Polynomial ℂ]
              Polynomial ℂ :=
            { toFun := fun z => B z (torusBorelOneParameterRestriction u v
                (ComplexPoint V.over) x)
              map_add' := fun z₁ z₂ => by simp [map_add]
              map_smul' := fun r z => by simp [map_smul] }
          let Lc : BorelCohomologyRing (ComplexPoint V.over) ℂ →ₗ[Polynomial ℂ]
              Polynomial ℂ :=
            { toFun := fun z => cor p.2 0 (z :: torusBorelOneParameterRestriction u v
                  (ComplexPoint V.over) c ::
                  (((Uᶜ.sort (· ≤ ·)).map w.get).map cls).map
                    (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))
                (torusBorelOneParameterRestriction u v (ComplexPoint V.over) a)
              map_add' := by intro z₁ z₂; exact (hcorlin p.2 _ _).1 z₁ z₂
              map_smul' := by intro r z; simp only [RingHom.id_apply, smul_eq_mul]; exact (hcorlin p.2 _ _).2 r z }
          have hLL : Lb = Lc := LinearMap.ext_on_range hspan (fun y => hB y)
          intro z
          exact LinearMap.congr_fun hLL z
        have h2 := hGWcor p.1 (b :: e :: ((U.sort (· ≤ ·)).map w.get).map cls) x
        have hφq : MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (u : ℂ) * Polynomial.X
              else Polynomial.C (v : ℂ) * Polynomial.X) (q' p U)
            = cor p.1 0 ((b :: e :: ((U.sort (· ≤ ·)).map w.get).map cls).map
                (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) x) := by
          rw [← hxval]
          exact h2
        have h3 := hlin (B.symm (cor p.1 0
          ((b :: e :: ((U.sort (· ≤ ·)).map w.get).map cls).map
            (torusBorelOneParameterRestriction u v (ComplexPoint V.over)))))
        rw [LinearEquiv.apply_symm_apply] at h3
        have hqq := hφq.trans h3
        simp only [List.map_cons] at hqq
        rw [hlist, hlist] at hqq
        exact hqq
    simp only [map_intCast] at hterm hterm'
    have hφL : (∑ p ∈ Finset.antidiagonal δ, ∑ U : Finset (Fin w.length),
        (-1 : Polynomial ℂ) ^ (ne * (((U.sort (· ≤ ·)).map w.get).map deg).sum) *
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : Polynomial ℂ) *
          MvPolynomial.aeval (fun i : Bool => if i then (u : Polynomial ℂ) * Polynomial.X
            else (v : Polynomial ℂ) * Polynomial.X) (q p U))
      = ∑ p ∈ Finset.antidiagonal δ, ∑ U : Finset (Fin w.length),
        (-1 : Polynomial ℂ) ^ (ne * (((U.sort (· ≤ ·)).map w.get).map deg).sum) *
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : Polynomial ℂ) *
          cor p.2 0 (B.symm (cor p.1 0
              ((torusBorelOneParameterRestriction u v (ComplexPoint V.over) b) ::
                (torusBorelOneParameterRestriction u v (ComplexPoint V.over) c) ::
                ((U.sort (· ≤ ·)).map w.get).map
                  (fun j => torusBorelOneParameterRestriction u v (ComplexPoint V.over) (cls j)))) ::
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) e) ::
              (((Uᶜ.sort (· ≤ ·)).map w.get).map
                (fun j => torusBorelOneParameterRestriction u v (ComplexPoint V.over) (cls j))))
            (torusBorelOneParameterRestriction u v (ComplexPoint V.over) a) := by
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun U _ => ?_
      rw [hterm p hp U]
    have hφR : (∑ p ∈ Finset.antidiagonal δ, ∑ U : Finset (Fin w.length),
        (-1 : Polynomial ℂ) ^ (nc * (((U.sort (· ≤ ·)).map w.get).map deg).sum) *
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : Polynomial ℂ) *
          MvPolynomial.aeval (fun i : Bool => if i then (u : Polynomial ℂ) * Polynomial.X
            else (v : Polynomial ℂ) * Polynomial.X) (q' p U))
      = ∑ p ∈ Finset.antidiagonal δ, ∑ U : Finset (Fin w.length),
        (-1 : Polynomial ℂ) ^ (nc * (((U.sort (· ≤ ·)).map w.get).map deg).sum) *
          (bulkKoszulSign (fun i => (deg (w.get i) : ℤ))
            ((U.sort (· ≤ ·) ++ Uᶜ.sort (· ≤ ·)).get) : Polynomial ℂ) *
          cor p.2 0 (B.symm (cor p.1 0
              ((torusBorelOneParameterRestriction u v (ComplexPoint V.over) b) ::
                (torusBorelOneParameterRestriction u v (ComplexPoint V.over) e) ::
                ((U.sort (· ≤ ·)).map w.get).map
                  (fun j => torusBorelOneParameterRestriction u v (ComplexPoint V.over) (cls j)))) ::
              (torusBorelOneParameterRestriction u v (ComplexPoint V.over) c) ::
              (((Uᶜ.sort (· ≤ ·)).map w.get).map
                (fun j => torusBorelOneParameterRestriction u v (ComplexPoint V.over) (cls j))))
            (torusBorelOneParameterRestriction u v (ComplexPoint V.over) a) := by
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun U _ => ?_
      rw [hterm' p hp U]
    rw [hL, hR]
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_intCast]
    rw [hφL, hφR]
    exact hwdvv
  have hpoly : ∀ a b : ℤ, MvPolynomial.eval (fun i : Bool => if i then (a : ℂ) else (b : ℂ))
      (L - R) = 0 := by
    intro a b
    have hcomp : (Polynomial.aeval (R := ℂ) (1 : ℂ)).comp
          (MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
            else Polynomial.C (b : ℂ) * Polynomial.X)) =
        MvPolynomial.aeval (fun i : Bool => if i then (a : ℂ) else (b : ℂ)) := by
      apply MvPolynomial.algHom_ext
      intro i
      cases i <;> simp
    have h0 : MvPolynomial.aeval (fun i : Bool => if i then Polynomial.C (a : ℂ) * Polynomial.X
          else Polynomial.C (b : ℂ) * Polynomial.X) (L - R) = 0 := by
      rw [map_sub, hspec a b, sub_self]
    have h3 := congrArg (fun F : MvPolynomial Bool ℂ →ₐ[ℂ] ℂ => F (L - R)) hcomp
    rw [AlgHom.comp_apply, h0, map_zero] at h3
    exact h3.symm
  set f : Bool → Option Unit := fun i => if i then some () else none with hf
  have hf_inj : Function.Injective f := by
    intro i j hij
    cases i <;> cases j <;> simp [hf] at hij ⊢
  have hkey : ∀ a b : ℤ,
      MvPolynomial.eval (fun x : Option Unit => Option.elim x (b : ℂ) (fun _ => (a : ℂ)))
        (MvPolynomial.rename f (L - R)) = 0 := by
    intro a b
    have hcompf : (fun x : Option Unit => Option.elim x (b : ℂ) (fun _ => (a : ℂ))) ∘ f
        = fun i : Bool => if i then (a : ℂ) else (b : ℂ) := by
      funext i
      cases i <;> rfl
    have h1 := hpoly a b
    rw [← hcompf, ← MvPolynomial.eval_rename] at h1
    exact h1
  set Q := MvPolynomial.optionEquivLeft ℂ Unit (MvPolynomial.rename f (L - R)) with hQ
  have hmap : ∀ a : ℤ,
      Polynomial.map (MvPolynomial.eval (fun _ : Unit => (a : ℂ))) Q = 0 := by
    intro a
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hsub : (Set.range fun b : ℤ => (b : ℂ)) ⊆
        {x : ℂ | Polynomial.IsRoot
          (Polynomial.map (MvPolynomial.eval (fun _ : Unit => (a : ℂ))) Q) x} := by
      rintro x ⟨b, rfl⟩
      have hzero := hkey a b
      rw [MvPolynomial.optionEquivLeft_elim_eval, ← hQ] at hzero
      exact hzero
    exact (Set.infinite_range_of_injective Int.cast_injective).mono hsub
  have hcoeff : ∀ k : ℕ, MvPolynomial.uniqueAlgEquiv ℂ Unit (Q.coeff k) = 0 := by
    intro k
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hsub : (Set.range fun a : ℤ => (a : ℂ)) ⊆
        {x : ℂ | Polynomial.IsRoot (MvPolynomial.uniqueAlgEquiv ℂ Unit (Q.coeff k)) x} := by
      rintro x ⟨a, rfl⟩
      have hmapk := congrArg (fun p : Polynomial ℂ => p.coeff k) (hmap a)
      rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hmapk
      show (MvPolynomial.uniqueAlgEquiv ℂ Unit (Q.coeff k)).IsRoot (a : ℂ)
      rw [Polynomial.IsRoot.def, MvPolynomial.eval_uniqueAlgEquiv (fun _ : Unit => (a : ℂ))]
      exact hmapk
    exact (Set.infinite_range_of_injective Int.cast_injective).mono hsub
  have hQcoeff : ∀ k : ℕ, Q.coeff k = 0 := by
    intro k
    have hk := hcoeff k
    rw [← map_zero (MvPolynomial.uniqueAlgEquiv ℂ Unit)] at hk
    exact (MvPolynomial.uniqueAlgEquiv ℂ Unit).injective hk
  have hQ0 : Q = 0 := by
    ext k
    rw [hQcoeff k]
    simp
  have hrename0 : MvPolynomial.rename f (L - R) = 0 := by
    have hle := hQ0
    rw [hQ, ← map_zero (MvPolynomial.optionEquivLeft ℂ Unit)] at hle
    exact (MvPolynomial.optionEquivLeft ℂ Unit).injective hle
  have hP0 : L - R = 0 := by
    have h' := hrename0
    rw [← map_zero (MvPolynomial.rename f)] at h'
    exact MvPolynomial.rename_injective f hf_inj h'
  exact sub_eq_zero.mp hP0

end HodgeAtoms
