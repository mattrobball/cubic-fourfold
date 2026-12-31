module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_cor_string_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_pairing_to_chow_degree.coeff_change
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety)

local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
local notation "HQ" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ
local notation "toC" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))

private theorem toC_one : (toC (1 : HQ) : HC) = 1 := by
  rw [DirectSum.one_def, DirectSum.one_def, HodgeAtoms.singularCohomology_gOne_eq,
    HodgeAtoms.singularCohomology_gOne_eq, DirectSum.map_of, ChernPairing.changeQC_zeroOne]

/-- Multilinear forms on the complex cohomology which agree on rational classes are equal. -/
private theorem multilinear_ext {n : ℕ}
    (F G : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => HC) ℂ)
    (h : ∀ x : Fin n → HQ, F (toC ∘ x) = G (toC ∘ x)) : F = G := by
  have h1 := fun x => complexDescendantCorrelator_rational Y n (fun _ => 0) 0 x
  have h2 : ∀ x : Fin n → HQ, (complexDescendantCorrelator Y n (fun _ => 0) 0 + (F - G)) (toC ∘ x) =
      ((descendantCorrelators Y n (fun _ => 0)).2 0 x : ℚ) := by
    intro x
    rw [MultilinearMap.add_apply, MultilinearMap.sub_apply, h x, sub_self, add_zero]
    exact h1 x
  have h3 := (existsUnique_complexDescendantCorrelator Y n (fun _ => 0) 0).unique h2 h1
  exact sub_eq_zero.mp (add_eq_left.mp h3)

/-- The correlator with one more insertion in front, as a complex descendant correlator. -/
private theorem cor_cons (B : HC ≃ₗ[ℂ] Module.Dual ℂ HC) (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List HC → Module.Dual ℂ HC) (hIn : OrdinaryFundamentalSolutionInputs Y B cor) (d : effectiveNumericalCurveClasses Y.structureMap) (k m : ℕ) (a : HC)
    (xs : Fin m → HC) (y : HC) :
    cor d k (a :: List.ofFn xs) y =
      complexDescendantCorrelator Y (m + 1 + 1) (Fin.cons 0 (Fin.snoc (fun _ => 0) k)) d
        (Fin.cons a (Fin.snoc (α := fun _ => HC) xs y)) := by
  have h1 : a :: List.ofFn xs = List.ofFn (Fin.cons a xs : Fin (m + 1) → HC) := by
    rw [List.ofFn_cons]
  have h0 : (fun _ : Fin (m + 1) => (0 : ℕ)) = Fin.cons 0 (fun _ : Fin m => 0) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [h1, ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn, h0,
    ← Fin.cons_snoc_eq_snoc_cons, ← Fin.cons_snoc_eq_snoc_cons]

/-- The string equation for the ordinary correlators with a cotangent power at the last marking. -/
private theorem cor_unit_cons (B : HC ≃ₗ[ℂ] Module.Dual ℂ HC) (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List HC → Module.Dual ℂ HC) (hIn : OrdinaryFundamentalSolutionInputs Y B cor) (d : effectiveNumericalCurveClasses Y.structureMap) (k m : ℕ)
    (hst : d ≠ 0 ∨ 2 ≤ m) (xs : Fin m → HC) (y : HC) :
    cor d k (1 :: List.ofFn xs) y = if k = 0 then 0 else cor d (k - 1) (List.ofFn xs) y := by
  let p : Fin (m + 1) → ℕ := Fin.snoc (fun _ => 0) k
  let p' : Fin (m + 1) → ℕ := Fin.snoc (fun _ => 0) (k - 1)
  have hkey : ∀ β ∈ representedStableMapHomologyClasses Y.over d, ∀ x : Fin (m + 1) → HQ,
      (descendantCorrelators Y (m + 1 + 1) (Fin.cons 0 p)).1 β (Fin.cons 1 x) =
        if k = 0 then 0 else (descendantCorrelators Y (m + 1) p').1 β x := by
    intro β hβ x
    rw [(descendantString Y (m + 1) β (hst.imp (represented_homology_ne_zero_of_ne_zero Y d β hβ) (by omega)) p x).1,
      Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
    · have h1 : p (Fin.last m) = k := Fin.snoc_last (α := fun _ => ℕ) _ _
      have h2 : Function.update p (Fin.last m) (k - 1) = p' :=
        Fin.update_snoc_last (α := fun _ => ℕ) _ _ _
      rw [h1, h2]
    · exact fun i _ => ite_eq_left (Fin.snoc_castSucc (α := fun _ => ℕ) _ _ _)
  have hrat : ∀ x : Fin (m + 1) → HQ,
      (descendantCorrelators Y (m + 1 + 1) (Fin.cons 0 p)).2 d (Fin.cons 1 x) =
        if k = 0 then 0 else (descendantCorrelators Y (m + 1) p').2 d x := by
    intro x
    rw [descendantNumericalCorrelator_eq_sum]
    by_cases hk : k = 0
    · rw [ite_eq_left hk]
      refine Finset.sum_eq_zero fun β hβ => ?_
      rw [hkey β ((Set.Finite.mem_toFinset _).mp hβ), ite_eq_left hk]
    · rw [ite_eq_right hk, descendantNumericalCorrelator_eq_sum]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [hkey β ((Set.Finite.mem_toFinset _).mp hβ), ite_eq_right hk]
  let C : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin (m + 1 + 1) => HC) ℂ :=
    complexDescendantCorrelator Y (m + 1 + 1) (Fin.cons 0 p) d
  let G : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin (m + 1) => HC) ℂ :=
    if k = 0 then 0 else complexDescendantCorrelator Y (m + 1) p' d
  have hG : ∀ x, G x = if k = 0 then 0 else complexDescendantCorrelator Y (m + 1) p' d x := by
    intro x
    dsimp only [G]
    split_ifs
    · rfl
    · rfl
  have hFG : C.curryLeft 1 = G := multilinear_ext Y _ _ fun x => by
    have h1 : (Fin.cons 1 (toC ∘ x) : Fin (m + 1 + 1) → HC) = toC ∘ (Fin.cons 1 x) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (toC_one Y).symm
      · rfl
    rw [MultilinearMap.curryLeft_apply, hG, h1]
    refine (complexDescendantCorrelator_rational Y _ _ d _).trans ?_
    rw [hrat]
    split_ifs
    · exact Rat.cast_zero
    · exact (complexDescendantCorrelator_rational Y _ _ d _).symm
  rw [cor_cons Y B cor hIn]
  show C (Fin.cons 1 (Fin.snoc (α := fun _ => HC) xs y)) = _
  rw [← MultilinearMap.curryLeft_apply, hFG, hG]
  split_ifs
  · rfl
  · exact (ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d (k - 1) m xs y).symm

/-- The divisor equation for the ordinary correlators with a cotangent power at the last marking,
for a rational class `ρ` of degree two with intersection number `δ` with the class `d`. -/
private theorem cor_divisor_cons (B : HC ≃ₗ[ℂ] Module.Dual ℂ HC) (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List HC → Module.Dual ℂ HC) (hIn : OrdinaryFundamentalSolutionInputs Y B cor) 
    (ρ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2))
    (d : effectiveNumericalCurveClasses Y.structureMap) (δ : ℚ)
    (hδ : ∀ β ∈ representedStableMapHomologyClasses Y.over d,
      ((TopCat.of (ComplexPoint Y.over)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ 2 ρ).hom
          ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
            (TopCat.of (ComplexPoint Y.over)) 2
            (HodgeAtoms.IntegralKronecker.homologyComparison
              (TopCat.of (ComplexPoint Y.over)) 2 β)) = δ)
    (k m : ℕ) (hst : d ≠ 0 ∨ 2 ≤ m) (xs : Fin m → HC) (y : HC) :
    cor d k ((toC (DirectSum.of _ 2 ρ) : HC) :: List.ofFn xs) y =
      (δ : ℂ) * cor d k (List.ofFn xs) y +
        if k = 0 then 0 else cor d (k - 1) (List.ofFn xs) ((toC (DirectSum.of _ 2 ρ) : HC) * y) := by
  let ρQ : HQ := DirectSum.of _ 2 ρ
  let ρC : HC := toC ρQ
  let p : Fin (m + 1) → ℕ := Fin.snoc (fun _ => 0) k
  let p' : Fin (m + 1) → ℕ := Fin.snoc (fun _ => 0) (k - 1)
  have hkey : ∀ β ∈ representedStableMapHomologyClasses Y.over d, ∀ x : Fin (m + 1) → HQ,
      (descendantCorrelators Y (m + 1 + 1) (Fin.cons 0 p)).1 β (Fin.cons ρQ x) =
        δ * (descendantCorrelators Y (m + 1) p).1 β x +
          if k = 0 then 0 else (descendantCorrelators Y (m + 1) p').1 β
            (Function.update x (Fin.last m) (ρQ * x (Fin.last m))) := by
    intro β hβ x
    have h := descendantDivisor Y (m + 1) β (hst.imp (represented_homology_ne_zero_of_ne_zero Y d β hβ) (by omega)) p ρ x
    refine h.trans ?_
    rw [hδ β hβ, Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
    · have h1 : p (Fin.last m) = k := Fin.snoc_last (α := fun _ => ℕ) _ _
      have h2 : Function.update p (Fin.last m) (k - 1) = p' :=
        Fin.update_snoc_last (α := fun _ => ℕ) _ _ _
      rw [h1, h2]
    · exact fun i _ => ite_eq_left (Fin.snoc_castSucc (α := fun _ => ℕ) _ _ _)
  have hrat : ∀ x : Fin (m + 1) → HQ,
      (descendantCorrelators Y (m + 1 + 1) (Fin.cons 0 p)).2 d (Fin.cons ρQ x) =
        δ * (descendantCorrelators Y (m + 1) p).2 d x +
          if k = 0 then 0 else (descendantCorrelators Y (m + 1) p').2 d
            (Function.update x (Fin.last m) (ρQ * x (Fin.last m))) := by
    intro x
    rw [descendantNumericalCorrelator_eq_sum, descendantNumericalCorrelator_eq_sum, Finset.mul_sum]
    by_cases hk : k = 0
    · rw [ite_eq_left hk, add_zero]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [hkey β ((Set.Finite.mem_toFinset _).mp hβ), ite_eq_left hk, add_zero]
    · rw [ite_eq_right hk, descendantNumericalCorrelator_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β hβ => ?_
      rw [hkey β ((Set.Finite.mem_toFinset _).mp hβ), ite_eq_right hk]
  let C : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin (m + 1 + 1) => HC) ℂ :=
    complexDescendantCorrelator Y (m + 1 + 1) (Fin.cons 0 p) d
  let C₀ : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin (m + 1) => HC) ℂ :=
    complexDescendantCorrelator Y (m + 1) p d
  let C₁ : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin (m + 1) => HC) ℂ :=
    complexDescendantCorrelator Y (m + 1) p' d
  let L : Fin (m + 1) → (HC →ₗ[ℂ] HC) := fun i =>
    if i = Fin.last m then LinearMap.mulLeft ℂ ρC else LinearMap.id
  have hL : ∀ x : Fin (m + 1) → HC,
      (fun i => L i (x i)) = Function.update x (Fin.last m) (ρC * x (Fin.last m)) := by
    intro x
    funext i
    dsimp only [L]
    by_cases hi : i = Fin.last m
    · rw [ite_eq_left hi, hi, Function.update_self]
      rfl
    · rw [ite_eq_right hi, Function.update_of_ne hi]
      rfl
  let G : _root_.MultilinearMap (RingHom.id ℂ) (fun _ : Fin (m + 1) => HC) ℂ :=
    (δ : ℂ) • C₀ + if k = 0 then 0 else C₁.compLinearMap L
  have hG : ∀ x, G x = (δ : ℂ) * C₀ x + if k = 0 then 0 else
      C₁ (Function.update x (Fin.last m) (ρC * x (Fin.last m))) := by
    intro x
    dsimp only [G]
    rw [MultilinearMap.add_apply, MultilinearMap.smul_apply, smul_eq_mul]
    congr 1
    split_ifs
    · rfl
    · rw [MultilinearMap.compLinearMap_apply, hL]
  have hFG : C.curryLeft ρC = G := multilinear_ext Y _ _ fun x => by
    have h1 : (Fin.cons ρC (toC ∘ x) : Fin (m + 1 + 1) → HC) = toC ∘ (Fin.cons ρQ x) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    have h2 : Function.update (toC ∘ x : Fin (m + 1) → HC) (Fin.last m)
        (ρC * (toC ∘ x : Fin (m + 1) → HC) (Fin.last m)) =
        toC ∘ Function.update x (Fin.last m) (ρQ * x (Fin.last m)) := by
      rw [Function.comp_update, rationalToComplexMap_mul]
      rfl
    rw [MultilinearMap.curryLeft_apply, hG, h1, h2]
    refine (complexDescendantCorrelator_rational Y _ _ d _).trans ?_
    rw [hrat, Rat.cast_add, Rat.cast_mul]
    congr 1
    · exact congrArg _ (complexDescendantCorrelator_rational Y _ _ d _).symm
    · split_ifs
      · exact Rat.cast_zero
      · exact (complexDescendantCorrelator_rational Y _ _ d _).symm
  rw [cor_cons Y B cor hIn]
  show C (Fin.cons ρC (Fin.snoc (α := fun _ => HC) xs y)) = _
  rw [← MultilinearMap.curryLeft_apply, hFG, hG]
  have h3 : Function.update (Fin.snoc (α := fun _ => HC) xs y) (Fin.last m)
      (ρC * (Fin.snoc (α := fun _ => HC) xs y : Fin (m + 1) → HC) (Fin.last m)) =
      Fin.snoc (α := fun _ => HC) xs (ρC * y) := by
    rw [Fin.snoc_last, Fin.update_snoc_last]
  rw [h3]
  congr 1
  · exact congrArg _ (ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d k m xs y).symm
  · split_ifs
    · rfl
    · exact (ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d (k - 1) m xs _).symm

/-- The string equation for the ordinary correlators with a cotangent power at the last marking, for
a list of insertions. -/
theorem cor_unit (B : HC ≃ₗ[ℂ] Module.Dual ℂ HC) (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List HC → Module.Dual ℂ HC) (hIn : OrdinaryFundamentalSolutionInputs Y B cor) (d : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ) (l : List HC)
    (hst : d ≠ 0 ∨ 2 ≤ l.length) (y : HC) :
    cor d k (1 :: l) y = if k = 0 then 0 else cor d (k - 1) l y := by
  have h := cor_unit_cons Y B cor hIn d k l.length hst l.get y
  rwa [List.ofFn_get] at h

/-- The divisor equation for the ordinary correlators with a cotangent power at the last marking,
for a list of insertions. -/
theorem cor_divisor (B : HC ≃ₗ[ℂ] Module.Dual ℂ HC) (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List HC → Module.Dual ℂ HC) (hIn : OrdinaryFundamentalSolutionInputs Y B cor) 
    (ρ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2))
    (d : effectiveNumericalCurveClasses Y.structureMap) (δ : ℚ)
    (hδ : ∀ β ∈ representedStableMapHomologyClasses Y.over d,
      ((TopCat.of (ComplexPoint Y.over)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ 2 ρ).hom
          ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
            (TopCat.of (ComplexPoint Y.over)) 2
            (HodgeAtoms.IntegralKronecker.homologyComparison
              (TopCat.of (ComplexPoint Y.over)) 2 β)) = δ)
    (k : ℕ) (l : List HC) (hst : d ≠ 0 ∨ 2 ≤ l.length) (y : HC) :
    cor d k ((toC (DirectSum.of _ 2 ρ) : HC) :: l) y =
      (δ : ℂ) * cor d k l y +
        if k = 0 then 0 else cor d (k - 1) l ((toC (DirectSum.of _ 2 ρ) : HC) * y) := by
  have h := cor_divisor_cons Y B cor hIn ρ d δ hδ k l.length hst l.get y
  rwa [List.ofFn_get] at h

end HodgeAtoms
