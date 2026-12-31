module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.congr_insertions
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.degree_zero_unit
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_smul.scalar
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.linear.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_scalar.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.evaluation_cycle
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.integration
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.self_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.cohomology_koszul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

attribute [local instance] Classical.propDecidable

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

set_option quotPrecheck false

local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

local notation "atStage[" Z "," s "]" =>
  (DirectSum.toModule ℂ ℕ (DirectSum ℕ (Hβ : borelApproximation Z s)) fun j =>
        (DirectSum.lof ℂ ℕ (Hβ : borelApproximation Z s) j).comp
          (if h : s ≤ j then
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
              (finiteModelInclusion Z s j h).op).hom
          else
            let hj : j ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge h)
            (LinearEquiv.ofBijective
              ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j).map
                (finiteModelInclusion Z j s hj).op).hom
              (finiteBorelCohomologyStability Z j s j hj (by omega))).symm.toLinearMap))

open scoped Classical in
/-- In curve class zero the geometric Borel descendant covectors have graded symmetry in two
adjacent homogeneous primary insertions. This is the class-zero case of the graded symmetry of
the geometric Borel correlators. -/
@[blueprint "geometric_borel_correlator_symmetry_class_zero"]
theorem geometricBorelCorrelator_symmetry_class_zero
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ))) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (correlator : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y pairing correlator →
      ∀ (k : ℕ) (pre : List H) (x y : H) (rest : List H) (r s : ℕ),
        (∀ q, q ≠ r → x q = 0) → (∀ q, q ≠ s → y q = 0) →
        correlator 0 k (pre ++ x :: y :: rest) =
          ((-1 : Polynomial ℂ) ^ (if Odd r ∧ Odd s then 1 else 0)) •
            correlator 0 k (pre ++ y :: x :: rest) := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro pairing correlator hinputs k pre x y rest r degS hx hy
  let signZ : ℤ := if Odd r ∧ Odd degS then (-1 : ℤ) else 1
  let signC : ℂ := (signZ : ℂ)
  let signA : Polynomial ℂ := (-1 : Polynomial ℂ) ^ (if Odd r ∧ Odd degS then 1 else 0)
  have hsignA : signA = Polynomial.C signC := by
    by_cases h : Odd r ∧ Odd degS
    · simp [signA, signC, signZ, h]
    · simp [signA, signC, signZ, h]
  have hcastIsGeom : ∀ {n m : ℕ} (h : n = m)
      {d : effectiveNumericalCurveClasses Y.structureMap}
      {v : Fin n → H} {a : Fin n → ℕ} {p : Polynomial ℂ},
      IsGeometricBorelDescendantValue Y n d v a p →
      IsGeometricBorelDescendantValue Y m d (fun j => v (Fin.cast h.symm j))
        (fun j => a (Fin.cast h.symm j)) p := by
    intro n m h d v a p hp
    subst h
    simpa using hp
  let Z := ComplexPoint Y.over
  have supported_eq : ∀ (sIdx q : ℕ) (u : DirectSum ℕ (borelStageFamily Z sIdx)),
      (∀ l, l ≠ q → u l = 0) →
        u = DirectSum.of (borelStageFamily Z sIdx) q (u q) := by
    intro sIdx q u hu
    apply DirectSum.ext
    intro l
    by_cases hl : l = q
    · subst hl; simp
    · rw [hu l hl]
      exact (DirectSum.of_eq_of_ne (β := borelStageFamily Z sIdx) q l (u q) hl).symm
  have hat : ∀ (sIdx : ℕ) (u : H),
      atStage[Z, sIdx] u = borelStageRestriction Z sIdx u := by
    intro sIdx u
    exact congrArg (fun L => L u)
      ((atStage_eq_atStageMap Z sIdx).trans (atStageMap_eq_borelStageRestriction Z sIdx))
  apply LinearMap.ext
  intro b
  change correlator 0 k (pre ++ x :: y :: rest) b =
    signA * correlator 0 k (pre ++ y :: x :: rest) b
  let xs1 : List H := pre ++ x :: y :: rest
  let xs2 : List H := pre ++ y :: x :: rest
  let n : ℕ := (xs1 ++ [b]).length
  let v1 : Fin n → H := (xs1 ++ [b]).get
  have h12 : n = (xs2 ++ [b]).length := by
    simp only [n, xs1, xs2, List.length_append, List.length_cons]
  let v2 : Fin n → H := fun i => ((xs2 ++ [b]).get) (Fin.cast h12 i)
  let a : Fin n → ℕ := fun i => if i.val = xs1.length then k else 0
  have hlen : xs1.length = xs2.length := by simp [xs1, xs2]
  have hcup_pull : ∀ (m : ℕ) (sIdx : ℕ) (W : TopCat.{0})
      (p : W ⟶ borelApproximation Z sIdx)
      (gamma : Fin m → DirectSum ℕ (borelStageFamily Z sIdx)),
      externalCupProduct ℂ m (fun _ : Fin m => p) gamma =
        ordinaryCohomologyPullback ℂ p.hom (List.ofFn gamma).prod := by
    intro m sIdx W p gamma
    rw [externalCupProduct_eq_list_prod]
    have hlist : (List.ofFn fun i : Fin m =>
        ordinaryCohomologyPullback ℂ p.hom (gamma i)) =
        (List.ofFn gamma).map (ordinaryCohomologyPullback ℂ p.hom) := by
      rw [List.map_ofFn]
      rfl
    rw [hlist]
    exact (map_list_prod (ordinaryCohomologyPullback ℂ p.hom) (List.ofFn gamma)).symm
  have h1 : IsGeometricBorelDescendantValue Y n 0 v1 a (correlator 0 k xs1 b) := by
    simpa [n, v1, a, xs1] using hinputs.2 0 k xs1 b
  have h2 : IsGeometricBorelDescendantValue Y n 0 v2 a (correlator 0 k xs2 b) := by
    have h0 := hcastIsGeom h12.symm (hinputs.2 0 k xs2 b)
    simpa only [v2, a, hlen, Fin.val_cast] using h0
  let i0 : Fin n := ⟨0, by simp [n, xs1]⟩
  let v2' : Fin n → H := Function.update v2 i0 (signA • v2 i0)
  have h2' : IsGeometricBorelDescendantValue Y n 0 v2' a
      (signA * correlator 0 k xs2 b) := by
    have hsm := geometricBorelDescendantValue_smul_scalar Y n 0 v2 a i0 signC
      (correlator 0 k xs2 b) h2
    rw [← hsignA] at hsm
    simpa [v2'] using hsm
  have hprod_at : ∀ sIdx : ℕ,
      (List.ofFn fun i => atStage[Z, sIdx] (v1 i)).prod =
        signZ • (List.ofFn fun i => atStage[Z, sIdx] (v2 i)).prod := by
    intro sIdx
    let f := borelStageRestriction Z sIdx
    have hmap1 : List.ofFn (fun i : Fin n => f (v1 i)) =
        (List.ofFn v1).map f := by
      rw [List.map_ofFn]
      rfl
    have hmap2 : List.ofFn (fun i : Fin n => f (v2 i)) =
        (List.ofFn v2).map f := by
      rw [List.map_ofFn]
      rfl
    have hv1 : List.ofFn v1 = xs1 ++ [b] := by
      simpa [v1, xs1] using List.ofFn_get (xs1 ++ [b])
    have hv2 : List.ofFn v2 = xs2 ++ [b] := by
      apply List.ext_getElem
      · simp [v2, h12]
      · intro kk hkk hkk'
        rw [List.getElem_ofFn hkk]
        simp [v2, Fin.val_cast, List.get_eq_getElem]
    have h1l : List.ofFn (fun i : Fin n => f (v1 i)) =
        (pre.map f) ++ f x :: f y :: ((rest.map f) ++ [f b]) := by
      rw [hmap1, hv1]
      simp [xs1, List.map_append, List.map_cons]
    have h2l : List.ofFn (fun i : Fin n => f (v2 i)) =
        (pre.map f) ++ f y :: f x :: ((rest.map f) ++ [f b]) := by
      rw [hmap2, hv2]
      simp [xs2, List.map_append, List.map_cons]
    have hxf : ∀ q, q ≠ r → f x q = 0 :=
      borelStageRestriction_supported (Z := Z) sIdx x r hx
    have hyf : ∀ q, q ≠ degS → f y q = 0 :=
      borelStageRestriction_supported (Z := Z) sIdx y degS hy
    have hfx : f x * f y = signZ • (f y * f x) := by
      have hux : f x = DirectSum.of (borelStageFamily Z sIdx) r (f x r) :=
        supported_eq sIdx r (f x) hxf
      have huy : f y = DirectSum.of (borelStageFamily Z sIdx) degS (f y degS) :=
        supported_eq sIdx degS (f y) hyf
      rw [hux, huy]
      have hcomm := singularCohomology_of_mul_of_koszul
        (TopCat.of (borelApproximation Z sIdx)) ℂ (f x r) (f y degS)
      have hsignEq :
          (if Odd (r : ℤ) ∧ Odd (degS : ℤ) then (-1 : ℤ) else 1) = signZ := by
        simp [signZ, Int.odd_natCast]
      rw [hsignEq] at hcomm
      exact hcomm
    rw [show (List.ofFn fun i => atStage[Z, sIdx] (v1 i)) =
      List.ofFn (fun i : Fin n => f (v1 i)) from by
        congr 1; funext i; exact hat sIdx (v1 i),
      show (List.ofFn fun i => atStage[Z, sIdx] (v2 i)) =
      List.ofFn (fun i : Fin n => f (v2 i)) from by
        congr 1; funext i; exact hat sIdx (v2 i),
      h1l, h2l]
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    set P := (pre.map f).prod
    set Tail := (rest.map f).prod * f b
    change P * (f x * (f y * Tail)) = signZ • (P * (f y * (f x * Tail)))
    calc
      P * (f x * (f y * Tail)) = P * ((f x * f y) * Tail) := by rw [mul_assoc]
      _ = P * ((signZ • (f y * f x)) * Tail) := by rw [hfx]
      _ = P * (signZ • ((f y * f x) * Tail)) := by rw [smul_mul_assoc]
      _ = signZ • (P * ((f y * f x) * Tail)) := by rw [mul_smul_comm]
      _ = signZ • (P * (f y * (f x * Tail))) := by rw [mul_assoc (f y) (f x) Tail]
  have hcoef : ∀
      (stages : ∀ sIdx, FiniteBorelDescendantStage
        (representedStableMapNumericalFiber Y 0) n sIdx (2 * sIdx)
        (borelApproximation Z sIdx) (borelApproximation PUnit sIdx))
      (mark : ∀ sIdx (c : representedStableMapNumericalFiber Y 0),
        IsGeometricStableMapBorelStage Y n c.val.2 sIdx
          ((stages sIdx).reindex (fun _ : PUnit.{1} => c)))
      (sIdx : ℕ),
      finiteBorelDescendantCoefficient 0 (representedStableMapNumericalFiber Y 0) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y 0) (stages sIdx)
        (fun i => atStage[Z, sIdx] (v1 i)) a =
      finiteBorelDescendantCoefficient 0 (representedStableMapNumericalFiber Y 0) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y 0) (stages sIdx)
        (fun i => atStage[Z, sIdx] (v2' i)) a := by
    intro stages mark sIdx
    let St := stages sIdx
    let at1 : Fin n → DirectSum ℕ (borelStageFamily Z sIdx) :=
      fun i => atStage[Z, sIdx] (v1 i)
    let at2 : Fin n → DirectSum ℕ (borelStageFamily Z sIdx) :=
      fun i => atStage[Z, sIdx] (v2 i)
    let at2' : Fin n → DirectSum ℕ (borelStageFamily Z sIdx) :=
      fun i => atStage[Z, sIdx] (v2' i)
    letI := St.hausdorff
    letI := St.charts
    letI := St.compact
    letI := St.integral
    letI := St.noetherian
    letI := St.projective
    letI := St.finiteType
    have hprod_cup : externalCupProduct ℂ n (fun _ : Fin n => St.pr i0) at1 =
        signC • externalCupProduct ℂ n (fun _ : Fin n => St.pr i0) at2 := by
      rw [hcup_pull n sIdx (TopCat.of (ComplexPoint St.P)) (St.pr i0) at1,
        hcup_pull n sIdx (TopCat.of (ComplexPoint St.P)) (St.pr i0) at2]
      have hmap := congrArg (ordinaryCohomologyPullback ℂ (St.pr i0).hom) (hprod_at sIdx)
      rw [map_zsmul] at hmap
      have hsc : signZ • (ordinaryCohomologyPullback ℂ (St.pr i0).hom
          (List.ofFn at2).prod) = signC • (ordinaryCohomologyPullback ℂ (St.pr i0).hom
            (List.ofFn at2).prod) := by
        rw [← Int.cast_smul_eq_zsmul (R := ℂ) signZ]
      rw [hsc] at hmap
      exact hmap
    have hcup_update_zsmul : ∀ (m : ℕ) (sIdx' : ℕ) (W : TopCat.{0})
        (fmap : Fin m → (W ⟶ borelApproximation Z sIdx'))
        (gamma : Fin m → DirectSum ℕ (borelStageFamily Z sIdx'))
        (i : Fin m) (z : ℤ),
        externalCupProduct ℂ m fmap (Function.update gamma i (z • gamma i)) =
          z • externalCupProduct ℂ m fmap gamma := by
      intro m sIdx' W fmap gamma i z
      let G : Fin m → DirectSum ℕ (borelStageFamily Z sIdx') →
          OrdinaryCohomologyRing W ℂ :=
        fun j u => ordinaryCohomologyPullback ℂ (fmap j).hom u
      have hG : ∀ j u, G j (z • u) = z • G j u := fun j u =>
        map_zsmul (ordinaryCohomologyPullback ℂ (fmap j).hom) z u
      have list_prod_set_zsmul : ∀ (l : List (OrdinaryCohomologyRing W ℂ))
          (idx : ℕ) (hi : idx < l.length) (c : ℤ)
          (y : OrdinaryCohomologyRing W ℂ),
          (l.set idx (c • y)).prod = c • (l.set idx y).prod := by
        intro l idx hi c y
        induction l generalizing idx with
        | nil => simp at hi
        | cons a l ih =>
          cases idx with
          | zero =>
            simp only [List.set, List.prod_cons]
            exact smul_mul_assoc c y l.prod
          | succ idx =>
            simp only [List.set, List.prod_cons]
            have hi' : idx < l.length := by simpa using hi
            rw [ih idx hi']
            exact mul_smul_comm c a (l.set idx y).prod
      rw [externalCupProduct_eq_list_prod, externalCupProduct_eq_list_prod]
      rw [show (List.ofFn fun j => ordinaryCohomologyPullback ℂ (fmap j).hom
          (Function.update gamma i (z • gamma i) j)) =
          List.ofFn (fun j => G j (Function.update gamma i (z • gamma i) j)) from rfl]
      rw [listOfFnUpdate G gamma i (z • gamma i)]
      rw [hG i (gamma i)]
      have hself_set : (List.ofFn fun j => G j (gamma j)).set i.val (G i (gamma i)) =
          List.ofFn (fun j => G j (gamma j)) := by
        have hlt : i.val < (List.ofFn fun j => G j (gamma j)).length := by
          simpa using i.isLt
        have hget : (List.ofFn fun j => G j (gamma j))[i.val]'hlt = G i (gamma i) := by
          simp [List.getElem_ofFn]
        rw [← hget]
        exact List.set_getElem_self hlt
      have hz := list_prod_set_zsmul (List.ofFn fun j => G j (gamma j)) i.val
        (by simpa using i.isLt) z (G i (gamma i))
      rw [hz, hself_set]
    have hC_smul : ∀ u : H, Polynomial.C signC • u = signC • u := by
      intro u
      change Polynomial.aeval (R := ℂ) (borelLambda Z ℂ) (Polynomial.C signC) * u =
        signC • u
      rw [Polynomial.aeval_C]
      exact (Algebra.smul_def signC u).symm
    have hgamma2' : at2' = Function.update at2 i0 (signC • at2 i0) := by
      funext j
      by_cases hj : j = i0
      · rw [hj, Function.update_self]
        have hv : v2' i0 = signC • v2 i0 := by
          simp only [v2', Function.update_self]
          rw [hsignA]
          exact hC_smul (v2 i0)
        change atStage[Z, sIdx] (v2' i0) = signC • atStage[Z, sIdx] (v2 i0)
        rw [hv]
        exact (atStage[Z, sIdx]).map_smul signC (v2 i0)
      · rw [Function.update_of_ne hj]
        have hv : v2' j = v2 j := by
          simp only [v2', Function.update_of_ne hj]
        change atStage[Z, sIdx] (v2' j) = atStage[Z, sIdx] (v2 j)
        rw [hv]
    have hcup_at2' : externalCupProduct ℂ n St.pr at2' =
        signC • externalCupProduct ℂ n St.pr at2 := by
      rw [hgamma2']
      have hscalar : signC • at2 i0 = signZ • at2 i0 := by
        rw [show signC = ((signZ : ℤ) : ℂ) from rfl, Int.cast_smul_eq_zsmul]
      rw [hscalar]
      rw [hcup_update_zsmul n sIdx (TopCat.of (ComplexPoint St.P)) St.pr at2 i0 signZ]
      rw [show signZ • externalCupProduct ℂ n St.pr at2 =
          signC • externalCupProduct ℂ n St.pr at2 by
        rw [show signC = ((signZ : ℤ) : ℂ) from rfl, Int.cast_smul_eq_zsmul]]
    have integral_scale : ∀ (c : representedStableMapNumericalFiber Y 0) (t : ℕ)
        (xch : rationalChowGroup (St.M c).X (t : ℤ)),
        let e := (exists_addEquiv_chowGroup_schemeStack ℂ St.P.left (t : ℤ)).choose
        let z : Homology ℚ (TopCat.of (ComplexPoint St.P)) (2 * t) :=
          projectiveCycleClass St.P (t : ℤ)
            ((e.toIntLinearEquiv.toLinearMap.baseChange ℚ)
              (chowProperPushforward ℂ (t : ℤ) (St.hM c) St.hP (St.ev c)
                (St.proper c) xch))
        virtualBorelPushforward ℂ (2 * sIdx) (2 * t) St.orientation St.p
            (qToCHomology (TopCat.of (ComplexPoint St.P)) (2 * t) z)
            (externalCupProduct ℂ n St.pr at1) =
          virtualBorelPushforward ℂ (2 * sIdx) (2 * t) St.orientation St.p
            (qToCHomology (TopCat.of (ComplexPoint St.P)) (2 * t) z)
            (externalCupProduct ℂ n St.pr at2') := by
      intro c t xch
      let DS := TopCat.of (ComplexPoint St.P)
      let e := (exists_addEquiv_chowGroup_schemeStack ℂ St.P.left (t : ℤ)).choose
      let z : Homology ℚ DS (2 * t) :=
        projectiveCycleClass St.P (t : ℤ)
          ((e.toIntLinearEquiv.toLinearMap.baseChange ℚ)
            (chowProperPushforward ℂ (t : ℤ) (St.hM c) St.hP (St.ev c)
              (St.proper c) xch))
      change virtualBorelPushforward ℂ (2 * sIdx) (2 * t) St.orientation St.p
          (qToCHomology DS (2 * t) z) (externalCupProduct ℂ n St.pr at1) =
        virtualBorelPushforward ℂ (2 * sIdx) (2 * t) St.orientation St.p
          (qToCHomology DS (2 * t) z) (externalCupProduct ℂ n St.pr at2')
      let Dp := St.reindex (fun _ : PUnit.{1} => c)
      have hstage0 : IsGeometricStableMapBorelStage Y n 0 sIdx Dp := by
        have hc := mark sIdx c
        have hβ : c.val.2 = 0 :=
          congrArg Prod.snd (representedStableMapNumericalFiber_zero Y c)
        rwa [hβ] at hc
      obtain ⟨cP, hpP, hprP, hevP⟩ :=
        IsGeometricStableMapBorelStage.exists_self_map (Y := Y) hstage0 rfl i0
      obtain ⟨cMap, hp, hpr, hev⟩ :=
        FiniteBorelDescendantStage.exists_self_map_of_reindex St
          (fun _ : PUnit.{1} => c) PUnit.unit i0 ⟨cP, hpP, hprP, hevP⟩
      have hz : homologyMap ℚ (2 * t) (complexAnalytification.map cMap) z = z :=
        homologyMap_evaluationCycle_of_self_map St.P cMap (St.M c) (St.hM c) St.hP
          (St.ev c) (St.proper c) hev t xch
      have hself1 := virtualBorelPushforward_self_map (Z := DS)
        (Y := borelApproximation Z sIdx) (B := borelApproximation PUnit sIdx)
        (b := 2 * sIdx) (v := 2 * t) St.orientation
        (complexAnalytification.map cMap) St.p hp z hz n St.pr at1
      have hself2 := virtualBorelPushforward_self_map (Z := DS)
        (Y := borelApproximation Z sIdx) (B := borelApproximation PUnit sIdx)
        (b := 2 * sIdx) (v := 2 * t) St.orientation
        (complexAnalytification.map cMap) St.p hp z hz n St.pr at2
      have hprod_map :
          externalCupProduct ℂ n
              (fun i : Fin n => complexAnalytification.map cMap ≫ St.pr i) at1 =
            signC • externalCupProduct ℂ n
              (fun i : Fin n => complexAnalytification.map cMap ≫ St.pr i) at2 := by
        have heq : (fun i : Fin n => complexAnalytification.map cMap ≫ St.pr i) =
            fun _ : Fin n => St.pr i0 := by
          funext i; exact hpr i
        rw [heq]
        exact hprod_cup
      have h3 : virtualBorelPushforward ℂ (2 * sIdx) (2 * t) St.orientation St.p
            (qToCHomology DS (2 * t) z)
            (externalCupProduct ℂ n
              (fun i : Fin n => complexAnalytification.map cMap ≫ St.pr i) at1) =
          signC • virtualBorelPushforward ℂ (2 * sIdx) (2 * t) St.orientation St.p
            (qToCHomology DS (2 * t) z)
            (externalCupProduct ℂ n
              (fun i : Fin n => complexAnalytification.map cMap ≫ St.pr i) at2) := by
        rw [hprod_map]
        exact virtualBorelPushforward_smul ℂ (2 * sIdx) (2 * t) St.orientation St.p
          (qToCHomology DS (2 * t) z) signC _
      have hgoal_scale : virtualBorelPushforward ℂ (2 * sIdx) (2 * t) St.orientation St.p
            (qToCHomology DS (2 * t) z) (externalCupProduct ℂ n St.pr at1) =
          signC • virtualBorelPushforward ℂ (2 * sIdx) (2 * t) St.orientation St.p
            (qToCHomology DS (2 * t) z) (externalCupProduct ℂ n St.pr at2) := by
        calc
          virtualBorelPushforward ℂ (2 * sIdx) (2 * t) St.orientation St.p
              (qToCHomology DS (2 * t) z) (externalCupProduct ℂ n St.pr at1)
            = virtualBorelPushforward ℂ (2 * sIdx) (2 * t) St.orientation St.p
                (qToCHomology DS (2 * t) z)
                (externalCupProduct ℂ n
                  (fun i : Fin n => complexAnalytification.map cMap ≫ St.pr i) at1) := hself1
          _ = signC • virtualBorelPushforward ℂ (2 * sIdx) (2 * t) St.orientation St.p
                (qToCHomology DS (2 * t) z)
                (externalCupProduct ℂ n
                  (fun i : Fin n => complexAnalytification.map cMap ≫ St.pr i) at2) := h3
          _ = signC • virtualBorelPushforward ℂ (2 * sIdx) (2 * t) St.orientation St.p
                (qToCHomology DS (2 * t) z) (externalCupProduct ℂ n St.pr at2) :=
            congrArg (fun w => signC • w) hself2.symm
      have hgoal2' : virtualBorelPushforward ℂ (2 * sIdx) (2 * t) St.orientation St.p
          (qToCHomology DS (2 * t) z) (externalCupProduct ℂ n St.pr at2') =
          signC • virtualBorelPushforward ℂ (2 * sIdx) (2 * t) St.orientation St.p
            (qToCHomology DS (2 * t) z) (externalCupProduct ℂ n St.pr at2) := by
        rw [hcup_at2']
        exact virtualBorelPushforward_smul ℂ (2 * sIdx) (2 * t) St.orientation St.p
          (qToCHomology DS (2 * t) z) signC _
      rw [hgoal2']
      exact hgoal_scale
    change finiteBorelDescendantCoefficient 0 (representedStableMapNumericalFiber Y 0) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y 0) St at1 a =
      finiteBorelDescendantCoefficient 0 (representedStableMapNumericalFiber Y 0) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y 0) St at2' a
    exact finiteBorelDescendantCoefficient_congr 0 (representedStableMapNumericalFiber Y 0)
      Prod.fst (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
      (mem_representedStableMapNumericalFiber Y 0) St at1 at2' a
      (fun c t xch => integral_scale c t xch)
  have h1' : IsGeometricBorelDescendantValue Y n 0 v2' a
      (correlator 0 k xs1 b) :=
    IsGeometricBorelDescendantValue.congr_insertions Y n 0 v1 v2' a
      (correlator 0 k xs1 b) hcoef h1
  obtain ⟨⟨stages, mark, compat, hval⟩, _⟩ := h1'
  have hEq : Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (correlator 0 k xs1 b) =
      Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)
        (signA * correlator 0 k xs2 b) :=
    hval.trans (h2'.2 stages mark compat).symm
  exact inj hEq

end HodgeAtoms
