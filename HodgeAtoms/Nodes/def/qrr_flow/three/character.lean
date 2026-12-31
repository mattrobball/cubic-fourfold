module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.«def».qrr_flow.three.eval
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».qrr_flow.three.weighted
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped IsMulCommutative
namespace HodgeAtoms
open Stack

/-- Transport a character insertion on a fixed Chow group by testing only
the individual Chern operations against the graded family of pairings. -/
theorem qrrFlowCharacterPairing {H : Type*} [Ring H] [Algebra ℚ H]
    (S : StackOver (Spec (.of ℂ)))
    (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S)
    (E : StackFiniteLocallyFreeModule S.X) (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r)
    (B : MvPolynomial (Fin r) ℚ →ₐ[ℚ] H)
    (P : ∀ m : ℤ, H →ₗ[ℚ] rationalChowGroup S.X m →ₗ[ℚ] ℂ)
    (h : ∀ (i : Fin r) (m : ℤ) (a : H) (x : rationalChowGroup S.X m),
      P (m - ((i.val + 1 : ℕ) : ℤ)) a (chernOperationsDMStacks S hS E r hr (i.val + 1) m x) =
        P m (a * B (MvPolynomial.X i)) x)
    (k : ℕ) (m : ℤ) (a : H) (x : rationalChowGroup S.X m) :
    P (m - (k : ℤ)) a ((dmStackChernCharacter S hS).1 E r hr k m x) =
      P m (a * B (TauCeti.chernCharacterPolynomial r k)) x := by
  classical
  let G := fun d => rationalChowGroup S.X d
  let c := fun i : Fin r => chernOperationTotal S hS E r hr (i.val + 1)
  let R := Algebra.adjoin ℚ (Set.range c)
  have : IsMulCommutative R := Algebra.isMulCommutative_adjoin ℚ <| by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact chernOperationTotal_commute S hS E E r r hr hr (i.val + 1) (j.val + 1)
  let v := fun i : Fin r => (⟨c i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : R)
  let A := R.val.comp (MvPolynomial.aeval v)
  let Q : ℤ → H →ₗ[ℚ] DirectSum ℤ G →ₗ[ℚ] ℂ := fun z =>
    (LinearMap.lcomp ℚ ℂ (DirectSum.component ℚ ℤ G z) |>.comp (P z))
  have hh (i : Fin r) (z : ℤ) (b : H) (y : DirectSum ℤ G) :
      Q (z - ((i.val + 1 : ℕ) : ℤ)) b (A (MvPolynomial.X i) y) =
        Q z (b * B (MvPolynomial.X i)) y := by
    have he : A (MvPolynomial.X i) = c i := by
      dsimp only [A, AlgHom.comp_apply]
      rw [MvPolynomial.aeval_X]
      rfl
    rw [he]
    induction y using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | of d y =>
      let j := i.val + 1
      change P _ b (DirectSum.component ℚ ℤ G (z - (j : ℤ))
        (chernOperationTotal S hS E r hr j (DirectSum.lof ℚ ℤ G d y))) =
        P z _ (DirectSum.component ℚ ℤ G z (DirectSum.lof ℚ ℤ G d y))
      rw [chernOperationTotal_lof]
      by_cases hd : d = z
      · subst d
        rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
        exact h i z b y
      · rw [DirectSum.component.of, dite_eq_right (show d - (j : ℤ) ≠ z - (j : ℤ) by omega),
          DirectSum.component.of, dite_eq_right hd, map_zero, map_zero]
  have ht := qrrFlowWeightedPairing r A B Q hh k m a (DirectSum.lof ℚ ℤ G m x)
  rw [(dmStackChernCharacter_def S hS).1, chernPolynomialOperation_apply]
  refine ht.trans ?_
  change P m _ (DirectSum.component ℚ ℤ G m (DirectSum.lof ℚ ℤ G m x)) = _
  rw [DirectSum.component.lof_self]

open QRR
set_option backward.isDefEq.respectTransparency false in
/-- The three-point cycle comparison follows by testing each Chern generator in the last slot. -/
theorem qrrFlowChernGenerators (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme) (k : ℕ)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (a : Fin 3 → CohomologyRing F) (m : ℤ) :
    let T := schemePower F.over 3
    let S : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
    let p : StackInGroupoids.Hom S.X (schemeStack F.scheme) :=
      schemeStackMap (Limits.WidePullback.π (fun _ : Fin 3 => F.over.hom) 2)
    letI : AlgebraicGeometry.IsIntegral T.left := (schemePower_projective_integral F 3).1
    letI : IsLocallyNoetherian T.left := (schemePower_projective_integral F 3).2.1
    letI : IsProjective T.hom := (schemePower_projective_integral F 3).2.2.1
    letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
      (schemePower_projective_integral F 3).2.2.2.1
    let pair := fun (b : Fin 3 → CohomologyRing F) (d : ℤ) (x : rationalChowGroup S.X d) =>
      totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T))
        (externalCupProduct ℂ 3 (schemePowerProjTop F.over 3) b)
        (projectiveCycleClassTotal T d
          (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ T.left d).toIntLinearMap x))
    let V' : FiniteLocallyFreeSheaf.FixedRank F.over.left r :=
      ⟨V, (FiniteLocallyFreeSheaf.isConstantRank_iff V r).mpr hV⟩
    let c := fun i : Fin r => DirectSum.of (cohomologyPart F) (2 * (i.val + 1))
      ((algebraicBundleSingularChernCharacter F.over r V' ℂ).1 (i.val + 1))
    ∀ (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S),
      (∀ (i : Fin r) (z : ℤ) (u : CohomologyRing F) (y : rationalChowGroup S.X z),
        pair ![a 0, a 1, u] (z - ((i.val + 1 : ℕ) : ℤ))
          (chernOperationsDMStacks S hS (stackFiniteLocallyFree_pullback p E) r
            (stackFiniteLocallyFree_pullback_rank p E r hr) (i.val + 1) z y) =
        pair ![a 0, a 1, u * c i] z y) →
      ∀ x : rationalChowGroup S.X m,
      pair a (m - (k : ℤ)) ((dmStackChernCharacter S hS).1
        (stackFiniteLocallyFree_pullback p E) r (stackFiniteLocallyFree_pullback_rank p E r hr) k m x) =
      pair ![a 0, a 1, a 2 * bundleChernCharacter F V k] m x := by
  intro T S p pair V' c hS h x
  let : AlgebraicGeometry.IsIntegral T.left := (schemePower_projective_integral F 3).1
  let : IsLocallyNoetherian T.left := (schemePower_projective_integral F 3).2.1
  let : IsProjective T.hom := (schemePower_projective_integral F 3).2.2.1
  let : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
    (schemePower_projective_integral F 3).2.2.2.1
  let : Algebra ℚ (CohomologyRing F) :=
    ((algebraMap ℂ (CohomologyRing F)).comp (algebraMap ℚ ℂ)).toAlgebra'
      (fun q b => Algebra.commutes (algebraMap ℚ ℂ q) b)
  obtain ⟨B, hB, hch⟩ := qrrFlowChernEvaluation F V r hV
  let cup := (externalCupProduct ℂ 3 (schemePowerProjTop F.over 3)).toLinearMap a 2
  let L := (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T))).comp cup
  let P : ∀ z : ℤ, CohomologyRing F →ₗ[ℚ] rationalChowGroup S.X z →ₗ[ℚ] ℂ :=
    fun z =>
    let ev := LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ T.left z).toIntLinearMap
    { toFun := fun b =>
        { toFun := fun y => L b (projectiveCycleClassTotal T z (ev y))
          map_add' := by intros; simp only [map_add]
          map_smul' := by intros; simp only [map_rat_smul, RingHom.id_apply] }
      map_add' := by intros; apply LinearMap.ext; intro; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply]
      map_smul' := by intros; apply LinearMap.ext; intro; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_rat_smul, RingHom.id_apply, LinearMap.smul_apply] }
  have hp (z : ℤ) (b : CohomologyRing F) (y : rationalChowGroup S.X z) :
      P z b y = pair ![a 0, a 1, b] z y := by
    rw [show ![a 0, a 1, b] = Function.update a 2 b by funext i; fin_cases i <;> rfl]
    rfl
  have hh (i : Fin r) (z : ℤ) (b : CohomologyRing F) (y : rationalChowGroup S.X z) :
      P (z - ((i.val + 1 : ℕ) : ℤ)) b (chernOperationsDMStacks S hS
        (stackFiniteLocallyFree_pullback p E) r (stackFiniteLocallyFree_pullback_rank p E r hr)
        (i.val + 1) z y) = P z (b * B (MvPolynomial.X i)) y := by
    rw [hp, hp, hB]
    exact h i z b y
  have ht := qrrFlowCharacterPairing S hS (stackFiniteLocallyFree_pullback p E) r
    (stackFiniteLocallyFree_pullback_rank p E r hr) B P hh k m (a 2) x
  rw [hp, hp, hch, show ![a 0, a 1, a 2] = a by funext i; fin_cases i <;> rfl] at ht
  exact ht
end HodgeAtoms
