module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.chern_operations
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.chern_flat_pullback
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.twist_iter
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical IsMulCommutative

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

/-- Polynomial intertwining: a linear map intertwining generators intertwines their
polynomial evaluations in the commutative subalgebra they generate. -/
theorem poly_comp_eq_of_intertwine {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℚ A] [Module ℚ B] {r : ℕ} {cA : Fin r → Module.End ℚ A}
    {cB : Fin r → Module.End ℚ B}
    [IsMulCommutative (Algebra.adjoin ℚ (Set.range cA))]
    [IsMulCommutative (Algebra.adjoin ℚ (Set.range cB))]
    (T : A →ₗ[ℚ] B) (hT : ∀ i, T.comp (cA i) = (cB i).comp T) (P : MvPolynomial (Fin r) ℚ) :
    T.comp ((MvPolynomial.aeval (fun i : Fin r =>
      (⟨cA i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
        Algebra.adjoin ℚ (Set.range cA))) P).val)
      = ((MvPolynomial.aeval (fun i : Fin r =>
      (⟨cB i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
        Algebra.adjoin ℚ (Set.range cB))) P).val).comp T := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    ext x
    simp [Algebra.algebraMap_eq_smul_one]
  | add p q ihp ihq =>
    ext x
    have ihp' := LinearMap.congr_fun ihp x
    have ihq' := LinearMap.congr_fun ihq x
    simp only [LinearMap.comp_apply] at ihp' ihq'
    simp only [map_add, Subalgebra.coe_add, LinearMap.comp_apply, LinearMap.add_apply]
    rw [ihp', ihq']
  | mul_X p n ih =>
    ext x
    have ih' := LinearMap.congr_fun ih (cA n x)
    have hTx := LinearMap.congr_fun (hT n) x
    simp only [LinearMap.comp_apply] at ih' hTx
    simp only [map_mul, MvPolynomial.aeval_X, Subalgebra.coe_mul, mul_apply_eq_comp,
      LinearMap.comp_apply]
    rw [ih', hTx]

section RefinedGysin

variable {K : Type u} [Field K] {Y' Y Z : StackOver (Spec (CommRingCat.of K))}
  (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
  (hZ : IsSeparatedDMFiniteType Z) (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y) (d : ℕ)
  (hi : IsStackRegularClosedImmersionOfCodimension d i.left)
  (hW : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))

/-- Refined Gysin pullback commutes with polynomial Chern operations. -/
theorem refinedGysin_chernPolynomialOperation (F : StackFiniteLocallyFreeModule Z.X) (r : ℕ)
    (hF : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (hwF : ∀ (x : (StackOver.twoFibreProduct g i).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), ((stackFiniteLocallyFree_pullback
        (StackOver.twoFibreProductFst g i).left F).pullback x).rank t = r)
    (P : MvPolynomial (Fin r) ℚ) (j : ℕ) (m : ℤ) (h : m - (d : ℤ) - (j : ℤ) = m - (j : ℤ) - (d : ℤ))
    (γ : rationalChowGroup Z.X m) :
    rationalChowReindex h
      (chernPolynomialOperation (StackOver.twoFibreProduct g i) hW
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g i).left F) r hwF
        P j (m - (d : ℤ)) (refinedGysin hY' hY hZ i g d hi m γ))
      = refinedGysin hY' hY hZ i g d hi (m - (j : ℤ))
        (chernPolynomialOperation Z hZ F r hF P j m γ) := by
  classical
  haveI : IsMulCommutative (Algebra.adjoin ℚ (Set.range fun k : Fin r =>
      chernOperationTotal Z hZ F r hF (k + 1))) :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact chernOperationTotal_commute Z hZ F F r r hF hF (a + 1) (b + 1)
  haveI : IsMulCommutative (Algebra.adjoin ℚ (Set.range fun k : Fin r =>
      chernOperationTotal (StackOver.twoFibreProduct g i) hW
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g i).left F) r hwF
        (k + 1))) :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact chernOperationTotal_commute _ hW _ _ r r hwF hwF (a + 1) (b + 1)
  set Γt : (DirectSum ℤ fun s => rationalChowGroup Z.X s) →ₗ[ℚ]
      (DirectSum ℤ fun s => rationalChowGroup (StackOver.twoFibreProduct g i).X s) :=
    DirectSum.toModule ℚ ℤ _ (fun s => (DirectSum.lof ℚ ℤ _ (s - (d : ℤ))).comp
      (refinedGysin hY' hY hZ i g d hi s)) with hΓt
  have hcompΓt : ∀ (y : DirectSum ℤ fun s => rationalChowGroup Z.X s) (a : ℤ),
      DirectSum.component ℚ ℤ _ (a - (d : ℤ)) (Γt y)
        = refinedGysin hY' hY hZ i g d hi a (DirectSum.component ℚ ℤ _ a y) := by
    intro y a
    have hmap : (DirectSum.component ℚ ℤ _ (a - (d : ℤ))).comp Γt
        = (refinedGysin hY' hY hZ i g d hi a).comp (DirectSum.component ℚ ℤ _ a) := by
      apply DirectSum.linearMap_ext
      intro k
      apply LinearMap.ext
      intro x
      by_cases hk : k = a
      · subst hk
        simp [hΓt, DirectSum.toModule_lof]
      · have hk' : k - (d : ℤ) ≠ a - (d : ℤ) := by
          intro hkk
          exact hk (by omega)
        simp [hΓt, DirectSum.toModule_lof, DirectSum.component.of, hk, hk']
    exact LinearMap.congr_fun hmap y
  have hTtot : ∀ j : ℕ, Γt.comp (chernOperationTotal Z hZ F r hF j)
      = (chernOperationTotal (StackOver.twoFibreProduct g i) hW
          (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g i).left F)
          r hwF j).comp Γt := by
    intro j
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    have hpt := LinearMap.congr_fun
      (refinedGysin_chernOperations hY' hY hZ i g d hi hW F r hF hwF j m
        (by omega : m - (d : ℤ) - (j : ℤ) = m - (j : ℤ) - (d : ℤ))) γ
    simp only [LinearMap.comp_apply] at hpt
    simp only [LinearMap.comp_apply, chernOperationTotal_lof, hΓt, DirectSum.toModule_lof]
    rw [← hpt]
    show DirectSum.of _ _ _ = DirectSum.of _ _ _
    exact directSum_of_rationalChowReindex _ _
  have hpoly := poly_comp_eq_of_intertwine (A := DirectSum ℤ fun s => rationalChowGroup Z.X s)
    (B := DirectSum ℤ fun s => rationalChowGroup (StackOver.twoFibreProduct g i).X s)
    Γt (fun i => hTtot (i + 1)) P
  have hcastcomp : ∀ {W : StackInGroupoids.{u}}
      (y : DirectSum ℤ fun s => rationalChowGroup W s) {a b : ℤ} (hh : a = b),
      rationalChowReindex hh (DirectSum.component ℚ ℤ _ a y)
        = DirectSum.component ℚ ℤ _ b y := by
    intro W y a b hh
    subst hh
    simp [rationalChowReindex_rfl]
  rw [chernPolynomialOperation_apply, chernPolynomialOperation_apply]
  have hlof : Γt (DirectSum.lof ℚ ℤ _ m γ)
      = DirectSum.lof ℚ ℤ _ (m - (d : ℤ)) (refinedGysin hY' hY hZ i g d hi m γ) := by
    simp [hΓt, DirectSum.toModule_lof]
  have hAa := LinearMap.congr_fun hpoly (DirectSum.lof ℚ ℤ _ m γ)
  simp only [LinearMap.comp_apply] at hAa
  rw [hlof] at hAa
  rw [← hAa, hcastcomp _ h, hcompΓt]

/-- Refined Gysin pullback commutes with the Chern character operations. -/
theorem refinedGysin_dmStackChernCharacter (F : StackFiniteLocallyFreeModule Z.X) (r : ℕ)
    (hF : ∀ (x : Z.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (hwF : ∀ (x : (StackOver.twoFibreProduct g i).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), ((stackFiniteLocallyFree_pullback
        (StackOver.twoFibreProductFst g i).left F).pullback x).rank t = r)
    (l : ℕ) (m : ℤ) (h : m - (d : ℤ) - (l : ℤ) = m - (l : ℤ) - (d : ℤ))
    (γ : rationalChowGroup Z.X m) :
    rationalChowReindex h
      ((dmStackChernCharacter (StackOver.twoFibreProduct g i) hW).1
        (stackFiniteLocallyFree_pullback (StackOver.twoFibreProductFst g i).left F) r hwF
        l (m - (d : ℤ)) (refinedGysin hY' hY hZ i g d hi m γ))
      = refinedGysin hY' hY hZ i g d hi (m - (l : ℤ))
        ((dmStackChernCharacter Z hZ).1 F r hF l m γ) := by
  rw [(dmStackChernCharacter_def Z hZ).1 F r hF l m,
    (dmStackChernCharacter_def (StackOver.twoFibreProduct g i) hW).1 _ r hwF l (m - (d : ℤ))]
  exact refinedGysin_chernPolynomialOperation hY' hY hZ i g d hi hW F r hF hwF
    (TauCeti.chernCharacterPolynomial r l) l m h γ

end RefinedGysin

section FlatPullback

variable {K : Type u} [Field K] {Y Y' : StackOver (Spec (CommRingCat.of K))}

/-- Flat pullback commutes with polynomial Chern operations. -/
theorem chernPolynomialOperation_flatPullback (hY : IsSeparatedDMFiniteType Y)
    (hY' : IsSeparatedDMFiniteType Y') (g : StackOver.Hom Y' Y) (n : ℕ)
    (hg : IsFlatMorphismDMStacks g.left) (hgn : IsPureRelativeDimensionDMStacks g.left n)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (hgF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback g.left F).pullback x).rank t = r)
    (P : MvPolynomial (Fin r) ℚ) (j : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup Y'.X)
        (by omega : m - (j : ℤ) + (n : ℤ) = m + (n : ℤ) - (j : ℤ)))
      (rationalChowFlatPullback hY' hY g hg n hgn (m - (j : ℤ))
        (chernPolynomialOperation Y hY F r hF P j m γ))
      = chernPolynomialOperation Y' hY' (stackFiniteLocallyFree_pullback g.left F) r hgF
        P j (m + (n : ℤ)) (rationalChowFlatPullback hY' hY g hg n hgn m γ) := by
  classical
  haveI : IsMulCommutative (Algebra.adjoin ℚ (Set.range fun k : Fin r =>
      chernOperationTotal Y hY F r hF (k + 1))) :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact chernOperationTotal_commute Y hY F F r r hF hF (a + 1) (b + 1)
  haveI : IsMulCommutative (Algebra.adjoin ℚ (Set.range fun k : Fin r =>
      chernOperationTotal Y' hY' (stackFiniteLocallyFree_pullback g.left F) r hgF (k + 1))) :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact chernOperationTotal_commute _ hY' _ _ r r hgF hgF (a + 1) (b + 1)
  set Ft : (DirectSum ℤ fun s => rationalChowGroup Y.X s) →ₗ[ℚ]
      (DirectSum ℤ fun s => rationalChowGroup Y'.X s) :=
    DirectSum.toModule ℚ ℤ _ (fun s => (DirectSum.lof ℚ ℤ _ (s + (n : ℤ))).comp
      (rationalChowFlatPullback hY' hY g hg n hgn s)) with hFt
  have hcompFt : ∀ (y : DirectSum ℤ fun s => rationalChowGroup Y.X s) (a : ℤ),
      DirectSum.component ℚ ℤ _ (a + (n : ℤ)) (Ft y)
        = rationalChowFlatPullback hY' hY g hg n hgn a (DirectSum.component ℚ ℤ _ a y) := by
    intro y a
    have hmap : (DirectSum.component ℚ ℤ _ (a + (n : ℤ))).comp Ft
        = (rationalChowFlatPullback hY' hY g hg n hgn a).comp
          (DirectSum.component ℚ ℤ _ a) := by
      apply DirectSum.linearMap_ext
      intro k
      apply LinearMap.ext
      intro x
      by_cases hk : k = a
      · subst hk
        simp [hFt, DirectSum.toModule_lof]
      · have hk' : k + (n : ℤ) ≠ a + (n : ℤ) := by
          intro hkk
          exact hk (by omega)
        simp [hFt, DirectSum.toModule_lof, DirectSum.component.of, hk, hk']
    exact LinearMap.congr_fun hmap y
  have hTtot : ∀ j : ℕ, Ft.comp (chernOperationTotal Y hY F r hF j)
      = (chernOperationTotal Y' hY' (stackFiniteLocallyFree_pullback g.left F)
          r hgF j).comp Ft := by
    intro j
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    have hpt := chernOperationsDMStacks_flatPullback Y Y' hY hY' g n hg hgn F r hF hgF m j γ
    simp only [LinearMap.comp_apply, chernOperationTotal_lof, hFt, DirectSum.toModule_lof]
    rw [← hpt]
    show DirectSum.of _ _ _ = DirectSum.of _ _ _
    exact (lof_cast_rationalChowGroup
      (show m - (j : ℤ) + (n : ℤ) = m + (n : ℤ) - (j : ℤ) by omega) _).symm
  have hpoly := poly_comp_eq_of_intertwine (A := DirectSum ℤ fun s => rationalChowGroup Y.X s)
    (B := DirectSum ℤ fun s => rationalChowGroup Y'.X s)
    Ft (fun i => hTtot (i + 1)) P
  have hcastcomp : ∀ {W : StackInGroupoids.{u}}
      (y : DirectSum ℤ fun s => rationalChowGroup W s) {a b : ℤ} (hh : a = b),
      rationalChowReindex hh (DirectSum.component ℚ ℤ _ a y)
        = DirectSum.component ℚ ℤ _ b y := by
    intro W y a b hh
    subst hh
    simp [rationalChowReindex_rfl]
  rw [chernPolynomialOperation_apply, chernPolynomialOperation_apply]
  have hlof : Ft (DirectSum.lof ℚ ℤ _ m γ)
      = DirectSum.lof ℚ ℤ _ (m + (n : ℤ)) (rationalChowFlatPullback hY' hY g hg n hgn m γ) := by
    simp [hFt, DirectSum.toModule_lof]
  have hAa := LinearMap.congr_fun hpoly (DirectSum.lof ℚ ℤ _ m γ)
  simp only [LinearMap.comp_apply] at hAa
  rw [hlof] at hAa
  rw [cast_eq_rationalChowReindex, ← hAa,
    ← hcastcomp _ (show m - (j : ℤ) + (n : ℤ) = m + (n : ℤ) - (j : ℤ) by omega), hcompFt]

/-- Flat pullback commutes with the Chern character operations. -/
theorem dmStackChernCharacter_flatPullback (hY : IsSeparatedDMFiniteType Y)
    (hY' : IsSeparatedDMFiniteType Y') (g : StackOver.Hom Y' Y) (n : ℕ)
    (hg : IsFlatMorphismDMStacks g.left) (hgn : IsPureRelativeDimensionDMStacks g.left n)
    (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (hgF : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      ((stackFiniteLocallyFree_pullback g.left F).pullback x).rank t = r)
    (l : ℕ) (m : ℤ) (γ : rationalChowGroup Y.X m) :
    cast (congrArg (rationalChowGroup Y'.X)
        (by omega : m - (l : ℤ) + (n : ℤ) = m + (n : ℤ) - (l : ℤ)))
      (rationalChowFlatPullback hY' hY g hg n hgn (m - (l : ℤ))
        ((dmStackChernCharacter Y hY).1 F r hF l m γ))
      = (dmStackChernCharacter Y' hY').1 (stackFiniteLocallyFree_pullback g.left F) r hgF
        l (m + (n : ℤ)) (rationalChowFlatPullback hY' hY g hg n hgn m γ) := by
  rw [(dmStackChernCharacter_def Y hY).1 F r hF l m,
    (dmStackChernCharacter_def Y' hY').1 _ r hgF l (m + (n : ℤ))]
  exact chernPolynomialOperation_flatPullback hY hY' g n hg hgn F r hF hgF
    (TauCeti.chernCharacterPolynomial r l) l m γ

end FlatPullback

end HodgeAtoms
