module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.three.character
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

open QRR
set_option backward.isDefEq.respectTransparency false in
/-- The cycle comparison follows by testing each Chern generator in a selected slot. -/
theorem qrrFlowGRRChernGenerators {ar : ℕ} (pos : Fin ar) (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme) (k : ℕ)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (a : Fin ar → CohomologyRing F) (m : ℤ) :
    let T := schemePower F.over ar
    let S : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
    let p : StackInGroupoids.Hom S.X (schemeStack F.scheme) :=
      schemeStackMap (Limits.WidePullback.π (fun _ : Fin ar => F.over.hom) pos)
    letI : AlgebraicGeometry.IsIntegral T.left := (schemePower_projective_integral F ar).1
    letI : IsLocallyNoetherian T.left := (schemePower_projective_integral F ar).2.1
    letI : IsProjective T.hom := (schemePower_projective_integral F ar).2.2.1
    letI : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
      (schemePower_projective_integral F ar).2.2.2.1
    let pair := fun (b : Fin ar → CohomologyRing F) (d : ℤ) (x : rationalChowGroup S.X d) =>
      totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint T))
        (externalCupProduct ℂ ar (schemePowerProjTop F.over ar) b)
        (projectiveCycleClassTotal T d
          (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ T.left d).toIntLinearMap x))
    let V' : FiniteLocallyFreeSheaf.FixedRank F.over.left r :=
      ⟨V, (FiniteLocallyFreeSheaf.isConstantRank_iff V r).mpr hV⟩
    let c := fun i : Fin r => DirectSum.of (cohomologyPart F) (2 * (i.val + 1))
      ((algebraicBundleSingularChernCharacter F.over r V' ℂ).1 (i.val + 1))
    ∀ (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S),
      (∀ (i : Fin r) (z : ℤ) (u : CohomologyRing F) (y : rationalChowGroup S.X z),
        pair (Function.update a pos (u)) (z - ((i.val + 1 : ℕ) : ℤ))
          (chernOperationsDMStacks S hS (stackFiniteLocallyFree_pullback p E) r
            (stackFiniteLocallyFree_pullback_rank p E r hr) (i.val + 1) z y) =
        pair (Function.update a pos (u * c i)) z y) →
      ∀ x : rationalChowGroup S.X m,
      pair a (m - (k : ℤ)) ((dmStackChernCharacter S hS).1
        (stackFiniteLocallyFree_pullback p E) r (stackFiniteLocallyFree_pullback_rank p E r hr) k m x) =
      pair (Function.update a pos (a pos * bundleChernCharacter F V k)) m x := by
  intro T S p pair V' c hS h x
  let : AlgebraicGeometry.IsIntegral T.left := (schemePower_projective_integral F ar).1
  let : IsLocallyNoetherian T.left := (schemePower_projective_integral F ar).2.1
  let : IsProjective T.hom := (schemePower_projective_integral F ar).2.2.1
  let : LocallyOfFiniteType (T.left ↘ Spec (.of ℂ)) :=
    (schemePower_projective_integral F ar).2.2.2.1
  let : Algebra ℚ (CohomologyRing F) :=
    ((algebraMap ℂ (CohomologyRing F)).comp (algebraMap ℚ ℂ)).toAlgebra'
      (fun q b => Algebra.commutes (algebraMap ℚ ℂ q) b)
  obtain ⟨B, hB, hch⟩ := qrrFlowChernEvaluation F V r hV
  let cup := (externalCupProduct ℂ ar (schemePowerProjTop F.over ar)).toLinearMap a pos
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
      P z b y = pair (Function.update a pos (b)) z y := by
    rfl
  have hh (i : Fin r) (z : ℤ) (b : CohomologyRing F) (y : rationalChowGroup S.X z) :
      P (z - ((i.val + 1 : ℕ) : ℤ)) b (chernOperationsDMStacks S hS
        (stackFiniteLocallyFree_pullback p E) r (stackFiniteLocallyFree_pullback_rank p E r hr)
        (i.val + 1) z y) = P z (b * B (MvPolynomial.X i)) y := by
    rw [hp, hp, hB]
    exact h i z b y
  have ht := qrrFlowCharacterPairing S hS (stackFiniteLocallyFree_pullback p E) r
    (stackFiniteLocallyFree_pullback_rank p E r hr) B P hh k m (a pos) x
  rw [hp, hp, hch, Function.update_eq_self] at ht
  exact ht
end HodgeAtoms
