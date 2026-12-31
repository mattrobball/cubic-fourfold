module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.correlator_perm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.evaluation_perm_public.schemePowerPerm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular HodgeAtoms.Stack
open scoped DirectSum

namespace HodgeAtoms

/-- The total cycle pairing transports proper pushforward to pullback in every dimension. -/
theorem projectiveCycleClassTotal_pairing_map
    (X : Over (Spec (.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (.of ℂ))]
    (Y : Over (Spec (.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
    [LocallyOfFiniteType (Y.left ↘ Spec (.of ℂ))]
    (p : X ⟶ Y) [IsProper p.left] (k : ℤ)
    (z : TensorProduct ℤ ℚ (Chow.ChowGroup X.left k))
    (a : OrdinaryCohomologyRing (ComplexPoint Y) ℂ) :
    totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y)) a
        (projectiveCycleClassTotal Y k
          (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap z)) =
      totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X))
        (ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom a)
        (projectiveCycleClassTotal X k z) := by
  cases k with
  | negSucc d => rw [(projectiveCycleClassTotal_apply Y).2, (projectiveCycleClassTotal_apply X).2,
      map_zero, map_zero]
  | ofNat d =>
    let f : TopCat.of (ComplexPoint X) ⟶ TopCat.of (ComplexPoint Y) := complexAnalytification.map p
    have hd : (ordinaryCohomologyPullback ℂ f.hom a) (2 * d) =
        TopCat.singularCohomologyMap f (2 * d) (a (2 * d)) := by
      change ((ordinaryCohomologyPullback ℂ f.hom).toLinearMap a) (2 * d) = _
      rw [ordinaryCohomologyPullback_toLinearMap]
      rfl
    rw [(projectiveCycleClassTotal_apply Y).1, (projectiveCycleClassTotal_apply X).1,
      totalMixedKroneckerPairing_lof_snd]
    refine Eq.trans ?_ (totalMixedKroneckerPairing_lof_snd ℂ (TopCat.of (ComplexPoint X))
      (2 * d) (projectiveCycleClass X (d : ℤ) z)
      (ordinaryCohomologyPullback ℂ f.hom a)).symm
    change mixedKroneckerPairing ℂ _ (2 * d) (a (2 * d))
      (projectiveCycleClass Y (d : ℤ)
        (TensorProduct.map LinearMap.id (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap z)) =
        mixedKroneckerPairing ℂ _ (2 * d) ((ordinaryCohomologyPullback ℂ f.hom a) (2 * d))
          (projectiveCycleClass X (d : ℤ) z)
    rw [hd]
    exact (congrArg (mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y)) (2 * d) (a (2 * d)))
      (projectiveCycleClass_proper_pushforward X Y p d z)).trans
        (mixedKroneckerPairing_naturality ℂ f (2 * d) (a (2 * d))
          (projectiveCycleClass X (d : ℤ) z)).symm

/-- The total cycle pairing transports proper pushforward to pullback in every dimension. -/
theorem projectiveCycleClassTotal_pairing_pushforward
    (X : Over (Spec (.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (.of ℂ))]
    (p : X ⟶ X) [IsProper p.left] (k : ℤ)
    (z : TensorProduct ℤ ℚ (Chow.ChowGroup X.left k))
    (a : OrdinaryCohomologyRing (ComplexPoint X) ℂ) :
    totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X)) a
        (projectiveCycleClassTotal X k
          (LinearMap.lTensor ℚ (HodgeAtoms.Chow.ChowGroup.map ℂ p.left).toIntLinearMap z)) =
      totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X))
        (ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom a)
        (projectiveCycleClassTotal X k z) := by
  exact projectiveCycleClassTotal_pairing_map X X p k z a

/-- Pullback by a coordinate permutation cancels the permutation of the insertions
up to their Koszul sign. -/
theorem schemePowerProjTop_perm_koszul (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (d : Fin n → ℕ)
    (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
    (ha : ∀ i, a i ∈ DirectSum.summand ℂ
      (fun j => (TopCat.of (ComplexPoint F.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) j) (d i)) :
    ordinaryCohomologyPullback ℂ (complexAnalytification.map (schemePowerPerm F.over n σ)).hom
        (externalCupProduct ℂ n (schemePowerProjTop F.over n) (a ∘ σ)) =
      bulkKoszulSign (fun i => (d i : ℤ)) σ •
        externalCupProduct ℂ n (schemePowerProjTop F.over n) a := by
  let p : TopCat.of (ComplexPoint (schemePower F.over n)) ⟶
      TopCat.of (ComplexPoint (schemePower F.over n)) := complexAnalytification.map (schemePowerPerm F.over n σ)
  let f := schemePowerProjTop F.over n
  have hproj : (fun i => p ≫ f i) = fun i => f (σ i) := by
    funext i
    exact (complexAnalytification.map_comp _ _).symm.trans
      (congrArg complexAnalytification.map (schemePowerPerm_proj F.over n σ i))
  choose γ hγ using fun i => DirectSum.mem_summand.mp (ha i)
  refine (externalCupProduct_precomp ℂ p n f (a ∘ σ)).symm.trans ?_
  rw [hproj]
  have ha' := funext hγ
  subst a
  exact externalCupProduct_perm_koszul ℂ n f d γ σ

/-- Pairing a permuted rational Chow class on the scheme stack with permuted homogeneous
insertions contributes precisely the Koszul sign. -/
theorem schemePowerStack_pairing_perm (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (d : Fin n → ℕ)
    (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
    (ha : ∀ i, a i ∈ DirectSum.summand ℂ
      (fun j => (TopCat.of (ComplexPoint F.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) j) (d i)) (k : ℤ) :
    let X := schemePower F.over n
    let P : StackOver (Spec (.of ℂ)) := ⟨schemeStack X.left, schemeStackMap X.hom⟩
    letI : AlgebraicGeometry.IsIntegral X.left := (schemePower_projective_integral F n).1
    letI : IsLocallyNoetherian X.left := (schemePower_projective_integral F n).2.1
    letI : IsProjective X.hom := (schemePower_projective_integral F n).2.2.1
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of ℂ)) :=
      (schemePower_projective_integral F n).2.2.2.1
    let cl := fun z : rationalChowGroup P.X k => projectiveCycleClassTotal X k
      (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ X.left k).toIntLinearMap z)
    ∀ (hP : IsSeparatedDMFiniteType P) (q : StackOver.Hom P P)
      (_ : q.left = schemeStackMap (schemePowerPerm F.over n σ).left)
      (hq : IsProperMorphismDMStacks hP hP q) (z : rationalChowGroup P.X k),
      totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X))
          (externalCupProduct ℂ n (schemePowerProjTop F.over n) (a ∘ σ))
          (cl (chowProperPushforward ℂ k hP hP q hq z)) =
        bulkKoszulSign (fun i => (d i : ℤ)) σ •
          totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X))
            (externalCupProduct ℂ n (schemePowerProjTop F.over n) a) (cl z) := by
  intro X P cl hP q heq hq z
  have props := schemePower_projective_integral F n
  letI : AlgebraicGeometry.IsIntegral X.left := props.1
  letI : IsLocallyNoetherian X.left := props.2.1
  letI : IsProjective X.hom := props.2.2.1
  letI : LocallyOfFiniteType (X.left ↘ Spec (.of ℂ)) := props.2.2.2.1
  let p := schemePowerPerm F.over n σ
  letI : LocallyOfFiniteType X.hom := (schemePower_projective_integral F n).2.2.2.1
  letI : IsSeparated X.hom := (schemePower_projective_integral F n).2.2.2.2.1
  letI : IsProper (p.left ≫ X.hom) := by rw [Over.w p]; infer_instance
  letI : IsProper p.left := IsProper.of_comp p.left X.hom
  dsimp only [cl]
  rw [chowGroupSchemeStackHom_properPushforward ℂ X X p k hP hP q heq hq z,
    projectiveCycleClassTotal_pairing_pushforward X p]
  have h := schemePowerProjTop_perm_koszul F n σ d a ha
  exact (congrArg (fun u => totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X)) u
    (cl z)) h).trans (congrArg (fun g => g (cl z))
      (map_zsmul (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint X)))
        (bulkKoszulSign (fun i => (d i : ℤ)) σ)
        (externalCupProduct ℂ n (schemePowerProjTop F.over n) a)))

end HodgeAtoms
