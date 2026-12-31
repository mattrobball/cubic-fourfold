module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.perm_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_public.schemePowerDropFirst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular HodgeAtoms.Stack
namespace HodgeAtoms

/-- A leading unit insertion pairs by projection to the remaining factors. -/
theorem qrrFlowGRRDrop (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (γ : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (k : ℤ) :
    let Yn := schemePower Y.over n
    let Yn1 := schemePower Y.over (n + 1)
    let P : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn.left, schemeStackMap Yn.hom⟩
    let P' : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn1.left, schemeStackMap Yn1.hom⟩
    letI : AlgebraicGeometry.IsIntegral Yn.left := (schemePower_projective_integral Y n).1
    letI : IsLocallyNoetherian Yn.left := (schemePower_projective_integral Y n).2.1
    letI : IsProjective Yn.hom := (schemePower_projective_integral Y n).2.2.1
    letI : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) :=
      (schemePower_projective_integral Y n).2.2.2.1
    letI : AlgebraicGeometry.IsIntegral Yn1.left := (schemePower_projective_integral Y (n + 1)).1
    letI : IsLocallyNoetherian Yn1.left := (schemePower_projective_integral Y (n + 1)).2.1
    letI : IsProjective Yn1.hom := (schemePower_projective_integral Y (n + 1)).2.2.1
    letI : LocallyOfFiniteType (Yn1.left ↘ Spec (.of ℂ)) :=
      (schemePower_projective_integral Y (n + 1)).2.2.2.1
    ∀ (hP : IsSeparatedDMFiniteType P) (hP' : IsSeparatedDMFiniteType P')
      (drop : StackOver.Hom P' P) (_ : drop.left = schemeStackMap (schemePowerDropFirst Y.over n).left)
      (hd : IsProperMorphismDMStacks hP' hP drop) (z : rationalChowGroup P'.X k),
      totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Yn))
        (externalCupProduct ℂ n (schemePowerProjTop Y.over n) γ)
        (projectiveCycleClassTotal Yn k
          (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Yn.left k).toIntLinearMap
            (chowProperPushforward ℂ k hP' hP drop hd z))) =
      totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Yn1))
        (externalCupProduct ℂ (n+1) (schemePowerProjTop Y.over (n+1)) (Fin.cases 1 γ))
        (projectiveCycleClassTotal Yn1 k
          (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Yn1.left k).toIntLinearMap z)) := by
  intro Yn Yn1 P P' hP hP' drop he hd z
  have props := schemePower_projective_integral Y n
  have props' := schemePower_projective_integral Y (n + 1)
  let _ : AlgebraicGeometry.IsIntegral Yn.left := props.1
  let _ : IsLocallyNoetherian Yn.left := props.2.1
  let _ : IsProjective Yn.hom := props.2.2.1
  let _ : LocallyOfFiniteType Yn.hom := props.2.2.2.1
  let _ : AlgebraicGeometry.IsIntegral Yn1.left := props'.1
  let _ : IsLocallyNoetherian Yn1.left := props'.2.1
  let _ : IsProjective Yn1.hom := props'.2.2.1
  let _ : LocallyOfFiniteType Yn1.hom := props'.2.2.2.1
  let _ : Yn.left.Over (Spec (.of ℂ)) := ⟨Yn.hom⟩
  let _ : Yn1.left.Over (Spec (.of ℂ)) := ⟨Yn1.hom⟩
  let _ : LocallyOfFiniteType (Yn.left ↘ Spec (.of ℂ)) := props.2.2.2.1
  let _ : LocallyOfFiniteType (Yn1.left ↘ Spec (.of ℂ)) := props'.2.2.2.1
  let p := schemePowerDropFirst Y.over n
  let _ : IsSeparated Yn.hom := props.2.2.2.2.1
  let _ : IsProper (p.left ≫ Yn.hom) := by
    rw [Over.w p]
    infer_instance
  let _ : IsProper p.left := IsProper.of_comp p.left Yn.hom
  let _ : p.left.IsOver (Spec (.of ℂ)) := ⟨Over.w p⟩
  let L := TopCat.of (ComplexPoint Yn1)
  let R := TopCat.of (ComplexPoint Yn)
  let pTop : L ⟶ R := complexAnalytification.map p
  let proj (i : Fin n) : schemePower Y.over n ⟶ Y.over :=
    Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
      (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i)
  let proj' (i : Fin (n + 1)) : schemePower Y.over (n + 1) ⟶ Y.over :=
    Over.homMk (WidePullback.π (fun _ : Fin (n + 1) => Y.over.hom) i)
      (WidePullback.π_arrow (fun _ : Fin (n + 1) => Y.over.hom) i)
  let f : Fin n → (R ⟶ TopCat.of (ComplexPoint Y.over)) := fun i =>
    complexAnalytification.map (proj i)
  let f' : Fin (n + 1) → (L ⟶ TopCat.of (ComplexPoint Y.over)) := fun i =>
    complexAnalytification.map (proj' i)
  have hComposed : (fun i : Fin n => f' i.succ) = fun i => pTop ≫ f i := by
    funext i
    dsimp only [f', pTop, f]
    have hp : p ≫ proj i = proj' i.succ := by
      apply Over.OverMorphism.ext
      exact WidePullback.lift_π (fun _ : Fin n => Y.over.hom) _ _ _ i
    exact (congrArg complexAnalytification.map hp.symm).trans
      (complexAnalytification.map_comp p (proj i))
  have hOne : (ordinaryCohomologyPullback ℂ (f' 0).hom).toLinearMap 1 = 1 :=
    map_one (ordinaryCohomologyPullback ℂ (f' 0).hom)
  have hProduct : externalCupProduct ℂ (n + 1) f' (Fin.cases 1 γ) =
      ordinaryCohomologyPullback ℂ pTop.hom (externalCupProduct ℂ n f γ) := by
    have hHead : externalCupProduct ℂ (n + 1) f' (Fin.cases 1 γ) =
        externalCupProduct ℂ n (fun i => f' i.succ) γ := by
      simp only [externalCupProduct, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ, List.prod_cons,
        Fin.cases_zero, Fin.cases_succ, hOne, one_mul]
    rw [hHead, hComposed]
    exact externalCupProduct_precomp ℂ pTop n f γ
  rw [chowGroupSchemeStackHom_properPushforward ℂ Yn1 Yn p k hP' hP drop he hd z,
    projectiveCycleClassTotal_pairing_map Yn1 Yn p]
  exact congrArg (fun u => totalMixedKroneckerPairing ℂ L u
    (projectiveCycleClassTotal Yn1 k
      (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ Yn1.left k).toIntLinearMap z))) hProduct.symm

end HodgeAtoms
