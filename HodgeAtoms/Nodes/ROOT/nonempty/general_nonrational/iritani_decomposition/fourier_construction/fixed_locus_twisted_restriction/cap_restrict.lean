module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_cocone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.forgetting_witness
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.restrict_group.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.restrict_group.api
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "H" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor
local notation "D" => (Over.forget S).op.toPseudofunctor


private theorem capRestrictAux {C : Type*} [Bicategory C]
    {X A B Y Z : C} (ha : A = B) (hz : Y = Z)
    (a : X ⟶ A) (b : X ⟶ B) (f : A ⟶ Y) (g : B ⟶ Z)
    (hab : HEq a b) (hfg : HEq f g) :
    Nonempty (a ≫ f ≫ eqToHom hz ≅ b ≫ g) := by
  subst B Z
  obtain rfl := eq_of_heq hab
  obtain rfl := eq_of_heq hfg
  exact ⟨Bicategory.whiskerLeftIso a (ρ_ f)⟩

/-- Use the ordinary labelled forgetting witness for the action on the
target restricted to the common torus. -/
theorem bigJFixed_cap_restrict (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (ρ : H ⟶ T) (hH : IsSplitTorusOver H) (X : FppfSliceStack S) :
    let A := trivialCoherentAction (yonedaGrp.obj H) X.val
    letI := degreeStableMapProperty_isClosed Y n β
    let B := degreeStableMapCoherentAction Y T hT n β
    let W := prestableCurveStack n S
    let c := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := B)
      (A' := trivialCoherentAction (yonedaGrp.obj T) W)
      (stableMapLabelledCurveForgetting Y T hT n β).choose ≫
      eqToHom (congrArg CoherentGroupPresheafAction.action
        (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) W))
    ∀ α : A.action ⟶ (B.restrictGroup (yonedaGrp.map ρ)).action,
    letI : ModObj (H).X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    ∀ α' : A.action ⟶ (degreeStableMapCoherentAction Y H hH n β).action, HEq α α' →
    Nonempty (α ≫ c ≅ α' ≫ (stableMapLabelledCurveForgetting Y H hH n β).choose) := by
  intro A B W c α
  let : ModObj (H).X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  intro α' he
  have ha := degreeStableMapCoherentAction_restrictGroup Y T hT H hH ρ n β
  have hf := stableMapLabelledCurveForgetting_restrictGroup_heq Y T hT H hH ρ n β
  exact capRestrictAux (congrArg CoherentGroupPresheafAction.action ha)
    (congrArg CoherentGroupPresheafAction.action
      (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) (prestableCurveStack n S)))
    α α' _ _ he hf

end HodgeAtoms
