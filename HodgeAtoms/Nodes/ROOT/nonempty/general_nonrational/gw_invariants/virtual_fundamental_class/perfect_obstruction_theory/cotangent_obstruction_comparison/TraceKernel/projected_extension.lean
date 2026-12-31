module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.projected_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.boundary_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.ringed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.compatible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.boundary_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap
public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

/-- A conormal comparison and a map into a short exact extension identify
the projected class with the negative of the target boundary. -/
theorem traceKernel_projected_extension
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {B R : Sheaf J CommRingCat.{u+1}}
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R))]
    (f : RingedToposMorphism B R)
    {E : ShortComplex (SheafOfModules.{u+1} (ringCatSheaf B))}
    {D : ShortComplex (SheafOfModules.{u+1} (ringCatSheaf R))}
    (hE : E.ShortExact) (hD : D.ShortExact)
    {L : SheafOfModules.{u+1} (ringCatSheaf B)}
    {L' : SheafOfModules.{u+1} (ringCatSheaf R)}
    (θ : L ⟶ E.X₁) (θ' : L' ⟶ D.X₁) (c : (modulePullback B R f).obj L ⟶ L')
    (w : E.X₁ ⟶ (moduleDirectImage f).obj D.X₁)
    (ha : (modulePullbackDirectImageAdjunction B R f).homEquiv _ _ (c ≫ θ') = θ ≫ w)
    {X : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf B))}
    (x : X ⟶ (DerivedCategory.singleFunctor _ (-1)).obj L)
    (d : X ⟶ (DerivedCategory.singleFunctor _ 0).obj E.X₃)
    (hx : x ≫ (DerivedCategory.singleFunctor _ (-1)).map θ ≫
      ((DerivedCategory.singleFunctors _).shiftIso (1 : ℤ) (-1) 0 (by decide)).inv.app E.X₁ =
      -(d ≫ hE.singleδ)) :
    let F := modulePullback B R f
    let P := ringedToposTotalLeftPullback B R f
    let a := ((modulePullbackDirectImageAdjunction B R f).homEquiv _ D.X₁).symm w
    ∀ (b : F.obj E.X₂ ⟶ D.X₂) (e : F.obj E.X₃ ⟶ D.X₃),
    F.map E.f ≫ b = a ≫ D.f → F.map E.g ≫ e = b ≫ D.g →
    ∀ (y : P.obj X ⟶ (DerivedCategory.singleFunctor _ (-1)).obj L'),
      y = P.map x ≫ ringedToposSinglePullbackComparison f (-1) L ≫
        (DerivedCategory.singleFunctor _ (-1)).map c →
      y ≫ (DerivedCategory.singleFunctor _ (-1)).map θ' =
        -((P.map d ≫ ringedToposSinglePullbackComparison f 0 E.X₃ ≫
            (DerivedCategory.singleFunctor _ 0).map e) ≫ hD.singleδ ≫
          ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.app D.X₁) := by
  intro F P a b e hf hg y hy
  refine (traceKernel_projected_boundary f θ θ' c w ha x (d ≫ hE.singleδ) hx y hy).trans ?_
  let : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B R f).choose
  let α := ringedToposPullbackCochainComparison B R f
  obtain ⟨sh, htri, hc⟩ := ringedToposTotalLeftPullback_compatible B R f
  have hP := (derivedPullbackTopHomology_isIso f
    ((DerivedCategory.singleFunctor _ 0).obj E.X₁) 0 (by infer_instance)).choose
  exact congrArg Neg.neg (traceKernel_boundary_of_square F P α hE hD a b e hf hg hP d)

end HodgeAtoms.Stack
