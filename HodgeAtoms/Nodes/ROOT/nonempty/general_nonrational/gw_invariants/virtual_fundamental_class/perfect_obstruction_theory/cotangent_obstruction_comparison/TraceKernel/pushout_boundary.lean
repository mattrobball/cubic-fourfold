module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.projected_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.flat_quotient_pull
import StacksFrontier.AlgebraicGeometry.LocalCohomology.Support.ShortExactPushout
public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

/-- Pull back an extension with flat quotient, push out its kernel along
the adjoint coefficient map and compute the resulting signed boundary. -/
theorem traceKernel_pushout_boundary
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {B R : Sheaf J CommRingCat.{u+1}}
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R))]
    (f : RingedToposMorphism B R)
    {E : ShortComplex (SheafOfModules.{u+1} (ringCatSheaf B))}
    (hE : E.ShortExact) (hQ : _root_.Flat.{u+1} B E.X₃)
    {M : SheafOfModules.{u+1} (ringCatSheaf R)}
    {L : SheafOfModules.{u+1} (ringCatSheaf B)}
    {L' : SheafOfModules.{u+1} (ringCatSheaf R)}
    (θ : L ⟶ E.X₁) (θ' : L' ⟶ M) (c : (modulePullback B R f).obj L ⟶ L')
    (w : E.X₁ ⟶ (moduleDirectImage f).obj M)
    (ha : (modulePullbackDirectImageAdjunction B R f).homEquiv _ _ (c ≫ θ') = θ ≫ w)
    {X : DerivedCategory (SheafOfModules.{u+1} (ringCatSheaf B))}
    (x : X ⟶ (DerivedCategory.singleFunctor _ (-1)).obj L)
    (d : X ⟶ (DerivedCategory.singleFunctor _ 0).obj E.X₃)
    (hx : x ≫ (DerivedCategory.singleFunctor _ (-1)).map θ ≫
      ((DerivedCategory.singleFunctors _).shiftIso (1 : ℤ) (-1) 0 (by decide)).inv.app E.X₁ =
      -(d ≫ hE.singleδ)) :
    let F := modulePullback B R f
    let P := ringedToposTotalLeftPullback B R f
    let a := ((modulePullbackDirectImageAdjunction B R f).homEquiv _ M).symm w
    ∀ {V : SheafOfModules.{u+1} (ringCatSheaf R)} (e : F.obj E.X₃ ≅ V),
    ∃ (U : SheafOfModules.{u+1} (ringCatSheaf R)) (b : F.obj E.X₂ ⟶ U)
      (i : M ⟶ U) (p : U ⟶ V) (h₀ : i ≫ p = 0)
      (hD : (ShortComplex.mk i p h₀).ShortExact),
      IsPushout (F.map E.f) a b i ∧ b ≫ p = F.map E.g ≫ e.hom ∧
      ∀ (y : P.obj X ⟶ (DerivedCategory.singleFunctor _ (-1)).obj L'),
      y = P.map x ≫ ringedToposSinglePullbackComparison f (-1) L ≫
        (DerivedCategory.singleFunctor _ (-1)).map c →
      y ≫ (DerivedCategory.singleFunctor _ (-1)).map θ' =
        -((P.map d ≫ ringedToposSinglePullbackComparison f 0 E.X₃ ≫
            (DerivedCategory.singleFunctor _ 0).map e.hom) ≫ hD.singleδ ≫
          ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by decide)).hom.app M) := by
  intro F P a V e
  let _ : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B R f).choose
  have h : (E.map F).ShortExact := traceKernel_flat_quotient_pull f hE hQ
  obtain ⟨U, b, i, q, hi, hp, hb, hs⟩ :=
    Stacks.CategoryTheory.exists_shortExact_pushout (E.map F).zero h a
  have hw : i ≫ q ≫ e.hom = 0 := by rw [← Category.assoc, hi, Limits.zero_comp]
  have hd : (ShortComplex.mk i (q ≫ e.hom) hw).ShortExact := by
    refine ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk i q hi)
      (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e ?_ ?_) hs
    · simp
    · simp
  have hg : b ≫ q ≫ e.hom = F.map E.g ≫ e.hom := by rw [← Category.assoc, hb]; rfl
  refine ⟨U, b, i, q ≫ e.hom, hw, hd, hp, hg, ?_⟩
  exact traceKernel_projected_extension f hE hd θ θ' c w ha x d hx b e.hom hp.w hg.symm

end HodgeAtoms.Stack
