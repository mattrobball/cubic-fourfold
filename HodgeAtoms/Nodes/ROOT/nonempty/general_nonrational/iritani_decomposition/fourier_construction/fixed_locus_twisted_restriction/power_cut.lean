module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_matching
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.regular_diagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_product_proper
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api.smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.divisor_cap_chow
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public noncomputable section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open CategoryTheory.Limits
local notation "S" => Spec (CommRingCat.of ℂ)

variable {C : StackOver S}
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
local notation "Hom" => StackOver.Hom
set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
open scoped Bicategory

/-- The proper ordered matching for a positive number of arms, presented
as one regular diagonal cut with the projections to every component. -/
theorem bigJFixed_power_cut (F₀ : SmoothProjectiveComplexVariety) {m : ℕ}
    (B : Fin (m+1) → StackOver S) (hB : ∀ j, IsSeparatedDMFiniteType (B j))
    (prB : ∀ j, dmFiniteTypeProperStacks.IsProperStack (B j))
    (hC : IsSeparatedDMFiniteType C) (prC : dmFiniteTypeProperStacks.IsProperStack C) :
    let F := F₀.over
    ∀ (a : Fin (m+1) → Hom C (schemeOverStack F)) (b : ∀ j, Hom (B j) (schemeOverStack F)),
    let R := bigJFixedOrderedMatching (C := B (Fin.last m)) (F := baseStackL S)
      (fun j : Fin m => B j.castSucc) (fun _ => toBaseHomL (B (Fin.last m)))
      (fun j => toBaseHomL (B j.castSucc))
    let proj : ∀ j, Hom R.1 (B j) :=
      Fin.lastCases (motive := fun j => Hom R.1 (B j)) R.2.1 R.2.2
    let r := toBaseHomL R.1
    let v := toBaseHomL C
    let P := StackOver.twoFibreProduct r v
    let x := StackOver.twoFibreProductFst r v
    let y := StackOver.twoFibreProductSnd r v
    let M := bigJFixedOrderedMatching B a b
    let Y := schemePower F (m+1)
    letI : AlgebraicGeometry.IsIntegral Y.left := (schemePower_projective_integral F₀ (m+1)).1
    letI : IsProjective Y.hom := (schemePower_projective_integral F₀ (m+1)).2.2.1
    let T := Over.mk (pullback.fst Y.hom Y.hom ≫ Y.hom)
    ∀ hM : IsSeparatedDMFiniteType M.1,
    IsSeparatedDMFiniteType R.1 ∧ dmFiniteTypeProperStacks.IsProperStack R.1 ∧
    dmFiniteTypeProperStacks.IsProperStack P ∧
    IsTwoCartesian x.left y.left R.1.toBase C.toBase ∧
    SmoothAlgebraicStackOfDimension (schemeOverStack Y) (TopologicalSpace.dim Y.left) ∧
    ∃ (hP : IsSeparatedDMFiniteType P) (hY : IsSeparatedDMFiniteType (schemeOverStack Y))
      (hT : IsSeparatedDMFiniteType (schemeOverStack T))
      (i : Hom (schemeOverStack Y) (schemeOverStack T)),
      i.left = schemeStackMap (pullback.diagonal Y.hom) ∧
      IsStackRegularClosedImmersionOfCodimension (TopologicalSpace.dim Y.left) i.left ∧
    ∃ (c : Hom C (schemeOverStack Y)) (β : Hom R.1 (schemeOverStack Y))
      (p : Hom P (schemeOverStack T)),
      (∀ V z k, (pt(c,V).obj z).down.as ≫ WidePullback.π (fun _ : Fin (m+1) => F.hom) k =
        (pt(a k,V).obj z).down.as) ∧
      (∀ V z k, (pt(β,V).obj z).down.as ≫ WidePullback.π (fun _ : Fin (m+1) => F.hom) k =
        (pt(b k,V).obj (pt(proj k,V).obj z)).down.as) ∧
      (∀ V z, (pt(p,V).obj z).down.as ≫ pullback.fst Y.hom Y.hom =
        (pt(β,V).obj (pt(x,V).obj z)).down.as) ∧
      (∀ V z, (pt(p,V).obj z).down.as ≫ pullback.snd Y.hom Y.hom =
        (pt(c,V).obj (pt(y,V).obj z)).down.as) ∧
      let W := StackOver.twoFibreProduct p i
      let π := StackOver.twoFibreProductFst p i
      let hW := twoFibreProduct_dmFiniteType hY hT hP i p
      dmFiniteTypeProperStacks.IsProperStack W ∧
      ∃ L : Hom W M.1, IsProperMorphismDMStacks hW hM L ∧ TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := W.X) (Y := M.1.X) L.left ∧
        (∀ V : LocallyDiscrete Scheme.{0}ᵒᵖ,
          pt(L,V) ⋙ pt(M.2.1,V) = pt(π,V) ⋙ pt(y,V) ∧
          ∀ j, pt(L,V) ⋙ pt(M.2.2 j,V) = pt(π,V) ⋙ pt(x,V) ⋙ pt(proj j,V)) ∧
        Nonempty (@Iso (W.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory (L.left.vcomp M.2.1.left)
          (π.left.vcomp y.left)) ∧
        ∀ k, Nonempty (@Iso (W.X.toSchPseudofunctor ⟶ (B k).X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory (L.left.vcomp (M.2.2 k).left)
          (π.left.vcomp (x.left.vcomp (proj k).left))) := by
  intro F a b R proj r v P x y M Y
  letI : AlgebraicGeometry.IsIntegral Y.left := (schemePower_projective_integral F₀ (m+1)).1
  letI : IsProjective Y.hom := (schemePower_projective_integral F₀ (m+1)).2.2.1
  intro T hM
  let Z : SmoothProjectiveComplexVariety :=
    @SmoothProjectiveComplexVariety.mk Y.left (schemePower_projective_integral F₀ (m+1)).1 Y.hom
      (by
        have := schemePower_smoothOfRelativeDimension F₀.over (TopologicalSpace.dim F₀.over.left) (m+1)
        exact SmoothOfRelativeDimension.smooth ((m+1) * TopologicalSpace.dim F₀.over.left) _)
      (schemePower_projective_integral F₀ (m+1)).2.2.1
  obtain ⟨hR,prR,hP,prP,xy⟩ := bigJFixed_arm_product_proper B hB prB hC prC
  obtain ⟨hY,hT,i,hi,reg⟩ := bigJFixed_regular_diagonal Z
  have smooth (A : SmoothProjectiveComplexVariety) := smoothAlgebraicStackOfDimension_schemeOverStack A.over (TopologicalSpace.dim A.over.left)
  have sm := smooth Z
  obtain ⟨c,β,p,hc,hβ,hx,hy,L,hL,pts,centre,arms⟩ := bigJFixed_power_matching F B a b i hi
  have ht := properDMStack_hom_isProper hP hT prP p
  have prW := matchedStack_isProper (W := Y) hP hT hY p ht i
  have hW := twoFibreProduct_dmFiniteType hY hT hP i p
  exact ⟨hR,prR,prP,xy,sm,hP,hY,hT,i,hi,reg,c,β,p,hc,hβ,hx,hy,prW,
    L,properDMStack_hom_isProper hW hM prW L,hL,pts,centre,arms⟩

end HodgeAtoms
