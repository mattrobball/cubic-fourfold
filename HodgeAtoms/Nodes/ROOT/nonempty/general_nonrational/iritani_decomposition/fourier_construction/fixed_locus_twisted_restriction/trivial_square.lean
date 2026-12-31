module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.finite_descent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "SpecC" => Spec (CommRingCat.of ℂ)
variable {r : ℕ}
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- A map of trivial actions compatible with the projections of quotient stacks
induces a Cartesian square over the underlying stacks on each mixed stage. -/
theorem bigJFixed_trivial_square
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (Base(F)))
    (G : FppfSliceStack SpecC) (hg : IsSeparatedDMFiniteType (Base(G)))
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) G G
      (trivialCoherentAction (yonedaGrp.obj T) G.val) (𝟙 _) d)
    {dF : _} (hdF : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) dF) :
    let X := trivialEquivariantDMStack G hg r
    let Z := trivialEquivariantDMStack F hF r
    let q := (trivialActionQuotientProjection T G d hd).left
    let π := (trivialActionQuotientProjection T F dF hdF).left
    ∀ (f : X.action.action ⟶ Z.action.action) (g : StackOver.Hom (Base(G)) (Base(F))),
    @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp g.left)
      ((equivariantQuotientMap X Z f).vcomp π) →
    ∀ {n v : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r n v),
    IsTwoCartesian (trivialActionMixedProjection r G hd a).left
      (stackActionMixedQuotientMapAlong T X.stack X.action a.classifying Z.stack Z.action f).left
      g.left (trivialActionMixedProjection r F hdF a).left := by
  intro X Z q π f g e n v a
  let m := stackActionMixedQuotientMapAlong T X.stack X.action a.classifying Z.stack Z.action f
  let u := (a.toQuotient (stackActionQuotientForget T X.stack X.action)).left
  let w := (a.toQuotient (stackActionQuotientForget T Z.stack Z.action)).left
  let j := equivariantQuotientMap X Z f
  have hc := (nonempty_iso_of_isTwoCartesian (mixedQuotientMap_isTwoCartesian X Z f a)).some
  have comm : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (m.left.vcomp (trivialActionMixedProjection r F hdF a).left)
      ((trivialActionMixedProjection r G hd a).left.vcomp g.left) := by
    rw [trivialActionMixedProjection_left, trivialActionMixedProjection_left]
    have glue {A B C D E L : SchPseudofunctor.{0}}
        (m : A ⟶ B) (w : B ⟶ D) (π : D ⟶ L) (u : A ⟶ C)
        (j : C ⟶ D) (q : C ⟶ E) (g : E ⟶ L)
        (b : u ≫ j ≅ m ≫ w) (a : q ≫ g ≅ j ≫ π) :
        Nonempty (m ≫ (w ≫ π) ≅ (u ≫ q) ≫ g) :=
      ⟨(α_ m w π).symm ≪≫ Bicategory.whiskerRightIso b.symm π ≪≫
        (α_ u j π) ≪≫ Bicategory.whiskerLeftIso u a.symm ≪≫ (α_ u q g).symm⟩
    exact (glue m.left w π u j q g.left hc e).some
  obtain ⟨θ, hθ⟩ := stackActionMixedQuotientMapAlong_snd T X.stack X.action a.classifying Z.stack Z.action f
  let := hθ
  apply isTwoCartesian_swap
  refine isTwoCartesian_paste_cancel_scheme SpecC ?_ (Over.w g).symm
    (isTwoCartesian_swap (trivialActionMixedStageProjection r F hF hdF a).1)
    (isTwoCartesian_swap (trivialActionMixedStageProjection r G hg hd a).1) comm
  symm
  apply hom_schemeStack_eq_of_iso (S := a.pair.quotient.left)
  exact Pseudofunctor.StrongTrans.isoMk (fun s => asIso (θ.app s)) (fun f => θ.naturality f)
end HodgeAtoms
