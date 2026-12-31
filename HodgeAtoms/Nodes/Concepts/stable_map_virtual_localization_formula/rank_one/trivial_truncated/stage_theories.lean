module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_smooth_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_descended_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
public import HodgeAtoms.Nodes.def.chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.stage_square
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.common_pullback
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.trivial_cells
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.base_change
import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.def.chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
import HodgeAtoms.Nodes.Concepts.absolute_mixed_stage_base_smooth
import HodgeAtoms.Nodes.Concepts.absolute_mixed_common_base_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.extract_tangent_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_diagram_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

/-!
# The stage theories of an obstruction theory on a stack with trivial action
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "qt(" k "," r "," F ")" => stackActionQuotientForget Tor(k, r) F
  (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) (Subtype.val F))
local notation "Pt(" k ")" => (⟨schemeStack (Spec (CommRingCat.of k)),
  𝟙 (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor⟩ : StackOver (Spec (CommRingCat.of k)))
local notation "toPt(" k "," X ")" =>
  (StackOver.Hom.mk' (StackOver.toBase X) (fun _ _ => rfl) : StackOver.Hom X Pt(k))

/-- The mixed stage of the absolute base action is flat over the base. -/
theorem absoluteMixedStageBase_toBase_flat {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver (Grp.X Tor(k, r))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a : EdidinGrahamStablePair (K := k) r v d) :
    IsRepresentableWith (HoldsViaSome @Flat)
      (a.mixed (absoluteEdidinGrahamMixedSpaces q).baseAction).toBase := by
  have : Smooth a.pair.quotient.hom :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp
      (pair_quotient_smoothOfRelativeDimension (r := r) a)).1
  have h : (StackOver.twoFibreProductSnd (absoluteEdidinGrahamMixedSpaces q).baseAction
      a.classifying).left.vcomp (schemeStackMap a.pair.quotient.hom) =
        (a.mixed (absoluteEdidinGrahamMixedSpaces q).baseAction).toBase :=
    Over.w (StackOver.twoFibreProductSnd _ a.classifying)
  rw [← h]
  exact IsRepresentableWith.precomp_fiberwiseEquiv _ (absoluteMixedStageSnd_isFiberwiseEquiv q a) _
    (isRepresentableWith_flat_of_smooth
      (schemeStackMap_isRepresentableWith_smooth a.pair.quotient.hom))

/-- For a trivial torus action, an obstruction theory on the stack pulls back to a compatible
family of theories on the mixed stages. -/
theorem exists_trivialStageTheories {k : Type} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tor(k, r)) F F
      (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) F.val) (𝟙 _) desc)
    (E : RelativePerfectObstructionTheory (OnBase F).toBase hF.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack)
    {r₁ r₀ : ℕ} (hE : E.HasRanks r₁ r₀) (v : ℤ) :
    ∃ (A : EdidinGrahamCompatibleObstructionTheories (absoluteEdidinGrahamMixedSpaces qt(k, r, F))
        ((trivialEquivariantDMStack F hF r).comparisons v) 0 r₁ r₀)
      (_ : A.diagram = (absoluteEdidinGrahamMixedSpaces qt(k, r, F)).inducedDiagram v
        (OnBase F).chowDimension)
      (cell : ∀ a, ((trivialActionMixedProjection r F hdesc a).left ≫ (OnBase F).toBase :
        (a.mixed qt(k, r, F)).X.toSchPseudofunctor ⟶
            (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) ≅
        (A.diagram.stage a).left ≫
          (a.mixed (absoluteEdidinGrahamMixedSpaces qt(k, r, F)).baseAction).toBase),
      (∀ a, IsObstructionBaseChangeSquare toPt(k, (OnBase F)) (A.diagram.stage a)
        (trivialActionMixedProjection r F hdesc a)
        toPt(k, (a.mixed (absoluteEdidinGrahamMixedSpaces qt(k, r, F)).baseAction)) (cell a)) ∧
      ∀ a, Nonempty (E.Pullback (A.stage a) (trivialActionMixedProjection r F hdesc a).left
        (a.mixed (absoluteEdidinGrahamMixedSpaces qt(k, r, F)).baseAction).toBase (cell a)) := by
  let D := absoluteEdidinGrahamMixedSpaces qt(k, r, F)
  let δ := D.inducedDiagram v (OnBase F).chowDimension
  let Z := trivialEquivariantDMStack F hF r
  choose cell sq hsqApex hsqFst hsqSnd hsqComm using
    fun a : EdidinGrahamStablePair (K := k) r v (OnBase F).chowDimension =>
      trivialStageSquare F hF hdesc a
  have stageEx : ∀ a : EdidinGrahamStablePair (K := k) r v (OnBase F).chowDimension,
      ∃ (E' : RelativePerfectObstructionTheory (δ.stage a).left ((Z.comparisons v).mixedDM a).1
          (absoluteMixedStageBase_smoothAlgebraicStack a).1)
        (_ : E.Pullback E' (trivialActionMixedProjection r F hdesc a).left
          (a.mixed D.baseAction).toBase (cell a)),
        ∀ s₁ s₀ : ℕ, E.HasRanks s₁ s₀ → E'.HasRanks s₁ s₀ := by
    intro a
    obtain ⟨E', b, -, hr, -⟩ := E.exists_presentedPullback
      (hX' := ((Z.comparisons v).mixedDM a).1)
      (hB' := (absoluteMixedStageBase_smoothAlgebraicStack a).1)
      (trivialActionMixedProjection r F hdesc a).left (a.mixed D.baseAction).toBase
      (cell a) (sq a) (hsqApex a) (hsqFst a) (hsqSnd a) (hsqComm a)
      (absoluteMixedStageBase_toBase_flat _ a)
      (RelativeDmCotangentPresentation.ofSmoothAtlas ((Z.comparisons v).mixedDM a).1
        (absoluteMixedStageBase_smoothAlgebraicStack a).1
        (Classical.choice (absoluteMixedStageBase_smoothAlgebraicStack a).1.nonempty_smoothAtlas))
    exact ⟨E', b, hr⟩
  choose stageA stagePull hstage using stageEx
  have commonEx : ∀ (a b : EdidinGrahamStablePair (K := k) r v (OnBase F).chowDimension),
      ∃ G : RelativePerfectObstructionTheory (δ.common a b).left
          ((Z.comparisons v).comparisonDM a b).1
          (absoluteMixedCommonBase_smoothAlgebraicStack qt(k, r, F) a b).1,
        Nonempty ((stageA a).Pullback G (a.commonFst b qt(k, r, F)).left
          (a.commonFst b D.baseAction).left (δ.fstCell a b)) ∧
        Nonempty ((stageA b).Pullback G (a.commonSnd b qt(k, r, F)).left
          (a.commonSnd b D.baseAction).left (δ.sndCell a b)) ∧
        ∀ s₁ s₀ : ℕ, (stageA a).HasRanks s₁ s₀ → G.HasRanks s₁ s₀ := by
    intro a b
    obtain ⟨θ⟩ := common_trivialProjection_iso r F hdesc a b
    obtain ⟨⟨s₁, a₁, b₁, c₁, d₁⟩, ⟨s₂, a₂, b₂, c₂, d₂⟩⟩ := inducedDiagram_cartesian D a b
    have hβ : (a.commonFst b D.baseAction).left.vcomp (a.mixed D.baseAction).toBase =
        (a.commonSnd b D.baseAction).left.vcomp (b.mixed D.baseAction).toBase :=
      (Over.w (a.commonFst b D.baseAction)).trans
        (Over.w (a.commonSnd b D.baseAction)).symm
    exact exists_commonPullback_of_pullbacks (δ.common a b).left
      ((Z.comparisons v).comparisonDM a b).1
      (absoluteMixedCommonBase_smoothAlgebraicStack qt(k, r, F) a b).1
      E (stageA a) (stageA b) (stagePull a) (stagePull b)
      (a.commonFst b qt(k, r, F)).left (a.commonFst b D.baseAction).left (δ.fstCell a b)
      (a.commonSnd b qt(k, r, F)).left (a.commonSnd b D.baseAction).left (δ.sndCell a b)
      θ (eqToIso hβ) s₁ a₁ b₁ c₁ d₁
      (isRepresentableWith_flat_of_smooth
        (absoluteMixedCommonFst_isRepresentableWith_smooth qt(k, r, F) a b))
      s₂ a₂ b₂ c₂ d₂
      (isRepresentableWith_flat_of_smooth
        (absoluteMixedCommonSnd_isRepresentableWith_smooth qt(k, r, F) a b))
  choose commonA fstPull sndPull hcommon using commonEx
  exact ⟨{ diagram := δ
           stageBase := fun a => absoluteMixedStageBase_smoothAlgebraicStack a
           commonBase := fun a b => absoluteMixedCommonBase_smoothAlgebraicStack qt(k, r, F) a b
           stage := stageA
           common := commonA
           stageRanks := fun a => hstage a _ _ hE
           commonRanks := fun a b => hcommon a b _ _ (hstage a _ _ hE)
           fstPullback := fun a b => Classical.choice (fstPull a b)
           sndPullback := fun a b => Classical.choice (sndPull a b) }, rfl, cell,
    fun a => ⟨sq a, hsqApex a, hsqFst a, hsqSnd a, hsqComm a⟩, fun a => ⟨stagePull a⟩⟩

end HodgeAtoms
