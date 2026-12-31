module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marks_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.etale_differentials
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.def.stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.def.stack_layer.representable_with.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.fixed_stack_conormal_moving_differentials.dm_of_closed_immersion
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open TauCeti.Stack.twoFiberProduct (fst snd)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

/-- Two stacks over `Q` with a common open part have the same cotangent module along sections that
come from one section of the open part. -/
theorem stackSectionCotangentModule_iso_of_common_open {Q P₁ P₂ A : StackInGroupoids.{0}}
    (hQ : IsDeligneMumford Q) (hP₁ : IsDeligneMumford P₁) (hP₂ : IsDeligneMumford P₂)
    (π₁ : P₁.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (π₂ : P₂.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (u₁ : A.toSchPseudofunctor ⟶ P₁.toSchPseudofunctor)
    (u₂ : A.toSchPseudofunctor ⟶ P₂.toSchPseudofunctor)
    (s : Q.toSchPseudofunctor ⟶ A.toSchPseudofunctor)
    (t₁ : Q.toSchPseudofunctor ⟶ P₁.toSchPseudofunctor)
    (t₂ : Q.toSchPseudofunctor ⟶ P₂.toSchPseudofunctor)
    (o₁ : representableOpenImmersion P₁.toSchPseudofunctor A.toSchPseudofunctor u₁)
    (o₂ : representableOpenImmersion P₂.toSchPseudofunctor A.toSchPseudofunctor u₂)
    (i : u₁ ≫ π₁ ≅ u₂ ≫ π₂) (j₁ : s ≫ u₁ ≅ t₁) (j₂ : s ≫ u₂ ≅ t₂) :
    Nonempty (stackSectionCotangentModule hQ hP₂ π₂ t₂ ≅
      stackSectionCotangentModule hQ hP₁ π₁ t₁) := by
  have e₁ := isRepresentableWith_etale_of_representableOpenImmersion o₁
  have e₂ := isRepresentableWith_etale_of_representableOpenImmersion o₂
  have rep : IsRepresentableWith (fun _ _ _ => True) u₁ := by
    obtain ⟨ha, hp, h⟩ := (isRepresentableWith_iff u₁).mp e₁
    refine (isRepresentableWith_iff u₁).mpr ⟨ha, hp, fun T x => ?_⟩
    obtain ⟨R, -⟩ := h T x
    exact ⟨R, trivial⟩
  have hA := HodgeAtoms.isDeligneMumford_of_representable u₁ rep hP₁
  obtain ⟨a⟩ := markedCotangentIsoOfEtale hQ hP₁ hA π₁ (u₁ ≫ π₁) u₁ e₁
    (Bicategory.rightUnitor (u₁ ≫ π₁)).symm s t₁ j₁
  obtain ⟨b⟩ := markedCotangentIsoOfEtale hQ hP₂ hA π₂ (u₁ ≫ π₁) u₂ e₂
    (i.symm ≪≫ (Bicategory.rightUnitor (u₁ ≫ π₁)).symm) s t₂ j₂
  rw [stackSectionCotangentModule_eq, stackSectionCotangentModule_eq,
    HodgeAtoms.dmModulePullback_def, HodgeAtoms.dmModulePullback_def]
  exact ⟨b.symm ≪≫ a⟩

/-- **The cotangent line at a mark away from the node.** Let the stable maps of `g` be glued from
those of `x` and `y` at the marks `i₁` and `i₂`, naturally over `Q`, and let the mark `t ≠ i₁` of `x` be the
mark `j` of `g`. Then the two marks have the same cotangent line on `Q`. -/
theorem stableMapCurve_line_iso {Y : SmoothProjectiveComplexVariety} {n₁ n₂ k : ℕ}
    {β₁ β₂ β : H₂(Y)} {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (x : StackInGroupoids.Hom Q M(Y,n₁,β₁).X) (y : StackInGroupoids.Hom Q M(Y,n₂,β₂).X)
    (g : StackInGroupoids.Hom Q M(Y,k,β).X)
    {hX : IsDeligneMumford M(Y,n₁,β₁).X} {hM : IsDeligneMumford M(Y,k,β).X}
    (p : StableMapMarkedCotangentPresentation Y n₁ β₁ hX)
    (q : StableMapMarkedCotangentPresentation Y k β hM)
    (L : CoGrothendieck.map x ⋙ stableMapCurve Y n₁ β₁ ⟶ CoGrothendieck.map g ⋙ stableMapCurve Y k β)
    (R : CoGrothendieck.map y ⋙ stableMapCurve Y n₂ β₂ ⟶ CoGrothendieck.map g ⋙ stableMapCurve Y k β)
    (hL : ∀ z, L.app z ≫ stableMapCurveBase ((CoGrothendieck.map g).obj z) =
      stableMapCurveBase ((CoGrothendieck.map x).obj z))
    (hR : ∀ z, R.app z ≫ stableMapCurveBase ((CoGrothendieck.map g).obj z) =
      stableMapCurveBase ((CoGrothendieck.map y).obj z))
    (cL : ∀ z, IsClosedImmersion (L.app z)) (cR : ∀ z, IsClosedImmersion (R.app z))
    (i₁ : Fin n₁) (i₂ : Fin n₂)
    (po : ∀ z, IsPushout (stableMapCurveMark i₁ ((CoGrothendieck.map x).obj z)).1
      (stableMapCurveMark i₂ ((CoGrothendieck.map y).obj z)).1 (L.app z) (R.app z))
    (t : Fin n₁) (ht : t ≠ i₁) (j : Fin k)
    (hk : ∀ z, (stableMapCurveMark t ((CoGrothendieck.map x).obj z)).1 ≫ L.app z =
      (stableMapCurveMark j ((CoGrothendieck.map g).obj z)).1) :
    Nonempty (rationalSectionPullbackTarget g hQ hM (stableMapPsiPowerCotangentModule Y k β hM q j) ≅
      rationalSectionPullbackTarget x hQ hX (stableMapPsiPowerCotangentModule Y n₁ β₁ hX p t)) := by
  obtain ⟨t₁, t₂, A, u₁, u₂, s, o₁, o₂, ⟨i⟩, ⟨j₁⟩, ⟨j₂⟩, ⟨d₁⟩, ⟨d₂⟩⟩ :=
    exists_marks_open x y g p q L R hL hR cL cR i₁ i₂ po t ht j hk
  have hP₁ := dmStackFibreProduct_isDeligneMumford x p.π hQ hX p.hU
  have hP₂ := dmStackFibreProduct_isDeligneMumford g q.π hQ hM q.hU
  obtain ⟨a⟩ := section_pullback_cotangent p t hQ hP₁ x (fst.{1, 0} x p.π) (snd.{1, 0} x p.π)
    (isTwoCartesian_snd_fst x p.π) t₁ d₁
  obtain ⟨b⟩ := section_pullback_cotangent q j hQ hP₂ g (fst.{1, 0} g q.π) (snd.{1, 0} g q.π)
    (isTwoCartesian_snd_fst g q.π) t₂ d₂
  obtain ⟨c⟩ := stackSectionCotangentModule_iso_of_common_open hQ hP₁ hP₂ (fst.{1, 0} x p.π)
    (fst.{1, 0} g q.π) u₁ u₂ s t₁ t₂ o₁ o₂ i j₁ j₂
  exact ⟨b ≪≫ (SheafOfModules.restrictScalars.{1} (structureSheafComparison Q).inv).mapIso c ≪≫
    a.symm⟩

end HodgeAtoms
