module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.defs
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.rank_pred
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.space_rep_open
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.scheme_point_object
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.representable_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.is_representable_with_postcomp_of_equivalence_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.rank_bound

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

/-- The rank predicate on F.stack (the theorem's rankPred). -/
private def rankLocusPred {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) :
    ∀ (U : Over B), ObjectProperty (F.stack.val.obj ⟨op U⟩) :=
  equivariantRankLocus_rankPred F N s

/-- N pulled back to F along the atlas map F ⟶ [F/G] (the theorem's NF). -/
private def rankLocusNF {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) :
    StackFiniteLocallyFreeModule (StackOver.ofSlice F.stack.val F.stack.property.1 F.stack.property.2).X :=
  stackFiniteLocallyFree_pullback (stackActionQuotientAtlasMap G.val F.stack F.action).left N

/-- The full subpseudofunctor of F.action.action cut out by the rank predicate (the theorem's L_act). -/
private def rankLocusAct {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) :
    LocallyDiscrete (Grothendieck (deloopedPresheaf (yonedaGrp.obj G.val))) ⥤ᵖ Cat.{u, u + 1} :=
  (equivariantRankLocus_actObjectProperty F N s).fullsubcategory

/-- The equivariant inclusion L_act ⟶ F.action.action (the theorem's incl). -/
private def rankLocusActIncl {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) :
    rankLocusAct F N s ⟶ F.action.action :=
  (equivariantRankLocus_actObjectProperty F N s).ι

/-- The underlying slice pseudofunctor of the rank locus (the theorem's L_val). -/
private def rankLocusVal {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) :
    LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor.comp (rankLocusAct F N s)

/-- The rank locus as an fppf slice stack (the theorem's L_stack). -/
private def rankLocusStack {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) : FppfSliceStack B :=
  ⟨rankLocusVal F N s, equivariantRankLocus_exists_hLGrp F N s,
    equivariantRankLocus_exists_hLStack F N s⟩

/-- The coherent G-action on the rank locus (the theorem's L_action). -/
private def rankLocusAction {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) :
    CoherentGroupPresheafAction (yonedaGrp.obj G.val) (rankLocusStack F N s).val :=
  ⟨rankLocusAct F N s, rfl⟩

/-- The rank locus as a stack over B (the theorem's L_over). -/
private def rankLocusOver {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) : StackOver B :=
  StackOver.ofSlice (rankLocusStack F N s).val (rankLocusStack F N s).property.1
    (rankLocusStack F N s).property.2

/-- The underlying map of stacks over B induced by the equivariant inclusion (the theorem's incl'). -/
private def rankLocusOverIncl (G : {G : Grp (Over B) // IsSplitTorusOver G})
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) :
    StackOver.Hom (rankLocusOver F N s) F.toStackOver :=
  coherentActionUnderlyingMap G.val (rankLocusStack F N s) (rankLocusAction F N s) F.stack F.action
    (rankLocusActIncl F N s)


private lemma cast_strongTrans_app_full {C : Type*} [Category C]
    {F₁ F₂ H₁ H₂ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (hF : F₁ = F₂) (hH : H₁ = H₂) (β : F₁ ⟶ H₁)
    (hβ : ∀ U : Cᵒᵖ, (β.app ⟨U⟩).toFunctor.Full) (U : Cᵒᵖ) :
    ((hF ▸ hH ▸ β : F₂ ⟶ H₂).app ⟨U⟩).toFunctor.Full := by
  subst hF; subst hH; exact hβ U

private lemma cast_strongTrans_app_faithful {C : Type*} [Category C]
    {F₁ F₂ H₁ H₂ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (hF : F₁ = F₂) (hH : H₁ = H₂) (β : F₁ ⟶ H₁)
    (hβ : ∀ U : Cᵒᵖ, (β.app ⟨U⟩).toFunctor.Faithful) (U : Cᵒᵖ) :
    ((hF ▸ hH ▸ β : F₂ ⟶ H₂).app ⟨U⟩).toFunctor.Faithful := by
  subst hF; subst hH; exact hβ U

private lemma equivariantRankLocus_exists_full
    {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    {F : EquivariantDMStack B G}
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) :
    ∀ U : Scheme.{u}ᵒᵖ, (((rankLocusOverIncl G F N s).left.app ⟨U⟩).toFunctor).Full := by
  let J := (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor
  let α : (rankLocusStack F N s).val ⟶ F.stack.val :=
    (rankLocusAction F N s).restrict ▸ F.action.restrict ▸ J.whiskerLeft (rankLocusActIncl F N s)
  obtain ⟨e, _⟩ := coherentActionUnderlyingMap_comparison_exists G.val
    (rankLocusStack F N s) (rankLocusAction F N s) F.stack F.action
    (rankLocusActIncl F N s)
  have hαFull : ∀ U : (Over B)ᵒᵖ, (α.app ⟨U⟩).toFunctor.Full :=
    cast_strongTrans_app_full (rankLocusAction F N s).restrict F.action.restrict
      (J.whiskerLeft (rankLocusActIncl F N s)) (fun _ => ObjectProperty.full_ι _)
  exact fun U => ofSlice_map_full _ _ _ _ α hαFull (rankLocusOverIncl G F N s) e U

private lemma equivariantRankLocus_exists_faithful
    {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    {F : EquivariantDMStack B G}
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) :
    ∀ U : Scheme.{u}ᵒᵖ, (((rankLocusOverIncl G F N s).left.app ⟨U⟩).toFunctor).Faithful := by
  let J := (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor
  let α : (rankLocusStack F N s).val ⟶ F.stack.val :=
    (rankLocusAction F N s).restrict ▸ F.action.restrict ▸ J.whiskerLeft (rankLocusActIncl F N s)
  obtain ⟨e, _⟩ := coherentActionUnderlyingMap_comparison_exists G.val
    (rankLocusStack F N s) (rankLocusAction F N s) F.stack F.action
    (rankLocusActIncl F N s)
  have hαFaith : ∀ U : (Over B)ᵒᵖ, (α.app ⟨U⟩).toFunctor.Faithful :=
    cast_strongTrans_app_faithful (rankLocusAction F N s).restrict F.action.restrict
      (J.whiskerLeft (rankLocusActIncl F N s)) (fun _ => ObjectProperty.faithful_ι _)
  exact fun U => ofSlice_map_faithful _ _ _ _ α hαFaith (rankLocusOverIncl G F N s) e U

private lemma cast_strongTrans_app_obj {C : Type*} [Category C]
    {F₁ F₂ H₁ H₂ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    (hF : F₁ = F₂) (hH : H₁ = H₂) (β : F₁ ⟶ H₁) (U : Cᵒᵖ) (v : F₂.obj ⟨U⟩) :
    ((hF ▸ hH ▸ β : F₂ ⟶ H₂).app ⟨U⟩).toFunctor.obj v =
      (eqToHom (congrArg (fun (K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat) => K.obj ⟨U⟩) hH)).toFunctor.obj
        ((β.app ⟨U⟩).toFunctor.obj
          ((eqToHom (congrArg (fun (K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat) => K.obj ⟨U⟩) hF.symm)).toFunctor.obj v)) := by
  subst hF; subst hH; rfl

private lemma rankLocus_alpha_mem
    {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    (U : Over B) (v : (rankLocusStack F N s).val.obj ⟨op U⟩) :
    let J := (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor
    let α : (rankLocusStack F N s).val ⟶ F.stack.val :=
      (rankLocusAction F N s).restrict ▸ F.action.restrict ▸ J.whiskerLeft (rankLocusActIncl F N s)
    equivariantRankLocus_rankPred F N s U ((α.app ⟨op U⟩).toFunctor.obj v) := by
  intro J α
  rw [cast_strongTrans_app_obj (rankLocusAction F N s).restrict F.action.restrict
    (J.whiskerLeft (rankLocusActIncl F N s)) (op U) v]
  exact (equivariantRankLocus_actObjectProperty_prop_singleObj_iff F N s U v.obj).mp v.property

private lemma rankLocus_alpha_lift
    {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    (U : Over B) (x : F.stack.val.obj ⟨op U⟩)
    (hx : equivariantRankLocus_rankPred F N s U x) :
    let J := (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor
    let α : (rankLocusStack F N s).val ⟶ F.stack.val :=
      (rankLocusAction F N s).restrict ▸ F.action.restrict ▸ J.whiskerLeft (rankLocusActIncl F N s)
    ∃ v : (rankLocusStack F N s).val.obj ⟨op U⟩, (α.app ⟨op U⟩).toFunctor.obj v = x := by
  intro J α
  let eqU : F.action.action.obj ⟨(yonedaGrp.obj G.val).singleObjSection.toFunctor.obj (op U)⟩ =
      F.stack.val.obj ⟨op U⟩ :=
    congrArg (fun (K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op U⟩)
      F.action.restrict
  have hcancel : ∀ z : F.stack.val.obj ⟨op U⟩,
      (eqToHom eqU).toFunctor.obj ((eqToHom eqU.symm).toFunctor.obj z) = z := by
    intro z
    have h1 : eqToHom eqU.symm ≫ eqToHom eqU = 𝟙 (F.stack.val.obj ⟨op U⟩) := by simp
    exact congrArg (fun (M : F.stack.val.obj ⟨op U⟩ ⟶ F.stack.val.obj ⟨op U⟩) => M.toFunctor.obj z) h1
  let v : (rankLocusStack F N s).val.obj ⟨op U⟩ :=
    ⟨(eqToHom eqU.symm).toFunctor.obj x, by
      exact (equivariantRankLocus_actObjectProperty_prop_singleObj_iff F N s U
        ((eqToHom eqU.symm).toFunctor.obj x)).mpr (by
          convert hx using 1
          exact hcancel x)⟩
  refine ⟨v, ?_⟩
  rw [cast_strongTrans_app_obj (rankLocusAction F N s).restrict F.action.restrict
    (J.whiskerLeft (rankLocusActIncl F N s)) (op U) v]
  exact hcancel x


open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
private lemma equivariantRankLocus_exists_mem_iff
    {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    {F : EquivariantDMStack B G}
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) :
    ∀ y : Pseudofunctor.CoGrothendieck F.toStackOver.X.toSchPseudofunctor,
      (∃ z : (rankLocusOver F N s).X.toSchPseudofunctor.obj ⟨op y.base⟩,
        Nonempty (((rankLocusOverIncl G F N s).left.app ⟨op y.base⟩).toFunctor.obj z ≅ y.fiber)) ↔
      ∀ t : y.base, ((stackFiniteLocallyFree_pullback
        (stackActionQuotientAtlasMap G.val F.stack F.action).left N).pullback y).rank t = s := by
  rintro ⟨T, yf⟩
  let J := (yonedaGrp.obj G.val).singleObjSection.toFunctor.toPseudofunctor
  let α : (rankLocusStack F N s).val ⟶ F.stack.val :=
    (rankLocusAction F N s).restrict ▸ F.action.restrict ▸ J.whiskerLeft (rankLocusActIncl F N s)
  obtain ⟨e, he⟩ := coherentActionUnderlyingMap_comparison_exists G.val
    (rankLocusStack F N s) (rankLocusAction F N s) F.stack F.action
    (rankLocusActIncl F N s)
  let x : F.stack.val.obj ⟨op (Over.mk (SliceExtension.g yf))⟩ :=
    (SliceExtension.base_eq yf).symm ▸ yf.1.fiber
  have hyf : SliceExtension.mk (SliceExtension.g yf) x = yf := SliceExtension.mk_eta yf
  constructor
  · rintro ⟨z, ⟨hz⟩⟩
    let ιF := Pseudofunctor.CoGrothendieck.ι F.toStackOver.X.toSchPseudofunctor T
    let iso1 : (Pseudofunctor.CoGrothendieck.map (rankLocusOverIncl G F N s).left).obj ⟨T, z⟩ ≅ ⟨T, yf⟩ :=
      ιF.mapIso hz
    let isoTot : (Pseudofunctor.CoGrothendieck.map α).obj
        ((sliceExtensionTotalComparison (rankLocusStack F N s).val).obj ⟨T, z⟩) ≅
        (sliceExtensionTotalComparison F.stack.val).obj ⟨T, yf⟩ :=
      (e.app ⟨T, z⟩).symm ≪≫ (sliceExtensionTotalComparison F.stack.val).mapIso iso1
    let w := (sliceExtensionTotalComparison (rankLocusStack F N s).val).obj ⟨T, z⟩
    have hw : equivariantRankLocus_rankPred F N s w.base ((α.app ⟨op w.base⟩).toFunctor.obj w.fiber) :=
      rankLocus_alpha_mem F N s w.base w.fiber
    let φ : yf.1 ⟶ ⟨w.base, (α.app ⟨op w.base⟩).toFunctor.obj w.fiber⟩ := isoTot.inv
    have hpull : equivariantRankLocus_rankPred F N s yf.1.base
        ((F.stack.val.map ⟨φ.base.op⟩).toFunctor.obj ((α.app ⟨op w.base⟩).toFunctor.obj w.fiber)) :=
      (equivariantRankLocus_rankPred_iff F N s _ _).mpr
        (equivariantRankLocus_rankPred_pull F N s φ.base _
          ((equivariantRankLocus_rankPred_iff F N s _ _).mp hw))
    have : IsGroupoid (F.stack.val.obj ⟨op yf.1.base⟩) := F.stack.property.1 (op yf.1.base)
    have : IsIso φ.fiber := IsGroupoid.all_isIso φ.fiber
    have hy1 : equivariantRankLocus_rankPred F N s yf.1.base yf.1.fiber :=
      (equivariantRankLocus_rankPred_iff F N s _ _).mpr
        ((equivariantRankLocus_rankPred_iso F N s (asIso φ.fiber)).mpr
          ((equivariantRankLocus_rankPred_iff F N s _ _).mp hpull))
    have hx : equivariantRankLocus_rankPred F N s (Over.mk (SliceExtension.g yf)) x := by
      have hgen : ∀ (V₁ V₂ : Over B) (hV : V₁ = V₂) (v : F.stack.val.obj ⟨op V₁⟩),
          equivariantRankLocus_rankPred F N s V₁ v →
          equivariantRankLocus_rankPred F N s V₂ (hV.symm ▸ v) := by
        intro V₁ V₂ hV v hv; subst hV; exact hv
      exact hgen yf.1.base (Over.mk (SliceExtension.g yf)) (SliceExtension.base_eq yf) yf.1.fiber hy1
    intro t
    have hxt := (equivariantRankLocus_rankPred_iff F N s _ _).mp hx t
    change ((stackFiniteLocallyFree_pullback
      (stackActionQuotientAtlasMap G.val F.stack F.action).left N).pullback
      ⟨T, SliceExtension.mk (SliceExtension.g yf) x⟩).rank t = s at hxt
    rwa [hyf] at hxt
  · intro hy
    have hx : equivariantRankLocus_rankPred F N s (Over.mk (SliceExtension.g yf)) x :=
      (equivariantRankLocus_rankPred_iff F N s _ _).mpr fun t => by
        have hyt := hy t
        change ((stackFiniteLocallyFree_pullback
          (stackActionQuotientAtlasMap G.val F.stack F.action).left N).pullback
          ⟨T, SliceExtension.mk (SliceExtension.g yf) x⟩).rank t = s
        rwa [hyf]
    obtain ⟨v, hv⟩ := rankLocus_alpha_lift F N s (Over.mk (SliceExtension.g yf)) x hx
    let z : (rankLocusOver F N s).X.toSchPseudofunctor.obj ⟨op T⟩ :=
      SliceExtension.mk (SliceExtension.g yf) v
    refine ⟨z, ?_⟩
    have hObjEq : (Pseudofunctor.CoGrothendieck.map α).obj
        ((sliceExtensionTotalComparison (rankLocusStack F N s).val).obj ⟨T, z⟩) =
        (sliceExtensionTotalComparison F.stack.val).obj
          ⟨T, SliceExtension.mk (SliceExtension.g yf) x⟩ := by
      change (⟨Over.mk (SliceExtension.g yf),
        (α.app ⟨op (Over.mk (SliceExtension.g yf))⟩).toFunctor.obj v⟩ :
        Pseudofunctor.CoGrothendieck F.stack.val) = ⟨Over.mk (SliceExtension.g yf), x⟩
      rw [hv]
    obtain ⟨hIso⟩ := ofSlice_iso_fiber_of_total_eq _ _ _ _ α (rankLocusOverIncl G F N s)
      e he z (SliceExtension.g yf) x hObjEq
    exact ⟨hIso ≪≫ eqToIso hyf⟩


private lemma rankLocusNF_rank_schemePointObject_comp
    {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    {F : EquivariantDMStack B G}
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X)
    {T V : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) F.toStackOver.X)
    (g : V ⟶ T) (v : V) :
    ((rankLocusNF F N).pullback ⟨V, (t.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩⟩).rank v =
      ((rankLocusNF F N).pullback (schemePointObject t)).rank (g v) := by
  let k : (⟨V, ⟨⟨g⟩⟩⟩ : (schemeStack T).toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T, ⟨⟨𝟙 T⟩⟩⟩ :=
    ⟨g, eqToHom (by
      change (⟨⟨g⟩⟩ : ULift.{u + 1} (Discrete (V ⟶ T))) = ⟨⟨g ≫ 𝟙 T⟩⟩
      simp)⟩
  let φ : (⟨V, (t.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩⟩ :
      F.toStackOver.X.toSchPseudofunctor.CoGrothendieck) ⟶ schemePointObject t :=
    (Pseudofunctor.CoGrothendieck.map t).map k
  exact stackFiniteLocallyFree_rank_hom (rankLocusNF F N) φ v

private lemma equivariantRankLocus_exists_hClopenRep
    {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    {F : EquivariantDMStack B G}
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) :
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) F.toStackOver.X),
      let E := (rankLocusNF F N).pullback (schemePointObject t)
      let W : T.Opens := ⟨(E.rankLocus s).carrier, (E.rankLocus s).isOpen⟩
      AlgebraicGeometry.IsOpenImmersion W.ι ∧ AlgebraicGeometry.IsClosedImmersion W.ι ∧
        IsRepresentableWith (fun {Z} {T'} q => ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z),
          IsOpenImmersion (yoneda.preimage (e.hom ≫ q)) ∧
          AlgebraicGeometry.IsClosedImmersion (yoneda.preimage (e.hom ≫ q)))
          (rankLocusOverIncl G F N s).left := by
  intro T t
  let E := (rankLocusNF F N).pullback (schemePointObject t)
  let W : T.Opens := ⟨(E.rankLocus s).carrier, (E.rankLocus s).isOpen⟩
  refine ⟨inferInstance,
    AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion W.ι
      (by rw [Scheme.Opens.range_ι]; exact (E.rankLocus s).isClosed),
    ⟨(rankLocusOver F N s).X.isGroupoid, F.toStackOver.X.isGroupoid, fun T' t' => ?_⟩⟩
  let E' := (rankLocusNF F N).pullback (schemePointObject t')
  let W' : T'.Opens := ⟨(E'.rankLocus s).carrier, (E'.rankLocus s).isOpen⟩
  have hMem : ∀ (V : Scheme.{u}) (g : V ⟶ T'),
      (∃ z : (rankLocusOver F N s).X.toSchPseudofunctor.obj ⟨op V⟩,
        Nonempty (((rankLocusOverIncl G F N s).left.app ⟨op V⟩).toFunctor.obj z ≅
          (t'.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩)) ↔
      ∀ v : V, g v ∈ W'.carrier := by
    intro V g
    rw [equivariantRankLocus_exists_mem_iff (F := F) (N := N) (s := s)
      ⟨V, (t'.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩⟩]
    constructor
    · intro h v
      have hv : ((rankLocusNF F N).pullback
          ⟨V, (t'.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩⟩).rank v = s := h v
      rw [rankLocusNF_rank_schemePointObject_comp N t' g v] at hv
      exact (FiniteLocallyFreeSheaf.mem_rankLocus (E := E') (n := s) (x := g v)).mpr hv
    · intro h v
      change ((rankLocusNF F N).pullback
        ⟨V, (t'.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩⟩).rank v = s
      rw [rankLocusNF_rank_schemePointObject_comp N t' g v]
      exact (FiniteLocallyFreeSheaf.mem_rankLocus (E := E') (n := s) (x := g v)).mp (h v)
  obtain ⟨R, e, he⟩ := spaceRep_open_of_fullyFaithful (rankLocusOverIncl G F N s).left
    (equivariantRankLocus_exists_full (G := G) (F := F) (N := N) (s := s))
    (equivariantRankLocus_exists_faithful (G := G) (F := F) (N := N) (s := s))
    T' t' W' hMem
  have hEq : yoneda.preimage (e.hom ≫ R.toBase) = W'.ι := by
    apply yoneda.map_injective
    rw [Functor.map_preimage, he]
  refine ⟨R, W'.toScheme, e, ?_, ?_⟩
  · rw [hEq]; infer_instance
  · rw [hEq]
    exact AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion W'.ι
      (by rw [Scheme.Opens.range_ι]; exact (E'.rankLocus s).isClosed)

private lemma equivariantRankLocus_exists_hIsOpen
    {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    {F : EquivariantDMStack B G}
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    (hClopenRep : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) F.toStackOver.X),
      let E := (rankLocusNF F N).pullback (schemePointObject t)
      let W : T.Opens := ⟨(E.rankLocus s).carrier, (E.rankLocus s).isOpen⟩
      AlgebraicGeometry.IsOpenImmersion W.ι ∧ AlgebraicGeometry.IsClosedImmersion W.ι ∧
        IsRepresentableWith (fun {Z} {T'} q => ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z),
          IsOpenImmersion (yoneda.preimage (e.hom ≫ q)) ∧
          AlgebraicGeometry.IsClosedImmersion (yoneda.preimage (e.hom ≫ q)))
          (rankLocusOverIncl G F N s).left) :
    representableOpenImmersion F.toStackOver.X.toSchPseudofunctor
      (rankLocusOver F N s).X.toSchPseudofunctor (rankLocusOverIncl G F N s).left := by
  refine (representableOpenImmersion_iff (f := (rankLocusOverIncl G F N s).left)).mpr ?_
  refine ⟨(rankLocusOver F N s).X.isGroupoid, F.toStackOver.X.isGroupoid, fun T t => ?_⟩
  obtain ⟨_, _, _, _, hRep⟩ := hClopenRep T t
  obtain ⟨R, U, e, hO, _⟩ := hRep T t
  exact ⟨R, U, e.symm, by simpa using hO⟩

private lemma equivariantRankLocus_exists_hIsClosed
    {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    {F : EquivariantDMStack B G}
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    (hClopenRep : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) F.toStackOver.X),
      let E := (rankLocusNF F N).pullback (schemePointObject t)
      let W : T.Opens := ⟨(E.rankLocus s).carrier, (E.rankLocus s).isOpen⟩
      AlgebraicGeometry.IsOpenImmersion W.ι ∧ AlgebraicGeometry.IsClosedImmersion W.ι ∧
        IsRepresentableWith (fun {Z} {T'} q => ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z),
          IsOpenImmersion (yoneda.preimage (e.hom ≫ q)) ∧
          AlgebraicGeometry.IsClosedImmersion (yoneda.preimage (e.hom ≫ q)))
          (rankLocusOverIncl G F N s).left) :
    IsClosedImmersion (rankLocusOverIncl G F N s).left := by
  refine ⟨(rankLocusOver F N s).X.isGroupoid, F.toStackOver.X.isGroupoid, fun T t => ?_⟩
  obtain ⟨_, _, _, _, hRep⟩ := hClopenRep T t
  obtain ⟨R, U, e, _, hC⟩ := hRep T t
  have hrel : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (e.hom ≫ R.toBase) := by
    have hmap := MorphismProperty.relative_map (P := @AlgebraicGeometry.IsClosedImmersion)
      (F := yoneda) hC
    simpa [yoneda.map_preimage] using hmap
  have : (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion).RespectsIso :=
    MorphismProperty.relative_respectsIso @AlgebraicGeometry.IsClosedImmersion
  exact ⟨R, (MorphismProperty.cancel_left_of_respectsIso
    (P := MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion) e.hom R.toBase).mp hrel⟩

private lemma equivariantRankLocus_exists_hIsFinite
    {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    {F : EquivariantDMStack B G}
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    (hClopenRep : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) F.toStackOver.X),
      let E := (rankLocusNF F N).pullback (schemePointObject t)
      let W : T.Opens := ⟨(E.rankLocus s).carrier, (E.rankLocus s).isOpen⟩
      AlgebraicGeometry.IsOpenImmersion W.ι ∧ AlgebraicGeometry.IsClosedImmersion W.ι ∧
        IsRepresentableWith (fun {Z} {T'} q => ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z),
          IsOpenImmersion (yoneda.preimage (e.hom ≫ q)) ∧
          AlgebraicGeometry.IsClosedImmersion (yoneda.preimage (e.hom ≫ q)))
          (rankLocusOverIncl G F N s).left) :
    IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      (rankLocusOverIncl G F N s).left := by
  refine ⟨(rankLocusOver F N s).X.isGroupoid, F.toStackOver.X.isGroupoid, fun T t => ?_⟩
  obtain ⟨_, _, _, _, hRep⟩ := hClopenRep T t
  obtain ⟨R, U, e, _, hC⟩ := hRep T t
  have : AlgebraicGeometry.IsClosedImmersion (yoneda.preimage (e.hom ≫ R.toBase)) := hC
  exact ⟨R, U, e, inferInstance⟩

private lemma isSeparatedStack_of_fiberwiseEquiv
    {B : Scheme.{u}} {L Z' : StackOver B}
    (φ : L.X.toSchPseudofunctor ⟶ Z'.X.toSchPseudofunctor)
    (hφFull : ∀ U : LocallyDiscrete Scheme.{u}ᵒᵖ, (φ.app U).toFunctor.Full)
    (hφFaith : ∀ U : LocallyDiscrete Scheme.{u}ᵒᵖ, (φ.app U).toFunctor.Faithful)
    (hstr_φ : ∀ (T : Scheme.{u}) (w : L.X.toSchPseudofunctor.obj ⟨op T⟩),
      Z'.str ((φ.app ⟨op T⟩).toFunctor.obj w) = L.str w)
    (hAlgL : IsAlgebraicStack L.X)
    (hSepZ' : dmFiniteTypeProperStacks.IsSeparatedStack Z') :
    dmFiniteTypeProperStacks.IsSeparatedStack L := by
  refine ⟨hAlgL, fun T₀ a b hstr R => ?_⟩
  let a' : (schemeStack T₀).toSchPseudofunctor ⟶ Z'.X.toSchPseudofunctor := a ≫ φ
  let b' : (schemeStack T₀).toSchPseudofunctor ⟶ Z'.X.toSchPseudofunctor := b ≫ φ
  have hstr' : Z'.str ((a'.app (.mk (op T₀))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T₀ ⟶ T₀)) from ⟨⟨𝟙 T₀⟩⟩)) =
      Z'.str ((b'.app (.mk (op T₀))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T₀ ⟶ T₀)) from ⟨⟨𝟙 T₀⟩⟩)) :=
    (hstr_φ T₀ _).trans (hstr.trans (hstr_φ T₀ _).symm)
  let mapPb (c : Scheme.{u}ᵒᵖ) :
      Limits.CategoricalPullback (a.app ⟨c⟩).toFunctor (b.app ⟨c⟩).toFunctor ⥤
        Limits.CategoricalPullback (a'.app ⟨c⟩).toFunctor (b'.app ⟨c⟩).toFunctor :=
    { obj := fun d => ⟨d.fst, d.snd, (φ.app ⟨c⟩).toFunctor.mapIso d.iso⟩
      map := fun k => ⟨k.fst, k.snd, by
        change (φ.app ⟨c⟩).toFunctor.map ((a.app ⟨c⟩).toFunctor.map k.fst) ≫
            (φ.app ⟨c⟩).toFunctor.map _ =
          (φ.app ⟨c⟩).toFunctor.map _ ≫
            (φ.app ⟨c⟩).toFunctor.map ((b.app ⟨c⟩).toFunctor.map k.snd)
        rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, k.w]⟩ }
  have hMapPbEq (c : Scheme.{u}ᵒᵖ) : (mapPb c).IsEquivalence := by
    have := hφFull ⟨c⟩
    have := hφFaith ⟨c⟩
    have hff := Functor.FullyFaithful.ofFullyFaithful (φ.app ⟨c⟩).toFunctor
    refine {
      faithful := ⟨fun {d₁ d₂} {k₁ k₂} h => by
        apply Limits.CategoricalPullback.hom_ext
        · exact congrArg (fun m => m.fst) h
        · exact congrArg (fun m => m.snd) h⟩
      full := ⟨fun {d₁ d₂} k =>
        ⟨⟨k.fst, k.snd, hff.map_injective (by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
          exact k.w)⟩, by apply Limits.CategoricalPullback.hom_ext <;> rfl⟩⟩
      essSurj := ⟨fun d =>
        ⟨⟨d.fst, d.snd, hff.preimageIso d.iso⟩,
          ⟨{ hom := ⟨𝟙 _, 𝟙 _, by
              change (a'.app ⟨c⟩).toFunctor.map (𝟙 _) ≫ _ = _ ≫ (b'.app ⟨c⟩).toFunctor.map (𝟙 _)
              rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id]
              exact (hff.map_preimage d.iso.hom).symm⟩
             inv := ⟨𝟙 _, 𝟙 _, by
              change (a'.app ⟨c⟩).toFunctor.map (𝟙 _) ≫ _ = _ ≫ (b'.app ⟨c⟩).toFunctor.map (𝟙 _)
              rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id]
              exact hff.map_preimage d.iso.hom⟩ }⟩⟩⟩ }
  have hMapPbNatComp {c c' : Scheme.{u}ᵒᵖ} (u : c ⟶ c')
      (d : Limits.CategoricalPullback (a.app ⟨c⟩).toFunctor (b.app ⟨c⟩).toFunctor) :
      ((mapPb c ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' u).obj d).iso.hom =
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u ⋙ mapPb c').obj d).iso.hom := by
    change ((a ≫ φ).naturality u.toLoc).hom.toNatTrans.app d.fst ≫
        (Z'.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((φ.app ⟨c⟩).toFunctor.map d.iso.hom) ≫
        ((b ≫ φ).naturality u.toLoc).inv.toNatTrans.app d.snd =
      (φ.app ⟨c'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app d.fst ≫
        (L.X.toSchPseudofunctor.map u.toLoc).toFunctor.map d.iso.hom ≫
        (b.naturality u.toLoc).inv.toNatTrans.app d.snd)
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.comp_naturality_inv_app,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    have hnat : (φ.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨c⟩).toFunctor.obj d.fst) ≫
        (Z'.X.toSchPseudofunctor.map u.toLoc).toFunctor.map ((φ.app ⟨c⟩).toFunctor.map d.iso.hom) =
        (φ.app ⟨c'⟩).toFunctor.map ((L.X.toSchPseudofunctor.map u.toLoc).toFunctor.map d.iso.hom) ≫
        (φ.naturality u.toLoc).hom.toNatTrans.app ((b.app ⟨c⟩).toFunctor.obj d.snd) :=
      ((Cat.Hom.toNatIso (φ.naturality u.toLoc)).hom.naturality d.iso.hom).symm
    have hinv : (φ.naturality u.toLoc).hom.toNatTrans.app ((b.app ⟨c⟩).toFunctor.obj d.snd) ≫
        (φ.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨c⟩).toFunctor.obj d.snd) = 𝟙 _ :=
      congrArg (fun m => m.toNatTrans.app ((b.app ⟨c⟩).toFunctor.obj d.snd))
        (φ.naturality u.toLoc).hom_inv_id
    exact (Category.assoc _ _ _).trans (congrArg _ (
      (Category.assoc _ _ _).symm.trans (
        (congrArg (· ≫ _) hnat).trans (
          (Category.assoc _ _ _).trans (congrArg _ (
            (Category.assoc _ _ _).symm.trans (
              (congrArg (· ≫ _) hinv).trans (Category.id_comp _))))))))
  let hMapPbNat {c c' : Scheme.{u}ᵒᵖ} (u : c ⟶ c') :
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u ⋙ mapPb c' ≅
        mapPb c ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' b' u :=
    NatIso.ofComponents (fun d =>
      { hom := ⟨𝟙 _, 𝟙 _, by
          change ((a'.app ⟨c'⟩).toFunctor.map (𝟙 _)) ≫ _ = _ ≫ ((b'.app ⟨c'⟩).toFunctor.map (𝟙 _))
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          exact (Category.id_comp _).trans ((hMapPbNatComp u d).trans (Category.comp_id _).symm)⟩
        inv := ⟨𝟙 _, 𝟙 _, by
          change ((a'.app ⟨c'⟩).toFunctor.map (𝟙 _)) ≫ _ = _ ≫ ((b'.app ⟨c'⟩).toFunctor.map (𝟙 _))
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
          exact (Category.id_comp _).trans ((hMapPbNatComp u d).symm.trans (Category.comp_id _).symm)⟩ })
      (fun k => by
        apply Limits.CategoricalPullback.hom_ext
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact (Category.comp_id _).trans (Category.id_comp _).symm)
  let R' : SpaceRep a' b' :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun c => R.equiv c ⋙ mapPb c
      isEquivalence := fun c =>
        have := R.isEquivalence c
        have := hMapPbEq c
        inferInstance
      naturality := fun u =>
        (CategoryTheory.Functor.associator _ _ _).symm ≪≫
          CategoryTheory.Functor.isoWhiskerRight (R.naturality u) (mapPb _) ≪≫
          CategoryTheory.Functor.associator _ _ _ ≪≫
          CategoryTheory.Functor.isoWhiskerLeft (R.equiv _) (hMapPbNat u) ≪≫
          (CategoryTheory.Functor.associator _ _ _).symm }
  exact hSepZ'.2 T₀ a' b' hstr' R'

private lemma isSeparatedDMFiniteType_of_bicategoryEquiv
    {B : Scheme.{u}} {L Z' : StackOver B}
    (eqv : Bicategory.Equivalence L.X.toSchPseudofunctor Z'.X.toSchPseudofunctor)
    (hφFull : ∀ U : LocallyDiscrete Scheme.{u}ᵒᵖ, (eqv.hom.app U).toFunctor.Full)
    (hφFaith : ∀ U : LocallyDiscrete Scheme.{u}ᵒᵖ, (eqv.hom.app U).toFunctor.Faithful)
    (hstr_φ : ∀ (T : Scheme.{u}) (w : L.X.toSchPseudofunctor.obj ⟨op T⟩),
      Z'.str ((eqv.hom.app ⟨op T⟩).toFunctor.obj w) = L.str w)
    (hZ' : IsSeparatedDMFiniteType Z') :
    IsSeparatedDMFiniteType L := by
  have hstr_hom : ∀ (T : Scheme.{u}) {y₁ y₂ : Z'.X.toSchPseudofunctor.obj ⟨op T⟩},
      (y₁ ⟶ y₂) → Z'.str y₁ = Z'.str y₂ := fun T _ _ m =>
    Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj B)
      ((Z'.toBase.app ⟨op T⟩).toFunctor.map m)
  have hL_diag : ∀ (T : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack T) L.X),
      IsRepresentableWith (fun _ _ _ => True) a := fun T a =>
    isRepresentableWith_of_comp_fullyFaithful a eqv.hom L.X.isGroupoid
      (fun U => ⟨hφFull ⟨op U⟩, hφFaith ⟨op U⟩⟩) (hZ'.1.1.diagonal T (a ≫ eqv.hom))
  obtain ⟨U₀, pZ', hEtZ', hSurjZ'⟩ := hZ'.1.exists_etale_atlas
  let pL : StackInGroupoids.Hom (schemeStack U₀) L.X := pZ' ≫ eqv.inv
  have hEtL : IsRepresentableWith (HoldsViaSome @Etale) pL :=
    isRepresentableWith_postcomp_of_equivalenceData hEtZ' eqv.inv eqv.hom eqv.counit eqv.unit.symm
  have hSurjL : IsRepresentableWith (HoldsViaSome @Surjective) pL :=
    isRepresentableWith_postcomp_of_equivalenceData hSurjZ' eqv.inv eqv.hom eqv.counit eqv.unit.symm
  have hAlgL : IsAlgebraicStack L.X :=
    ⟨hL_diag, ⟨{
      U := U₀
      map := pL
      isSmooth := ⟨hEtL.1, hEtL.2.1, fun T t => by
        obtain ⟨R, π, hπ⟩ := hEtL.2.2 T t
        exact ⟨R, π, @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ⟩⟩
      isSurjective := hSurjL }⟩⟩
  have hDML : IsDeligneMumford L.X := ⟨hAlgL, U₀, pL, hEtL, hSurjL⟩
  have hSepL : dmFiniteTypeProperStacks.IsSeparatedStack L :=
    isSeparatedStack_of_fiberwiseEquiv eqv.hom hφFull hφFaith hstr_φ hAlgL hZ'.2.1
  obtain ⟨_, AZ', hqcAZ', hlftAZ'⟩ := hZ'.2.2
  let AL : SmoothAtlas L.X.toSchPseudofunctor :=
    { U := AZ'.U
      map := AZ'.map ≫ eqv.inv
      isSmooth := isRepresentableWith_postcomp_of_equivalenceData AZ'.isSmooth
        eqv.inv eqv.hom eqv.counit eqv.unit.symm
      isSurjective := isRepresentableWith_postcomp_of_equivalenceData AZ'.isSurjective
        eqv.inv eqv.hom eqv.counit eqv.unit.symm }
  have hstrAL : L.atlasStr AL = Z'.atlasStr AZ' := by
    change L.str _ = Z'.str _
    rw [← hstr_φ AZ'.U _]
    exact hstr_hom AZ'.U ((eqv.counit.hom.as.app ⟨op AZ'.U⟩).toNatTrans.app _)
  have hFTL : dmFiniteTypeProperStacks.IsFiniteTypeStack L :=
    ⟨hAlgL, AL, by rw [hstrAL]; exact hqcAZ', by rw [hstrAL]; exact hlftAZ'⟩
  exact ⟨hDML, hSepL, hFTL⟩

private lemma equivariantRankLocus_exists_hDM
    {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    {F : EquivariantDMStack B G}
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    (_hClopenRep : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) F.toStackOver.X),
      let E := (rankLocusNF F N).pullback (schemePointObject t)
      let W : T.Opens := ⟨(E.rankLocus s).carrier, (E.rankLocus s).isOpen⟩
      AlgebraicGeometry.IsOpenImmersion W.ι ∧ AlgebraicGeometry.IsClosedImmersion W.ι ∧
        IsRepresentableWith (fun {Z} {T'} q => ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z),
          IsOpenImmersion (yoneda.preimage (e.hom ≫ q)) ∧
          AlgebraicGeometry.IsClosedImmersion (yoneda.preimage (e.hom ≫ q)))
          (rankLocusOverIncl G F N s).left) :
    IsSeparatedDMFiniteType (rankLocusOver F N s) := by
  let L := rankLocusOver F N s
  let incl := rankLocusOverIncl G F N s
  let P : F.toStackOver.X.toSchPseudofunctor.ObjectProperty :=
    { prop := fun U x => ∀ v : U.as.unop, ((rankLocusNF F N).pullback ⟨U.as.unop, x⟩).rank v = s }
  have hPiso : P.IsClosedUnderIsomorphisms :=
    { isClosedUnderIsomorphisms := fun ⟨U⟩ =>
        { of_iso := fun {x y} e hx v => by
            let φ : (⟨U.unop, y⟩ : Pseudofunctor.CoGrothendieck F.toStackOver.X.toSchPseudofunctor) ⟶
                ⟨U.unop, x⟩ :=
              ⟨𝟙 U.unop, e.inv ≫ ((F.toStackOver.X.toSchPseudofunctor.mapId ⟨U⟩).inv.toNatTrans.app x)⟩
            rw [stackFiniteLocallyFree_rank_hom (rankLocusNF F N) φ v]
            exact hx v } }
  have hPmap : P.IsClosedUnderMapObj :=
    { map_obj := fun {U V} x hx f v =>
        (stackFiniteLocallyFree_rank_hom (rankLocusNF F N)
          (Pseudofunctor.CoGrothendieck.cartesianLift
            (F := F.toStackOver.X.toSchPseudofunctor) x f.as.unop) v).trans (hx (f.as.unop v)) }
  have hPloc : HodgeAtoms.SmoothArtin.IsLocalObjectProperty Scheme.fppfTopology P := by
    intro T x R hR hRx v
    have hle : Scheme.fppfTopology.{u} ≤ Scheme.jointlySurjectiveTopology := by
      rw [Scheme.jointlySurjectiveTopology_eq_toGrothendieck_jointlySurjectivePretopology]
      change Scheme.fppfPrecoverage.toGrothendieck ≤
        Scheme.jointlySurjectivePrecoverage.toPretopology.toGrothendieck
      rw [Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck]
      exact Precoverage.toGrothendieck_mono
        (show Scheme.fppfPrecoverage ≤ Scheme.jointlySurjectivePrecoverage from inf_le_left)
    obtain ⟨_, _, hfR, w, hw⟩ :=
      Scheme.mem_jointlySurjectiveTopology_iff_jointlySurjectivePretopology.mp (hle _ hR) v
    rcases hfR with @⟨V, f, hfR⟩
    rw [← hw]
    exact (stackFiniteLocallyFree_rank_hom (rankLocusNF F N)
      (Pseudofunctor.CoGrothendieck.cartesianLift
        (F := F.toStackOver.X.toSchPseudofunctor) x f) w).symm.trans (hRx f hfR w)
  have : F.toStackOver.X.toSchPseudofunctor.IsStack Scheme.fppfTopology :=
    F.toStackOver.X.isStack
  have hStackP : P.fullsubcategory.IsStack Scheme.fppfTopology :=
    (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
      (fun S => F.toStackOver.X.isGroupoid S.unop) P).mpr hPloc
  let Z'_X : StackInGroupoids.{u} :=
    ⟨P.fullsubcategory, objectProperty_fullsubcategory_isGroupoid F.toStackOver.X P, hStackP⟩
  let Z' : StackOver B :=
    ⟨Z'_X, Pseudofunctor.StrongTrans.vcomp P.ι F.toStackOver.toBase⟩
  have hPι_rep : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) F.toStackOver.X),
      let E := (rankLocusNF F N).pullback (schemePointObject t)
      let W : T.Opens := ⟨(E.rankLocus s).carrier, (E.rankLocus s).isOpen⟩
      ∃ (R : SpaceRep P.ι t) (e : yoneda.obj W.toScheme ≅ R.space),
        e.hom ≫ R.toBase = yoneda.map W.ι ∧ AlgebraicGeometry.IsClosedImmersion W.ι := by
    intro T t
    let E := (rankLocusNF F N).pullback (schemePointObject t)
    let W : T.Opens := ⟨(E.rankLocus s).carrier, (E.rankLocus s).isOpen⟩
    have hMemP : ∀ (V : Scheme.{u}) (g : V ⟶ T),
        (∃ z : Z'_X.toSchPseudofunctor.obj ⟨op V⟩,
          Nonempty ((P.ι.app ⟨op V⟩).toFunctor.obj z ≅
            (t.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩)) ↔
        ∀ v : V, g v ∈ W.carrier := by
      intro V g
      constructor
      · rintro ⟨z, ⟨ez⟩⟩ v
        have hzv : ((rankLocusNF F N).pullback
            ⟨V, (t.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩⟩).rank v = s :=
          (hPiso.isClosedUnderIsomorphisms ⟨op V⟩).of_iso ez z.property v
        rw [rankLocusNF_rank_schemePointObject_comp N t g v] at hzv
        exact (FiniteLocallyFreeSheaf.mem_rankLocus (E := E) (n := s) (x := g v)).mpr hzv
      · intro h
        have hp : P.prop ⟨op V⟩ ((t.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩) := fun v => by
          rw [rankLocusNF_rank_schemePointObject_comp N t g v]
          exact (FiniteLocallyFreeSheaf.mem_rankLocus (E := E) (n := s) (x := g v)).mp (h v)
        exact ⟨⟨(t.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩, hp⟩, ⟨Iso.refl _⟩⟩
    obtain ⟨R, e, he⟩ := spaceRep_open_of_fullyFaithful (X := Z'_X) (Y := F.toStackOver.X) P.ι
      (fun b => (ObjectProperty.fullyFaithfulι (P.prop ⟨b⟩)).full)
      (fun b => (ObjectProperty.fullyFaithfulι (P.prop ⟨b⟩)).faithful)
      T t W hMemP
    exact ⟨R, e, he, AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion W.ι
      (by rw [Scheme.Opens.range_ι]; exact (E.rankLocus s).isClosed)⟩
  obtain ⟨hZ'_diag, hZ'_sep_of_alg⟩ :=
    IntegralSubstack.fullSubstack_diag_and_separated (Z := F.toStackOver) P hStackP F.isDM.2.1
  obtain ⟨U₀, p₀, hEt₀, hSurj₀⟩ := F.isDM.1.exists_etale_atlas
  obtain ⟨R₀, e₀, he₀, _⟩ := hPι_rep U₀ p₀
  let E₀ := (rankLocusNF F N).pullback (schemePointObject p₀)
  let W₀ : U₀.Opens := ⟨(E₀.rankLocus s).carrier, (E₀.rankLocus s).isOpen⟩
  obtain ⟨pZ', _, hrepZ'⟩ := IntegralSubstack.fullSubstack_pullback_atlas (Z := F.toStackOver)
    P hStackP p₀ W₀.ι R₀ e₀.symm he₀
  have hEtZ' : IsRepresentableWith (HoldsViaSome @Etale) pZ' := hrepZ' _ hEt₀
  have hSurjZ' : IsRepresentableWith (HoldsViaSome @Surjective) pZ' := hrepZ' _ hSurj₀
  have hAlgZ' : IsAlgebraicStack Z'_X :=
    ⟨hZ'_diag, ⟨{
      U := W₀.toScheme
      map := pZ'
      isSmooth := ⟨hEtZ'.1, hEtZ'.2.1, fun T t => by
        obtain ⟨R, π, hπ⟩ := hEtZ'.2.2 T t
        exact ⟨R, π, @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ⟩⟩
      isSurjective := hSurjZ' }⟩⟩
  have hDMZ' : IsDeligneMumford Z'_X := ⟨hAlgZ', W₀.toScheme, pZ', hEtZ', hSurjZ'⟩
  have hSepZ' : dmFiniteTypeProperStacks.IsSeparatedStack Z' := hZ'_sep_of_alg hAlgZ'
  obtain ⟨_, A, hqcA, hlftA⟩ := F.isDM.2.2
  obtain ⟨R₁, e₁, he₁, hC₁⟩ := hPι_rep A.U A.map
  let E₁ := (rankLocusNF F N).pullback (schemePointObject A.map)
  let W₁ : A.U.Opens := ⟨(E₁.rankLocus s).carrier, (E₁.rankLocus s).isOpen⟩
  obtain ⟨pAZ', hstrAZ', hrepAZ'⟩ := IntegralSubstack.fullSubstack_pullback_atlas (Z := F.toStackOver)
    P hStackP A.map W₁.ι R₁ e₁.symm he₁
  let AZ' : SmoothAtlas Z'_X.toSchPseudofunctor :=
    { U := W₁.toScheme
      map := pAZ'
      isSmooth := hrepAZ' _ A.isSmooth
      isSurjective := hrepAZ' _ A.isSurjective }
  have hFTZ' : dmFiniteTypeProperStacks.IsFiniteTypeStack Z' := by
    refine ⟨hAlgZ', AZ', ?_, ?_⟩
    · change QuasiCompact (Z'.str ((pAZ'.app (.mk (op W₁.toScheme))).toFunctor.obj _))
      rw [hstrAZ']
      have : AlgebraicGeometry.IsClosedImmersion W₁.ι := hC₁
      have : QuasiCompact (F.toStackOver.str ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := hqcA
      infer_instance
    · change LocallyOfFiniteType (Z'.str ((pAZ'.app (.mk (op W₁.toScheme))).toFunctor.obj _))
      rw [hstrAZ']
      have : AlgebraicGeometry.IsClosedImmersion W₁.ι := hC₁
      have : LocallyOfFiniteType (F.toStackOver.str ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) := hlftA
      infer_instance
  have hmemL : ∀ (U : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : L.X.toSchPseudofunctor.obj U),
      P.prop U ((incl.left.app U).toFunctor.obj w) := by
    rintro ⟨U⟩ w
    exact (equivariantRankLocus_exists_mem_iff (F := F) (N := N) (s := s)
      ⟨U.unop, (incl.left.app ⟨U⟩).toFunctor.obj w⟩).mp ⟨w, ⟨Iso.refl _⟩⟩
  let φ : L.X.toSchPseudofunctor ⟶ Z'_X.toSchPseudofunctor :=
    IntegralSubstack.fullSubstackLift P hStackP incl.left hmemL
  have hφFull : ∀ U : LocallyDiscrete Scheme.{u}ᵒᵖ, (φ.app U).toFunctor.Full := fun ⟨U⟩ =>
    ⟨fun {x y} k => by
      have := equivariantRankLocus_exists_full (G := G) (F := F) (N := N) (s := s) U
      refine ⟨(incl.left.app ⟨U⟩).toFunctor.preimage k.hom, ?_⟩
      exact ObjectProperty.hom_ext _ ((incl.left.app ⟨U⟩).toFunctor.map_preimage k.hom)⟩
  have hφFaith : ∀ U : LocallyDiscrete Scheme.{u}ᵒᵖ, (φ.app U).toFunctor.Faithful := fun ⟨U⟩ =>
    ⟨fun {x y} {k₁ k₂} h => by
      have := equivariantRankLocus_exists_faithful (G := G) (F := F) (N := N) (s := s) U
      exact (incl.left.app ⟨U⟩).toFunctor.map_injective (congrArg (fun m => m.hom) h)⟩
  have hφEss : ∀ U : LocallyDiscrete Scheme.{u}ᵒᵖ, (φ.app U).toFunctor.EssSurj := fun ⟨U⟩ =>
    ⟨fun z => by
      obtain ⟨w, ⟨ew⟩⟩ := (equivariantRankLocus_exists_mem_iff (F := F) (N := N) (s := s)
        ⟨U.unop, z.obj⟩).mpr z.property
      exact ⟨w, ⟨(ObjectProperty.fullyFaithfulι (P.prop ⟨U⟩)).preimageIso ew⟩⟩⟩
  have : ∀ U : LocallyDiscrete Scheme.{u}ᵒᵖ, (φ.app U).toFunctor.IsEquivalence := fun U =>
    { faithful := hφFaith U, full := hφFull U, essSurj := hφEss U }
  exact isSeparatedDMFiniteType_of_bicategoryEquiv φ.equivalenceOfIsEquivalence
    hφFull hφFaith (fun T w => incl.str_app T w) ⟨hDMZ', hSepZ', hFTZ'⟩

private lemma equivariantRankLocus_exists_hProper
    {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    {F : EquivariantDMStack B G}
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ)
    (hDM : IsSeparatedDMFiniteType (rankLocusOver F N s))
    (hIsFinite : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      (rankLocusOverIncl G F N s).left) :
    IsProperMorphismDMStacks (X := rankLocusOver F N s) hDM F.isDM
      (rankLocusOverIncl G F N s) :=
  ⟨isProperMorphismDMStacks_of_representable_finite_qc hDM F.isDM (rankLocusOverIncl G F N s) hIsFinite,
    isProperMorphismDMStacks_of_representable_finite_lft hDM F.isDM (rankLocusOverIncl G F N s) hIsFinite,
    isProperMorphismDMStacks_of_representable_finite_separated hDM F.isDM (rankLocusOverIncl G F N s) hIsFinite,
    isProperMorphismDMStacks_of_representable_finite_closed hDM F.isDM (rankLocusOverIncl G F N s) hIsFinite⟩

/-- The rank locus exists. -/
@[blueprint "equivariant_rank_locus_exists"]
theorem equivariantRankLocus_exists {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) :
    Nonempty (EquivariantRankLocus F N s) := by
  open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
  let NF := rankLocusNF F N
  let rankPred : ∀ (U : Over B), ObjectProperty (F.stack.val.obj ⟨op U⟩) :=
    rankLocusPred F N s
  have hRankIso : ∀ {U : Over B} {x x' : F.stack.val.obj ⟨op U⟩} (e : x ≅ x'),
      rankPred U x ↔ rankPred U x' :=
    fun e => (equivariantRankLocus_rankPred_iff F N s _ _).trans
      ((equivariantRankLocus_rankPred_iso F N s e).trans
        (equivariantRankLocus_rankPred_iff F N s _ _).symm)
  have hRankPull : ∀ {U V : Over B} (f : V ⟶ U) (x : F.stack.val.obj ⟨op U⟩),
      rankPred U x → rankPred V ((F.stack.val.map ⟨f.op⟩).toFunctor.obj x) :=
    fun f x hx => (equivariantRankLocus_rankPred_iff F N s _ _).mpr
      (equivariantRankLocus_rankPred_pull F N s f x
        ((equivariantRankLocus_rankPred_iff F N s _ _).mp hx))
  have hRankAct : ∀ (U : Over B) (g : (yonedaGrp.obj G.val).obj (op U))
      (x : F.stack.val.obj ⟨op U⟩),
      let a : Grothendieck (deloopedPresheaf (yonedaGrp.obj G.val)) :=
        (yonedaGrp.obj G.val).singleObjSection.toFunctor.obj (op U)
      let eqU : F.action.action.obj ⟨a⟩ = F.stack.val.obj ⟨op U⟩ :=
        congrArg (fun (K : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op U⟩)
          F.action.restrict
      let gx : F.stack.val.obj ⟨op U⟩ :=
        let k := (yonedaGrp.obj G.val).singleObjSection.toFunctor.obj (op U)
        let a : k ⟶ k := ⟨𝟙 (op U), g⟩
        (eqToHom eqU).toFunctor.obj ((F.action.action.map a.toLoc).toFunctor.obj
          ((eqToHom eqU.symm).toFunctor.obj x))
      rankPred U x → rankPred U gx :=
    fun U g x hx => (equivariantRankLocus_rankPred_iff F N s _ _).mpr
      (equivariantRankLocus_rankPred_act F N s U g x
        ((equivariantRankLocus_rankPred_iff F N s _ _).mp hx))
  -- Build the full equivariant subpseudofunctor L_act of F.action.action
  let L_act := rankLocusAct F N s
  let L_val := rankLocusVal F N s
  have hLGrp : ∀ U : (Over B)ᵒᵖ, IsGroupoid (L_val.obj ⟨U⟩) := equivariantRankLocus_exists_hLGrp F N s
  let incl := rankLocusActIncl F N s
  have hLStack : L_val.IsStack (Scheme.fppfTopology.over B) := equivariantRankLocus_exists_hLStack F N s
  let L_stack := rankLocusStack F N s
  let L_action := rankLocusAction F N s
  let L_over := rankLocusOver F N s
  let incl' := rankLocusOverIncl G F N s
  -- Base change along any scheme chart T -> F is represented by the clopen subscheme rankLocus s
  have hClopenRep : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) F.toStackOver.X),
        let E := NF.pullback (schemePointObject t)
        let W : T.Opens := ⟨(E.rankLocus s).carrier, (E.rankLocus s).isOpen⟩
        AlgebraicGeometry.IsOpenImmersion W.ι ∧ AlgebraicGeometry.IsClosedImmersion W.ι ∧
          IsRepresentableWith (fun {Z} {T'} q => ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z),
            IsOpenImmersion (yoneda.preimage (e.hom ≫ q)) ∧
            AlgebraicGeometry.IsClosedImmersion (yoneda.preimage (e.hom ≫ q))) incl'.left
    := equivariantRankLocus_exists_hClopenRep (F := F) (N := N) (s := s)
  have hIsOpen : representableOpenImmersion F.toStackOver.X.toSchPseudofunctor
        L_over.X.toSchPseudofunctor incl'.left
    := equivariantRankLocus_exists_hIsOpen (G := G) N s hClopenRep
  have hIsClosed : IsClosedImmersion incl'.left := equivariantRankLocus_exists_hIsClosed (G := G) N s hClopenRep
  have hIsFinite : 
IsRepresentableWith
        (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
          ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
        incl'.left
    := equivariantRankLocus_exists_hIsFinite (G := G) N s hClopenRep
  -- Inherit IsSeparatedDMFiniteType via fullSubstack_diag_and_separated and fullSubstack_pullback_atlas
  -- (same argument as chowLocalizationOpenGood, with QuasiCompact from IsClosedImmersion)
  have hDM : IsSeparatedDMFiniteType L_over := equivariantRankLocus_exists_hDM N s hClopenRep
  let L_eq : EquivariantDMStack B G := ⟨L_stack, L_action, hDM⟩
  have hProper : IsProperMorphismDMStacks L_eq.isDM F.isDM incl'
    := equivariantRankLocus_exists_hProper (G := G) N s hDM hIsFinite
  refine ⟨{
    locus := L_eq
    inclusion := incl
    full := equivariantRankLocus_exists_full (G := G) (F := F) (N := N) (s := s)
    faithful := equivariantRankLocus_exists_faithful (G := G) (F := F) (N := N) (s := s)
    mem_iff := equivariantRankLocus_exists_mem_iff (F := F) (N := N) (s := s)
    isOpen := hIsOpen
    isClosed := hIsClosed
    proper := hProper }⟩

/-- The rank locus. -/
def equivariantRankLocus {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient G.val F.stack F.action).X) (s : ℕ) :
    EquivariantRankLocus F N s :=
  (equivariantRankLocus_exists (G := G) F N s).some


end HodgeAtoms.Stack
