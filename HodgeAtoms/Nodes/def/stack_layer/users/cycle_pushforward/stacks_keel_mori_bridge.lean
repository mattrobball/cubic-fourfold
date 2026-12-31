module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.CategoryTheory.Sites.RegularEpi
import Mathlib.CategoryTheory.Sites.PreservesLimits
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_equiv_rel_quotient.stacks_02WW_bridge
import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupoidSchemeRealization
import StacksFrontier.AlgebraicGeometry.Stacks.EtaleLocalStructureRealization
import StacksFrontier.AlgebraicGeometry.Stacks.SmallQuotientStackMap
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.QuotientStackDiagonal
import StacksFrontier.AlgebraicGeometry.Stacks.IntegralQuasiSeparatedStack
import StacksFrontier.AlgebraicGeometry.Stacks.KeelMori.KeelMoriTheorem
import StacksFrontier.AlgebraicGeometry.Stacks.KeelMori.ModuliFiniteType
import StacksFrontier.AlgebraicGeometry.Stacks.ModuliSeparation.ModuliSpaceSeparation
import StacksFrontier.AlgebraicGeometry.Stacks.ModuliSeparation.SpaceSeparationBridge
import StacksFrontier.AlgebraicGeometry.Stacks.QuotientStackModuliSpace
import StacksFrontier.AlgebraicGeometry.Stacks.VersalSituationBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.CoproductAlgebraic
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteAffineProper
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteProperQuasiFinite
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PointsOfFiniteType
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedCoherentEquivalence
import StacksFrontier.AlgebraicGeometry.Stacks.KeelMoriEtaleLocal.GeometricPoints
import StacksFrontier.AlgebraicGeometry.Stacks.QuotientProjectionEtaleGroupoidScheme
import StacksFrontier.AlgebraicGeometry.Stacks.ClassifyingStackUniversallyInjective
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.StandardCoverings
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Continuous
import StacksFrontier.SetTheory.Cardinal.StrongPrelimitCofinality
import StacksFrontier.AlgebraicGeometry.Stacks.CancelTwoFibreProductAlgebraicStack
import StacksFrontier.AlgebraicGeometry.Stacks.LiftingAffinesRestriction
import StacksFrontier.AlgebraicGeometry.Stacks.PointsAlgebraicSpaceStack
import StacksFrontier.AlgebraicGeometry.Stacks.NoetherianPointsAlgebraicStack
import StacksFrontier.AlgebraicGeometry.Stacks.PointsEquivalenceHomeomorph
import StacksFrontier.AlgebraicGeometry.Stacks.SurjectiveBaseChange
import StacksFrontier.AlgebraicGeometry.Stacks.SmoothAlgebraicStackBaseChange
import StacksFrontier.AlgebraicGeometry.Stacks.SeparationEquivalenceInvariance
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.stacks_keel_mori_bridge_quotient
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.stacks_keel_mori_bridge_closed_map

/-!
# Pure-Mathlib Keel–Mori bridge for étale groupoid schemes

This `module`-isolated bridge keeps all `StacksFrontier` imports private so consumers importing
`TauCeti` incur zero cross-library name collisions. It takes an étale groupoid scheme
`(U, R, s, t, comp, id, inv)` over `S` with finite `(t, s) : R ⟶ U ×_S U` and exports the
Keel–Mori coarse moduli space `M` on all of `Scheme.{u}` via Stacks `0DUT` + `0DUX` + `0DUY` +
`02WW`.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry Cardinal
open _root_.Stacks.AlgebraicGeometry.Stack AlgebraicGeometry.Space

namespace HodgeAtoms.Stack.StacksKeelMoriBridge

universe u

local instance (priority := high) hasPullbacks_presheaf_KeelMoriBridge
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} :
    HasPullbacks ((Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

local instance (priority := high) hasPullback_presheaf_KeelMoriBridge
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y Z : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

private lemma exists_bigFppfSite_ge_containing (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (S₀ : Set Scheme.{u}) [Small.{u} S₀] :
    ∃ B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}, B.cutoff ≤ B'.cutoff ∧ ∀ X ∈ S₀, B'.Contains X := by
  let S₁ : Set Scheme.{u} := insert (Spec (CommRingCat.of (ULift.{u} ℤ))) S₀
  have : Small.{u} S₁ := inferInstance
  obtain ⟨κ₀, _, _, _, hS₁⟩ := Stacks.AlgebraicGeometry.exists_size_cutoff S₁
  obtain ⟨κ, hle, hsl, _, hcof⟩ :=
    Stacks.Cardinal.exists_isStrongPrelimit_gt_of_lt_cof (max B.cutoff κ₀) Cardinal.aleph0
  have hκ_gt_B : B.cutoff < κ := (le_max_left _ _).trans_lt hle
  have hκ_gt_κ₀ : κ₀ < κ := (le_max_right _ _).trans_lt hle
  have hS₀ : ∀ X ∈ S₀, (Stacks.AlgebraicGeometry.Scheme.size X) < κ := fun X hX =>
    (hS₁ X (Set.mem_insert_of_mem _ hX)).trans hκ_gt_κ₀
  refine ⟨Stacks.AlgebraicGeometry.BigFppfSite.ofCutoff κ (B.aleph0_lt_cutoff.trans hκ_gt_B) hsl hcof S₀ hS₀,
    hκ_gt_B.le, hS₀⟩

/-- From `Space.IsSeparatedOver B S hS M_B` and a presentation `R_M ⇉ U_M ⟶ M_B`, deduce that
`(t_M, s_M) : R_M ⟶ U_M ×_S U_M` is a closed immersion of schemes. -/
private lemma isClosedImmersion_relation_of_isSeparatedOver
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    {U_M R_M : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (t_M s_M : R_M ⟶ U_M)
    {M_B : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {q_M : yoneda.obj U_M ⟶ M_B}
    (hqPb : IsPullback (yoneda.map t_M) (yoneda.map s_M) q_M q_M)
    (hSep : Stacks.AlgebraicGeometry.Space.IsSeparatedOver B S hS M_B) :
    let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
    IsClosedImmersion (pullback.lift (ι.map t_M) (ι.map s_M)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom t_M).trans (Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom s_M).symm) :
      ι.obj R_M ⟶ pullback (B.inclusion.map U_M.hom) (B.inclusion.map U_M.hom)) := by
  intro ι
  let UU : Scheme.{u} := pullback (B.inclusion.map U_M.hom) (B.inclusion.map U_M.hom)
  have hUU : B.Contains UU :=
    Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ U_M.left.property U_M.left.property
  let UU_ov : Over S :=
    Over.mk (pullback.fst (B.inclusion.map U_M.hom) (B.inclusion.map U_M.hom) ≫ B.inclusion.map U_M.hom)
  let UU_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS (X := UU_ov) hUU
  obtain ⟨p₁, hp₁⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS (X := UU_B) (Y := U_M)
    (pullback.fst (B.inclusion.map U_M.hom) (B.inclusion.map U_M.hom)) rfl
  obtain ⟨p₂, hp₂⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS (X := UU_B) (Y := U_M)
    (pullback.snd (B.inclusion.map U_M.hom) (B.inclusion.map U_M.hom)) pullback.condition.symm
  let ts_sch : ι.obj R_M ⟶ UU :=
    pullback.lift (ι.map t_M) (ι.map s_M)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom t_M).trans (Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom s_M).symm)
  obtain ⟨ts_B, hts_B⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS (X := R_M) (Y := UU_B) ts_sch (by
    change ts_sch ≫ pullback.fst _ _ ≫ B.inclusion.map U_M.hom = B.inclusion.map R_M.hom
    rw [← Category.assoc, pullback.lift_fst]
    exact Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom t_M)
  have hts_p₁ : ts_B ≫ p₁ = t_M := ι.map_injective (by
    rw [Functor.map_comp, hts_B, hp₁]; exact pullback.lift_fst _ _ _)
  have hts_p₂ : ts_B ≫ p₂ = s_M := ι.map_injective (by
    rw [Functor.map_comp, hts_B, hp₂]; exact pullback.lift_snd _ _ _)
  let g : yoneda.obj UU_B ⟶ M_B ⨯ M_B :=
    prod.lift (yoneda.map p₁ ≫ q_M) (yoneda.map p₂ ≫ q_M)
  have hcomm : (yoneda.map t_M ≫ q_M) ≫ diag M_B = yoneda.map ts_B ≫ g := by
    apply prod.hom_ext
    · rw [Category.assoc, diag, prod.lift_fst, Category.comp_id, Category.assoc, prod.lift_fst,
        ← yoneda.map_comp_assoc, hts_p₁]
    · rw [Category.assoc, diag, prod.lift_snd, Category.comp_id, Category.assoc, prod.lift_snd,
        ← yoneda.map_comp_assoc, hts_p₂, hqPb.w]
  have hpb_diag : IsPullback (yoneda.map t_M ≫ q_M) (yoneda.map ts_B) (diag M_B) g := by
    refine IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk (yoneda.map t_M ≫ q_M) (yoneda.map ts_B) hcomm)
        fun s => ?_)
    have hqeq : (s.snd ≫ yoneda.map p₁) ≫ q_M = (s.snd ≫ yoneda.map p₂) ≫ q_M := by
      have h1 := congrArg (· ≫ prod.fst) s.condition
      have h2 := congrArg (· ≫ prod.snd) s.condition
      simp only [Category.assoc, diag, prod.lift_fst, prod.lift_snd, Category.comp_id, g] at h1 h2
      exact h1.symm.trans h2
    refine ⟨hqPb.lift (s.snd ≫ yoneda.map p₁) (s.snd ≫ yoneda.map p₂) hqeq, ?_, ?_, fun {m} hm₁ hm₂ => ?_⟩
    · change hqPb.lift (s.snd ≫ yoneda.map p₁) (s.snd ≫ yoneda.map p₂) hqeq ≫
        (yoneda.map t_M ≫ q_M) = s.fst
      rw [← Category.assoc, hqPb.lift_fst]
      have h1 := congrArg (· ≫ prod.fst) s.condition
      simpa [g, diag] using h1.symm
    · ext W x
      apply ι.map_injective
      apply pullback.hom_ext
      · have hL := congrArg (fun φ => ι.map (φ.app W x)) (hqPb.lift_fst (s.snd ≫ yoneda.map p₁)
          (s.snd ≫ yoneda.map p₂) hqeq)
        have hp₁' : ι.map p₁ = pullback.fst (B.inclusion.map U_M.hom) (B.inclusion.map U_M.hom) := hp₁
        change ι.map (((hqPb.lift _ _ hqeq).app W x) ≫ ts_B) ≫
            pullback.fst (B.inclusion.map U_M.hom) (B.inclusion.map U_M.hom) =
          ι.map (s.snd.app W x) ≫ pullback.fst (B.inclusion.map U_M.hom) (B.inclusion.map U_M.hom)
        rw [← hp₁', ← Functor.map_comp, ← Functor.map_comp, Category.assoc, hts_p₁]
        exact hL
      · have hR := congrArg (fun φ => ι.map (φ.app W x)) (hqPb.lift_snd (s.snd ≫ yoneda.map p₁)
          (s.snd ≫ yoneda.map p₂) hqeq)
        have hp₂' : ι.map p₂ = pullback.snd (B.inclusion.map U_M.hom) (B.inclusion.map U_M.hom) := hp₂
        change ι.map (((hqPb.lift _ _ hqeq).app W x) ≫ ts_B) ≫
            pullback.snd (B.inclusion.map U_M.hom) (B.inclusion.map U_M.hom) =
          ι.map (s.snd.app W x) ≫ pullback.snd (B.inclusion.map U_M.hom) (B.inclusion.map U_M.hom)
        rw [← hp₂', ← Functor.map_comp, ← Functor.map_comp, Category.assoc, hts_p₂]
        exact hR
    · refine hqPb.hom_ext ?_ ?_
      · rw [hqPb.lift_fst, ← hts_p₁, yoneda.map_comp, ← Category.assoc]
        exact congrArg (· ≫ yoneda.map p₁) hm₂
      · rw [hqPb.lift_snd, ← hts_p₂, yoneda.map_comp, ← Category.assoc]
        exact congrArg (· ≫ yoneda.map p₂) hm₂
  have hcl : IsClosedImmersion (ι.map ts_B) := hSep.2 g (yoneda.map t_M ≫ q_M) ts_B hpb_diag
  rwa [hts_B] at hcl

/-- Restrict a global presheaf `M` over `S` (`M_to_S : M ⟶ yoneda.obj S`) to the over-`S`
presheaf on `BigFppfOver B S hS`. -/
private def overBasePresheaf (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    {M : Scheme.{u}ᵒᵖ ⥤ Type u} (M_to_S : M ⟶ yoneda.obj S) :
    (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  { obj := fun T =>
      { m : M.obj (op (ι.obj T.unop)) //
        M_to_S.app (op (ι.obj T.unop)) m = B.inclusion.map T.unop.hom }
    map := fun {T₁ T₂} f => TypeCat.ofHom fun m =>
      ⟨M.map (ι.map f.unop).op m.1, by
        have hnat := congrArg (fun φ => φ m.1) (M_to_S.naturality (ι.map f.unop).op)
        have h1 : M_to_S.app (op (ι.obj T₂.unop)) (M.map (ι.map f.unop).op m.1) =
            ι.map f.unop ≫ M_to_S.app (op (ι.obj T₁.unop)) m.1 := by
          simp
        rw [h1, m.2]
        exact Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom f.unop⟩
    map_id := fun T => by
      ext m
      change M.map (ι.map (𝟙 T.unop)).op m.1 = m.1
      rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id]
      rfl
    map_comp := fun f g => by
      ext m
      change M.map (ι.map (g.unop ≫ f.unop)).op m.1 =
        M.map (ι.map g.unop).op (M.map (ι.map f.unop).op m.1)
      rw [CategoryTheory.Functor.map_comp, op_comp, CategoryTheory.Functor.map_comp]
      rfl }

private lemma schemeSiteObject_hom_map (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (X : Over S) (hX : B.Contains X.left) :
    B.inclusion.map (Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hX).hom = X.hom :=
  rfl

private lemma overBasePresheaf_map_val (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    {M : Scheme.{u}ᵒᵖ ⥤ Type u} (M_to_S : M ⟶ yoneda.obj S)
    {T₁ T₂ : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (f : T₁ ⟶ T₂)
    (m : (overBasePresheaf B hS M_to_S).obj (op T₂)) :
    ((overBasePresheaf B hS M_to_S).map f.op m).1 =
      M.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f).op m.1 :=
  rfl

private lemma natTrans_yoneda_app_eq {C : Type*} [Category C]
    {F : Cᵒᵖ ⥤ Type*} {X Y : C} (f : X ⟶ Y) (η : yoneda.obj Y ⟶ F) :
    η.app (op X) f = F.map f.op (η.app (op Y) (𝟙 Y)) := by
  have hnat := congrArg (fun φ => φ (𝟙 Y)) (η.naturality f.op)
  simpa using hnat

private lemma yonedaEquiv_comp_yoneda_map_eq {C : Type*} [Category C]
    {F : Cᵒᵖ ⥤ Type*} {X Y : C} (f : X ⟶ Y) (η : yoneda.obj Y ⟶ F) :
    yonedaEquiv (yoneda.map f ≫ η) = F.map f.op (η.app (op Y) (𝟙 Y)) := by
  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
  exact natTrans_yoneda_app_eq f η

private lemma yonedaEquiv_apply_symm {C : Type*} [Category C] {F : Cᵒᵖ ⥤ Type*} {X : C}
    (x : F.obj (op X)) : yonedaEquiv (yonedaEquiv.symm x) = x :=
  Equiv.apply_symm_apply yonedaEquiv x

/-- Given a global algebraic space `M` over `S` with étale equivalence-relation presentation
`(U_M, R_M, t_M, s_M, q_M)`, its over-`S` restriction `overBasePresheaf B hS M_to_S` on any site
`B` containing `S, U_M, R_M` is an `IsAlgebraicSpace B S hS` presented by `(U_MB, R_MB, t_MB, s_MB)`. -/
private lemma isAlgebraicSpace_overBasePresheaf
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    {M : Scheme.{u}ᵒᵖ ⥤ Type u} (M_to_S : M ⟶ yoneda.obj S)
    (U_M R_M : Over S) (t_M s_M : R_M ⟶ U_M)
    (q_M : yoneda.obj U_M.left ⟶ M)
    (hM_sh : Presheaf.IsSheaf Scheme.fppfTopology.{u} M)
    (hM_diag : yoneda.relativelyRepresentable (diag M))
    (hM_to_S : q_M ≫ M_to_S = yoneda.map U_M.hom)
    (hq_et : MorphismProperty.presheaf @Etale.{u} q_M)
    (hq_surj : MorphismProperty.presheaf @Surjective.{u} q_M)
    (hq_pb : IsPullback (yoneda.map t_M.left) (yoneda.map s_M.left) q_M q_M)
    (hUM : B.Contains U_M.left) (hRM : B.Contains R_M.left) :
    let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
    let U_MB : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hUM
    let R_MB : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hRM
    let t_MB : R_MB ⟶ U_MB := Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hRM hUM t_M
    let s_MB : R_MB ⟶ U_MB := Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hRM hUM s_M
    let q_MB : yoneda.obj U_MB ⟶ overBasePresheaf B hS M_to_S :=
      yonedaEquiv.symm ⟨q_M.app (op U_M.left) (𝟙 U_M.left), by
        have h := congrArg (fun φ => φ.app (op U_M.left) (𝟙 U_M.left)) hM_to_S
        change M_to_S.app (op U_M.left) (q_M.app (op U_M.left) (𝟙 U_M.left)) = U_M.hom
        simpa using h⟩
    Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS (overBasePresheaf B hS M_to_S) ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u}) ι)) q_MB ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u}) ι)) q_MB ∧
      IsPullback (yoneda.map t_MB) (yoneda.map s_MB) q_MB q_MB := by
  dsimp only
  let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let J := Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS
  have : ι.IsContinuous J Scheme.fppfTopology.{u} :=
    bigFppfOver_toScheme_isContinuous_fppf B S hS
  let U_MB : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hUM
  let R_MB : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hRM
  let t_MB : R_MB ⟶ U_MB := Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hRM hUM t_M
  let s_MB : R_MB ⟶ U_MB := Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hRM hUM s_M
  let q_MB : yoneda.obj U_MB ⟶ overBasePresheaf B hS M_to_S :=
    yonedaEquiv.symm ⟨q_M.app (op U_M.left) (𝟙 U_M.left), by
      have h := congrArg (fun φ => φ.app (op U_M.left) (𝟙 U_M.left)) hM_to_S
      change M_to_S.app (op U_M.left) (q_M.app (op U_M.left) (𝟙 U_M.left)) = U_M.hom
      simpa using h⟩
  have hS_sh : Presheaf.IsSheaf Scheme.fppfTopology.{u} (yoneda.obj S) :=
    (Scheme.fppfTopology.{u}.yoneda.obj S).property
  -- 1. `overBasePresheaf B hS M_to_S` is an fppf sheaf on `BigFppfOver B S hS`.
  have hsh' : Presheaf.IsSheaf J (overBasePresheaf B hS M_to_S) := by
    have hM_shB : Presheaf.IsSheaf J (ι.op ⋙ M) :=
      ι.op_comp_isSheaf_of_isSheaf J Scheme.fppfTopology.{u} M hM_sh
    have hM_type : Presieve.IsSheaf J (ι.op ⋙ M) := (isSheaf_iff_isSheaf_of_type J _).1 hM_shB
    have hS_type : Presieve.IsSheaf J (ι.op ⋙ yoneda.obj S) :=
      (isSheaf_iff_isSheaf_of_type J _).1
        (ι.op_comp_isSheaf_of_isSheaf J Scheme.fppfTopology.{u} (yoneda.obj S) hS_sh)
    rw [isSheaf_iff_isSheaf_of_type]
    intro T R_cov hR_cov fam hcompat
    let famM : Presieve.FamilyOfElements (ι.op ⋙ M) R_cov.arrows :=
      fun W g hg => (fam g hg).1
    have hcompatM : famM.Compatible := fun W₁ W₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ heq =>
      congrArg Subtype.val (hcompat g₁ g₂ hf₁ hf₂ heq)
    obtain ⟨m, hm, hm_uniq⟩ := hM_type R_cov hR_cov famM hcompatM
    have hmS : M_to_S.app (op (ι.obj T)) m = B.inclusion.map T.hom := by
      refine (hS_type R_cov hR_cov).isSeparatedFor.ext fun W g hg => ?_
      have h1 : (ι.op ⋙ yoneda.obj S).map g.op (M_to_S.app (op (ι.obj T)) m) =
          M_to_S.app (op (ι.obj W)) (M.map (ι.map g).op m) := by
        simp
      have h2 : M.map (ι.map g).op m = (fam g hg).1 := hm g hg
      have h3 : (ι.op ⋙ yoneda.obj S).map g.op (B.inclusion.map T.hom) =
          B.inclusion.map W.hom := Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom g
      rw [h1, h2, (fam g hg).2, h3]
    refine ⟨⟨m, hmS⟩, fun W g hg => Subtype.ext (hm g hg), fun m' hm' =>
      Subtype.ext (hm_uniq m'.1 fun W g hg => congrArg Subtype.val (hm' g hg))⟩
  -- 2. Representable diagonal of `overBasePresheaf B hS M_to_S`.
  have hdiag' : yoneda.relativelyRepresentable (diag (overBasePresheaf B hS M_to_S)) := by
    intro T g
    let g₁ : yoneda.obj (ι.obj T) ⟶ M := yonedaEquiv.symm ((g ≫ prod.fst).app (op T) (𝟙 T)).1
    let g₂ : yoneda.obj (ι.obj T) ⟶ M := yonedaEquiv.symm ((g ≫ prod.snd).app (op T) (𝟙 T)).1
    obtain ⟨D, d, a, hpbD⟩ := hM_diag (prod.lift g₁ g₂)
    have hd_mono : Mono d := by
      have : Mono (yoneda.map d) := ⟨fun {X} f₁ f₂ hf =>
        hpbD.hom_ext
          (by rw [← cancel_mono (diag M), Category.assoc, Category.assoc, hpbD.w,
            ← Category.assoc, hf, Category.assoc])
          hf⟩
      exact Functor.mono_of_mono_map yoneda inferInstance
    have hD_size : B.Contains D :=
      (Stacks.AlgebraicGeometry.Scheme.size_le_of_mono d).trans_lt (max_lt
        (B.cutoff_isStrongPrelimit
          ((Stacks.AlgebraicGeometry.Scheme.mk_le_two_pow_size (ι.obj T)).trans_lt
            (B.cutoff_isStrongPrelimit T.left.property)))
        T.left.property)
    let D_ov : Over S := Over.mk (d ≫ B.inclusion.map T.hom)
    let D_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS (X := D_ov) hD_size
    obtain ⟨d_B, hd_B⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS (X := D_B) (Y := T) d rfl
    have ha_to_S : M_to_S.app (op D) (a.app (op D) (𝟙 D)) = d ≫ B.inclusion.map T.hom := by
      have hw1 := congrArg (fun φ => yonedaEquiv (φ ≫ prod.fst)) hpbD.w
      simp only [Category.assoc, diag, prod.lift_fst, Category.comp_id] at hw1
      have ha_eq : a.app (op D) (𝟙 D) = M.map d.op ((g ≫ prod.fst).app (op T) (𝟙 T)).1 := by
        simpa [g₁, yonedaEquiv] using hw1
      rw [ha_eq]
      have hnat := congrArg (fun φ => φ ((g ≫ prod.fst).app (op T) (𝟙 T)).1)
        (M_to_S.naturality d.op)
      have h1 : M_to_S.app (op D) (M.map d.op ((g ≫ prod.fst).app (op T) (𝟙 T)).1) =
          d ≫ M_to_S.app (op (ι.obj T)) ((g ≫ prod.fst).app (op T) (𝟙 T)).1 := by
        simp
      rw [h1, ((g ≫ prod.fst).app (op T) (𝟙 T)).2]
    let a_B : yoneda.obj D_B ⟶ overBasePresheaf B hS M_to_S :=
      yonedaEquiv.symm ⟨a.app (op D) (𝟙 D), ha_to_S⟩
    have hcomm : a_B ≫ diag (overBasePresheaf B hS M_to_S) = yoneda.map d_B ≫ g := by
      apply prod.hom_ext
      · apply yonedaEquiv.injective
        apply Subtype.ext
        have hw1 := congrArg (fun φ => yonedaEquiv (φ ≫ prod.fst)) hpbD.w
        simp only [Category.assoc, diag, prod.lift_fst, Category.comp_id] at hw1 ⊢
        have hw1' : a.app (op D) (𝟙 D) = M.map d.op ((g ≫ prod.fst).app (op T) (𝟙 T)).1 := by
          simpa [g₁, yonedaEquiv] using hw1
        have h1 : (yonedaEquiv a_B).1 = M.map d.op ((g ≫ prod.fst).app (op T) (𝟙 T)).1 := by
          rw [show yonedaEquiv a_B = ⟨a.app (op D) (𝟙 D), ha_to_S⟩ from Equiv.apply_symm_apply yonedaEquiv _]
          exact hw1'
        have h2 : (yonedaEquiv (yoneda.map d_B ≫ g ≫ prod.fst)).1 =
            M.map d.op ((g ≫ prod.fst).app (op T) (𝟙 T)).1 := by
          have hd' : (ι.map d_B : D ⟶ ι.obj T) = d := hd_B
          have h2a : (yonedaEquiv (yoneda.map d_B ≫ g ≫ prod.fst)).1 =
              M.map (ι.map d_B : D ⟶ ι.obj T).op ((g ≫ prod.fst).app (op T) (𝟙 T)).1 :=
            congrArg Subtype.val (yonedaEquiv_comp_yoneda_map_eq d_B (g ≫ prod.fst))
          rwa [hd'] at h2a
        exact h1.trans h2.symm
      · apply yonedaEquiv.injective
        apply Subtype.ext
        have hw2 := congrArg (fun φ => yonedaEquiv (φ ≫ prod.snd)) hpbD.w
        simp only [Category.assoc, diag, prod.lift_snd, Category.comp_id] at hw2 ⊢
        have hw2' : a.app (op D) (𝟙 D) = M.map d.op ((g ≫ prod.snd).app (op T) (𝟙 T)).1 := by
          simpa [g₂, yonedaEquiv] using hw2
        have h1 : (yonedaEquiv a_B).1 = M.map d.op ((g ≫ prod.snd).app (op T) (𝟙 T)).1 := by
          rw [show yonedaEquiv a_B = ⟨a.app (op D) (𝟙 D), ha_to_S⟩ from Equiv.apply_symm_apply yonedaEquiv _]
          exact hw2'
        have h2 : (yonedaEquiv (yoneda.map d_B ≫ g ≫ prod.snd)).1 =
            M.map d.op ((g ≫ prod.snd).app (op T) (𝟙 T)).1 := by
          have hd' : (ι.map d_B : D ⟶ ι.obj T) = d := hd_B
          have h2a : (yonedaEquiv (yoneda.map d_B ≫ g ≫ prod.snd)).1 =
              M.map (ι.map d_B : D ⟶ ι.obj T).op ((g ≫ prod.snd).app (op T) (𝟙 T)).1 :=
            congrArg Subtype.val (yonedaEquiv_comp_yoneda_map_eq d_B (g ≫ prod.snd))
          rwa [hd'] at h2a
        exact h1.trans h2.symm
    refine ⟨D_B, d_B, a_B, IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk a_B (yoneda.map d_B) hcomm) fun s => ?_)⟩
    have hl_ex : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (x : s.pt.obj (op W)),
        ∃! l : W ⟶ D_B, l ≫ d_B = s.snd.app (op W) x ∧
          a_B.app (op W) l = s.fst.app (op W) x := by
      intro W x
      let k : W ⟶ T := s.snd.app (op W) x
      let y₀ := (s.fst.app (op W) x).1
      have hcond : yonedaEquiv.symm y₀ ≫ diag M = yoneda.map (ι.map k) ≫ prod.lift g₁ g₂ := by
        apply prod.hom_ext
        · apply yonedaEquiv.injective
          have h1 := congrArg (fun φ : s.pt ⟶ overBasePresheaf B hS M_to_S ⨯ overBasePresheaf B hS M_to_S =>
            ((φ ≫ prod.fst).app (op W) x).1) s.condition
          have h1' : y₀ = ((g ≫ prod.fst).app (op W) k).1 := by simpa [diag, k, y₀] using h1
          have h2' : ((g ≫ prod.fst).app (op W) k).1 =
              M.map (ι.map k).op ((g ≫ prod.fst).app (op T) (𝟙 T)).1 :=
            congrArg Subtype.val (natTrans_yoneda_app_eq k (g ≫ prod.fst))
          simpa [yonedaEquiv, g₁] using h1'.trans h2'
        · apply yonedaEquiv.injective
          have h1 := congrArg (fun φ : s.pt ⟶ overBasePresheaf B hS M_to_S ⨯ overBasePresheaf B hS M_to_S =>
            ((φ ≫ prod.snd).app (op W) x).1) s.condition
          have h1' : y₀ = ((g ≫ prod.snd).app (op W) k).1 := by simpa [diag, k, y₀] using h1
          have h2' : ((g ≫ prod.snd).app (op W) k).1 =
              M.map (ι.map k).op ((g ≫ prod.snd).app (op T) (𝟙 T)).1 :=
            congrArg Subtype.val (natTrans_yoneda_app_eq k (g ≫ prod.snd))
          simpa [yonedaEquiv, g₂] using h1'.trans h2'
      let l_sch : ι.obj W ⟶ D :=
        yoneda.preimage (hpbD.lift (yonedaEquiv.symm y₀) (yoneda.map (ι.map k)) hcond)
      have hl_d : l_sch ≫ d = ι.map k := yoneda.map_injective (by
        rw [Functor.map_comp, yoneda.map_preimage, hpbD.lift_snd])
      obtain ⟨l_B, hl_B⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS (X := W) (Y := D_B) l_sch (by
        change l_sch ≫ d ≫ B.inclusion.map T.hom = B.inclusion.map W.hom
        rw [← Category.assoc, hl_d]
        exact Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom k)
      refine ⟨l_B, ⟨ι.map_injective (by rw [Functor.map_comp, hl_B, hd_B]; exact hl_d), ?_⟩, ?_⟩
      · apply Subtype.ext
        have hf := congrArg yonedaEquiv
          (hpbD.lift_fst (yonedaEquiv.symm y₀) (yoneda.map (ι.map k)) hcond)
        have ha1 : yonedaEquiv (yoneda.map l_sch ≫ a) = M.map l_sch.op (a.app (op D) (𝟙 D)) := by
          have := congrArg (fun φ => φ (𝟙 D)) (a.naturality l_sch.op)
          simpa [yonedaEquiv] using this
        have hl' : (ι.map l_B : ι.obj W ⟶ D) = l_sch := hl_B
        change M.map (ι.map l_B : ι.obj W ⟶ D).op (a.app (op D) (𝟙 D)) = y₀
        rw [hl']
        exact ha1.symm.trans (by
          rw [show yoneda.map l_sch = hpbD.lift (yonedaEquiv.symm y₀) (yoneda.map (ι.map k)) hcond from
            yoneda.map_preimage _]
          exact hf.trans (Equiv.apply_symm_apply yonedaEquiv y₀))
      · rintro l' ⟨hl'd, -⟩
        apply ι.map_injective
        let l'_sch : ι.obj W ⟶ D := ι.map l'
        have hl_eq : l'_sch = l_sch := by
          rw [← cancel_mono d, hl_d]
          have h := congrArg ι.map hl'd
          have hd' : (ι.map d_B : D ⟶ ι.obj T) = d := hd_B
          rw [Functor.map_comp] at h
          change l'_sch ≫ (ι.map d_B : D ⟶ ι.obj T) = ι.map k at h
          rwa [hd'] at h
        exact hl_eq.trans hl_B.symm
    refine ⟨{
      app := fun W => TypeCat.ofHom fun x => (hl_ex W.unop x).choose
      naturality := fun {W₁ W₂} f => by
        ext x
        change (hl_ex W₂.unop (s.pt.map f x)).choose = f.unop ≫ (hl_ex W₁.unop x).choose
        refine ((hl_ex W₂.unop (s.pt.map f x)).choose_spec.2
          (f.unop ≫ (hl_ex W₁.unop x).choose) ?_).symm
        have h1 := (hl_ex W₁.unop x).choose_spec.1
        have hn1 := congrArg (fun φ => φ x) (s.snd.naturality f)
        have hn2 := congrArg (fun φ => φ x) (s.fst.naturality f)
        refine ⟨by rw [Category.assoc, h1.1]; exact hn1.symm, ?_⟩
        have ha_nat := congrArg (fun φ => φ (hl_ex W₁.unop x).choose) (a_B.naturality f)
        have ha' : a_B.app W₂ (f.unop ≫ (hl_ex W₁.unop x).choose) =
            (overBasePresheaf B hS M_to_S).map f (a_B.app W₁ (hl_ex W₁.unop x).choose) := by
          simpa using ha_nat
        rw [ha', h1.2]
        exact hn2.symm }, ?_, ?_, fun {m} hm₁ hm₂ => ?_⟩
    · ext W x; exact (hl_ex W.unop x).choose_spec.1.2
    · ext W x; exact (hl_ex W.unop x).choose_spec.1.1
    · ext W x
      exact (hl_ex W.unop x).choose_spec.2 (m.app W x)
        ⟨congrArg (fun φ => φ.app W x) hm₂, congrArg (fun φ => φ.app W x) hm₁⟩
  -- 3. `q_MB` is representable by étale surjective morphisms.
  have hq_pb_site : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (g : yoneda.obj T ⟶ overBasePresheaf B hS M_to_S),
      ∃ (P_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (pT : P_B ⟶ T) (pU : yoneda.obj P_B ⟶ yoneda.obj U_MB),
        IsPullback pU (yoneda.map pT) q_MB g ∧ Etale (ι.map pT) ∧ Surjective (ι.map pT) := by
    intro T g
    let g_sch : yoneda.obj (ι.obj T) ⟶ M := yonedaEquiv.symm (g.app (op T) (𝟙 T)).1
    obtain ⟨P, pT_sch, pU_y, hpbP⟩ := hq_et.1 g_sch
    have hEt_pT : Etale pT_sch := hq_et.2 g_sch pU_y pT_sch hpbP
    have hSurj_pT : Surjective pT_sch := hq_surj.2 g_sch pU_y pT_sch hpbP
    let pU_sch : P ⟶ U_M.left := yoneda.preimage pU_y
    have hpU_y : yoneda.map pU_sch = pU_y := yoneda.map_preimage pU_y
    let m : P ⟶ pullback (terminal.from U_M.left) (terminal.from (ι.obj T)) :=
      pullback.lift pU_sch pT_sch (terminal.hom_ext _ _)
    have hm_mono : Mono m := ⟨fun {Z} f₁ f₂ hf => by
      apply yoneda.map_injective
      refine hpbP.hom_ext ?_ ?_
      · rw [← hpU_y, ← yoneda.map_comp, ← yoneda.map_comp]
        congr 1; simpa [m, Category.assoc] using congrArg (· ≫ pullback.fst _ _) hf
      · rw [← yoneda.map_comp, ← yoneda.map_comp]
        congr 1; simpa [m, Category.assoc] using congrArg (· ≫ pullback.snd _ _) hf⟩
    have hUT_lt : (Stacks.AlgebraicGeometry.Scheme.size (pullback (terminal.from U_M.left) (terminal.from (ι.obj T)))) < B.cutoff :=
      Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hUM T.left.property
    have hP_size : B.Contains P :=
      (Stacks.AlgebraicGeometry.Scheme.size_le_of_mono m).trans_lt (max_lt
        (B.cutoff_isStrongPrelimit
          ((Stacks.AlgebraicGeometry.Scheme.mk_le_two_pow_size _).trans_lt (B.cutoff_isStrongPrelimit hUT_lt)))
        hUT_lt)
    have hpU_over : pU_sch ≫ U_M.hom = pT_sch ≫ B.inclusion.map T.hom := by
      have hw := congrArg (fun φ => yonedaEquiv (φ ≫ M_to_S)) hpbP.w
      have hL : yonedaEquiv (pU_y ≫ q_M ≫ M_to_S) = pU_sch ≫ U_M.hom := by
        rw [← hpU_y, hM_to_S, ← yoneda.map_comp]
        simp [yonedaEquiv]
      have hR : yonedaEquiv (yoneda.map pT_sch ≫ g_sch ≫ M_to_S) =
          pT_sch ≫ B.inclusion.map T.hom := by
        have hgS : g_sch ≫ M_to_S = yoneda.map (B.inclusion.map T.hom) := by
          apply yonedaEquiv.injective
          simp only [g_sch, yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
          exact (g.app (op T) (𝟙 T)).2
        rw [hgS, ← yoneda.map_comp]
        simp [yonedaEquiv]
      simp only [Category.assoc] at hw
      exact hL.symm.trans (hw.trans hR)
    let P_ov : Over S := Over.mk (pT_sch ≫ B.inclusion.map T.hom)
    let P_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS (X := P_ov) hP_size
    obtain ⟨pT, hpT⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS (X := P_B) (Y := T) pT_sch rfl
    obtain ⟨pU, hpU⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS (X := P_B) (Y := U_MB) pU_sch
      hpU_over
    have hcomm : yoneda.map pU ≫ q_MB = yoneda.map pT ≫ g := by
      apply yonedaEquiv.injective
      apply Subtype.ext
      have hw := congrArg yonedaEquiv hpbP.w
      have h1 : (yonedaEquiv (yoneda.map pU ≫ q_MB)).1 = q_M.app (op P) pU_sch := by
        have hnat := congrArg (fun φ => φ (𝟙 U_M.left)) (q_M.naturality pU_sch.op)
        have hnat' : M.map pU_sch.op (q_M.app (op U_M.left) (𝟙 U_M.left)) = q_M.app (op P) pU_sch := by
          simpa using hnat.symm
        have hpU' : (ι.map pU : P ⟶ U_M.left) = pU_sch := hpU
        change M.map (ι.map pU : P ⟶ U_M.left).op (q_M.app (op U_M.left) (𝟙 U_M.left)) = _
        rw [hpU']
        exact hnat'
      have h2 : (yonedaEquiv (yoneda.map pT ≫ g)).1 =
          M.map pT_sch.op (g.app (op T) (𝟙 T)).1 := by
        have hpT' : (ι.map pT : P ⟶ ι.obj T) = pT_sch := hpT
        have h2a : (yonedaEquiv (yoneda.map pT ≫ g)).1 =
            M.map (ι.map pT : P ⟶ ι.obj T).op (g.app (op T) (𝟙 T)).1 :=
          congrArg Subtype.val (yonedaEquiv_comp_yoneda_map_eq pT g)
        rwa [hpT'] at h2a
      have h3 : q_M.app (op P) pU_sch = M.map pT_sch.op (g.app (op T) (𝟙 T)).1 := by
        rw [← hpU_y] at hw
        simpa [g_sch, yonedaEquiv] using hw
      exact h1.trans (h3.trans h2.symm)
    refine ⟨P_B, pT, yoneda.map pU, IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk (yoneda.map pU) (yoneda.map pT) hcomm) fun s => ?_),
      by rw [show ι.map pT = pT_sch from hpT]; exact hEt_pT,
      by rw [show ι.map pT = pT_sch from hpT]; exact hSurj_pT⟩
    have hl_ex : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (x : s.pt.obj (op W)),
        ∃! l : W ⟶ P_B, l ≫ pU = s.fst.app (op W) x ∧ l ≫ pT = s.snd.app (op W) x := by
      intro W x
      let a : W ⟶ U_MB := s.fst.app (op W) x
      let b : W ⟶ T := s.snd.app (op W) x
      let aU : ι.obj W ⟶ U_M.left := ι.map a
      have hcond : yoneda.map aU ≫ q_M = yoneda.map (ι.map b) ≫ g_sch := by
        apply yonedaEquiv.injective
        have h1 := congrArg (fun φ => (φ.app (op W) x).1) s.condition
        have hL : yonedaEquiv (yoneda.map aU ≫ q_M) = ((s.fst ≫ q_MB).app (op W) x).1 := by
          have hnat := congrArg (fun φ => φ (𝟙 U_M.left)) (q_M.naturality aU.op)
          change q_M.app (op (ι.obj W)) aU = M.map aU.op (q_M.app (op U_M.left) (𝟙 U_M.left))
          simpa using hnat
        have hR : yonedaEquiv (yoneda.map (ι.map b) ≫ g_sch) = ((s.snd ≫ g).app (op W) x).1 := by
          have h1' : yonedaEquiv (yoneda.map (ι.map b) ≫ g_sch) =
              M.map (ι.map b).op (g.app (op T) (𝟙 T)).1 := by
            rw [yonedaEquiv_comp_yoneda_map_eq]
            change M.map (ι.map b).op (yonedaEquiv (yonedaEquiv.symm (g.app (op T) (𝟙 T)).1)) = _
            rw [Equiv.apply_symm_apply]
          exact h1'.trans (congrArg Subtype.val (natTrans_yoneda_app_eq b g)).symm
        exact hL.trans (h1.trans hR.symm)
      let l_sch : ι.obj W ⟶ P :=
        yoneda.preimage (hpbP.lift (yoneda.map aU) (yoneda.map (ι.map b)) hcond)
      have hl_pT : l_sch ≫ pT_sch = ι.map b := yoneda.map_injective (by
        rw [Functor.map_comp, yoneda.map_preimage, hpbP.lift_snd])
      have hl_pU : l_sch ≫ pU_sch = aU := yoneda.map_injective (by
        rw [Functor.map_comp, yoneda.map_preimage, hpU_y, hpbP.lift_fst])
      obtain ⟨l_B, hl_B⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS (X := W) (Y := P_B) l_sch (by
        change l_sch ≫ pT_sch ≫ B.inclusion.map T.hom = B.inclusion.map W.hom
        rw [← Category.assoc, hl_pT]
        exact Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom b)
      refine ⟨l_B, ⟨ι.map_injective (by
          rw [Functor.map_comp, show (ι.map l_B : ι.obj W ⟶ P) = l_sch from hl_B,
            show (ι.map pU : P ⟶ U_M.left) = pU_sch from hpU]
          exact hl_pU),
        ι.map_injective (by
          rw [Functor.map_comp, show (ι.map l_B : ι.obj W ⟶ P) = l_sch from hl_B,
            show (ι.map pT : P ⟶ ι.obj T) = pT_sch from hpT]
          exact hl_pT)⟩, ?_⟩
      rintro l' ⟨hl'1, hl'2⟩
      apply ι.map_injective
      let l'_sch : ι.obj W ⟶ P := ι.map l'
      have hl_eq : l'_sch = l_sch := by
        rw [← cancel_mono m]
        apply pullback.hom_ext
        · simp only [Category.assoc, m, pullback.lift_fst, hl_pU]
          have h := congrArg ι.map hl'1
          have hpU' : (ι.map pU : P ⟶ U_M.left) = pU_sch := hpU
          rw [Functor.map_comp] at h
          change l'_sch ≫ (ι.map pU : P ⟶ U_M.left) = _ at h
          rwa [hpU'] at h
        · simp only [Category.assoc, m, pullback.lift_snd, hl_pT]
          have h := congrArg ι.map hl'2
          have hpT' : (ι.map pT : P ⟶ ι.obj T) = pT_sch := hpT
          rw [Functor.map_comp] at h
          change l'_sch ≫ (ι.map pT : P ⟶ ι.obj T) = _ at h
          rwa [hpT'] at h
      exact hl_eq.trans hl_B.symm
    refine ⟨{
      app := fun W => TypeCat.ofHom fun x => (hl_ex W.unop x).choose
      naturality := fun {W₁ W₂} f => by
        ext x
        change (hl_ex W₂.unop (s.pt.map f x)).choose = f.unop ≫ (hl_ex W₁.unop x).choose
        refine ((hl_ex W₂.unop (s.pt.map f x)).choose_spec.2
          (f.unop ≫ (hl_ex W₁.unop x).choose) ?_).symm
        have h1 := (hl_ex W₁.unop x).choose_spec.1
        have hn1 := congrArg (fun φ => φ x) (s.fst.naturality f)
        have hn2 := congrArg (fun φ => φ x) (s.snd.naturality f)
        exact ⟨by rw [Category.assoc, h1.1]; exact hn1.symm,
          by rw [Category.assoc, h1.2]; exact hn2.symm⟩ }, ?_, ?_, fun {m'} hm₁ hm₂ => ?_⟩
    · ext W x; exact (hl_ex W.unop x).choose_spec.1.1
    · ext W x; exact (hl_ex W.unop x).choose_spec.1.2
    · ext W x
      exact (hl_ex W.unop x).choose_spec.2 (m'.app W x)
        ⟨congrArg (fun φ => φ.app W x) hm₁, congrArg (fun φ => φ.app W x) hm₂⟩
  have hqEt' : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) ι)) q_MB := by
    refine ⟨fun {T} g => ?_, fun {T} {P} g fst snd hpb => ?_⟩
    · obtain ⟨P_B, pT, pU, hpb, -, -⟩ := hq_pb_site T g
      exact ⟨P_B, pT, pU, hpb⟩
    · obtain ⟨P_B, pT, pU, hpb', hEt, -⟩ := hq_pb_site T g
      let e : P ≅ P_B := yoneda.preimageIso (hpb.isoIsPullback _ _ hpb')
      have hcomp : e.hom ≫ pT = snd := yoneda.map_injective (by
        rw [Functor.map_comp]; dsimp [e]; rw [Functor.preimageIso_hom, yoneda.map_preimage]
        exact hpb.isoIsPullback_hom_snd _ _ hpb')
      change Etale (ι.map snd)
      rw [← hcomp, Functor.map_comp]
      exact MorphismProperty.comp_mem _ _ _ (inferInstance : Etale (ι.map e.hom)) hEt
  have hqSurj' : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) ι)) q_MB := by
    refine ⟨fun {T} g => ?_, fun {T} {P} g fst snd hpb => ?_⟩
    · obtain ⟨P_B, pT, pU, hpb, -, -⟩ := hq_pb_site T g
      exact ⟨P_B, pT, pU, hpb⟩
    · obtain ⟨P_B, pT, pU, hpb', -, hSurj⟩ := hq_pb_site T g
      let e : P ≅ P_B := yoneda.preimageIso (hpb.isoIsPullback _ _ hpb')
      have hcomp : e.hom ≫ pT = snd := yoneda.map_injective (by
        rw [Functor.map_comp]; dsimp [e]; rw [Functor.preimageIso_hom, yoneda.map_preimage]
        exact hpb.isoIsPullback_hom_snd _ _ hpb')
      change Surjective (ι.map snd)
      rw [← hcomp, Functor.map_comp]
      have : Surjective (ι.map e.hom) := inferInstance
      have : Surjective (ι.map pT) := hSurj
      infer_instance
  have hqPb' : IsPullback (yoneda.map t_MB) (yoneda.map s_MB) q_MB q_MB := by
    have hcomm : yoneda.map t_MB ≫ q_MB = yoneda.map s_MB ≫ q_MB := by
      apply yonedaEquiv.injective
      apply Subtype.ext
      have hw := congrArg yonedaEquiv hq_pb.w
      have h1 : ((yonedaEquiv (yoneda.map t_MB ≫ q_MB)).1 : M.obj (op R_M.left)) =
          q_M.app (op R_M.left) t_M.left := by
        have hnat := congrArg (fun φ => φ (𝟙 U_M.left)) (q_M.naturality t_M.left.op)
        change M.map t_M.left.op (q_M.app (op U_M.left) (𝟙 U_M.left)) = _
        simpa using hnat.symm
      have h2 : ((yonedaEquiv (yoneda.map s_MB ≫ q_MB)).1 : M.obj (op R_M.left)) =
          q_M.app (op R_M.left) s_M.left := by
        have hnat := congrArg (fun φ => φ (𝟙 U_M.left)) (q_M.naturality s_M.left.op)
        change M.map s_M.left.op (q_M.app (op U_M.left) (𝟙 U_M.left)) = _
        simpa using hnat.symm
      have hmid : q_M.app (op R_M.left) t_M.left = q_M.app (op R_M.left) s_M.left := by
        simpa [yonedaEquiv] using hw
      exact h1.trans (hmid.trans h2.symm)
    refine IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk (yoneda.map t_MB) (yoneda.map s_MB) hcomm)
        fun s => ?_)
    have hl_ex : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (x : s.pt.obj (op W)),
        ∃! l : W ⟶ R_MB, l ≫ t_MB = s.fst.app (op W) x ∧ l ≫ s_MB = s.snd.app (op W) x := by
      intro W x
      let a : W ⟶ U_MB := s.fst.app (op W) x
      let b : W ⟶ U_MB := s.snd.app (op W) x
      let a_sch : ι.obj W ⟶ U_M.left := ι.map a
      let b_sch : ι.obj W ⟶ U_M.left := ι.map b
      have hcond : yoneda.map a_sch ≫ q_M = yoneda.map b_sch ≫ q_M := by
        apply yonedaEquiv.injective
        have h1 := congrArg (fun φ => (φ.app (op W) x).1) s.condition
        have hL : yonedaEquiv (yoneda.map a_sch ≫ q_M) = ((s.fst ≫ q_MB).app (op W) x).1 := by
          have hnat := congrArg (fun φ => φ (𝟙 U_M.left)) (q_M.naturality a_sch.op)
          change q_M.app (op (ι.obj W)) a_sch = M.map a_sch.op (q_M.app (op U_M.left) (𝟙 U_M.left))
          simpa using hnat
        have hR : yonedaEquiv (yoneda.map b_sch ≫ q_M) = ((s.snd ≫ q_MB).app (op W) x).1 := by
          have hnat := congrArg (fun φ => φ (𝟙 U_M.left)) (q_M.naturality b_sch.op)
          change q_M.app (op (ι.obj W)) b_sch = M.map b_sch.op (q_M.app (op U_M.left) (𝟙 U_M.left))
          simpa using hnat
        exact hL.trans (h1.trans hR.symm)
      let l_sch : ι.obj W ⟶ R_M.left :=
        yoneda.preimage (hq_pb.lift (yoneda.map a_sch) (yoneda.map b_sch) hcond)
      have hlt : l_sch ≫ t_M.left = a_sch := yoneda.map_injective (by
        rw [Functor.map_comp, yoneda.map_preimage]
        exact hq_pb.lift_fst (yoneda.map a_sch) (yoneda.map b_sch) hcond)
      have hls : l_sch ≫ s_M.left = b_sch := yoneda.map_injective (by
        rw [Functor.map_comp, yoneda.map_preimage]
        exact hq_pb.lift_snd (yoneda.map a_sch) (yoneda.map b_sch) hcond)
      obtain ⟨l_B, hl_B⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B S hS (X := W) (Y := R_MB) l_sch (by
        change l_sch ≫ R_M.hom = B.inclusion.map W.hom
        rw [← t_M.w, ← Category.assoc, hlt]
        exact Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom a)
      refine ⟨l_B, ⟨ι.map_injective (by
          rw [Functor.map_comp, show (ι.map l_B : ι.obj W ⟶ R_M.left) = l_sch from hl_B]; exact hlt),
        ι.map_injective (by
          rw [Functor.map_comp, show (ι.map l_B : ι.obj W ⟶ R_M.left) = l_sch from hl_B]; exact hls)⟩, ?_⟩
      rintro l' ⟨hl'1, hl'2⟩
      apply ι.map_injective
      let l'_sch : ι.obj W ⟶ R_M.left := ι.map l'
      have hl_eq : l'_sch = l_sch := by
        apply yoneda.map_injective
        rw [yoneda.map_preimage]
        refine hq_pb.hom_ext ?_ ?_
        · rw [hq_pb.lift_fst, ← yoneda.map_comp]
          congr 1; exact congrArg ι.map hl'1
        · rw [hq_pb.lift_snd, ← yoneda.map_comp]
          congr 1; exact congrArg ι.map hl'2
      exact hl_eq.trans hl_B.symm
    refine ⟨{
      app := fun W => TypeCat.ofHom fun x => (hl_ex W.unop x).choose
      naturality := fun {W₁ W₂} f => by
        ext x
        change (hl_ex W₂.unop (s.pt.map f x)).choose = f.unop ≫ (hl_ex W₁.unop x).choose
        refine ((hl_ex W₂.unop (s.pt.map f x)).choose_spec.2
          (f.unop ≫ (hl_ex W₁.unop x).choose) ?_).symm
        have h1 := (hl_ex W₁.unop x).choose_spec.1
        have hn1 := congrArg (fun φ => φ x) (s.fst.naturality f)
        have hn2 := congrArg (fun φ => φ x) (s.snd.naturality f)
        exact ⟨by rw [Category.assoc, h1.1]; exact hn1.symm,
          by rw [Category.assoc, h1.2]; exact hn2.symm⟩ }, ?_, ?_, fun {m'} hm₁ hm₂ => ?_⟩
    · ext W x; exact (hl_ex W.unop x).choose_spec.1.1
    · ext W x; exact (hl_ex W.unop x).choose_spec.1.2
    · ext W x
      exact (hl_ex W.unop x).choose_spec.2 (m'.app W x)
        ⟨congrArg (fun φ => φ.app W x) hm₁, congrArg (fun φ => φ.app W x) hm₂⟩
  exact ⟨⟨hsh', hdiag', U_MB, q_MB, hqSurj', hqEt'⟩, hqEt', hqSurj', hqPb'⟩

/-- Two objects of `BigFppfOver B S hS` with the same underlying scheme and structure morphism to `S`
are equal. -/
private lemma bigFppfOver_eq_of_eq {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (h1 : X.left.obj = Y.left.obj)
    (h2 : B.inclusion.map X.hom = eqToHom h1 ≫ B.inclusion.map Y.hom) : X = Y := by
  rcases X with ⟨⟨X_obj, hX⟩, ⟨⟩, xhom⟩
  rcases Y with ⟨⟨Y_obj, hY⟩, ⟨⟩, yhom⟩
  dsimp at h1 h2
  subst h1
  have hx : xhom = yhom := B.inclusion.map_injective (by simpa using h2)
  subst hx
  rfl

/-- Inclusion functor `BigFppfOver B₀ S hS₀ ⥤ BigFppfOver B' S hS'` for `B₀.cutoff ≤ B'.cutoff`. -/
private noncomputable def siteInclusionFunctor (B₀ B' : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hcut : B₀.cutoff ≤ B'.cutoff) {S : Scheme.{u}} (hS₀ : B₀.Contains S) :
    Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀ ⥤ Stacks.AlgebraicGeometry.BigFppfOver B' S (hS₀.trans_le hcut) where
  obj X :=
    Over.mk (B'.inclusion.preimage
      (X := B'.obj (X.left.property.trans_le hcut)) (Y := B'.obj (hS₀.trans_le hcut))
      (B₀.inclusion.map X.hom))
  map {X Y} f :=
    Over.homMk (B'.inclusion.preimage
      (X := B'.obj (X.left.property.trans_le hcut))
      (Y := B'.obj (Y.left.property.trans_le hcut))
      (B₀.inclusion.map f.left))
      (B'.inclusion.map_injective (by
        rw [CategoryTheory.Functor.map_comp, B'.inclusion.map_preimage]
        dsimp only [Over.mk_hom]
        rw [B'.inclusion.map_preimage, B'.inclusion.map_preimage,
          ← CategoryTheory.Functor.map_comp]
        exact congrArg B₀.inclusion.map f.w))
  map_id X := Over.OverMorphism.ext (B'.inclusion.map_injective (by
    dsimp only [Over.homMk_left, Over.id_left]
    rw [B'.inclusion.map_preimage, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl))
  map_comp f g := Over.OverMorphism.ext (B'.inclusion.map_injective (by
    dsimp only [Over.homMk_left, Over.comp_left]
    rw [CategoryTheory.Functor.map_comp, B'.inclusion.map_preimage,
      CategoryTheory.Functor.map_comp, B'.inclusion.map_preimage, B'.inclusion.map_preimage]))

private lemma siteInclusionFunctor_obj_hom (B₀ B' : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hcut : B₀.cutoff ≤ B'.cutoff) {S : Scheme.{u}} (hS₀ : B₀.Contains S)
    (X : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀) :
    B'.inclusion.map ((siteInclusionFunctor B₀ B' hcut hS₀).obj X).hom =
      B₀.inclusion.map X.hom :=
  B'.inclusion.map_preimage _

private lemma siteInclusionFunctor_obj_eq_schemeSiteObject
    (B₀ B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hcut : B₀.cutoff ≤ B'.cutoff)
    {S : Scheme.{u}} (hS₀ : B₀.Contains S)
    {X : Over S} (hX₀ : B₀.Contains X.left) :
    (siteInclusionFunctor B₀ B' hcut hS₀).obj (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hX₀) =
      Stacks.AlgebraicGeometry.Space.schemeSiteObject B' (hS₀.trans_le hcut) (hX₀.trans_le hcut) :=
  bigFppfOver_eq_of_eq rfl (by
    have h1 : B'.inclusion.map ((siteInclusionFunctor B₀ B' hcut hS₀).obj
        (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hX₀)).hom = X.hom :=
      siteInclusionFunctor_obj_hom B₀ B' hcut hS₀ _
    exact h1.trans (Category.id_comp _).symm)

private lemma siteInclusionFunctor_obj_schemeSiteObject_eq
    (B₀ B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hcut : B₀.cutoff ≤ B'.cutoff)
    {S : Scheme.{u}} (hS₀ : B₀.Contains S)
    (Z' : Stacks.AlgebraicGeometry.BigFppfOver B' S (hS₀.trans_le hcut))
    (hZ₀ : B₀.Contains ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S (hS₀.trans_le hcut)).obj Z')) :
    (siteInclusionFunctor B₀ B' hcut hS₀).obj
      (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ (X := Over.mk (B'.inclusion.map Z'.hom)) hZ₀) = Z' :=
  bigFppfOver_eq_of_eq rfl (by
    have h1 : B'.inclusion.map ((siteInclusionFunctor B₀ B' hcut hS₀).obj
        (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ (X := Over.mk (B'.inclusion.map Z'.hom)) hZ₀)).hom =
        B'.inclusion.map Z'.hom :=
      siteInclusionFunctor_obj_hom B₀ B' hcut hS₀ _
    exact h1.trans (Category.id_comp _).symm)

private lemma siteInclusionFunctor_map (B₀ B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hcut : B₀.cutoff ≤ B'.cutoff)
    {S : Scheme.{u}} (hS₀ : B₀.Contains S) {X Y : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀} (f : X ⟶ Y) :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S (hS₀.trans_le hcut)).map
        ((siteInclusionFunctor B₀ B' hcut hS₀).map f) =
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S hS₀).map f :=
  B'.inclusion.map_preimage _

private instance siteInclusionFunctor_full (B₀ B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hcut : B₀.cutoff ≤ B'.cutoff)
    {S : Scheme.{u}} (hS₀ : B₀.Contains S) :
    (siteInclusionFunctor B₀ B' hcut hS₀).Full where
  map_surjective {X Y} f :=
    ⟨Over.homMk (B₀.inclusion.preimage (X := X.left) (Y := Y.left)
        (B'.inclusion.map f.left : B₀.inclusion.obj X.left ⟶ B₀.inclusion.obj Y.left))
      (B₀.inclusion.map_injective (by
        rw [CategoryTheory.Functor.map_comp]
        have h1 : B₀.inclusion.map (B₀.inclusion.preimage (X := X.left) (Y := Y.left)
            (B'.inclusion.map f.left : B₀.inclusion.obj X.left ⟶ B₀.inclusion.obj Y.left)) =
            B'.inclusion.map f.left := B₀.inclusion.map_preimage _
        rw [h1]
        have hw := congrArg B'.inclusion.map f.w
        rw [CategoryTheory.Functor.map_comp,
          siteInclusionFunctor_obj_hom B₀ B' hcut hS₀ Y,
          siteInclusionFunctor_obj_hom B₀ B' hcut hS₀ X] at hw
        exact hw)),
      Over.OverMorphism.ext (B'.inclusion.map_injective (by
        dsimp only [siteInclusionFunctor, Over.homMk_left]
        rw [B'.inclusion.map_preimage]
        exact B₀.inclusion.map_preimage _))⟩

private instance siteInclusionFunctor_faithful (B₀ B' : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hcut : B₀.cutoff ≤ B'.cutoff) {S : Scheme.{u}} (hS₀ : B₀.Contains S) :
    (siteInclusionFunctor B₀ B' hcut hS₀).Faithful where
  map_injective {X Y} f₁ f₂ h :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S hS₀).map_injective (by
      rw [← siteInclusionFunctor_map B₀ B' hcut hS₀ f₁,
        ← siteInclusionFunctor_map B₀ B' hcut hS₀ f₂, h])

/-- Restricting an algebraic space `M'` on a larger site `B'` with étale surjective atlas
`q' : U' ⟶ M'` whose source `U'` fits inside `B₀` yields an algebraic space on `B₀`. -/
private lemma isAlgebraicSpace_restrict_site
    (B₀ B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hcut : B₀.cutoff ≤ B'.cutoff)
    {S : Scheme.{u}} (hS₀ : B₀.Contains S)
    {M' : (Stacks.AlgebraicGeometry.BigFppfOver B' S (hS₀.trans_le hcut))ᵒᵖ ⥤ Type u}
    (hM' : Stacks.AlgebraicGeometry.IsAlgebraicSpace B' S (hS₀.trans_le hcut) M')
    (U' : Stacks.AlgebraicGeometry.BigFppfOver B' S (hS₀.trans_le hcut))
    (q' : yoneda.obj U' ⟶ M')
    (hq'_et : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S (hS₀.trans_le hcut)))) q')
    (hq'_surj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S (hS₀.trans_le hcut)))) q')
    (hU'_B₀ : B₀.Contains ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S (hS₀.trans_le hcut)).obj U')) :
    Stacks.AlgebraicGeometry.IsAlgebraicSpace B₀ S hS₀ ((siteInclusionFunctor B₀ B' hcut hS₀).op ⋙ M') := by
  let hS' : B'.Contains S := hS₀.trans_le hcut
  let j := siteInclusionFunctor B₀ B' hcut hS₀
  let ι₀ := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S hS₀
  let ι' := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS'
  let J₀ := Stacks.AlgebraicGeometry.BigFppfOver.topology B₀ S hS₀
  let J' := Stacks.AlgebraicGeometry.BigFppfOver.topology B' S hS'
  let M'_res : (Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀)ᵒᵖ ⥤ Type u := j.op ⋙ M'
  have hj_map : ∀ {X Y} (f : X ⟶ Y), ι'.map (j.map f) = ι₀.map f :=
    siteInclusionFunctor_map B₀ B' hcut hS₀
  have hM'_sh' : Presieve.IsSheaf J' M' := (isSheaf_iff_isSheaf_of_type J' _).1 hM'.isSheaf
  -- 1. `M'_res` is an fppf sheaf on `B₀`.
  have hsh_res : Presheaf.IsSheaf J₀ M'_res := by
    have hcoc' : ι'.IsCocontinuous J' Scheme.fppfTopology.{u} :=
      bigFppfOver_toScheme_isCocontinuous_fppf B' S hS'
    have hcont₀ : ι₀.IsContinuous J₀ Scheme.fppfTopology.{u} :=
      bigFppfOver_toScheme_isContinuous_fppf B₀ S hS₀
    have hj_cov : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀) (R₀ : Sieve T), R₀ ∈ J₀ T →
        Sieve.functorPushforward j R₀ ∈ J' (j.obj T) := by
      intro T R₀ hR₀
      have hsch : Sieve.functorPushforward ι₀ R₀ ∈ Scheme.fppfTopology.{u} (ι₀.obj T) :=
        (CoverPreserving.of_isContinuous ι₀ J₀ Scheme.fppfTopology.{u}).cover_preserve hR₀
      let R₀_sch : Sieve (ι'.obj (j.obj T)) := Sieve.functorPushforward ι₀ R₀
      have hpb : R₀_sch.functorPullback ι' ∈ J' (j.obj T) :=
        Functor.IsCocontinuous.cover_lift (G := ι') (J := J') (K := Scheme.fppfTopology.{u}) hsch
      refine J'.superset_covering ?_ hpb
      rintro W g ⟨Z, b, a, hb, hab⟩
      obtain ⟨a', ha'⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B' S hS' (X := W) (Y := j.obj Z) a (by
        calc a ≫ B'.inclusion.map (j.obj Z).hom
            = a ≫ B₀.inclusion.map Z.hom := by rw [siteInclusionFunctor_obj_hom]
          _ = a ≫ ι₀.map b ≫ B₀.inclusion.map T.hom := by rw [Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom]
          _ = (a ≫ ι₀.map b) ≫ B₀.inclusion.map T.hom := by rw [Category.assoc]
          _ = ι'.map g ≫ B'.inclusion.map (j.obj T).hom := by
              rw [← hab, siteInclusionFunctor_obj_hom]; rfl
          _ = B'.inclusion.map W.hom := Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom g)
      exact ⟨Z, b, a', hb, ι'.map_injective (by rw [Functor.map_comp, ha', hj_map b]; exact hab)⟩
    rw [isSheaf_iff_isSheaf_of_type]
    intro T R₀ hR₀ fam hcompat
    let R' := Sieve.functorPushforward j R₀
    have hR' : R' ∈ J' (j.obj T) := hj_cov T R₀ hR₀
    let fam' : Presieve.FamilyOfElements M' R'.arrows :=
      fun W g hg =>
        let Z := hg.choose
        let b : Z ⟶ T := hg.choose_spec.choose
        let a : W ⟶ j.obj Z := hg.choose_spec.choose_spec.choose
        M'.map a.op (fam b hg.choose_spec.choose_spec.choose_spec.1)
    have hfam'_eq : ∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B' S hS'} {g : W ⟶ j.obj T} (hg : R'.arrows g)
        {Z : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀} (a : W ⟶ j.obj Z) (b : Z ⟶ T) (hb : R₀.arrows b),
        a ≫ j.map b = g → fam' g hg = M'.map a.op (fam b hb) := by
      intro W g hg Z a b hb hab
      let Z₁ := hg.choose
      let b₁ : Z₁ ⟶ T := hg.choose_spec.choose
      let a₁ : W ⟶ j.obj Z₁ := hg.choose_spec.choose_spec.choose
      have hb₁ : R₀.arrows b₁ := hg.choose_spec.choose_spec.choose_spec.1
      have hab₁ : a₁ ≫ j.map b₁ = g := hg.choose_spec.choose_spec.choose_spec.2.symm
      let P_sch := pullback (ι₀.map b₁) (ι₀.map b)
      have hP_B₀ : B₀.Contains P_sch :=
        Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ Z₁.left.property Z.left.property
      let P_ov : Over S := Over.mk (pullback.fst (ι₀.map b₁) (ι₀.map b) ≫ B₀.inclusion.map Z₁.hom)
      let P₀ : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀ := Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ (X := P_ov) hP_B₀
      obtain ⟨p₁, hp₁⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B₀ S hS₀ (X := P₀) (Y := Z₁)
        (pullback.fst (ι₀.map b₁) (ι₀.map b)) rfl
      obtain ⟨p₂, hp₂⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B₀ S hS₀ (X := P₀) (Y := Z)
        (pullback.snd (ι₀.map b₁) (ι₀.map b)) (by
          change pullback.snd _ _ ≫ B₀.inclusion.map Z.hom =
            pullback.fst _ _ ≫ B₀.inclusion.map Z₁.hom
          rw [← Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom b, ← Category.assoc, ← pullback.condition,
            Category.assoc, Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom b₁])
      have hp_eq : p₁ ≫ b₁ = p₂ ≫ b := ι₀.map_injective (by
        rw [Functor.map_comp, Functor.map_comp, hp₁, hp₂]; exact pullback.condition)
      have hW_cond : ι'.map a₁ ≫ ι₀.map b₁ = ι'.map a ≫ ι₀.map b := by
        have h1 : ι'.map (a₁ ≫ j.map b₁) = ι'.map g := congrArg ι'.map hab₁
        have h2 : ι'.map (a ≫ j.map b) = ι'.map g := congrArg ι'.map hab
        rw [Functor.map_comp, hj_map b₁] at h1
        rw [Functor.map_comp, hj_map b] at h2
        exact h1.trans h2.symm
      let l_sch : ι'.obj W ⟶ P_sch := pullback.lift (ι'.map a₁) (ι'.map a) hW_cond
      obtain ⟨l', hl'⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B' S hS' (X := W) (Y := j.obj P₀) l_sch (by
        change l_sch ≫ B'.inclusion.map (j.obj P₀).hom = B'.inclusion.map W.hom
        have h1 : B'.inclusion.map (j.obj P₀).hom =
            pullback.fst (ι₀.map b₁) (ι₀.map b) ≫ B₀.inclusion.map Z₁.hom :=
          siteInclusionFunctor_obj_hom B₀ B' hcut hS₀ P₀
        rw [h1, ← Category.assoc, show l_sch ≫ pullback.fst _ _ = ι'.map a₁ from pullback.lift_fst _ _ _]
        have h2 := Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom a₁
        rw [siteInclusionFunctor_obj_hom] at h2
        exact h2)
      have hl'1 : l' ≫ j.map p₁ = a₁ := ι'.map_injective (by
        rw [Functor.map_comp, hl', hj_map p₁, hp₁]; exact pullback.lift_fst _ _ _)
      have hl'2 : l' ≫ j.map p₂ = a := ι'.map_injective (by
        rw [Functor.map_comp, hl', hj_map p₂, hp₂]; exact pullback.lift_snd _ _ _)
      have hcomp0 : M'_res.map p₁.op (fam b₁ hb₁) = M'_res.map p₂.op (fam b hb) :=
        hcompat p₁ p₂ hb₁ hb hp_eq
      change M'.map a₁.op (fam b₁ hb₁) = M'.map a.op (fam b hb)
      rw [← hl'1, ← hl'2, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
      exact congrArg (M'.map l'.op) hcomp0
    have hcompat' : fam'.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro W₁ W₂ g k hg
      let Z₁ := hg.choose
      let b₁ : Z₁ ⟶ T := hg.choose_spec.choose
      let a₁ : W₁ ⟶ j.obj Z₁ := hg.choose_spec.choose_spec.choose
      have hb₁ : R₀.arrows b₁ := hg.choose_spec.choose_spec.choose_spec.1
      have hab₁ : a₁ ≫ j.map b₁ = g := hg.choose_spec.choose_spec.choose_spec.2.symm
      rw [hfam'_eq (R'.downward_closed hg k) (k ≫ a₁) b₁ hb₁ (by rw [Category.assoc, hab₁])]
      rw [hfam'_eq hg a₁ b₁ hb₁ hab₁]
      simp
    obtain ⟨y, hy, hy_uniq⟩ := hM'_sh' R' hR' fam' hcompat'
    refine ⟨y, fun Z b hb => ?_, fun y' hy' => hy_uniq y' fun W g hg => ?_⟩
    · have hmem : R'.arrows (j.map b) := ⟨Z, b, 𝟙 (j.obj Z), hb, (Category.id_comp _).symm⟩
      have h1 := hy (j.map b) hmem
      rw [hfam'_eq hmem (𝟙 (j.obj Z)) b hb (Category.id_comp _), op_id,
        CategoryTheory.Functor.map_id] at h1
      exact h1
    · let Z₁ := hg.choose
      let b₁ : Z₁ ⟶ T := hg.choose_spec.choose
      let a₁ : W ⟶ j.obj Z₁ := hg.choose_spec.choose_spec.choose
      have hb₁ : R₀.arrows b₁ := hg.choose_spec.choose_spec.choose_spec.1
      have hab₁ : a₁ ≫ j.map b₁ = g := hg.choose_spec.choose_spec.choose_spec.2.symm
      rw [hfam'_eq hg a₁ b₁ hb₁ hab₁, ← hy' b₁ hb₁, ← hab₁, op_comp, Functor.map_comp]
      rfl
  -- 2. `M'_res` has representable diagonal on `B₀`.
  have hdiag_res : yoneda.relativelyRepresentable (diag M'_res) := by
    intro T g
    let g' : yoneda.obj (j.obj T) ⟶ M' ⨯ M' :=
      prod.lift
        (yonedaEquiv.symm ((g ≫ prod.fst).app (op T) (𝟙 T)))
        (yonedaEquiv.symm ((g ≫ prod.snd).app (op T) (𝟙 T)))
    obtain ⟨D', d', a', hpbD'⟩ := hM'.diagonal_representable g'
    have hd'_mono_site : Mono d' := by
      have : Mono (yoneda.map d') := ⟨fun {X} f₁ f₂ hf =>
        hpbD'.hom_ext
          (by rw [← cancel_mono (diag M'), Category.assoc, Category.assoc,
            hpbD'.w, ← Category.assoc, hf, Category.assoc])
          hf⟩
      exact Functor.mono_of_mono_map yoneda inferInstance
    have hd'_mono : Mono (ι'.map d') := by
      refine ⟨fun {W} f₁ f₂ hf => ?_⟩
      let P := pullback (ι'.map d') (ι'.map d')
      have hP' : B'.Contains P := Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ D'.left.property D'.left.property
      let P_B' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS'
        (X := Over.mk (pullback.fst (ι'.map d') (ι'.map d') ≫ B'.inclusion.map D'.hom)) hP'
      obtain ⟨q₁, hq₁⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B' S hS' (X := P_B') (Y := D')
        (pullback.fst (ι'.map d') (ι'.map d')) rfl
      obtain ⟨q₂, hq₂⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B' S hS' (X := P_B') (Y := D')
        (pullback.snd (ι'.map d') (ι'.map d')) (by
          change pullback.snd _ _ ≫ B'.inclusion.map D'.hom =
            pullback.fst _ _ ≫ B'.inclusion.map D'.hom
          rw [← Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom d', ← Category.assoc, ← pullback.condition,
            Category.assoc, Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom d'])
      have hqeq : q₁ = q₂ := (cancel_mono d').1 (ι'.map_injective (by
        rw [Functor.map_comp, Functor.map_comp, hq₁, hq₂]; exact pullback.condition))
      have hfst_snd : pullback.fst (ι'.map d') (ι'.map d') = pullback.snd (ι'.map d') (ι'.map d') := by
        rw [← hq₁, ← hq₂, hqeq]
      let l := pullback.lift f₁ f₂ hf
      calc f₁ = l ≫ pullback.fst _ _ := (pullback.lift_fst _ _ _).symm
        _ = l ≫ pullback.snd _ _ := by rw [hfst_snd]
        _ = f₂ := pullback.lift_snd _ _ _
    have hD'_B₀ : B₀.Contains (ι'.obj D') :=
      (Stacks.AlgebraicGeometry.Scheme.size_le_of_mono (ι'.map d')).trans_lt (max_lt
        (B₀.cutoff_isStrongPrelimit
          ((Stacks.AlgebraicGeometry.Scheme.mk_le_two_pow_size (ι₀.obj T)).trans_lt
            (B₀.cutoff_isStrongPrelimit T.left.property)))
        T.left.property)
    let D₀ : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀ := Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀
      (X := Over.mk (B'.inclusion.map D'.hom)) hD'_B₀
    have hjD₀ : j.obj D₀ = D' := siteInclusionFunctor_obj_schemeSiteObject_eq B₀ B' hcut hS₀ D' hD'_B₀
    let eD : j.obj D₀ ≅ D' := eqToIso hjD₀
    let d₀ : D₀ ⟶ T := j.preimage (eD.hom ≫ d')
    have hjd₀ : j.map d₀ = eD.hom ≫ d' := j.map_preimage _
    let a₀ : yoneda.obj D₀ ⟶ M'_res :=
      yonedaEquiv.symm ((yoneda.map eD.hom ≫ a').app (op (j.obj D₀)) (𝟙 _))
    have hcomm_D : a₀ ≫ diag M'_res = yoneda.map d₀ ≫ g := by
      apply prod.hom_ext
      · apply yonedaEquiv.injective
        have hw1 := congrArg (fun φ => yonedaEquiv (yoneda.map eD.hom ≫ φ ≫ prod.fst)) hpbD'.w
        simp only [Category.assoc, diag, prod.lift_fst, Category.comp_id, ← yoneda.map_comp_assoc,
          ← hjd₀] at hw1
        have hnat := congrArg (fun φ => φ (𝟙 T)) ((g ≫ prod.fst).naturality d₀.op)
        have hL : yonedaEquiv (a₀ ≫ diag M'_res ≫ prod.fst) =
            yonedaEquiv (yoneda.map eD.hom ≫ a') := by simp [a₀, diag, yonedaEquiv]
        have hR : yonedaEquiv (yoneda.map d₀ ≫ g ≫ prod.fst) =
            yonedaEquiv (yoneda.map (j.map d₀) ≫ g' ≫ prod.fst) := by
          simpa [M'_res, g', yonedaEquiv] using hnat
        exact hL.trans (hw1.trans hR.symm)
      · apply yonedaEquiv.injective
        have hw2 := congrArg (fun φ => yonedaEquiv (yoneda.map eD.hom ≫ φ ≫ prod.snd)) hpbD'.w
        simp only [Category.assoc, diag, prod.lift_snd, Category.comp_id, ← yoneda.map_comp_assoc,
          ← hjd₀] at hw2
        have hnat := congrArg (fun φ => φ (𝟙 T)) ((g ≫ prod.snd).naturality d₀.op)
        have hL : yonedaEquiv (a₀ ≫ diag M'_res ≫ prod.snd) =
            yonedaEquiv (yoneda.map eD.hom ≫ a') := by simp [a₀, diag, yonedaEquiv]
        have hR : yonedaEquiv (yoneda.map d₀ ≫ g ≫ prod.snd) =
            yonedaEquiv (yoneda.map (j.map d₀) ≫ g' ≫ prod.snd) := by
          simpa [M'_res, g', yonedaEquiv] using hnat
        exact hL.trans (hw2.trans hR.symm)
    refine ⟨D₀, d₀, a₀, IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk a₀ (yoneda.map d₀) hcomm_D) fun s => ?_)⟩
    have hl_ex : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀) (x : s.pt.obj (op W)),
        ∃! l : W ⟶ D₀, l ≫ d₀ = s.snd.app (op W) x ∧ a₀.app (op W) l = s.fst.app (op W) x := by
      intro W x
      let k : W ⟶ T := s.snd.app (op W) x
      let y₀ : M'.obj (op (j.obj W)) := s.fst.app (op W) x
      let y₀_hom : yoneda.obj (j.obj W) ⟶ M' := yonedaEquiv.symm y₀
      have hcond : y₀_hom ≫ diag M' = yoneda.map (j.map k) ≫ g' := by
        apply prod.hom_ext
        · apply yonedaEquiv.injective
          have h1 := congrArg (fun φ : s.pt ⟶ M'_res ⨯ M'_res =>
            (φ ≫ prod.fst).app (op W) x) s.condition
          have h2 := congrArg (fun φ => φ (𝟙 T)) ((g ≫ prod.fst).naturality k.op)
          simp only [NatTrans.comp_app, diag] at h1
          simpa [M'_res, y₀_hom, yonedaEquiv, g', k, y₀] using h1.trans h2
        · apply yonedaEquiv.injective
          have h1 := congrArg (fun φ : s.pt ⟶ M'_res ⨯ M'_res =>
            (φ ≫ prod.snd).app (op W) x) s.condition
          have h2 := congrArg (fun φ => φ (𝟙 T)) ((g ≫ prod.snd).naturality k.op)
          simp only [NatTrans.comp_app, diag] at h1
          simpa [M'_res, y₀_hom, yonedaEquiv, g', k, y₀] using h1.trans h2
      let l' : j.obj W ⟶ D' :=
        yoneda.preimage (hpbD'.lift y₀_hom (yoneda.map (j.map k)) hcond)
      let l : W ⟶ D₀ := j.preimage (l' ≫ eD.inv)
      have hjl : j.map l = l' ≫ eD.inv := j.map_preimage _
      have hl_d : l ≫ d₀ = k := j.map_injective (by
        rw [Functor.map_comp, hjl, hjd₀, Category.assoc, Iso.inv_hom_id_assoc]
        exact yoneda.map_injective (by rw [Functor.map_comp, yoneda.map_preimage, hpbD'.lift_snd]))
      have hl_a : a₀.app (op W) l = y₀ := by
        have hf := congrArg yonedaEquiv (hpbD'.lift_fst y₀_hom (yoneda.map (j.map k)) hcond)
        have h1 : a₀.app (op W) l = yonedaEquiv (yoneda.map l' ≫ a') := by
          have hnat := congrArg (fun φ => φ (𝟙 (j.obj D₀)))
            ((yoneda.map eD.hom ≫ a').naturality (j.map l).op)
          have hcomp : yoneda.map (j.map l) ≫ yoneda.map eD.hom ≫ a' = yoneda.map l' ≫ a' := by
            rw [← yoneda.map_comp_assoc, hjl, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          change M'.map (j.map l).op ((yoneda.map eD.hom ≫ a').app (op (j.obj D₀)) (𝟙 _)) = _
          rw [← hcomp]
          simpa [yonedaEquiv] using hnat.symm
        rw [h1]
        rw [show yoneda.map l' = hpbD'.lift y₀_hom (yoneda.map (j.map k)) hcond from
          yoneda.map_preimage _]
        exact hf.trans (Equiv.apply_symm_apply yonedaEquiv y₀)
      refine ⟨l, ⟨hl_d, hl_a⟩, fun l₁ ⟨hl₁d, _⟩ => j.map_injective ?_⟩
      rw [hjl]
      rw [← cancel_mono eD.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [← cancel_mono d', Category.assoc, ← hjd₀, ← Functor.map_comp, hl₁d]
      exact (yoneda.map_injective (by rw [Functor.map_comp, yoneda.map_preimage, hpbD'.lift_snd])).symm
    refine ⟨{
      app := fun W => TypeCat.ofHom fun x => (hl_ex W.unop x).choose
      naturality := fun {W₁ W₂} f => by
        ext x
        change (hl_ex W₂.unop (s.pt.map f x)).choose = f.unop ≫ (hl_ex W₁.unop x).choose
        refine ((hl_ex W₂.unop (s.pt.map f x)).choose_spec.2
          (f.unop ≫ (hl_ex W₁.unop x).choose) ?_).symm
        have h1 := (hl_ex W₁.unop x).choose_spec.1
        have hn1 := congrArg (fun φ => φ x) (s.snd.naturality f)
        have hn2 := congrArg (fun φ => φ x) (s.fst.naturality f)
        refine ⟨by rw [Category.assoc, h1.1]; exact hn1.symm, ?_⟩
        have ha_nat := congrArg (fun φ => φ (hl_ex W₁.unop x).choose) (a₀.naturality f)
        have ha' : a₀.app W₂ (f.unop ≫ (hl_ex W₁.unop x).choose) =
            M'_res.map f (a₀.app W₁ (hl_ex W₁.unop x).choose) := by simpa using ha_nat
        rw [ha', h1.2]; exact hn2.symm }, ?_, ?_, fun {m} hm₁ hm₂ => ?_⟩
    · ext W x; exact (hl_ex W.unop x).choose_spec.1.2
    · ext W x; exact (hl_ex W.unop x).choose_spec.1.1
    · ext W x
      exact (hl_ex W.unop x).choose_spec.2 (m.app W x)
        ⟨congrArg (fun φ => φ.app W x) hm₂, congrArg (fun φ => φ.app W x) hm₁⟩
  -- 3. `M'_res` has étale surjective atlas `U'_0 ⟶ M'_res` on `B₀`.
  let U'_0 : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀ := Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀
    (X := Over.mk (B'.inclusion.map U'.hom)) hU'_B₀
  have hjU' : j.obj U'_0 = U' := siteInclusionFunctor_obj_schemeSiteObject_eq B₀ B' hcut hS₀ U' hU'_B₀
  let eU' : j.obj U'_0 ≅ U' := eqToIso hjU'
  let q'_0 : yoneda.obj U'_0 ⟶ M'_res :=
    yonedaEquiv.symm ((yoneda.map eU'.hom ≫ q').app (op (j.obj U'_0)) (𝟙 _))
  have hq'_pb : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀) (g : yoneda.obj T ⟶ M'_res),
      ∃ (P₀ : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀) (pT : P₀ ⟶ T) (pU : yoneda.obj P₀ ⟶ yoneda.obj U'_0),
        IsPullback pU (yoneda.map pT) q'_0 g ∧ Etale (ι₀.map pT) ∧ Surjective (ι₀.map pT) := by
    intro T g
    let g' : yoneda.obj (j.obj T) ⟶ M' := yonedaEquiv.symm (g.app (op T) (𝟙 T))
    obtain ⟨P', pT', pU', hpbP'⟩ := hq'_et.1 g'
    have hEt_pT' : Etale (ι'.map pT') := hq'_et.2 g' pU' pT' hpbP'
    have hSurj_pT' : Surjective (ι'.map pT') := hq'_surj.2 g' pU' pT' hpbP'
    let pU'_sch : ι'.obj P' ⟶ ι'.obj U' := ι'.map (yoneda.preimage pU')
    let m : ι'.obj P' ⟶ pullback (terminal.from (ι'.obj U')) (terminal.from (ι'.obj (j.obj T))) :=
      pullback.lift pU'_sch (ι'.map pT') (terminal.hom_ext _ _)
    have hm_mono : Mono m := ⟨fun {Z} f₁ f₂ hf => by
      let UU := pullback (B'.inclusion.map U'.hom) (B'.inclusion.map (j.obj T).hom)
      have hUU' : B'.Contains UU := Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _
        U'.left.property (j.obj T).left.property
      let UU_B' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS'
        (X := Over.mk (pullback.fst _ _ ≫ B'.inclusion.map U'.hom)) hUU'
      let mu_sch : ι'.obj P' ⟶ UU :=
        pullback.lift pU'_sch (ι'.map pT') (by
          have h1 := Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom (yoneda.preimage pU')
          have h2 := Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom pT'
          exact h1.trans h2.symm)
      obtain ⟨mu, hmu⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B' S hS' (X := P') (Y := UU_B') mu_sch (by
        change mu_sch ≫ pullback.fst _ _ ≫ B'.inclusion.map U'.hom = B'.inclusion.map P'.hom
        rw [← Category.assoc, pullback.lift_fst]
        exact Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom (yoneda.preimage pU'))
      have hmu_mono : Mono mu := ⟨fun {W} a₁ a₂ ha => by
        apply yoneda.map_injective
        refine hpbP'.hom_ext ?_ ?_
        · rw [← yoneda.map_preimage pU', ← yoneda.map_comp, ← yoneda.map_comp]
          congr 1; apply ι'.map_injective
          have hmu' : (ι'.map mu : ι'.obj P' ⟶ UU) = mu_sch := hmu
          have h1 : ι'.map a₁ ≫ mu_sch = ι'.map a₂ ≫ mu_sch := by
            have h0 := congrArg ι'.map ha
            rw [Functor.map_comp, Functor.map_comp] at h0
            change ι'.map a₁ ≫ (ι'.map mu : ι'.obj P' ⟶ UU) =
              ι'.map a₂ ≫ (ι'.map mu : ι'.obj P' ⟶ UU) at h0
            rwa [hmu'] at h0
          have h2 := congrArg (· ≫ pullback.fst (B'.inclusion.map U'.hom) (B'.inclusion.map (j.obj T).hom)) h1
          rw [Category.assoc, Category.assoc, pullback.lift_fst] at h2
          rw [Functor.map_comp, Functor.map_comp]
          exact h2
        · rw [← yoneda.map_comp, ← yoneda.map_comp]
          congr 1; apply ι'.map_injective
          have hmu' : (ι'.map mu : ι'.obj P' ⟶ UU) = mu_sch := hmu
          have h1 : ι'.map a₁ ≫ mu_sch = ι'.map a₂ ≫ mu_sch := by
            have h0 := congrArg ι'.map ha
            rw [Functor.map_comp, Functor.map_comp] at h0
            change ι'.map a₁ ≫ (ι'.map mu : ι'.obj P' ⟶ UU) =
              ι'.map a₂ ≫ (ι'.map mu : ι'.obj P' ⟶ UU) at h0
            rwa [hmu'] at h0
          have h2 := congrArg (· ≫ pullback.snd (B'.inclusion.map U'.hom) (B'.inclusion.map (j.obj T).hom)) h1
          rw [Category.assoc, Category.assoc, pullback.lift_snd] at h2
          rw [Functor.map_comp, Functor.map_comp]
          exact h2⟩
      let K := pullback mu_sch mu_sch
      have hK' : B'.Contains K := Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ P'.left.property P'.left.property
      let K_B' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS'
        (X := Over.mk (pullback.fst _ _ ≫ B'.inclusion.map P'.hom)) hK'
      obtain ⟨k₁, hk₁⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B' S hS' (X := K_B') (Y := P')
        (pullback.fst mu_sch mu_sch) rfl
      obtain ⟨k₂, hk₂⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B' S hS' (X := K_B') (Y := P')
        (pullback.snd mu_sch mu_sch) (by
          change pullback.snd _ _ ≫ B'.inclusion.map P'.hom =
            pullback.fst _ _ ≫ B'.inclusion.map P'.hom
          have hmu_hom : mu_sch ≫ (pullback.fst (B'.inclusion.map U'.hom) (B'.inclusion.map (j.obj T).hom) ≫
              B'.inclusion.map U'.hom) = B'.inclusion.map P'.hom := by
            rw [← Category.assoc, pullback.lift_fst]
            exact Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom (yoneda.preimage pU')
          rw [← hmu_hom]
          simp only [← Category.assoc]
          rw [pullback.condition])
      have hk_eq : k₁ = k₂ := (cancel_mono mu).1 (ι'.map_injective (by
        rw [Functor.map_comp, Functor.map_comp, hk₁, hk₂, hmu]; exact pullback.condition))
      have hfst_snd : pullback.fst mu_sch mu_sch = pullback.snd mu_sch mu_sch := by
        rw [← hk₁, ← hk₂, hk_eq]
      have hmf : f₁ ≫ mu_sch = f₂ ≫ mu_sch := by
        apply pullback.hom_ext
        · have h := congrArg (· ≫ pullback.fst (terminal.from (ι'.obj U')) (terminal.from (ι'.obj (j.obj T)))) hf
          rw [Category.assoc, Category.assoc] at h ⊢
          rw [pullback.lift_fst] at h ⊢
          exact h
        · have h := congrArg (· ≫ pullback.snd (terminal.from (ι'.obj U')) (terminal.from (ι'.obj (j.obj T)))) hf
          rw [Category.assoc, Category.assoc] at h ⊢
          rw [pullback.lift_snd] at h ⊢
          exact h
      let l := pullback.lift f₁ f₂ hmf
      calc f₁ = l ≫ pullback.fst _ _ := (pullback.lift_fst _ _ _).symm
        _ = l ≫ pullback.snd _ _ := by rw [hfst_snd]
        _ = f₂ := pullback.lift_snd _ _ _⟩
    have hUT_lt : (Stacks.AlgebraicGeometry.Scheme.size (pullback (terminal.from (ι'.obj U')) (terminal.from (ι'.obj (j.obj T))))) <
        B₀.cutoff := Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hU'_B₀ T.left.property
    have hP'_B₀ : B₀.Contains (ι'.obj P') :=
      (Stacks.AlgebraicGeometry.Scheme.size_le_of_mono m).trans_lt (max_lt
        (B₀.cutoff_isStrongPrelimit
          ((Stacks.AlgebraicGeometry.Scheme.mk_le_two_pow_size _).trans_lt (B₀.cutoff_isStrongPrelimit hUT_lt)))
        hUT_lt)
    let P₀ : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀ := Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀
      (X := Over.mk (B'.inclusion.map P'.hom)) hP'_B₀
    have hjP₀ : j.obj P₀ = P' := siteInclusionFunctor_obj_schemeSiteObject_eq B₀ B' hcut hS₀ P' hP'_B₀
    let eP : j.obj P₀ ≅ P' := eqToIso hjP₀
    let pT₀ : P₀ ⟶ T := j.preimage (eP.hom ≫ pT')
    have hjpT₀ : j.map pT₀ = eP.hom ≫ pT' := j.map_preimage _
    let pU₀ : P₀ ⟶ U'_0 := j.preimage (eP.hom ≫ yoneda.preimage pU' ≫ eU'.inv)
    have hjpU₀ : j.map pU₀ = eP.hom ≫ yoneda.preimage pU' ≫ eU'.inv := j.map_preimage _
    have hcomm_P : yoneda.map pU₀ ≫ q'_0 = yoneda.map pT₀ ≫ g := by
      apply yonedaEquiv.injective
      have hw := congrArg (fun φ => yonedaEquiv (yoneda.map eP.hom ≫ φ)) hpbP'.w
      have hL : yonedaEquiv (yoneda.map pU₀ ≫ q'_0) =
          yonedaEquiv (yoneda.map eP.hom ≫ pU' ≫ q') := by
        have hnat := congrArg (fun φ => φ (𝟙 (j.obj U'_0)))
          ((yoneda.map eU'.hom ≫ q').naturality (j.map pU₀).op)
        have hcomp : yoneda.map (j.map pU₀) ≫ yoneda.map eU'.hom ≫ q' =
            yoneda.map eP.hom ≫ pU' ≫ q' := by
          rw [← yoneda.map_comp_assoc, hjpU₀, Category.assoc, Category.assoc, Iso.inv_hom_id,
            Category.comp_id, yoneda.map_comp_assoc, yoneda.map_preimage]
        change M'.map (j.map pU₀).op
          ((yoneda.map eU'.hom ≫ q').app (op (j.obj U'_0)) (𝟙 _)) = _
        rw [← hcomp]
        simpa [yonedaEquiv] using hnat.symm
      have hR : yonedaEquiv (yoneda.map pT₀ ≫ g) =
          yonedaEquiv (yoneda.map eP.hom ≫ yoneda.map pT' ≫ g') := by
        have hnat := congrArg (fun φ => φ (𝟙 T)) (g.naturality pT₀.op)
        rw [← yoneda.map_comp_assoc, ← hjpT₀]
        simpa [M'_res, g', yonedaEquiv] using hnat
      exact hL.trans (hw.trans hR.symm)
    refine ⟨P₀, pT₀, yoneda.map pU₀, IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk (yoneda.map pU₀) (yoneda.map pT₀) hcomm_P) fun s => ?_),
      ?_, ?_⟩
    · have hl_ex : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀) (x : s.pt.obj (op W)),
          ∃! l : W ⟶ P₀, l ≫ pU₀ = s.fst.app (op W) x ∧ l ≫ pT₀ = s.snd.app (op W) x := by
        intro W x
        let a : W ⟶ U'_0 := s.fst.app (op W) x
        let b : W ⟶ T := s.snd.app (op W) x
        have hcond : yoneda.map (j.map a ≫ eU'.hom) ≫ q' =
            yoneda.map (j.map b) ≫ g' := by
          apply yonedaEquiv.injective
          have h1 := congrArg (fun φ => φ.app (op W) x) s.condition
          have hL : yonedaEquiv (yoneda.map (j.map a ≫ eU'.hom) ≫ q') =
              (s.fst ≫ q'_0).app (op W) x := by
            have hnat := congrArg (fun φ => φ (𝟙 (j.obj U'_0)))
              ((yoneda.map eU'.hom ≫ q').naturality (j.map a).op)
            rw [yoneda.map_comp, Category.assoc]
            simpa [M'_res, q'_0, yonedaEquiv, a] using hnat
          have hR : yonedaEquiv (yoneda.map (j.map b) ≫ g') = (s.snd ≫ g).app (op W) x := by
            have hnat := congrArg (fun φ => φ (𝟙 T)) (g.naturality b.op)
            simpa [M'_res, g', yonedaEquiv, b] using hnat.symm
          exact hL.trans (h1.trans hR.symm)
        let l' : j.obj W ⟶ P' :=
          yoneda.preimage (hpbP'.lift (yoneda.map (j.map a ≫ eU'.hom)) (yoneda.map (j.map b)) hcond)
        let l : W ⟶ P₀ := j.preimage (l' ≫ eP.inv)
        have hjl : j.map l = l' ≫ eP.inv := j.map_preimage _
        have hl1 : l ≫ pU₀ = a := j.map_injective (by
          rw [Functor.map_comp, hjl, hjpU₀, Category.assoc, Iso.inv_hom_id_assoc]
          rw [← cancel_mono eU'.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
          exact yoneda.map_injective (by
            rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage, hpbP'.lift_fst]))
        have hl2 : l ≫ pT₀ = b := j.map_injective (by
          rw [Functor.map_comp, hjl, hjpT₀, Category.assoc, Iso.inv_hom_id_assoc]
          exact yoneda.map_injective (by
            rw [Functor.map_comp, yoneda.map_preimage, hpbP'.lift_snd]))
        refine ⟨l, ⟨hl1, hl2⟩, fun l₁ ⟨hl₁1, hl₁2⟩ => j.map_injective ?_⟩
        rw [hjl, ← cancel_mono eP.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        apply yoneda.map_injective
        rw [yoneda.map_preimage]
        refine hpbP'.hom_ext ?_ ?_
        · rw [hpbP'.lift_fst, ← yoneda.map_preimage pU', ← yoneda.map_comp]
          congr 1
          have h := congrArg (fun φ => j.map φ ≫ eU'.hom) hl₁1
          simpa [Functor.map_comp, hjpU₀, Category.assoc] using h
        · rw [hpbP'.lift_snd, ← yoneda.map_comp]
          congr 1
          have h := congrArg j.map hl₁2
          simpa [Functor.map_comp, hjpT₀, Category.assoc] using h
      refine ⟨{
        app := fun W => TypeCat.ofHom fun x => (hl_ex W.unop x).choose
        naturality := fun {W₁ W₂} f => by
          ext x
          change (hl_ex W₂.unop (s.pt.map f x)).choose = f.unop ≫ (hl_ex W₁.unop x).choose
          refine ((hl_ex W₂.unop (s.pt.map f x)).choose_spec.2
            (f.unop ≫ (hl_ex W₁.unop x).choose) ?_).symm
          have h1 := (hl_ex W₁.unop x).choose_spec.1
          have hn1 := congrArg (fun φ => φ x) (s.fst.naturality f)
          have hn2 := congrArg (fun φ => φ x) (s.snd.naturality f)
          exact ⟨by rw [Category.assoc, h1.1]; exact hn1.symm,
            by rw [Category.assoc, h1.2]; exact hn2.symm⟩ }, ?_, ?_, fun {m'} hm₁ hm₂ => ?_⟩
      · ext W x; exact (hl_ex W.unop x).choose_spec.1.1
      · ext W x; exact (hl_ex W.unop x).choose_spec.1.2
      · ext W x
        exact (hl_ex W.unop x).choose_spec.2 (m'.app W x)
          ⟨congrArg (fun φ => φ.app W x) hm₁, congrArg (fun φ => φ.app W x) hm₂⟩
    · rw [← hj_map pT₀, hjpT₀, Functor.map_comp]
      exact MorphismProperty.comp_mem _ _ _ (inferInstance : Etale (ι'.map eP.hom)) hEt_pT'
    · rw [← hj_map pT₀, hjpT₀, Functor.map_comp]
      exact ⟨hSurj_pT'.1.comp (inferInstance : Surjective (ι'.map eP.hom)).1⟩
  refine ⟨hsh_res, hdiag_res, U'_0, q'_0, ?_, ?_⟩
  · refine ⟨fun {T} g => ?_, fun {T} {P} g fst snd hpb => ?_⟩
    · obtain ⟨P₀, pT, pU, hpb, -, -⟩ := hq'_pb T g
      exact ⟨P₀, pT, pU, hpb⟩
    · obtain ⟨P₀, pT, pU, hpb', -, hSurj⟩ := hq'_pb T g
      let e : P ≅ P₀ := yoneda.preimageIso (hpb.isoIsPullback _ _ hpb')
      have hcomp : e.hom ≫ pT = snd := yoneda.map_injective (by
        rw [Functor.map_comp]; dsimp [e]; rw [Functor.preimageIso_hom, yoneda.map_preimage]
        exact hpb.isoIsPullback_hom_snd _ _ hpb')
      change Surjective (ι₀.map snd)
      rw [← hcomp, Functor.map_comp]
      exact ⟨hSurj.1.comp (inferInstance : Surjective (ι₀.map e.hom)).1⟩
  · refine ⟨fun {T} g => ?_, fun {T} {P} g fst snd hpb => ?_⟩
    · obtain ⟨P₀, pT, pU, hpb, -, -⟩ := hq'_pb T g
      exact ⟨P₀, pT, pU, hpb⟩
    · obtain ⟨P₀, pT, pU, hpb', hEt, -⟩ := hq'_pb T g
      let e : P ≅ P₀ := yoneda.preimageIso (hpb.isoIsPullback _ _ hpb')
      have hcomp : e.hom ≫ pT = snd := yoneda.map_injective (by
        rw [Functor.map_comp]; dsimp [e]; rw [Functor.preimageIso_hom, yoneda.map_preimage]
        exact hpb.isoIsPullback_hom_snd _ _ hpb')
      change Etale (ι₀.map snd)
      rw [← hcomp, Functor.map_comp]
      exact MorphismProperty.comp_mem _ _ _ (inferInstance : Etale (ι₀.map e.hom)) hEt

/-- Site-independence of the Keel–Mori coarse moduli space: given the global algebraic space
`M` over `S` reconstructed from a small Keel–Mori cover on `B₀`, its over-`S` presheaf on ANY
larger site `B' ⊇ B₀` is canonically isomorphic to ANY universal quotient `M'` on `B'` whose
étale atlas fits inside `B₀`, compatibly with `p_U`.
All parameters are kept opaque (no `G.realization` or `KeelMoriCover` in the type) so `isDefEq`
stays instant. -/
private lemma keelMori_siteIndep
    (B₀ B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hcut : B₀.cutoff ≤ B'.cutoff)
    {S : Scheme.{u}} (hS₀ : B₀.Contains S)
    (U R : Over S) (s t : R ⟶ U)
    (hU₀ : B₀.Contains U.left) (hR₀ : B₀.Contains R.left)
    {M₀ : (Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀)ᵒᵖ ⥤ Type u} (hM₀_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B₀ S hS₀ M₀)
    (φ₀ : yoneda.obj (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hU₀) ⟶ M₀)
    (hφ₀_inv : yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hR₀ hU₀ t) ≫ φ₀ =
      yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hR₀ hU₀ s) ≫ φ₀)
    (hφ₀_init : ∀ (W : Stacks.AlgebraicGeometry.AlgebraicSpaces B₀ S hS₀)
      (ψ : yoneda.obj (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hU₀) ⟶ W.obj),
      yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hR₀ hU₀ t) ≫ ψ =
        yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hR₀ hU₀ s) ≫ ψ →
      ∃! χ : M₀ ⟶ W.obj, φ₀ ≫ χ = ψ)
    {M : Scheme.{u}ᵒᵖ ⥤ Type u} (M_to_S : M ⟶ yoneda.obj S)
    (U_M R_M : Over S) (t_M s_M : R_M ⟶ U_M) (q_M : yoneda.obj U_M.left ⟶ M)
    (hM_sh : Presheaf.IsSheaf Scheme.fppfTopology.{u} M)
    (hM_diag : yoneda.relativelyRepresentable (diag M))
    (hM_to_S : q_M ≫ M_to_S = yoneda.map U_M.hom)
    (hq_et : MorphismProperty.presheaf @Etale.{u} q_M)
    (hq_surj : MorphismProperty.presheaf @Surjective.{u} q_M)
    (hq_pb : IsPullback (yoneda.map t_M.left) (yoneda.map s_M.left) q_M q_M)
    (hUM₀ : B₀.Contains U_M.left) (hRM₀ : B₀.Contains R_M.left)
    (e₀ : overBasePresheaf B₀ hS₀ M_to_S ≅ M₀)
    (p_U_val : M.obj (op U.left))
    (hpU_to_S : M_to_S.app (op U.left) p_U_val = U.hom)
    (hpU_eq₀ : ((φ₀ ≫ e₀.inv).app (op (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hU₀)) (𝟙 _)).1 = p_U_val)
    {M' : (Stacks.AlgebraicGeometry.BigFppfOver B' S (hS₀.trans_le hcut))ᵒᵖ ⥤ Type u}
    (hM'_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B' S (hS₀.trans_le hcut) M')
    (U' : Stacks.AlgebraicGeometry.BigFppfOver B' S (hS₀.trans_le hcut)) (q' : yoneda.obj U' ⟶ M')
    (hq'_et : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S (hS₀.trans_le hcut)))) q')
    (hq'_surj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S (hS₀.trans_le hcut)))) q')
    (hU'_lt_B₀ : B₀.Contains ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S (hS₀.trans_le hcut)).obj U'))
    (φ' : yoneda.obj (Stacks.AlgebraicGeometry.Space.schemeSiteObject B' (hS₀.trans_le hcut) (hU₀.trans_le hcut)) ⟶ M')
    (hφ'_inv : yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B' (hS₀.trans_le hcut) (hR₀.trans_le hcut)
        (hU₀.trans_le hcut) t) ≫ φ' =
      yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B' (hS₀.trans_le hcut) (hR₀.trans_le hcut)
        (hU₀.trans_le hcut) s) ≫ φ')
    (hφ'_init : ∀ (W : Stacks.AlgebraicGeometry.AlgebraicSpaces B' S (hS₀.trans_le hcut))
      (ψ : yoneda.obj (Stacks.AlgebraicGeometry.Space.schemeSiteObject B' (hS₀.trans_le hcut) (hU₀.trans_le hcut)) ⟶ W.obj),
      yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B' (hS₀.trans_le hcut) (hR₀.trans_le hcut)
          (hU₀.trans_le hcut) t) ≫ ψ =
        yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B' (hS₀.trans_le hcut) (hR₀.trans_le hcut)
          (hU₀.trans_le hcut) s) ≫ ψ →
      ∃! χ : M' ⟶ W.obj, φ' ≫ χ = ψ) :
    let hS' : B'.Contains S := hS₀.trans_le hcut
    let hU' : B'.Contains U.left := hU₀.trans_le hcut
    let U_B' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' hU'
    let p_U'_sec : (overBasePresheaf B' hS' M_to_S).obj (op U_B') :=
      ⟨p_U_val, hpU_to_S⟩
    ∃ e' : M' ≅ overBasePresheaf B' hS' M_to_S, φ' ≫ e'.hom = yonedaEquiv.symm p_U'_sec := by
  dsimp only
  let hS' : B'.Contains S := hS₀.trans_le hcut
  let hU' : B'.Contains U.left := hU₀.trans_le hcut
  let hR' : B'.Contains R.left := hR₀.trans_le hcut
  let U_B₀ : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀ := Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hU₀
  let R_B₀ : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀ := Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hR₀
  let t_B₀ : R_B₀ ⟶ U_B₀ := Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hR₀ hU₀ t
  let s_B₀ : R_B₀ ⟶ U_B₀ := Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hR₀ hU₀ s
  let U_B' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' hU'
  let R_B' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' hR'
  let s_B' : R_B' ⟶ U_B' := Stacks.AlgebraicGeometry.Space.schemeSiteMap B' hS' hR' hU' s
  let t_B' : R_B' ⟶ U_B' := Stacks.AlgebraicGeometry.Space.schemeSiteMap B' hS' hR' hU' t
  let p_U_sec : (overBasePresheaf B₀ hS₀ M_to_S).obj (op U_B₀) :=
    (φ₀ ≫ e₀.inv).app (op U_B₀) (𝟙 U_B₀)
  let p_U'_sec : (overBasePresheaf B' hS' M_to_S).obj (op U_B') :=
    ⟨p_U_val, hpU_to_S⟩
  let p_U' : yoneda.obj U_B' ⟶ overBasePresheaf B' hS' M_to_S := yonedaEquiv.symm p_U'_sec
  let U_M₀' : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀ := Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hUM₀
  let R_M₀' : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀ := Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hRM₀
  let t_M₀' : R_M₀' ⟶ U_M₀' := Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hRM₀ hUM₀ t_M
  let s_M₀' : R_M₀' ⟶ U_M₀' := Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hRM₀ hUM₀ s_M
  let q_M₀' : yoneda.obj U_M₀' ⟶ overBasePresheaf B₀ hS₀ M_to_S :=
    yonedaEquiv.symm ⟨q_M.app (op U_M.left) (𝟙 U_M.left), by
      have h := congrArg (fun φ => φ.app (op U_M.left) (𝟙 U_M.left)) hM_to_S
      change M_to_S.app (op U_M.left) (q_M.app (op U_M.left) (𝟙 U_M.left)) = U_M.hom
      simpa using h⟩
  obtain ⟨hAlg₀, hqEt₀, hqSurj₀, hqPb₀⟩ :=
    isAlgebraicSpace_overBasePresheaf B₀ hS₀ M_to_S U_M R_M t_M s_M q_M
      hM_sh hM_diag hM_to_S hq_et hq_surj hq_pb hUM₀ hRM₀
  obtain ⟨hAlgM', hqEtM', hqSurjM', hqPbM'⟩ :=
    isAlgebraicSpace_overBasePresheaf B' hS' M_to_S U_M R_M t_M s_M q_M
      hM_sh hM_diag hM_to_S hq_et hq_surj hq_pb
      (hUM₀.trans_le hcut) (hRM₀.trans_le hcut)
  have hpU'_inv : yoneda.map t_B' ≫ p_U' = yoneda.map s_B' ≫ p_U' := by
    apply yonedaEquiv.injective
    apply Subtype.ext
    have hinv0 := congrArg
      (fun (ψ : yoneda.obj R_B₀ ⟶ overBasePresheaf B₀ hS₀ M_to_S) => (yonedaEquiv ψ).1)
      (congrArg (· ≫ e₀.inv) hφ₀_inv)
    simp only [Category.assoc] at hinv0
    have h1 : (yonedaEquiv (yoneda.map t_B' ≫ p_U')).1 =
        (yonedaEquiv (yoneda.map t_B₀ ≫ φ₀ ≫ e₀.inv)).1 := by
      have ha : (yonedaEquiv (yoneda.map t_B' ≫ p_U')).1 = M.map t.left.op p_U_val := by
        rw [yonedaEquiv_comp_yoneda_map_eq, overBasePresheaf_map_val]
        change M.map t.left.op (yonedaEquiv (yonedaEquiv.symm p_U'_sec)).1 = _
        rw [yonedaEquiv_apply_symm]
      have hb : (yonedaEquiv (yoneda.map t_B₀ ≫ φ₀ ≫ e₀.inv)).1 = M.map t.left.op p_U_val := by
        rw [yonedaEquiv_comp_yoneda_map_eq, overBasePresheaf_map_val, hpU_eq₀]; rfl
      exact ha.trans hb.symm
    have h2 : (yonedaEquiv (yoneda.map s_B' ≫ p_U')).1 =
        (yonedaEquiv (yoneda.map s_B₀ ≫ φ₀ ≫ e₀.inv)).1 := by
      have ha : (yonedaEquiv (yoneda.map s_B' ≫ p_U')).1 = M.map s.left.op p_U_val := by
        rw [yonedaEquiv_comp_yoneda_map_eq, overBasePresheaf_map_val]
        change M.map s.left.op (yonedaEquiv (yonedaEquiv.symm p_U'_sec)).1 = _
        rw [yonedaEquiv_apply_symm]
      have hb : (yonedaEquiv (yoneda.map s_B₀ ≫ φ₀ ≫ e₀.inv)).1 = M.map s.left.op p_U_val := by
        rw [yonedaEquiv_comp_yoneda_map_eq, overBasePresheaf_map_val, hpU_eq₀]; rfl
      exact ha.trans hb.symm
    exact h1.trans (hinv0.trans h2.symm)
  -- Unique `α : M' ⟶ overBasePresheaf B' hS' M_to_S` with `φ' ≫ α = p_U'`.
  obtain ⟨α, hα, -⟩ := hφ'_init ⟨overBasePresheaf B' hS' M_to_S, hAlgM'⟩ p_U' hpU'_inv
  -- Restrict `M'` from `B'` to `B₀` along `j := siteInclusionFunctor B₀ B' hcut hS₀`.
  let j := siteInclusionFunctor B₀ B' hcut hS₀
  have hj_map : ∀ {X Y} (f : X ⟶ Y),
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map (j.map f) =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S hS₀).map f :=
    siteInclusionFunctor_map B₀ B' hcut hS₀
  let M'_res : (Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀)ᵒᵖ ⥤ Type u := j.op ⋙ M'
  have hM'_res_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B₀ S hS₀ M'_res :=
    isAlgebraicSpace_restrict_site B₀ B' hcut hS₀ hM'_alg U' q' hq'_et hq'_surj hU'_lt_B₀
  -- Compare `M₀` and `M'_res` on `B₀` via `hφ₀_init`.
  have hjU : j.obj U_B₀ = U_B' := siteInclusionFunctor_obj_eq_schemeSiteObject B₀ B' hcut hS₀ hU₀
  have hjR : j.obj R_B₀ = R_B' := siteInclusionFunctor_obj_eq_schemeSiteObject B₀ B' hcut hS₀ hR₀
  let eJU : j.obj U_B₀ ≅ U_B' := eqToIso hjU
  let eJR : j.obj R_B₀ ≅ R_B' := eqToIso hjR
  have hj_t : j.map t_B₀ ≫ eJU.hom = eJR.hom ≫ t_B' :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map_injective (by
      simp only [Functor.map_comp, hj_map]
      have h1 : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B' S hS'} (h : X = Y),
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map (eqToIso h).hom =
            eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').obj h) := by rintro X _ rfl; simp
      rw [h1, h1]
      change t.left ≫ eqToHom rfl = eqToHom rfl ≫ t.left; simp)
  have hj_s : j.map s_B₀ ≫ eJU.hom = eJR.hom ≫ s_B' :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map_injective (by
      simp only [Functor.map_comp, hj_map]
      have h1 : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B' S hS'} (h : X = Y),
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map (eqToIso h).hom =
            eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').obj h) := by rintro X _ rfl; simp
      rw [h1, h1]
      change s.left ≫ eqToHom rfl = eqToHom rfl ≫ s.left; simp)
  let φ'_res : yoneda.obj U_B₀ ⟶ M'_res :=
    yonedaEquiv.symm ((yoneda.map eJU.hom ≫ φ').app (op (j.obj U_B₀)) (𝟙 _))
  have hφ'_res_inv : yoneda.map t_B₀ ≫ φ'_res = yoneda.map s_B₀ ≫ φ'_res := by
    apply yonedaEquiv.injective
    have h1 := congrArg (fun ψ => yonedaEquiv (yoneda.map eJR.hom ≫ ψ)) hφ'_inv
    rw [← yoneda.map_comp_assoc, ← yoneda.map_comp_assoc, ← hj_t, ← hj_s,
      yoneda.map_comp_assoc, yoneda.map_comp_assoc] at h1
    have hL : yonedaEquiv (yoneda.map t_B₀ ≫ φ'_res) =
        yonedaEquiv (yoneda.map (j.map t_B₀) ≫ yoneda.map eJU.hom ≫ φ') := by
      have hnat := congrArg (fun φ => φ (𝟙 (j.obj U_B₀)))
        ((yoneda.map eJU.hom ≫ φ').naturality (j.map t_B₀).op)
      simpa [M'_res, φ'_res, yonedaEquiv] using hnat.symm
    have hR : yonedaEquiv (yoneda.map s_B₀ ≫ φ'_res) =
        yonedaEquiv (yoneda.map (j.map s_B₀) ≫ yoneda.map eJU.hom ≫ φ') := by
      have hnat := congrArg (fun φ => φ (𝟙 (j.obj U_B₀)))
        ((yoneda.map eJU.hom ≫ φ').naturality (j.map s_B₀).op)
      simpa [M'_res, φ'_res, yonedaEquiv] using hnat.symm
    exact hL.trans (h1.trans hR.symm)
  obtain ⟨β₀, hβ₀, -⟩ := hφ₀_init ⟨M'_res, hM'_res_alg⟩ φ'_res hφ'_res_inv
  -- Extend `e₀.hom ≫ β₀ : overBasePresheaf B₀ hS₀ M_to_S ⟶ M'_res` to `β`.
  let U_MB' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' (hUM₀.trans_le hcut)
  let R_MB' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' (hRM₀.trans_le hcut)
  have hjUM : j.obj U_M₀' = U_MB' := siteInclusionFunctor_obj_eq_schemeSiteObject B₀ B' hcut hS₀ hUM₀
  have hjRM : j.obj R_M₀' = R_MB' := siteInclusionFunctor_obj_eq_schemeSiteObject B₀ B' hcut hS₀ hRM₀
  let eJUM : j.obj U_M₀' ≅ U_MB' := eqToIso hjUM
  let eJRM : j.obj R_M₀' ≅ R_MB' := eqToIso hjRM
  let t_MB' : R_MB' ⟶ U_MB' :=
    Stacks.AlgebraicGeometry.Space.schemeSiteMap B' hS' (hRM₀.trans_le hcut) (hUM₀.trans_le hcut) t_M
  let s_MB' : R_MB' ⟶ U_MB' :=
    Stacks.AlgebraicGeometry.Space.schemeSiteMap B' hS' (hRM₀.trans_le hcut) (hUM₀.trans_le hcut) s_M
  have hj_tM : j.map t_M₀' ≫ eJUM.hom = eJRM.hom ≫ t_MB' :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map_injective (by
      simp only [Functor.map_comp, hj_map]
      have h1 : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B' S hS'} (h : X = Y),
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map (eqToIso h).hom =
            eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').obj h) := by rintro X _ rfl; simp
      rw [h1, h1]
      change t_M.left ≫ eqToHom rfl = eqToHom rfl ≫ t_M.left; simp)
  have hj_sM : j.map s_M₀' ≫ eJUM.hom = eJRM.hom ≫ s_MB' :=
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map_injective (by
      simp only [Functor.map_comp, hj_map]
      have h1 : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B' S hS'} (h : X = Y),
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map (eqToIso h).hom =
            eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').obj h) := by rintro X _ rfl; simp
      rw [h1, h1]
      change s_M.left ≫ eqToHom rfl = eqToHom rfl ≫ s_M.left; simp)
  let β_U : yoneda.obj U_MB' ⟶ M' :=
    yonedaEquiv.symm (M'.map eJUM.inv.op
      ((q_M₀' ≫ e₀.hom ≫ β₀).app (op U_M₀') (𝟙 U_M₀')))
  have hβ_U_inv : yoneda.map t_MB' ≫ β_U = yoneda.map s_MB' ≫ β_U := by
    apply yonedaEquiv.injective
    have h0 := congrArg (fun ψ => ψ.app (op R_M₀') (𝟙 R_M₀'))
      (show yoneda.map t_M₀' ≫ q_M₀' ≫ e₀.hom ≫ β₀ = yoneda.map s_M₀' ≫ q_M₀' ≫ e₀.hom ≫ β₀ by
        rw [← Category.assoc (yoneda.map t_M₀'), ← Category.assoc (yoneda.map s_M₀'), hqPb₀.w])
    have hnt := congrArg (fun φ => φ (𝟙 U_M₀')) ((q_M₀' ≫ e₀.hom ≫ β₀).naturality t_M₀'.op)
    have hns := congrArg (fun φ => φ (𝟙 U_M₀')) ((q_M₀' ≫ e₀.hom ≫ β₀).naturality s_M₀'.op)
    have hEqM : M'.map (j.map t_M₀').op
          ((q_M₀' ≫ e₀.hom ≫ β₀).app (op U_M₀') (𝟙 U_M₀')) =
        M'.map (j.map s_M₀').op
          ((q_M₀' ≫ e₀.hom ≫ β₀).app (op U_M₀') (𝟙 U_M₀')) := by
      simpa [M'_res] using hnt.symm.trans (h0.trans hns)
    have h1 : yonedaEquiv (yoneda.map t_MB' ≫ β_U) =
        M'.map eJRM.inv.op (M'.map (j.map t_M₀').op
          ((q_M₀' ≫ e₀.hom ≫ β₀).app (op U_M₀') (𝟙 U_M₀'))) := by
      have hcomp : t_MB' ≫ eJUM.inv = eJRM.inv ≫ j.map t_M₀' := by
        rw [Iso.comp_inv_eq, Category.assoc, hj_tM, Iso.inv_hom_id_assoc]
      change M'.map t_MB'.op (M'.map eJUM.inv.op _) = _
      rw [← Functor.map_comp_apply, ← op_comp, hcomp, op_comp, Functor.map_comp_apply]
    have h2 : yonedaEquiv (yoneda.map s_MB' ≫ β_U) =
        M'.map eJRM.inv.op (M'.map (j.map s_M₀').op
          ((q_M₀' ≫ e₀.hom ≫ β₀).app (op U_M₀') (𝟙 U_M₀'))) := by
      have hcomp : s_MB' ≫ eJUM.inv = eJRM.inv ≫ j.map s_M₀' := by
        rw [Iso.comp_inv_eq, Category.assoc, hj_sM, Iso.inv_hom_id_assoc]
      change M'.map s_MB'.op (M'.map eJUM.inv.op _) = _
      rw [← Functor.map_comp_apply, ← op_comp, hcomp, op_comp, Functor.map_comp_apply]
    rw [h1, h2, hEqM]
  obtain ⟨β, hβ, -⟩ := existsUnique_desc_of_etaleSurj_kernelPair_site B' hS'
    hqEtM' hqSurjM' hqPbM' hM'_alg.isSheaf β_U hβ_U_inv
  let jM_iso : overBasePresheaf B₀ hS₀ M_to_S ≅ j.op ⋙ overBasePresheaf B' hS' M_to_S :=
    NatIso.ofComponents (fun T =>
      { hom := TypeCat.ofHom fun m => ⟨m.1, by
          change M_to_S.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S hS₀).obj T.unop)) m.1 =
            B'.inclusion.map (j.obj T.unop).hom
          rw [siteInclusionFunctor_obj_hom]; exact m.2⟩
        inv := TypeCat.ofHom fun m => ⟨m.1, by
          have hm := m.2
          change M_to_S.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S hS₀).obj T.unop)) m.1 =
            B'.inclusion.map (j.obj T.unop).hom at hm
          rwa [siteInclusionFunctor_obj_hom] at hm⟩
        hom_inv_id := by ext m; rfl
        inv_hom_id := by ext m; rfl })
      (fun {T₁ T₂} f => by
        ext m
        apply Subtype.ext
        exact congrArg (fun g : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S hS₀).obj T₂.unop ⟶
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S hS₀).obj T₁.unop => M.map g.op m.1) (hj_map f.unop).symm)
  let q_sec : (overBasePresheaf B' hS' M_to_S).obj (op U_MB') :=
    ⟨q_M.app (op U_M.left) (𝟙 U_M.left), by
      have h := congrArg (fun φ => φ.app (op U_M.left) (𝟙 U_M.left)) hM_to_S
      change M_to_S.app (op U_M.left) (q_M.app (op U_M.left) (𝟙 U_M.left)) = U_M.hom
      simpa using h⟩
  have hM_eJUM : ∀ (x : M.obj (op U_M.left)),
      M.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map eJUM.hom).op x = x := by
    intro x
    have h1 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map eJUM.hom = 𝟙 U_M.left := by
      have h1' : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B' S hS'} (h : X = Y),
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map (eqToIso h).hom =
            eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').obj h) := by rintro X _ rfl; simp
      rw [h1']; rfl
    exact (congrArg (fun f : U_M.left ⟶ U_M.left => M.map f.op x) h1).trans
      (by rw [op_id, CategoryTheory.Functor.map_id]; rfl)
  have hq_map : (overBasePresheaf B' hS' M_to_S).map eJUM.hom.op q_sec =
      jM_iso.hom.app (op U_M₀') (q_M₀'.app (op U_M₀') (𝟙 U_M₀')) := by
    apply Subtype.ext
    rw [overBasePresheaf_map_val, hM_eJUM]
    let q_sec₀ : (overBasePresheaf B₀ hS₀ M_to_S).obj (op U_M₀') :=
      ⟨q_M.app (op U_M.left) (𝟙 U_M.left), by
        have h := congrArg (fun φ => φ.app (op U_M.left) (𝟙 U_M.left)) hM_to_S
        change M_to_S.app (op U_M.left) (q_M.app (op U_M.left) (𝟙 U_M.left)) = U_M.hom
        simpa using h⟩
    exact (congrArg Subtype.val (Equiv.apply_symm_apply yonedaEquiv q_sec₀)).symm
  have hj_β : jM_iso.hom ≫ Functor.whiskerLeft j.op β = e₀.hom ≫ β₀ := by
    refine (existsUnique_desc_of_etaleSurj_kernelPair_site B₀ hS₀ hqEt₀ hqSurj₀ hqPb₀
      hM'_res_alg.isSheaf (q_M₀' ≫ e₀.hom ≫ β₀)
      (by rw [← Category.assoc, hqPb₀.w, Category.assoc])).unique ?_ rfl
    apply yonedaEquiv.injective
    have h1 : β.app (op U_MB') q_sec =
        M'.map eJUM.inv.op ((q_M₀' ≫ e₀.hom ≫ β₀).app (op U_M₀') (𝟙 U_M₀')) := by
      have h1' := congrArg yonedaEquiv hβ
      rw [yonedaEquiv_comp] at h1'
      have hL : yonedaEquiv (yonedaEquiv.symm q_sec) = q_sec :=
        Equiv.apply_symm_apply yonedaEquiv q_sec
      have hR : yonedaEquiv β_U =
          M'.map eJUM.inv.op ((q_M₀' ≫ e₀.hom ≫ β₀).app (op U_M₀') (𝟙 U_M₀')) :=
        Equiv.apply_symm_apply yonedaEquiv _
      exact (congrArg (β.app (op U_MB')) hL.symm).trans (h1'.trans hR)
    have h2 := congrArg (fun φ => φ q_sec) (β.naturality eJUM.hom.op)
    dsimp only [CategoryTheory.types_comp_apply] at h2
    have hbeta_apply : β.app (op (j.obj U_M₀')) (jM_iso.hom.app (op U_M₀') (q_M₀'.app (op U_M₀') (𝟙 U_M₀'))) =
        M'.map eJUM.hom.op (β.app (op U_MB') q_sec) := by
      rw [← hq_map]; exact h2
    change β.app (op (j.obj U_M₀')) (jM_iso.hom.app (op U_M₀') (q_M₀'.app (op U_M₀') (𝟙 U_M₀'))) =
      (q_M₀' ≫ e₀.hom ≫ β₀).app (op U_M₀') (𝟙 U_M₀')
    rw [hbeta_apply, h1, ← Functor.map_comp_apply, ← op_comp, eJUM.hom_inv_id, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  have hM_eJU : ∀ (x : M.obj (op U.left)),
      M.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map eJU.hom).op x = x := by
    intro x
    have h1 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map eJU.hom = 𝟙 U.left := by
      have h1' : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B' S hS'} (h : X = Y),
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map (eqToIso h).hom =
            eqToHom (congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').obj h) := by rintro X _ rfl; simp
      rw [h1']; rfl
    exact (congrArg (fun f : U.left ⟶ U.left => M.map f.op x) h1).trans
      (by rw [op_id, CategoryTheory.Functor.map_id]; rfl)
  have hpU_map : (overBasePresheaf B' hS' M_to_S).map eJU.hom.op p_U'_sec =
      jM_iso.hom.app (op U_B₀) p_U_sec := by
    apply Subtype.ext
    rw [overBasePresheaf_map_val, hM_eJU]
    exact hpU_eq₀.symm
  have hpU'_β : p_U' ≫ β = φ' := by
    apply yonedaEquiv.injective
    have h1 := congrArg (fun ψ => ψ.app (op U_B₀) (𝟙 U_B₀))
      (show φ₀ ≫ e₀.inv ≫ jM_iso.hom ≫ Functor.whiskerLeft j.op β = φ'_res by
        rw [hj_β, e₀.inv_hom_id_assoc, hβ₀])
    have h2 := congrArg (fun φ => φ p_U'_sec) (β.naturality eJU.hom.op)
    dsimp only [CategoryTheory.types_comp_apply] at h2
    have h3 : M'.map eJU.hom.op (β.app (op U_B') p_U'_sec) =
        M'.map eJU.hom.op (φ'.app (op U_B') (𝟙 U_B')) := by
      have hL : M'.map eJU.hom.op (β.app (op U_B') p_U'_sec) =
          β.app (op (j.obj U_B₀)) (jM_iso.hom.app (op U_B₀) p_U_sec) := by
        rw [← hpU_map]; exact h2.symm
      have hR : M'.map eJU.hom.op (φ'.app (op U_B') (𝟙 U_B')) =
          φ'_res.app (op U_B₀) (𝟙 U_B₀) := by
        have hnat := congrArg (fun φ => φ (𝟙 U_B')) (φ'.naturality eJU.hom.op)
        simpa [φ'_res, yonedaEquiv] using hnat.symm
      exact hL.trans (h1.trans hR.symm)
    have h4 := congrArg (M'.map eJU.inv.op) h3
    simp only [← Functor.map_comp_apply, ← op_comp, eJU.inv_hom_id, op_id] at h4
    rw [CategoryTheory.Functor.map_id] at h4
    rw [yonedaEquiv_comp, show yonedaEquiv p_U' = p_U'_sec from Equiv.apply_symm_apply _ _]
    exact h4
  have hαβ : α ≫ β = 𝟙 M' :=
    (hφ'_init ⟨M', hM'_alg⟩ φ' hφ'_inv).unique
      (by rw [← Category.assoc, hα, hpU'_β]) (Category.comp_id _)
  have hβα : β ≫ α = 𝟙 (overBasePresheaf B' hS' M_to_S) := by
    have hj_βα : jM_iso.hom ≫ Functor.whiskerLeft j.op (β ≫ α) ≫ jM_iso.inv =
        𝟙 (overBasePresheaf B₀ hS₀ M_to_S) := by
      have hfix : φ₀ ≫ (e₀.inv ≫ (jM_iso.hom ≫ Functor.whiskerLeft j.op (β ≫ α) ≫ jM_iso.inv) ≫ e₀.hom) = φ₀ := by
        have hstep1 : φ₀ ≫ e₀.inv ≫ jM_iso.hom ≫ Functor.whiskerLeft j.op β = φ'_res := by
          rw [hj_β, e₀.inv_hom_id_assoc, hβ₀]
        have hstep2 : φ'_res ≫ Functor.whiskerLeft j.op α ≫ jM_iso.inv = φ₀ ≫ e₀.inv := by
          apply yonedaEquiv.injective
          have ha := congrArg yonedaEquiv hα
          rw [yonedaEquiv_comp, show yonedaEquiv p_U' = p_U'_sec from Equiv.apply_symm_apply _ _] at ha
          have hnat := congrArg (fun φ => φ (φ'.app (op U_B') (𝟙 U_B'))) (α.naturality eJU.hom.op)
          dsimp only [CategoryTheory.types_comp_apply] at hnat
          have h1 : α.app (op (j.obj U_B₀)) (φ'_res.app (op U_B₀) (𝟙 U_B₀)) =
              (overBasePresheaf B' hS' M_to_S).map eJU.hom.op (α.app (op U_B') (φ'.app (op U_B') (𝟙 U_B'))) := by
            have hn := congrArg (fun φ => φ (𝟙 U_B')) (φ'.naturality eJU.hom.op)
            have hφe : φ'_res.app (op U_B₀) (𝟙 U_B₀) =
                M'.map eJU.hom.op (φ'.app (op U_B') (𝟙 U_B')) := by
              simpa [φ'_res, yonedaEquiv] using hn
            rw [hφe]
            exact hnat
          apply Subtype.ext
          change (jM_iso.inv.app (op U_B₀) (α.app (op (j.obj U_B₀)) (φ'_res.app (op U_B₀) (𝟙 U_B₀)))).1 = p_U_sec.1
          rw [h1, show α.app (op U_B') (φ'.app (op U_B') (𝟙 U_B')) = p_U'_sec from ha, hpU_map]
          rfl
        calc φ₀ ≫ (e₀.inv ≫ (jM_iso.hom ≫ Functor.whiskerLeft j.op (β ≫ α) ≫ jM_iso.inv) ≫ e₀.hom)
            = (φ₀ ≫ e₀.inv ≫ jM_iso.hom ≫ Functor.whiskerLeft j.op β) ≫
                (Functor.whiskerLeft j.op α ≫ jM_iso.inv) ≫ e₀.hom := by
              simp only [Functor.whiskerLeft_comp, Category.assoc]
          _ = (φ'_res ≫ Functor.whiskerLeft j.op α ≫ jM_iso.inv) ≫ e₀.hom := by
              rw [hstep1, ← Category.assoc]
          _ = (φ₀ ≫ e₀.inv) ≫ e₀.hom := by rw [hstep2]
          _ = φ₀ := by rw [Category.assoc, e₀.inv_hom_id, Category.comp_id]
      have heq0 := (hφ₀_init ⟨M₀, hM₀_alg⟩ φ₀ hφ₀_inv).unique hfix (Category.comp_id _)
      calc jM_iso.hom ≫ Functor.whiskerLeft j.op (β ≫ α) ≫ jM_iso.inv
          = e₀.hom ≫ (e₀.inv ≫ (jM_iso.hom ≫ Functor.whiskerLeft j.op (β ≫ α) ≫ jM_iso.inv) ≫
              e₀.hom) ≫ e₀.inv := by simp [Category.assoc]
        _ = e₀.hom ≫ 𝟙 _ ≫ e₀.inv := by rw [heq0]
        _ = 𝟙 _ := by simp
    refine (existsUnique_desc_of_etaleSurj_kernelPair_site B' hS' hqEtM' hqSurjM' hqPbM'
      hAlgM'.isSheaf _ hqPbM'.w).unique ?_ (Category.comp_id _)
    apply yonedaEquiv.injective
    have h0 := congrArg (fun ψ => (ψ.app (op U_M₀') (q_M₀'.app (op U_M₀') (𝟙 U_M₀'))).1) hj_βα
    have h0' : (β ≫ α).app (op (j.obj U_M₀')) (jM_iso.hom.app (op U_M₀') (q_M₀'.app (op U_M₀') (𝟙 U_M₀'))) =
        jM_iso.hom.app (op U_M₀') (q_M₀'.app (op U_M₀') (𝟙 U_M₀')) :=
      Subtype.ext h0
    have hnat := congrArg (fun φ => φ q_sec) ((β ≫ α).naturality eJUM.hom.op)
    dsimp only [CategoryTheory.types_comp_apply] at hnat
    have h1 : (overBasePresheaf B' hS' M_to_S).map eJUM.hom.op ((β ≫ α).app (op U_MB') q_sec) =
        (overBasePresheaf B' hS' M_to_S).map eJUM.hom.op q_sec := by
      rw [hq_map, ← h0', ← hq_map]
      exact hnat.symm
    have h2 := congrArg ((overBasePresheaf B' hS' M_to_S).map eJUM.inv.op) h1
    simp only [← Functor.map_comp_apply, ← op_comp, eJUM.inv_hom_id, op_id] at h2
    rw [CategoryTheory.Functor.map_id] at h2
    rw [yonedaEquiv_comp]
    have hq_eq : yonedaEquiv (yonedaEquiv.symm q_sec) = q_sec :=
      Equiv.apply_symm_apply yonedaEquiv q_sec
    exact (congrArg ((β ≫ α).app (op U_MB')) hq_eq).trans (h2.trans hq_eq.symm)
  exact ⟨⟨α, β, hαβ, hβα⟩, hα⟩

/-- Two sheaves on `BigFppfOver B₀ S hS₀` with isomorphic étale surjective presentations and
matching kernel pairs are canonically isomorphic. (Kept completely opaque in `F₁, F₂` so `isDefEq`
never unfolds `overBasePresheaf` or `KeelMoriCover`.) -/
private lemma keelMori_base_iso
    (B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS₀ : B₀.Contains S)
    {F₁ F₂ : (Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀)ᵒᵖ ⥤ Type u}
    (hF₁_sh : Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B₀ S hS₀) F₁)
    (hF₂_sh : Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B₀ S hS₀) F₂)
    {U₁ R₁ : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀} {t₁ s₁ : R₁ ⟶ U₁} {q₁ : yoneda.obj U₁ ⟶ F₁}
    (hq₁_et : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S hS₀))) q₁)
    (hq₁_surj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S hS₀))) q₁)
    (hq₁_pb : IsPullback (yoneda.map t₁) (yoneda.map s₁) q₁ q₁)
    {U₂ R₂ : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀} {t₂ s₂ : R₂ ⟶ U₂} {q₂ : yoneda.obj U₂ ⟶ F₂}
    (hq₂_et : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S hS₀))) q₂)
    (hq₂_surj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S hS₀))) q₂)
    (hq₂_pb : IsPullback (yoneda.map t₂) (yoneda.map s₂) q₂ q₂)
    (eU : U₁ ≅ U₂) (eR : R₁ ≅ R₂)
    (ht : t₁ ≫ eU.hom = eR.hom ≫ t₂) (hs : s₁ ≫ eU.hom = eR.hom ≫ s₂) :
    Nonempty (F₁ ≅ F₂) := by
  obtain ⟨e_hom, he_hom, -⟩ :=
    existsUnique_desc_of_etaleSurj_kernelPair_site B₀ hS₀ hq₁_et hq₁_surj hq₁_pb hF₂_sh
      (yoneda.map eU.hom ≫ q₂)
      (by
        rw [← yoneda.map_comp_assoc, ← yoneda.map_comp_assoc, ht, hs,
          yoneda.map_comp_assoc, yoneda.map_comp_assoc, hq₂_pb.w])
  obtain ⟨e_inv, he_inv, -⟩ :=
    existsUnique_desc_of_etaleSurj_kernelPair_site B₀ hS₀ hq₂_et hq₂_surj hq₂_pb hF₁_sh
      (yoneda.map eU.inv ≫ q₁)
      (by
        have ht' : t₂ ≫ eU.inv = eR.inv ≫ t₁ := by
          rw [Iso.comp_inv_eq, Category.assoc, ht, Iso.inv_hom_id_assoc]
        have hs' : s₂ ≫ eU.inv = eR.inv ≫ s₁ := by
          rw [Iso.comp_inv_eq, Category.assoc, hs, Iso.inv_hom_id_assoc]
        rw [← yoneda.map_comp_assoc, ← yoneda.map_comp_assoc, ht', hs',
          yoneda.map_comp_assoc, yoneda.map_comp_assoc, hq₁_pb.w])
  have he_hi : e_hom ≫ e_inv = 𝟙 F₁ :=
    (existsUnique_desc_of_etaleSurj_kernelPair_site B₀ hS₀ hq₁_et hq₁_surj hq₁_pb hF₁_sh
      q₁ hq₁_pb.w).unique
      (by rw [← Category.assoc, he_hom, Category.assoc, he_inv, ← yoneda.map_comp_assoc,
        eU.hom_inv_id, yoneda.map_id, Category.id_comp])
      (Category.comp_id _)
  have he_ih : e_inv ≫ e_hom = 𝟙 F₂ :=
    (existsUnique_desc_of_etaleSurj_kernelPair_site B₀ hS₀ hq₂_et hq₂_surj hq₂_pb hF₂_sh
      q₂ hq₂_pb.w).unique
      (by rw [← Category.assoc, he_inv, Category.assoc, he_hom, ← yoneda.map_comp_assoc,
        eU.inv_hom_id, yoneda.map_id, Category.id_comp])
      (Category.comp_id _)
  exact ⟨⟨e_hom, e_inv, he_hi, he_ih⟩⟩

/-- Lift site-level initiality on every `B' ⊇ B₀` to global initiality among ALL algebraic spaces
`A : Scheme.{u}ᵒᵖ ⥤ Type u`. -/
private lemma keelMori_global_initiality
    (B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS₀ : B₀.Contains S)
    (U R : Over S) (s t : R ⟶ U) (hU₀ : B₀.Contains U.left) (hR₀ : B₀.Contains R.left)
    {M : Scheme.{u}ᵒᵖ ⥤ Type u} (M_to_S : M ⟶ yoneda.obj S)
    (U_M R_M : Over S) (t_M s_M : R_M ⟶ U_M) (q_M : yoneda.obj U_M.left ⟶ M)
    (hM_sh : Presheaf.IsSheaf Scheme.fppfTopology.{u} M)
    (hM_diag : yoneda.relativelyRepresentable (diag M))
    (hM_to_S : q_M ≫ M_to_S = yoneda.map U_M.hom)
    (hq_et : MorphismProperty.presheaf @Etale.{u} q_M)
    (hq_surj : MorphismProperty.presheaf @Surjective.{u} q_M)
    (hq_pb : IsPullback (yoneda.map t_M.left) (yoneda.map s_M.left) q_M q_M)
    (hUM₀ : B₀.Contains U_M.left) (hRM₀ : B₀.Contains R_M.left)
    (p_U_val : M.obj (op U.left)) (hpU_val_to_S : M_to_S.app (op U.left) p_U_val = U.hom)
    (hInit : ∀ (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hcut : B₀.cutoff ≤ B'.cutoff),
      let hS' : B'.Contains S := hS₀.trans_le hcut
      let hU' : B'.Contains U.left := hU₀.trans_le hcut
      let hR' : B'.Contains R.left := hR₀.trans_le hcut
      let U_B' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' hU'
      let R_B' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' hR'
      let s_B' : R_B' ⟶ U_B' := Stacks.AlgebraicGeometry.Space.schemeSiteMap B' hS' hR' hU' s
      let t_B' : R_B' ⟶ U_B' := Stacks.AlgebraicGeometry.Space.schemeSiteMap B' hS' hR' hU' t
      let p_U'_sec : (overBasePresheaf B' hS' M_to_S).obj (op U_B') :=
        ⟨p_U_val, hpU_val_to_S⟩
      ∀ (W : Stacks.AlgebraicGeometry.AlgebraicSpaces B' S hS') (ψ : yoneda.obj U_B' ⟶ W.obj),
        yoneda.map t_B' ≫ ψ = yoneda.map s_B' ≫ ψ →
        ∃! χ : overBasePresheaf B' hS' M_to_S ⟶ W.obj, yonedaEquiv.symm p_U'_sec ≫ χ = ψ)
    (A : Scheme.{u}ᵒᵖ ⥤ Type u)
    (hA_sh : Presheaf.IsSheaf Scheme.fppfTopology.{u} A)
    (hA_diag : yoneda.relativelyRepresentable (diag A))
    (hA_atlas : ∃ (U_A : Scheme.{u}) (q_A : yoneda.obj U_A ⟶ A),
      MorphismProperty.presheaf @Etale.{u} q_A ∧ MorphismProperty.presheaf @Surjective.{u} q_A)
    (φ : yoneda.obj U.left ⟶ A)
    (hφ : yoneda.map t.left ≫ φ = yoneda.map s.left ≫ φ) :
    ∃! h : M ⟶ A, (yonedaEquiv.symm p_U_val : yoneda.obj U.left ⟶ M) ≫ h = φ := by
  let p_U : yoneda.obj U.left ⟶ M := yonedaEquiv.symm p_U_val
  obtain ⟨U_A, q_A, hqA_et, hqA_surj⟩ := hA_atlas
  obtain ⟨B', hcut, hB'⟩ := exists_bigFppfSite_ge_containing B₀ ({U_A, U_A ⨯ S} : Set Scheme.{u})
  have hS' : B'.Contains S := hS₀.trans_le hcut
  have hU' : B'.Contains U.left := hU₀.trans_le hcut
  have hR' : B'.Contains R.left := hR₀.trans_le hcut
  have hUA' : B'.Contains U_A := hB' U_A (by simp)
  have hUS' : B'.Contains (U_A ⨯ S) := hB' (U_A ⨯ S) (by simp)
  let ι' := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS'
  have hA_alg' : Stacks.AlgebraicGeometry.IsAlgebraicSpace B' S hS' (ι'.op ⋙ A) :=
    isAlgebraicSpace_restrict_of_schemeAlgSpace B' hS' A hA_sh hA_diag U_A q_A hqA_et hqA_surj
      hUA' hUS'
  let U_B' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' hU'
  let R_B' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' hR'
  let s_B' : R_B' ⟶ U_B' := Stacks.AlgebraicGeometry.Space.schemeSiteMap B' hS' hR' hU' s
  let t_B' : R_B' ⟶ U_B' := Stacks.AlgebraicGeometry.Space.schemeSiteMap B' hS' hR' hU' t
  let φ' : yoneda.obj U_B' ⟶ ι'.op ⋙ A := yonedaEquiv.symm (φ.app (op U.left) (𝟙 U.left))
  have hφ'_inv : yoneda.map t_B' ≫ φ' = yoneda.map s_B' ≫ φ' := by
    apply yonedaEquiv.injective
    have h1 := congrArg yonedaEquiv hφ
    rw [yonedaEquiv_comp_yoneda_map_eq, yonedaEquiv_comp_yoneda_map_eq] at h1 ⊢
    change A.map t.left.op (yonedaEquiv (yonedaEquiv.symm (φ.app (op U.left) (𝟙 U.left)))) =
      A.map s.left.op (yonedaEquiv (yonedaEquiv.symm (φ.app (op U.left) (𝟙 U.left))))
    rw [Equiv.apply_symm_apply]
    exact h1
  obtain ⟨χ', hχ', hχ'_uniq⟩ := hInit B' hcut ⟨ι'.op ⋙ A, hA_alg'⟩ φ' hφ'_inv
  obtain ⟨-, hqEt', hqSurj', hqPb'⟩ :=
    isAlgebraicSpace_overBasePresheaf B' hS' M_to_S U_M R_M t_M s_M q_M
      hM_sh hM_diag hM_to_S hq_et hq_surj hq_pb (hUM₀.trans_le hcut) (hRM₀.trans_le hcut)
  let U_MB' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' (hUM₀.trans_le hcut)
  let R_MB' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' (hRM₀.trans_le hcut)
  let q_MB' : yoneda.obj U_MB' ⟶ overBasePresheaf B' hS' M_to_S :=
    yonedaEquiv.symm ⟨q_M.app (op U_M.left) (𝟙 U_M.left), by
      have h := congrArg (fun φ => φ.app (op U_M.left) (𝟙 U_M.left)) hM_to_S
      change M_to_S.app (op U_M.left) (q_M.app (op U_M.left) (𝟙 U_M.left)) = U_M.hom
      simpa using h⟩
  let ψ_U : yoneda.obj U_M.left ⟶ A := yonedaEquiv.symm ((q_MB' ≫ χ').app (op U_MB') (𝟙 U_MB'))
  have hψ_U_inv : yoneda.map t_M.left ≫ ψ_U = yoneda.map s_M.left ≫ ψ_U := by
    apply yonedaEquiv.injective
    have h1 := congrArg yonedaEquiv (congrArg (· ≫ χ') hqPb'.w)
    simp only [Category.assoc] at h1
    rw [yonedaEquiv_comp_yoneda_map_eq, yonedaEquiv_comp_yoneda_map_eq] at h1 ⊢
    change A.map t_M.left.op (yonedaEquiv ψ_U) = A.map s_M.left.op (yonedaEquiv ψ_U)
    rw [show yonedaEquiv ψ_U = (q_MB' ≫ χ').app (op U_MB') (𝟙 U_MB') from Equiv.apply_symm_apply _ _]
    exact h1
  obtain ⟨h, hh_q, hh_uniq⟩ :=
    existsUnique_desc_of_etaleSurj_kernelPair_scheme hq_et hq_surj hq_pb hA_sh ψ_U hψ_U_inv
  let restr (k : M ⟶ A) : overBasePresheaf B' hS' M_to_S ⟶ ι'.op ⋙ A :=
    { app := fun T => TypeCat.ofHom fun m => k.app (op (ι'.obj T.unop)) m.1
      naturality := fun {T₁ T₂} f => by
        ext m
        exact congrArg (fun φ => φ m.1) (k.naturality (ι'.map f.unop).op) }
  have hrestr_h : restr h = χ' :=
    (existsUnique_desc_of_etaleSurj_kernelPair_site B' hS' hqEt' hqSurj' hqPb'
      hA_alg'.isSheaf (q_MB' ≫ χ') (by rw [← Category.assoc, hqPb'.w, Category.assoc])).unique
      (by
        apply yonedaEquiv.injective
        have h1 : h.app (op U_M.left) (q_M.app (op U_M.left) (𝟙 U_M.left)) =
            (q_MB' ≫ χ').app (op U_MB') (𝟙 U_MB') := by
          have h1' := congrArg yonedaEquiv hh_q
          rw [yonedaEquiv_comp] at h1'
          exact h1'.trans (Equiv.apply_symm_apply yonedaEquiv _)
        rw [yonedaEquiv_comp]
        have hq_eq : yonedaEquiv q_MB' = ⟨q_M.app (op U_M.left) (𝟙 U_M.left), by
            have h := congrArg (fun ψ => ψ.app (op U_M.left) (𝟙 U_M.left)) hM_to_S
            change M_to_S.app (op U_M.left) (q_M.app (op U_M.left) (𝟙 U_M.left)) = U_M.hom
            simpa using h⟩ := Equiv.apply_symm_apply yonedaEquiv _
        exact (congrArg ((restr h).app (op U_MB')) hq_eq).trans h1)
      rfl
  let p_U'_sec : (overBasePresheaf B' hS' M_to_S).obj (op U_B') := ⟨p_U_val, hpU_val_to_S⟩
  have hph : p_U ≫ h = φ := by
    apply yonedaEquiv.injective
    have hχ'_h : yonedaEquiv.symm p_U'_sec ≫ restr h = φ' := by
      rwa [hrestr_h]
    have h1 := congrArg yonedaEquiv hχ'_h
    rw [yonedaEquiv_comp] at h1
    have hp_eq : yonedaEquiv (yonedaEquiv.symm p_U'_sec) = p_U'_sec :=
      Equiv.apply_symm_apply yonedaEquiv p_U'_sec
    have hφ'_eq : yonedaEquiv φ' = φ.app (op U.left) (𝟙 U.left) :=
      Equiv.apply_symm_apply yonedaEquiv _
    have hpU_eq : yonedaEquiv p_U = p_U_val := Equiv.apply_symm_apply yonedaEquiv p_U_val
    rw [yonedaEquiv_comp]
    exact (congrArg (h.app (op U.left)) hpU_eq).trans
      ((congrArg ((restr h).app (op U_B')) hp_eq.symm).trans (h1.trans hφ'_eq))
  refine ⟨h, hph, fun h' hh' => ?_⟩
  have hrestr_h' : restr h' = χ' := hχ'_uniq (restr h') (by
    apply yonedaEquiv.injective
    have h1 := congrArg yonedaEquiv hh'
    rw [yonedaEquiv_comp] at h1
    have hpU_eq : yonedaEquiv p_U = p_U_val := Equiv.apply_symm_apply yonedaEquiv p_U_val
    have hp_eq : yonedaEquiv (yonedaEquiv.symm p_U'_sec) = p_U'_sec :=
      Equiv.apply_symm_apply yonedaEquiv p_U'_sec
    have hφ'_eq : yonedaEquiv φ' = φ.app (op U.left) (𝟙 U.left) :=
      Equiv.apply_symm_apply yonedaEquiv _
    rw [yonedaEquiv_comp]
    exact (congrArg ((restr h').app (op U_B')) hp_eq).trans
      ((congrArg (h'.app (op U.left)) hpU_eq.symm).trans (h1.trans hφ'_eq.symm)))
  refine hh_uniq h' ?_
  apply yonedaEquiv.injective
  have h1 := congrArg yonedaEquiv (congrArg (q_MB' ≫ ·) hrestr_h')
  rw [yonedaEquiv_comp] at h1
  have hq_eq : yonedaEquiv q_MB' = ⟨q_M.app (op U_M.left) (𝟙 U_M.left), by
      have h := congrArg (fun ψ => ψ.app (op U_M.left) (𝟙 U_M.left)) hM_to_S
      change M_to_S.app (op U_M.left) (q_M.app (op U_M.left) (𝟙 U_M.left)) = U_M.hom
      simpa using h⟩ := Equiv.apply_symm_apply yonedaEquiv _
  have hψ_eq : yonedaEquiv ψ_U = (q_MB' ≫ χ').app (op U_MB') (𝟙 U_MB') :=
    Equiv.apply_symm_apply yonedaEquiv _
  rw [yonedaEquiv_comp]
  exact (congrArg ((restr h').app (op U_MB')) hq_eq.symm).trans (h1.trans hψ_eq.symm)

/-- Lift site-level geometric-point surjectivity and orbit characterization on every `B' ⊇ B₀`
to all algebraically closed fields `k : Type u`. -/
private lemma keelMori_global_geomPoints
    (B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS₀ : B₀.Contains S)
    (U R : Over S) (s t : R ⟶ U) (hU₀ : B₀.Contains U.left) (hR₀ : B₀.Contains R.left)
    {M : Scheme.{u}ᵒᵖ ⥤ Type u} (M_to_S : M ⟶ yoneda.obj S)
    (p_U_val : M.obj (op U.left)) (hpU_val_to_S : M_to_S.app (op U.left) p_U_val = U.hom)
    (hPts : ∀ (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hcut : B₀.cutoff ≤ B'.cutoff),
      let hS' : B'.Contains S := hS₀.trans_le hcut
      let hU' : B'.Contains U.left := hU₀.trans_le hcut
      let hR' : B'.Contains R.left := hR₀.trans_le hcut
      let U_B' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' hU'
      let R_B' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' hR'
      let s_B' : R_B' ⟶ U_B' := Stacks.AlgebraicGeometry.Space.schemeSiteMap B' hS' hR' hU' s
      let t_B' : R_B' ⟶ U_B' := Stacks.AlgebraicGeometry.Space.schemeSiteMap B' hS' hR' hU' t
      let p_U'_sec : (overBasePresheaf B' hS' M_to_S).obj (op U_B') :=
        ⟨p_U_val, hpU_val_to_S⟩
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (V : Stacks.AlgebraicGeometry.BigFppfOver B' S hS')
        (_eV : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').obj V ≅ Spec (.of k)),
        (∀ m : (overBasePresheaf B' hS' M_to_S).obj (op V),
          ∃ u : V ⟶ U_B', (yonedaEquiv.symm p_U'_sec).app (op V) u = m) ∧
        (∀ u₁ u₂ : V ⟶ U_B',
          (yonedaEquiv.symm p_U'_sec).app (op V) u₁ = (yonedaEquiv.symm p_U'_sec).app (op V) u₂ →
          ∃ r : V ⟶ R_B', r ≫ t_B' = u₁ ∧ r ≫ s_B' = u₂))
    (k : Type u) [Field k] [IsAlgClosed k] :
    let p_U : yoneda.obj U.left ⟶ M := yonedaEquiv.symm p_U_val
    (∀ m : M.obj (op (Spec (.of k))),
      ∃ u : Spec (.of k) ⟶ U.left, p_U.app (op (Spec (.of k))) u = m) ∧
    (∀ u₁ u₂ : Spec (.of k) ⟶ U.left,
      p_U.app (op (Spec (.of k))) u₁ = p_U.app (op (Spec (.of k))) u₂ →
      ∃ r : Spec (.of k) ⟶ R.left, r ≫ t.left = u₁ ∧ r ≫ s.left = u₂) := by
  dsimp only
  let p_U : yoneda.obj U.left ⟶ M := yonedaEquiv.symm p_U_val
  have hpU_to_S : p_U ≫ M_to_S = yoneda.map U.hom := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    dsimp only [p_U]
    rw [yonedaEquiv_apply_symm]
    exact hpU_val_to_S
  obtain ⟨B', hcut, hB'⟩ := exists_bigFppfSite_ge_containing B₀ ({Spec (.of k)} : Set Scheme.{u})
  have hS' : B'.Contains S := hS₀.trans_le hcut
  have hU' : B'.Contains U.left := hU₀.trans_le hcut
  have hR' : B'.Contains R.left := hR₀.trans_le hcut
  have hk' : B'.Contains (Spec (.of k)) := hB' (Spec (.of k)) (by simp)
  let p_U'_sec : (overBasePresheaf B' hS' M_to_S).obj (op (Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' hU')) :=
    ⟨p_U_val, hpU_val_to_S⟩
  constructor
  · intro m
    let V : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' :=
      Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' (X := Over.mk (M_to_S.app (op (Spec (.of k))) m)) hk'
    obtain ⟨hsurj', -⟩ := hPts B' hcut k V (Iso.refl _)
    obtain ⟨u, hu⟩ := hsurj' ⟨m, rfl⟩
    refine ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map u, ?_⟩
    exact congrArg Subtype.val hu
  · intro u₁ u₂ hu
    have hstr : u₁ ≫ U.hom = u₂ ≫ U.hom := by
      have h1 := congrArg (fun φ => (φ ≫ M_to_S).app (op (Spec (.of k))) (𝟙 _))
        (show yoneda.map u₁ ≫ p_U = yoneda.map u₂ ≫ p_U by
          apply yonedaEquiv.injective
          rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
          exact hu)
      simp only [Category.assoc, hpU_to_S, ← yoneda.map_comp] at h1
      simpa using h1
    let V : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' :=
      Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' (X := Over.mk (u₁ ≫ U.hom)) hk'
    obtain ⟨u₁_B, hu₁_B⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B' S hS'
      (X := V) (Y := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' hU') u₁ rfl
    obtain ⟨u₂_B, hu₂_B⟩ := Stacks.AlgebraicGeometry.BigFppfOver.exists_hom_of_comp_eq B' S hS'
      (X := V) (Y := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' hU') u₂ hstr.symm
    obtain ⟨-, horb'⟩ := hPts B' hcut k V (Iso.refl _)
    have heq_B : (yonedaEquiv.symm p_U'_sec).app (op V) u₁_B =
        (yonedaEquiv.symm p_U'_sec).app (op V) u₂_B := by
      apply Subtype.ext
      have hL : ((yonedaEquiv.symm p_U'_sec).app (op V) u₁_B).1 = p_U.app (op (Spec (.of k))) u₁ :=
        congrArg (fun f : Spec (.of k) ⟶ U.left => M.map f.op p_U_val) hu₁_B
      have hR : ((yonedaEquiv.symm p_U'_sec).app (op V) u₂_B).1 = p_U.app (op (Spec (.of k))) u₂ :=
        congrArg (fun f : Spec (.of k) ⟶ U.left => M.map f.op p_U_val) hu₂_B
      exact hL.trans (hu.trans hR.symm)
    obtain ⟨r_B, hrt_B, hrs_B⟩ := horb' u₁_B u₂_B heq_B
    refine ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map r_B, ?_, ?_⟩
    · have h := congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map hrt_B
      rw [Functor.map_comp, hu₁_B] at h; exact h
    · have h := congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').map hrs_B
      rw [Functor.map_comp, hu₂_B] at h; exact h

/-- Extract the scheme-level `IsEquivalenceRelation` from a `KeelMoriCover`. -/
private lemma keelMori_isEquivalenceRelation_of_cover
    (B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS₀ : B₀.Contains S)
    {𝒳 : AlgebraicStacks.{u, u} B₀ S hS₀} {C₀ : KeelMoriCover B₀ S hS₀ 𝒳}
    (hC₀ : C₀.IsSmall) :
    IsEquivalenceRelation
      ((Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).map (KeelMoriCover.sR hC₀)).left
      ((Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).map (KeelMoriCover.tR hC₀)).left := by
  let U_M₀ : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀ := KeelMoriCover.U hC₀
  let R_M₀ : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀ := KeelMoriCover.R hC₀
  let t_M₀ : R_M₀ ⟶ U_M₀ := KeelMoriCover.sR hC₀
  let s_M₀ : R_M₀ ⟶ U_M₀ := KeelMoriCover.tR hC₀
  let U_M : Over S := (Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).obj U_M₀
  let R_M : Over S := (Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).obj R_M₀
  let t_M : R_M ⟶ U_M := (Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).map t_M₀
  let s_M : R_M ⟶ U_M := (Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).map s_M₀
  let rel₀ := KeelMoriCover.rel hC₀
  have hrel_ov : IsEquivalenceRelation rel₀.target rel₀.source :=
    (KeelMoriCover.isEtaleEquivalenceRelation_rel hC₀).isEquivalenceRelation
  let e0 := Classical.choice hrel_ov.nonempty_equivalenceRelation
  have hsrc_ov : rel₀.source = (Over.post B₀.inclusion).map s_M₀ := prod.lift_snd _ _
  have htgt_ov : rel₀.target = (Over.post B₀.inclusion).map t_M₀ := prod.lift_fst _ _
  have hsrc : rel₀.source.left = s_M.left := congrArg Over.Hom.left hsrc_ov
  have htgt : rel₀.target.left = t_M.left := congrArg Over.Hom.left htgt_ov
  let e1 : EquivalenceRelation t_M.left s_M.left :=
    { r := e0.r.left
      reflexivity₁ := by
        have h := congrArg Over.Hom.left e0.reflexivity₁
        change e0.r.left ≫ rel₀.target.left = 𝟙 U_M.left at h
        rwa [htgt] at h
      reflexivity₂ := by
        have h := congrArg Over.Hom.left e0.reflexivity₂
        change e0.r.left ≫ rel₀.source.left = 𝟙 U_M.left at h
        rwa [hsrc] at h
      s := e0.s.left
      symmetry₁ := by
        have h := congrArg Over.Hom.left e0.symmetry₁
        change e0.s.left ≫ rel₀.target.left = rel₀.source.left at h
        rwa [htgt, hsrc] at h
      symmetry₂ := by
        have h := congrArg Over.Hom.left e0.symmetry₂
        change e0.s.left ≫ rel₀.source.left = rel₀.target.left at h
        rwa [htgt, hsrc] at h
      c := PullbackCone.mk e0.c.fst.left e0.c.snd.left (by
        have h := congrArg Over.Hom.left e0.c.condition
        change e0.c.fst.left ≫ rel₀.source.left = e0.c.snd.left ≫ rel₀.target.left at h
        rwa [htgt, hsrc] at h)
      isLimit := by
        have hpb_ov : IsPullback e0.c.fst e0.c.snd rel₀.source rel₀.target :=
          IsPullback.of_isLimit e0.isLimit
        have hpb_sch : IsPullback e0.c.fst.left e0.c.snd.left rel₀.source.left rel₀.target.left :=
          hpb_ov.map (Over.forget S)
        rw [hsrc, htgt] at hpb_sch
        exact hpb_sch.isLimit
      t := e0.t.left
      transitivity₁ := by
        have h := congrArg Over.Hom.left e0.transitivity₁
        change e0.t.left ≫ rel₀.target.left = e0.c.fst.left ≫ rel₀.target.left at h
        rwa [htgt] at h
      transitivity₂ := by
        have h := congrArg Over.Hom.left e0.transitivity₂
        change e0.t.left ≫ rel₀.source.left = e0.c.snd.left ≫ rel₀.source.left at h
        rwa [hsrc] at h
      right_cancellation := fun {W} a b ht_eq hs_eq => by
        let Wa : Over S := Over.mk (a ≫ R_M.hom)
        let a_ov : Wa ⟶ (Over.post B₀.inclusion).obj R_M₀ := Over.homMk a rfl
        let b_ov : Wa ⟶ (Over.post B₀.inclusion).obj R_M₀ := Over.homMk b (by
          change b ≫ R_M.hom = a ≫ R_M.hom
          rw [← t_M.w, ← Category.assoc, ← Category.assoc, ht_eq])
        have h := e0.right_cancellation a_ov b_ov
          (Over.OverMorphism.ext (by
            change a ≫ rel₀.target.left = b ≫ rel₀.target.left; rwa [htgt]))
          (Over.OverMorphism.ext (by
            change a ≫ rel₀.source.left = b ≫ rel₀.source.left; rwa [hsrc]))
        exact congrArg Over.Hom.left h }
  exact ⟨⟨e1⟩⟩

/-- Site-independence of initiality and geometric points for a fixed groupoid realization `G`
across every enlargement `B' ⊇ B₀`. -/
private lemma keelMori_siteIndep_of_realization
    (B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS₀ : B₀.Contains S)
    (G : Stacks.Groupoids.GroupoidScheme S) [Etale G.source.left] [Etale G.target.left]
    (hU₀ : B₀.Contains G.objects.left) (hR₀ : B₀.Contains G.arrows.left)
    (hP₀ : B₀.Contains (pullback G.source G.target).left)
    (hfin : IsFinite (pullback.lift G.target.left G.source.left
      (G.target.w.trans G.source.w.symm) : G.arrows.left ⟶ pullback G.objects.hom G.objects.hom))
    {M₀ : (Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀)ᵒᵖ ⥤ Type u} (hM₀_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B₀ S hS₀ M₀)
    (φ₀ : yoneda.obj (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hU₀) ⟶ M₀)
    (hφ₀_inv : yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hR₀ hU₀ G.target) ≫ φ₀ =
      yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hR₀ hU₀ G.source) ≫ φ₀)
    (hφ₀_init : ∀ (W : Stacks.AlgebraicGeometry.AlgebraicSpaces B₀ S hS₀)
      (ψ : yoneda.obj (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hU₀) ⟶ W.obj),
      yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hR₀ hU₀ G.target) ≫ ψ =
        yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hR₀ hU₀ G.source) ≫ ψ →
      ∃! χ : M₀ ⟶ W.obj, φ₀ ≫ χ = ψ)
    {M : Scheme.{u}ᵒᵖ ⥤ Type u} (M_to_S : M ⟶ yoneda.obj S)
    (U_M R_M : Over S) (t_M s_M : R_M ⟶ U_M) (q_M : yoneda.obj U_M.left ⟶ M)
    (hM_sh : Presheaf.IsSheaf Scheme.fppfTopology.{u} M)
    (hM_diag : yoneda.relativelyRepresentable (diag M))
    (hM_to_S : q_M ≫ M_to_S = yoneda.map U_M.hom)
    (hq_et : MorphismProperty.presheaf @Etale.{u} q_M)
    (hq_surj : MorphismProperty.presheaf @Surjective.{u} q_M)
    (hq_pb : IsPullback (yoneda.map t_M.left) (yoneda.map s_M.left) q_M q_M)
    (hUM₀ : B₀.Contains U_M.left) (hRM₀ : B₀.Contains R_M.left)
    (e₀ : overBasePresheaf B₀ hS₀ M_to_S ≅ M₀)
    (p_U_val : M.obj (op G.objects.left)) (hpU_val_to_S : M_to_S.app (op G.objects.left) p_U_val = G.objects.hom)
    (hpU_eq₀ : ((φ₀ ≫ e₀.inv).app (op (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hU₀))
      (𝟙 (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hU₀))).1 = p_U_val)
    (B' : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hcut : B₀.cutoff ≤ B'.cutoff) :
    let hS' : B'.Contains S := hS₀.trans_le hcut
    let hU' : B'.Contains G.objects.left := hU₀.trans_le hcut
    let hR' : B'.Contains G.arrows.left := hR₀.trans_le hcut
    let U_B' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' hU'
    let R_B' : Stacks.AlgebraicGeometry.BigFppfOver B' S hS' := Stacks.AlgebraicGeometry.Space.schemeSiteObject B' hS' hR'
    let s_B' : R_B' ⟶ U_B' := Stacks.AlgebraicGeometry.Space.schemeSiteMap B' hS' hR' hU' G.source
    let t_B' : R_B' ⟶ U_B' := Stacks.AlgebraicGeometry.Space.schemeSiteMap B' hS' hR' hU' G.target
    let p_U'_sec : (overBasePresheaf B' hS' M_to_S).obj (op U_B') :=
      ⟨p_U_val, hpU_val_to_S⟩
    (∀ (W : Stacks.AlgebraicGeometry.AlgebraicSpaces B' S hS') (ψ : yoneda.obj U_B' ⟶ W.obj),
      yoneda.map t_B' ≫ ψ = yoneda.map s_B' ≫ ψ →
      ∃! χ : overBasePresheaf B' hS' M_to_S ⟶ W.obj, yonedaEquiv.symm p_U'_sec ≫ χ = ψ) ∧
    (∀ (k : Type u) [Field k] [IsAlgClosed k] (V : Stacks.AlgebraicGeometry.BigFppfOver B' S hS')
      (_eV : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').obj V ≅ Spec (.of k)),
      (∀ m : (overBasePresheaf B' hS' M_to_S).obj (op V),
        ∃ u : V ⟶ U_B', (yonedaEquiv.symm p_U'_sec).app (op V) u = m) ∧
      (∀ u₁ u₂ : V ⟶ U_B',
        (yonedaEquiv.symm p_U'_sec).app (op V) u₁ = (yonedaEquiv.symm p_U'_sec).app (op V) u₂ →
        ∃ r : V ⟶ R_B', r ≫ t_B' = u₁ ∧ r ≫ s_B' = u₂)) := by
  intro hS' hU' hR' U_B' R_B' s_B' t_B' p_U'_sec
  let hP' : B'.Contains (pullback G.source G.target).left := hP₀.trans_le hcut
  let p_U' : yoneda.obj U_B' ⟶ overBasePresheaf B' hS' M_to_S := yonedaEquiv.symm p_U'_sec
  obtain ⟨C', hC', hsizeU', -, -, -, hUH', hu'⟩ :=
    exists_smallKeelMoriCover_of_realization B' hS' G hU' hR' hP' hfin
  obtain ⟨φ', hφ'_inv, hφ'_init, hφ'_pts⟩ :=
    keelMori_quotient_of_realization B' hS' G hU' hR' hP' hC' hUH' hu'
  have hU'_lt_B₀ : B₀.Contains ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B' S hS').obj (KeelMoriCover.U hC')) :=
    hsizeU'.trans_lt (B₀.cutoff_isStrongPrelimit (B₀.cutoff_isStrongPrelimit hU₀))
  obtain ⟨e', he'⟩ := keelMori_siteIndep B₀ B' hcut hS₀ G.objects G.arrows G.source G.target hU₀ hR₀
    hM₀_alg φ₀ hφ₀_inv hφ₀_init
    M_to_S U_M R_M t_M s_M q_M hM_sh hM_diag hM_to_S hq_et hq_surj hq_pb
    hUM₀ hRM₀ e₀ p_U_val hpU_val_to_S hpU_eq₀
    (KeelMoriCover.isAlgebraicSpace_Mq hC') (KeelMoriCover.U hC') (KeelMoriCover.π hC')
    (KeelMoriCover.π_etale hC') (KeelMoriCover.π_surjective hC') hU'_lt_B₀
    φ' hφ'_inv hφ'_init
  have he'_pU : φ' ≫ e'.hom = p_U' := he'
  have hpU'_inv_e : p_U' ≫ e'.inv = φ' := by
    rw [← he'_pU, Category.assoc, e'.hom_inv_id, Category.comp_id]
  constructor
  · intro W ψ hψ
    obtain ⟨χ₀, hχ₀, hχ₀_uniq⟩ := hφ'_init W ψ hψ
    refine ⟨e'.inv ≫ χ₀, ?_, fun χ' hχ' => ?_⟩
    · change p_U' ≫ e'.inv ≫ χ₀ = ψ
      rw [← Category.assoc, hpU'_inv_e, hχ₀]
    · change p_U' ≫ χ' = ψ at hχ'
      have h1 := hχ₀_uniq (e'.hom ≫ χ') (by dsimp only; rw [← Category.assoc, he'_pU, hχ'])
      calc χ' = e'.inv ≫ e'.hom ≫ χ' := by rw [Iso.inv_hom_id_assoc]
        _ = e'.inv ≫ χ₀ := by rw [h1]
  · intro k _ _ V eV
    obtain ⟨hsurj', horb'⟩ := hφ'_pts k V eV
    constructor
    · intro m
      obtain ⟨u, hu⟩ := hsurj' (e'.inv.app (op V) m)
      refine ⟨u, ?_⟩
      have h1 : p_U'.app (op V) u = e'.hom.app (op V) (φ'.app (op V) u) :=
        congrArg (fun ψ => ψ.app (op V) u) he'_pU.symm
      rw [h1, hu]
      exact congrArg (fun ψ => ψ.app (op V) m) e'.inv_hom_id
    · intro u₁ u₂ hu
      apply horb' u₁ u₂
      have h1 : φ'.app (op V) u₁ = e'.inv.app (op V) (p_U'.app (op V) u₁) :=
        congrArg (fun ψ => ψ.app (op V) u₁) hpU'_inv_e.symm
      have h2 : φ'.app (op V) u₂ = e'.inv.app (op V) (p_U'.app (op V) u₂) :=
        congrArg (fun ψ => ψ.app (op V) u₂) hpU'_inv_e.symm
      rw [h1, h2, hu]

/-- Lift `φ₀ : U_{B₀} ⟶ M₀` along an isomorphism `e₀ : overBasePresheaf B₀ M_to_S ≅ M₀`
to a global `R`-invariant morphism `p_U : U ⟶ M` over `S`. -/
private lemma keelMori_pU_of_baseIso
    (B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS₀ : B₀.Contains S)
    (U R : Over S) (s t : R ⟶ U) (hU₀ : B₀.Contains U.left) (hR₀ : B₀.Contains R.left)
    {M₀ : (Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀)ᵒᵖ ⥤ Type u}
    (φ₀ : yoneda.obj (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hU₀) ⟶ M₀)
    (hφ₀_inv : yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hR₀ hU₀ t) ≫ φ₀ =
      yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hR₀ hU₀ s) ≫ φ₀)
    {M : Scheme.{u}ᵒᵖ ⥤ Type u} (M_to_S : M ⟶ yoneda.obj S)
    (e₀ : overBasePresheaf B₀ hS₀ M_to_S ≅ M₀) :
    let U_B₀ : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀ := Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hU₀
    let p_U_sec := (φ₀ ≫ e₀.inv).app (op U_B₀) (𝟙 U_B₀)
    let p_U : yoneda.obj U.left ⟶ M := yonedaEquiv.symm p_U_sec.1
    p_U ≫ M_to_S = yoneda.map U.hom ∧
      yoneda.map t.left ≫ p_U = yoneda.map s.left ≫ p_U := by
  intro U_B₀ p_U_sec p_U
  have hpU_val_to_S : M_to_S.app (op U.left) p_U_sec.1 = U.hom := p_U_sec.2
  constructor
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    exact (congrArg (M_to_S.app (op U.left)) (Equiv.apply_symm_apply yonedaEquiv p_U_sec.1)).trans
      hpU_val_to_S
  · apply yonedaEquiv.injective
    let t_B₀ := Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hR₀ hU₀ t
    let s_B₀ := Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hR₀ hU₀ s
    have hinv0 := congrArg
      (fun (ψ : yoneda.obj (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hR₀) ⟶ overBasePresheaf B₀ hS₀ M_to_S) =>
        (yonedaEquiv ψ).1)
      (congrArg (· ≫ e₀.inv) hφ₀_inv)
    simp only [Category.assoc] at hinv0
    have h1 : yonedaEquiv (yoneda.map t.left ≫ p_U) =
        (yonedaEquiv (yoneda.map t_B₀ ≫ φ₀ ≫ e₀.inv)).1 := by
      have ha : yonedaEquiv (yoneda.map t.left ≫ p_U) = M.map t.left.op p_U_sec.1 := by
        rw [yonedaEquiv_comp_yoneda_map_eq]
        exact congrArg (M.map t.left.op) (Equiv.apply_symm_apply yonedaEquiv p_U_sec.1)
      have hb : (yonedaEquiv (yoneda.map t_B₀ ≫ φ₀ ≫ e₀.inv)).1 = M.map t.left.op p_U_sec.1 := by
        rw [yonedaEquiv_comp_yoneda_map_eq, overBasePresheaf_map_val]; rfl
      exact ha.trans hb.symm
    have h2 : yonedaEquiv (yoneda.map s.left ≫ p_U) =
        (yonedaEquiv (yoneda.map s_B₀ ≫ φ₀ ≫ e₀.inv)).1 := by
      have ha : yonedaEquiv (yoneda.map s.left ≫ p_U) = M.map s.left.op p_U_sec.1 := by
        rw [yonedaEquiv_comp_yoneda_map_eq]
        exact congrArg (M.map s.left.op) (Equiv.apply_symm_apply yonedaEquiv p_U_sec.1)
      have hb : (yonedaEquiv (yoneda.map s_B₀ ≫ φ₀ ≫ e₀.inv)).1 = M.map s.left.op p_U_sec.1 := by
        rw [yonedaEquiv_comp_yoneda_map_eq, overBasePresheaf_map_val]; rfl
      exact ha.trans hb.symm
    exact h1.trans (hinv0.trans h2.symm)

/-- Base-site comparison isomorphism `overBasePresheaf B₀ hS₀ M_to_S ≅ F₂` for an opaque
sheaf `F₂` presented by `(U_M₀, R_M₀, t_M₀, s_M₀, q₂)` on `BigFppfOver B₀ S hS₀`. -/
private lemma keelMori_base_iso_of_cover
    (B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS₀ : B₀.Contains S)
    (U_M₀ R_M₀ : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀) (t_M₀ s_M₀ : R_M₀ ⟶ U_M₀)
    {F₂ : (Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀)ᵒᵖ ⥤ Type u}
    (hF₂_sh : Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B₀ S hS₀) F₂)
    (q₂ : yoneda.obj U_M₀ ⟶ F₂)
    (hq₂_et : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S hS₀))) q₂)
    (hq₂_surj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S hS₀))) q₂)
    (hq₂_pb : IsPullback (yoneda.map t_M₀) (yoneda.map s_M₀) q₂ q₂)
    {M : Scheme.{u}ᵒᵖ ⥤ Type u} (M_to_S : M ⟶ yoneda.obj S)
    (q_M : yoneda.obj ((Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).obj U_M₀).left ⟶ M)
    (hM_sh : Presheaf.IsSheaf Scheme.fppfTopology.{u} M)
    (hM_diag : yoneda.relativelyRepresentable (diag M))
    (hM_to_S : q_M ≫ M_to_S = yoneda.map ((Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).obj U_M₀).hom)
    (hq_et : MorphismProperty.presheaf @Etale.{u} q_M)
    (hq_surj : MorphismProperty.presheaf @Surjective.{u} q_M)
    (hq_pb : IsPullback
      (yoneda.map ((Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).map t_M₀).left)
      (yoneda.map ((Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).map s_M₀).left) q_M q_M) :
    Nonempty (overBasePresheaf B₀ hS₀ M_to_S ≅ F₂) := by
  rcases U_M₀ with ⟨⟨U_obj, hU⟩, ⟨⟩, ⟨u_hom⟩⟩
  rcases R_M₀ with ⟨⟨R_obj, hR⟩, ⟨⟩, ⟨r_hom⟩⟩
  rcases t_M₀ with ⟨⟨t_left⟩, ⟨⟩, ht_w⟩
  rcases s_M₀ with ⟨⟨s_left⟩, ⟨⟩, hs_w⟩
  obtain ⟨hAlg₀, hqEt₀, hqSurj₀, hqPb₀⟩ :=
    isAlgebraicSpace_overBasePresheaf B₀ hS₀ M_to_S
      (Over.mk u_hom) (Over.mk r_hom)
      ((Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).map (CommaMorphism.mk ⟨t_left⟩ (𝟙 _) ht_w))
      ((Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).map (CommaMorphism.mk ⟨s_left⟩ (𝟙 _) hs_w))
      q_M hM_sh hM_diag hM_to_S hq_et hq_surj hq_pb hU hR
  exact keelMori_base_iso B₀ hS₀ hAlg₀.isSheaf hF₂_sh
    hqEt₀ hqSurj₀ hqPb₀ hq₂_et hq₂_surj hq₂_pb
    (Iso.refl _) (Iso.refl _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Lift the étale equivalence relation presentation of a small `KeelMoriCover` to a global
algebraic space `M` over `S` (via Stacks `02WW`) and produce the base-site comparison isomorphism
`e₀ : overBasePresheaf B₀ hS₀ M_to_S ≅ KeelMoriCover.Mq hC₀`. -/
private lemma keelMori_global_space_of_cover
    (B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS₀ : B₀.Contains S)
    {𝒳 : AlgebraicStacks.{u, u} B₀ S hS₀} {C₀ : KeelMoriCover B₀ S hS₀ 𝒳}
    (hC₀ : C₀.IsSmall)
    (hSep₀ : Stacks.AlgebraicGeometry.Space.IsSeparatedOver B₀ S hS₀ (KeelMoriCover.Mq hC₀)) :
    let U_M : Over S := (Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).obj (KeelMoriCover.U hC₀)
    let R_M : Over S := (Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).obj (KeelMoriCover.R hC₀)
    let t_M : R_M ⟶ U_M := (Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).map (KeelMoriCover.sR hC₀)
    let s_M : R_M ⟶ U_M := (Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).map (KeelMoriCover.tR hC₀)
    ∃ (M : Scheme.{u}ᵒᵖ ⥤ Type u) (M_to_S : M ⟶ yoneda.obj S)
      (q_M : yoneda.obj U_M.left ⟶ M),
      Presheaf.IsSheaf Scheme.fppfTopology.{u} M ∧
      yoneda.relativelyRepresentable (diag M) ∧
      q_M ≫ M_to_S = yoneda.map U_M.hom ∧
      MorphismProperty.presheaf @Etale.{u} q_M ∧
      MorphismProperty.presheaf @Surjective.{u} q_M ∧
      IsPullback (yoneda.map t_M.left) (yoneda.map s_M.left) q_M q_M ∧
      IsEquivalenceRelation t_M.left s_M.left ∧
      Etale s_M.left ∧ Etale t_M.left ∧
      IsClosedImmersion (pullback.lift t_M.left s_M.left (t_M.w.trans s_M.w.symm) :
        R_M.left ⟶ pullback U_M.hom U_M.hom) ∧
      Nonempty (overBasePresheaf B₀ hS₀ M_to_S ≅ KeelMoriCover.Mq hC₀) := by
  intro U_M R_M t_M s_M
  let t_M₀ : KeelMoriCover.R hC₀ ⟶ KeelMoriCover.U hC₀ := KeelMoriCover.sR hC₀
  let s_M₀ : KeelMoriCover.R hC₀ ⟶ KeelMoriCover.U hC₀ := KeelMoriCover.tR hC₀
  have hEt_sM : Etale s_M.left := KeelMoriCover.etale_tR hC₀
  have hEt_tM : Etale t_M.left := KeelMoriCover.etale_sR hC₀
  have hEq_M : IsEquivalenceRelation t_M.left s_M.left :=
    keelMori_isEquivalenceRelation_of_cover B₀ hS₀ hC₀
  have hClosed_M : IsClosedImmersion (pullback.lift t_M.left s_M.left (t_M.w.trans s_M.w.symm) :
      R_M.left ⟶ pullback U_M.hom U_M.hom) :=
    isClosedImmersion_relation_of_isSeparatedOver B₀ hS₀ t_M₀ s_M₀
      (KeelMoriCover.isPullback_π hC₀) hSep₀
  obtain ⟨M, q_M, hM_sh, hM_diag, hq_et, hq_surj, hq_pb⟩ :=
    Stacks02WWBridge.etaleEquivRel_quotientGeneral_mathlib s_M.left t_M.left hEq_M hEt_sM hEt_tM
  have hS_sh : Presheaf.IsSheaf Scheme.fppfTopology.{u} (yoneda.obj S) :=
    (Scheme.fppfTopology.{u}.yoneda.obj S).property
  obtain ⟨M_to_S, hM_to_S, _⟩ :=
    existsUnique_desc_of_etaleSurj_kernelPair_scheme hq_et hq_surj hq_pb hS_sh
      (yoneda.map U_M.hom) (by rw [← yoneda.map_comp, ← yoneda.map_comp, t_M.w, s_M.w])
  have he₀ := keelMori_base_iso_of_cover B₀ hS₀ (KeelMoriCover.U hC₀) (KeelMoriCover.R hC₀)
    t_M₀ s_M₀ (KeelMoriCover.isAlgebraicSpace_Mq hC₀).isSheaf (KeelMoriCover.π hC₀)
    (KeelMoriCover.π_etale hC₀) (KeelMoriCover.π_surjective hC₀) (KeelMoriCover.isPullback_π hC₀)
    M_to_S q_M hM_sh hM_diag hM_to_S hq_et hq_surj hq_pb
  exact ⟨M, M_to_S, q_M, hM_sh, hM_diag, hM_to_S, hq_et, hq_surj, hq_pb,
    hEq_M, hEt_sM, hEt_tM, hClosed_M, he₀⟩

/-- Keel–Mori theorem packaged for an opaque `Stacks.Groupoids.GroupoidScheme S`. -/
private lemma keelMori_of_groupoidScheme {S : Scheme.{u}}
    (G : Stacks.Groupoids.GroupoidScheme S) [Etale G.source.left] [Etale G.target.left]
    (hfin : IsFinite (pullback.lift G.target.left G.source.left
      (G.target.w.trans G.source.w.symm) :
      G.arrows.left ⟶ pullback G.objects.hom G.objects.hom)) :
    ∃ (M : Scheme.{u}ᵒᵖ ⥤ Type u) (M_to_S : M ⟶ yoneda.obj S)
      (U_M R_M : Over S) (s_M t_M : R_M ⟶ U_M) (q_M : yoneda.obj U_M.left ⟶ M)
      (p_U : yoneda.obj G.objects.left ⟶ M),
      Presheaf.IsSheaf Scheme.fppfTopology.{u} M ∧
      yoneda.relativelyRepresentable (diag M) ∧
      q_M ≫ M_to_S = yoneda.map U_M.hom ∧
      MorphismProperty.presheaf @Etale.{u} q_M ∧
      MorphismProperty.presheaf @Surjective.{u} q_M ∧
      IsPullback (yoneda.map t_M.left) (yoneda.map s_M.left) q_M q_M ∧
      IsEquivalenceRelation t_M.left s_M.left ∧
      Etale s_M.left ∧ Etale t_M.left ∧
      IsClosedImmersion (pullback.lift t_M.left s_M.left (t_M.w.trans s_M.w.symm) :
        R_M.left ⟶ pullback U_M.hom U_M.hom) ∧
      (IsLocallyNoetherian S → LocallyOfFiniteType G.objects.hom → LocallyOfFiniteType U_M.hom) ∧
      p_U ≫ M_to_S = yoneda.map G.objects.hom ∧
      yoneda.map G.target.left ≫ p_U = yoneda.map G.source.left ≫ p_U ∧
      (∀ (A : Scheme.{u}ᵒᵖ ⥤ Type u),
        Presheaf.IsSheaf Scheme.fppfTopology.{u} A →
        yoneda.relativelyRepresentable (diag A) →
        (∃ (U_A : Scheme.{u}) (q_A : yoneda.obj U_A ⟶ A),
          MorphismProperty.presheaf @Etale.{u} q_A ∧
          MorphismProperty.presheaf @Surjective.{u} q_A) →
        ∀ (φ : yoneda.obj G.objects.left ⟶ A),
          yoneda.map G.target.left ≫ φ = yoneda.map G.source.left ≫ φ →
          ∃! h : M ⟶ A, p_U ≫ h = φ) ∧
      (∀ (k : Type u) [Field k] [IsAlgClosed k],
        (∀ m : M.obj (op (Spec (.of k))),
          ∃ u : Spec (.of k) ⟶ G.objects.left, p_U.app (op (Spec (.of k))) u = m) ∧
        (∀ u₁ u₂ : Spec (.of k) ⟶ G.objects.left,
          p_U.app (op (Spec (.of k))) u₁ = p_U.app (op (Spec (.of k))) u₂ →
          ∃ r : Spec (.of k) ⟶ G.arrows.left, r ≫ G.target.left = u₁ ∧ r ≫ G.source.left = u₂)) := by
  classical
  obtain ⟨B₀, hB₀⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing
    ({S, G.objects.left, G.arrows.left, (pullback G.source G.target).left} : Set Scheme.{u})
  have hS₀ : B₀.Contains S := hB₀ S (by simp)
  have hU₀ : B₀.Contains G.objects.left := hB₀ G.objects.left (by simp)
  have hR₀ : B₀.Contains G.arrows.left := hB₀ G.arrows.left (by simp)
  have hP₀ : B₀.Contains (pullback G.source G.target).left := hB₀ (pullback G.source G.target).left (by simp)
  obtain ⟨C₀, hC₀, _, _, hSep₀, hLFT₀, hUH₀, hu₀⟩ :=
    exists_smallKeelMoriCover_of_realization B₀ hS₀ G hU₀ hR₀ hP₀ hfin
  obtain ⟨φ₀, hφ₀_inv, hφ₀_init, -⟩ :=
    keelMori_quotient_of_realization B₀ hS₀ G hU₀ hR₀ hP₀ hC₀ hUH₀ hu₀
  let U_M : Over S := (Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).obj (KeelMoriCover.U hC₀)
  let R_M : Over S := (Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).obj (KeelMoriCover.R hC₀)
  let t_M : R_M ⟶ U_M := (Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).map (KeelMoriCover.sR hC₀)
  let s_M : R_M ⟶ U_M := (Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).map (KeelMoriCover.tR hC₀)
  obtain ⟨M, M_to_S, q_M, hM_sh, hM_diag, hM_to_S, hq_et, hq_surj, hq_pb,
    hEq_M, hEt_sM, hEt_tM, hClosed_M, ⟨e₀⟩⟩ :=
    keelMori_global_space_of_cover B₀ hS₀ hC₀ hSep₀
  let U_B₀ : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀ := Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hU₀
  let p_U_sec := (φ₀ ≫ e₀.inv).app (op U_B₀) (𝟙 U_B₀)
  let p_U : yoneda.obj G.objects.left ⟶ M := yonedaEquiv.symm p_U_sec.1
  obtain ⟨hpU_to_S, hpU_inv⟩ := keelMori_pU_of_baseIso B₀ hS₀ G.objects G.arrows G.source G.target
    hU₀ hR₀ φ₀ hφ₀_inv M_to_S e₀
  have hSiteIndep := keelMori_siteIndep_of_realization B₀ hS₀ G hU₀ hR₀ hP₀ hfin
    (KeelMoriCover.isAlgebraicSpace_Mq hC₀) φ₀ hφ₀_inv hφ₀_init
    M_to_S U_M R_M t_M s_M q_M hM_sh hM_diag hM_to_S hq_et hq_surj hq_pb
    (KeelMoriCover.U hC₀).left.property (KeelMoriCover.R hC₀).left.property e₀ p_U_sec.1 p_U_sec.2 rfl
  exact ⟨M, M_to_S, U_M, R_M, s_M, t_M, q_M, p_U,
    hM_sh, hM_diag, hM_to_S, hq_et, hq_surj, hq_pb,
    hEq_M, hEt_sM, hEt_tM, hClosed_M, hLFT₀, hpU_to_S, hpU_inv,
    fun A hA_sh hA_diag hA_atlas φ hφ =>
      keelMori_global_initiality B₀ hS₀ G.objects G.arrows G.source G.target hU₀ hR₀
        M_to_S U_M R_M t_M s_M q_M hM_sh hM_diag hM_to_S hq_et hq_surj hq_pb
        (KeelMoriCover.U hC₀).left.property (KeelMoriCover.R hC₀).left.property p_U_sec.1 p_U_sec.2
        (fun B' hcut => (hSiteIndep B' hcut).1) A hA_sh hA_diag hA_atlas φ hφ,
    fun k _ _ =>
      keelMori_global_geomPoints B₀ hS₀ G.objects G.arrows G.source G.target hU₀ hR₀
        M_to_S p_U_sec.1 p_U_sec.2 (fun B' hcut => (hSiteIndep B' hcut).2) k⟩

/-- Restricting a pullback square `yoneda P → (yoneda U, yoneda T) → M` over `S` to
`overBasePresheaf B hS M_to_S` gives a pullback square on `BigFppfOver B S hS`. -/
private lemma isPullback_overBasePresheaf
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    {M : Scheme.{u}ᵒᵖ ⥤ Type u} (M_to_S : M ⟶ yoneda.obj S)
    {U T P : Over S} (hU : B.Contains U.left) (hT : B.Contains T.left) (hP : B.Contains P.left)
    (pU : P ⟶ U) (pT : P ⟶ T)
    (p_U : yoneda.obj U.left ⟶ M) (g : yoneda.obj T.left ⟶ M)
    (hpb : IsPullback (yoneda.map pU.left) (yoneda.map pT.left) p_U g)
    (p_U_B : yoneda.obj (Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hU) ⟶ overBasePresheaf B hS M_to_S)
    (g_B : yoneda.obj (Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hT) ⟶ overBasePresheaf B hS M_to_S)
    (hp_app : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (u : W ⟶ Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hU),
      (p_U_B.app (op W) u).1 =
        p_U.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map u))
    (hg_app : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (v : W ⟶ Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hT),
      (g_B.app (op W) v).1 =
        g.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W)) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v)) :
    IsPullback
      (yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hP hU pU))
      (yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hP hT pT))
      p_U_B g_B := by
  let U_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hU
  let T_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hT
  let P_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hP
  let pU_B : P_B ⟶ U_B := Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hP hU pU
  let pT_B : P_B ⟶ T_B := Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hP hT pT
  let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  have hw : yoneda.map pU_B ≫ p_U_B = yoneda.map pT_B ≫ g_B := by
    ext W w
    apply Subtype.ext
    change (p_U_B.app (op W.unop) (w ≫ pU_B)).1 = (g_B.app (op W.unop) (w ≫ pT_B)).1
    rw [hp_app, hg_app, ι.map_comp, ι.map_comp]
    exact congrArg (fun α => α.app (op (ι.obj W.unop)) (ι.map w)) hpb.w
  refine ⟨⟨hw⟩, ⟨evaluationJointlyReflectsLimits _ fun W => ?_⟩⟩
  have hlimW := (hpb.map ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj (op (ι.obj W.unop)))).isLimit
  refine
    { lift := fun s => TypeCat.ofHom fun x => by
        let u : ι.obj W.unop ⟶ U.left := ι.map (s.π.app WalkingCospan.left x)
        let v : ι.obj W.unop ⟶ T.left := ι.map (s.π.app WalkingCospan.right x)
        have huv : p_U.app (op (ι.obj W.unop)) u = g.app (op (ι.obj W.unop)) v := by
          have hl := congrArg Subtype.val (ConcreteCategory.congr_hom (s.w WalkingCospan.Hom.inl) x)
          have hr := congrArg Subtype.val (ConcreteCategory.congr_hom (s.w WalkingCospan.Hom.inr) x)
          exact (hp_app W.unop _).symm.trans ((hl.trans hr.symm).trans (hg_app W.unop _))
        let coneX : PullbackCone (p_U.app (op (ι.obj W.unop))) (g.app (op (ι.obj W.unop))) :=
          PullbackCone.mk (TypeCat.ofHom fun (_ : PUnit) => u) (TypeCat.ofHom fun (_ : PUnit) => v)
            (ConcreteCategory.hom_ext _ _ fun _ => huv)
        let f_sch : ι.obj W.unop ⟶ P.left := hlimW.lift coneX PUnit.unit
        have hf_u : f_sch ≫ pU.left = u :=
          ConcreteCategory.congr_hom (hlimW.fac coneX WalkingCospan.left) PUnit.unit
        have hf_w : f_sch ≫ P.hom = B.inclusion.map W.unop.hom := by
          rw [← pU.w, ← Category.assoc, hf_u]
          exact Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom (s.π.app WalkingCospan.left x)
        exact Over.homMk ⟨f_sch⟩ (by ext; exact hf_w)
      fac := fun s j => by
        cases j with
        | none =>
          refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
          let u : ι.obj W.unop ⟶ U.left := ι.map (s.π.app WalkingCospan.left x)
          let v : ι.obj W.unop ⟶ T.left := ι.map (s.π.app WalkingCospan.right x)
          have huv : p_U.app (op (ι.obj W.unop)) u = g.app (op (ι.obj W.unop)) v := by
            have hl := congrArg Subtype.val (ConcreteCategory.congr_hom (s.w WalkingCospan.Hom.inl) x)
            have hr := congrArg Subtype.val (ConcreteCategory.congr_hom (s.w WalkingCospan.Hom.inr) x)
            exact (hp_app W.unop _).symm.trans ((hl.trans hr.symm).trans (hg_app W.unop _))
          let coneX : PullbackCone (p_U.app (op (ι.obj W.unop))) (g.app (op (ι.obj W.unop))) :=
            PullbackCone.mk (TypeCat.ofHom fun (_ : PUnit) => u) (TypeCat.ofHom fun (_ : PUnit) => v)
              (ConcreteCategory.hom_ext _ _ fun _ => huv)
          let f_sch : ι.obj W.unop ⟶ P.left := hlimW.lift coneX PUnit.unit
          have hf_u : f_sch ≫ pU.left = u :=
            ConcreteCategory.congr_hom (hlimW.fac coneX WalkingCospan.left) PUnit.unit
          have hl := congrArg Subtype.val (ConcreteCategory.congr_hom (s.w WalkingCospan.Hom.inl) x)
          have hf_w : f_sch ≫ P.hom = B.inclusion.map W.unop.hom := by
            rw [← pU.w, ← Category.assoc, hf_u]
            exact Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom (s.π.app WalkingCospan.left x)
          let f_B : W.unop ⟶ P_B := Over.homMk ⟨f_sch⟩ (by ext; exact hf_w)
          change (p_U_B.app (op W.unop) (f_B ≫ pU_B)).1 = (s.π.app WalkingCospan.one x).1
          rw [hp_app W.unop, ι.map_comp]
          change p_U.app (op (ι.obj W.unop)) (f_sch ≫ pU.left) = _
          rw [hf_u, ← hp_app W.unop]
          exact hl
        | some j =>
          cases j with
          | left =>
            refine ConcreteCategory.hom_ext _ _ fun x => ι.map_injective ?_
            let u : ι.obj W.unop ⟶ U.left := ι.map (s.π.app WalkingCospan.left x)
            let v : ι.obj W.unop ⟶ T.left := ι.map (s.π.app WalkingCospan.right x)
            have huv : p_U.app (op (ι.obj W.unop)) u = g.app (op (ι.obj W.unop)) v := by
              have hl := congrArg Subtype.val (ConcreteCategory.congr_hom (s.w WalkingCospan.Hom.inl) x)
              have hr := congrArg Subtype.val (ConcreteCategory.congr_hom (s.w WalkingCospan.Hom.inr) x)
              exact (hp_app W.unop _).symm.trans ((hl.trans hr.symm).trans (hg_app W.unop _))
            let coneX : PullbackCone (p_U.app (op (ι.obj W.unop))) (g.app (op (ι.obj W.unop))) :=
              PullbackCone.mk (TypeCat.ofHom fun (_ : PUnit) => u) (TypeCat.ofHom fun (_ : PUnit) => v)
                (ConcreteCategory.hom_ext _ _ fun _ => huv)
            exact ConcreteCategory.congr_hom (hlimW.fac coneX WalkingCospan.left) PUnit.unit
          | right =>
            refine ConcreteCategory.hom_ext _ _ fun x => ι.map_injective ?_
            let u : ι.obj W.unop ⟶ U.left := ι.map (s.π.app WalkingCospan.left x)
            let v : ι.obj W.unop ⟶ T.left := ι.map (s.π.app WalkingCospan.right x)
            have huv : p_U.app (op (ι.obj W.unop)) u = g.app (op (ι.obj W.unop)) v := by
              have hl := congrArg Subtype.val (ConcreteCategory.congr_hom (s.w WalkingCospan.Hom.inl) x)
              have hr := congrArg Subtype.val (ConcreteCategory.congr_hom (s.w WalkingCospan.Hom.inr) x)
              exact (hp_app W.unop _).symm.trans ((hl.trans hr.symm).trans (hg_app W.unop _))
            let coneX : PullbackCone (p_U.app (op (ι.obj W.unop))) (g.app (op (ι.obj W.unop))) :=
              PullbackCone.mk (TypeCat.ofHom fun (_ : PUnit) => u) (TypeCat.ofHom fun (_ : PUnit) => v)
                (ConcreteCategory.hom_ext _ _ fun _ => huv)
            exact ConcreteCategory.congr_hom (hlimW.fac coneX WalkingCospan.right) PUnit.unit
      uniq := fun s m hm => ConcreteCategory.hom_ext _ _ fun x => ι.map_injective (by
        let u : ι.obj W.unop ⟶ U.left := ι.map (s.π.app WalkingCospan.left x)
        let v : ι.obj W.unop ⟶ T.left := ι.map (s.π.app WalkingCospan.right x)
        have huv : p_U.app (op (ι.obj W.unop)) u = g.app (op (ι.obj W.unop)) v := by
          have hl := congrArg Subtype.val (ConcreteCategory.congr_hom (s.w WalkingCospan.Hom.inl) x)
          have hr := congrArg Subtype.val (ConcreteCategory.congr_hom (s.w WalkingCospan.Hom.inr) x)
          exact (hp_app W.unop _).symm.trans ((hl.trans hr.symm).trans (hg_app W.unop _))
        let coneX : PullbackCone (p_U.app (op (ι.obj W.unop))) (g.app (op (ι.obj W.unop))) :=
          PullbackCone.mk (TypeCat.ofHom fun (_ : PUnit) => u) (TypeCat.ofHom fun (_ : PUnit) => v)
            (ConcreteCategory.hom_ext _ _ fun _ => huv)
        have hmL : ι.map (m x) ≫ pU.left = u :=
          (ι.map_comp (m x) pU_B).symm.trans (congrArg ι.map (ConcreteCategory.congr_hom (hm WalkingCospan.left) x))
        have hmR : ι.map (m x) ≫ pT.left = v :=
          (ι.map_comp (m x) pT_B).symm.trans (congrArg ι.map (ConcreteCategory.congr_hom (hm WalkingCospan.right) x))
        have huniq := hlimW.uniq coneX (TypeCat.ofHom fun (_ : PUnit) => ι.map (m x)) (fun j => by
          cases j with
          | none =>
            refine ConcreteCategory.hom_ext _ _ fun _ => ?_
            change p_U.app (op (ι.obj W.unop)) (ι.map (m x) ≫ pU.left) = p_U.app (op (ι.obj W.unop)) u
            rw [hmL]
          | some j =>
            cases j with
            | left => exact ConcreteCategory.hom_ext _ _ fun _ => hmL
            | right => exact ConcreteCategory.hom_ext _ _ fun _ => hmR)
        exact ConcreteCategory.congr_hom huniq PUnit.unit) }

private lemma isPullback_postcomp_iso {C : Type*} [Category C]
    {P X Y Z Z' : C} {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {f' : X ⟶ Z'} (h : IsPullback p q f g) (e : Z ≅ Z') (hf' : f ≫ e.hom = f') :
    IsPullback p q f' (g ≫ e.hom) :=
  IsPullback.of_iso h (Iso.refl _) (Iso.refl _) (Iso.refl _) e
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (hf'.trans (Category.id_comp f').symm) (Category.id_comp _).symm

/-- Step 1 of transporting `P = U ×_M T` to the base-site Keel–Mori model: compare `M ≅ M_KM`
via initiality and lift `T` and `P` to `Over S`. Pure `Scheme.{u}` (no `BigFppfSite`). -/
private lemma keelMori_iso_moduli_and_overS {S : Scheme.{u}}
    (U R : Over S) (s t : R ⟶ U)
    {M_KM : Scheme.{u}ᵒᵖ ⥤ Type u} (M_to_S : M_KM ⟶ yoneda.obj S)
    (hMKM_sh : Presheaf.IsSheaf Scheme.fppfTopology.{u} M_KM)
    (hMKM_diag : yoneda.relativelyRepresentable (diag M_KM))
    (hMKM_atlas : ∃ (U_M : Scheme.{u}) (q_M : yoneda.obj U_M ⟶ M_KM),
      MorphismProperty.presheaf @Etale.{u} q_M ∧
      MorphismProperty.presheaf @Surjective.{u} q_M)
    (p_U_KM : yoneda.obj U.left ⟶ M_KM)
    (hpUKM_to_S : p_U_KM ≫ M_to_S = yoneda.map U.hom)
    (hpUKM_inv : yoneda.map t.left ≫ p_U_KM = yoneda.map s.left ≫ p_U_KM)
    (hMKM_init : ∀ (A : Scheme.{u}ᵒᵖ ⥤ Type u),
      Presheaf.IsSheaf Scheme.fppfTopology.{u} A →
      yoneda.relativelyRepresentable (diag A) →
      (∃ (U_A : Scheme.{u}) (q_A : yoneda.obj U_A ⟶ A),
        MorphismProperty.presheaf @Etale.{u} q_A ∧
        MorphismProperty.presheaf @Surjective.{u} q_A) →
      ∀ (φ : yoneda.obj U.left ⟶ A),
        yoneda.map t.left ≫ φ = yoneda.map s.left ≫ φ →
        ∃! h : M_KM ⟶ A, p_U_KM ≫ h = φ)
    (M : Scheme.{u}ᵒᵖ ⥤ Type u)
    (hM_sh : Presheaf.IsSheaf Scheme.fppfTopology.{u} M)
    (hM_diag : yoneda.relativelyRepresentable (diag M))
    (hM_atlas : ∃ (U_M : Scheme.{u}) (q_M : yoneda.obj U_M ⟶ M),
      MorphismProperty.presheaf @Etale.{u} q_M ∧
      MorphismProperty.presheaf @Surjective.{u} q_M)
    (p_U : yoneda.obj U.left ⟶ M)
    (hpU_inv : yoneda.map t.left ≫ p_U = yoneda.map s.left ≫ p_U)
    (hpU_init : ∀ (A : Scheme.{u}ᵒᵖ ⥤ Type u),
      Presheaf.IsSheaf Scheme.fppfTopology.{u} A →
      yoneda.relativelyRepresentable (diag A) →
      (∃ (U_A : Scheme.{u}) (q_A : yoneda.obj U_A ⟶ A),
        MorphismProperty.presheaf @Etale.{u} q_A ∧
        MorphismProperty.presheaf @Surjective.{u} q_A) →
      ∀ (φ : yoneda.obj U.left ⟶ A),
        yoneda.map t.left ≫ φ = yoneda.map s.left ≫ φ →
        ∃! h : M ⟶ A, p_U ≫ h = φ)
    (T : Scheme.{u}) (g : yoneda.obj T ⟶ M)
    (P : Scheme.{u}) (pU : P ⟶ U.left) (pT : P ⟶ T)
    (hpb : IsPullback (yoneda.map pU) (yoneda.map pT) p_U g) :
    ∃ (T_ov P_ov : Over S) (eT : T_ov.left = T) (eP : P_ov.left = P)
      (pU_ov : P_ov ⟶ U) (pT_ov : P_ov ⟶ T_ov)
      (g_KM : yoneda.obj T_ov.left ⟶ M_KM),
      pU_ov.left = eqToHom eP ≫ pU ∧
      pT_ov.left = eqToHom eP ≫ pT ≫ eqToHom eT.symm ∧
      g_KM ≫ M_to_S = yoneda.map T_ov.hom ∧
      IsPullback (yoneda.map pU_ov.left) (yoneda.map pT_ov.left) p_U_KM g_KM := by
  obtain ⟨isoM, hisoM⟩ : ∃ isoM : M ≅ M_KM, p_U ≫ isoM.hom = p_U_KM := by
    obtain ⟨h_fwd, hfwd_w, _⟩ := hpU_init M_KM hMKM_sh hMKM_diag hMKM_atlas p_U_KM hpUKM_inv
    obtain ⟨h_bwd, hbwd_w, _⟩ := hMKM_init M hM_sh hM_diag hM_atlas p_U hpU_inv
    have hfb : h_fwd ≫ h_bwd = 𝟙 M := by
      have h1 := (hpU_init M hM_sh hM_diag hM_atlas p_U hpU_inv).choose_spec.2
      exact (h1 (h_fwd ≫ h_bwd) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hfwd_w).trans hbwd_w))).trans
        (h1 (𝟙 M) (Category.comp_id _)).symm
    have hbf : h_bwd ≫ h_fwd = 𝟙 M_KM := by
      have h1 := (hMKM_init M_KM hMKM_sh hMKM_diag hMKM_atlas p_U_KM hpUKM_inv).choose_spec.2
      exact (h1 (h_bwd ≫ h_fwd) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hbwd_w).trans hfwd_w))).trans
        (h1 (𝟙 M_KM) (Category.comp_id _)).symm
    exact ⟨⟨h_fwd, h_bwd, hfb, hbf⟩, hfwd_w⟩
  obtain ⟨g_KM, hpb_KM⟩ : ∃ g_KM : yoneda.obj T ⟶ M_KM,
      IsPullback (yoneda.map pU) (yoneda.map pT) p_U_KM g_KM :=
    ⟨g ≫ isoM.hom, isPullback_postcomp_iso hpb isoM hisoM⟩
  obtain ⟨T_hom, hgKM_S⟩ : ∃ T_hom : T ⟶ S, g_KM ≫ M_to_S = yoneda.map T_hom :=
    ⟨yoneda.preimage (g_KM ≫ M_to_S), (yoneda.map_preimage _).symm⟩
  let T_ov : Over S := Over.mk T_hom
  have hpU_pT_S : pU ≫ U.hom = pT ≫ T_hom := by
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp, ← hpUKM_to_S, ← hgKM_S, ← Category.assoc,
      ← Category.assoc, hpb_KM.w]
  let P_ov : Over S := Over.mk (pT ≫ T_hom)
  let pU_ov : P_ov ⟶ U := Over.homMk pU hpU_pT_S
  let pT_ov : P_ov ⟶ T_ov := Over.homMk pT rfl
  exact ⟨T_ov, P_ov, rfl, rfl, pU_ov, pT_ov, g_KM,
    (Category.id_comp pU).symm,
    ((Category.comp_id pT).trans (Category.id_comp pT)).symm,
    hgKM_S, hpb_KM⟩

/-- Step 2 of transporting `P = U ×_M T` to the base-site Keel–Mori model: given opaque
`T_ov, P_ov : Over S` and a pullback square into `M_KM`, restrict it along `e₀ : overBasePresheaf ≅ M₀`. -/
private lemma keelMori_pullback_to_baseSite_of_overS
    (B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS₀ : B₀.Contains S)
    {U T_ov P_ov : Over S}
    (hU₀ : B₀.Contains U.left) (hT₀ : B₀.Contains T_ov.left) (hP₀ : B₀.Contains P_ov.left)
    (pU_ov : P_ov ⟶ U) (pT_ov : P_ov ⟶ T_ov)
    {M₀ : (Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀)ᵒᵖ ⥤ Type u}
    (φ₀ : yoneda.obj (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hU₀) ⟶ M₀)
    {M_KM : Scheme.{u}ᵒᵖ ⥤ Type u} (M_to_S : M_KM ⟶ yoneda.obj S)
    (e₀ : overBasePresheaf B₀ hS₀ M_to_S ≅ M₀)
    (p_U_KM : yoneda.obj U.left ⟶ M_KM)
    (hpUKM_eq : p_U_KM.app (op U.left) (𝟙 U.left) =
      ((φ₀ ≫ e₀.inv).app (op (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hU₀))
        (𝟙 (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hU₀))).1)
    (g_KM : yoneda.obj T_ov.left ⟶ M_KM)
    (hgKM_S : g_KM ≫ M_to_S = yoneda.map T_ov.hom)
    (hpb_KM : IsPullback (yoneda.map pU_ov.left) (yoneda.map pT_ov.left) p_U_KM g_KM) :
    ∃ g_C₀ : yoneda.obj (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hT₀) ⟶ M₀,
      IsPullback
        (yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hP₀ hU₀ pU_ov))
        (yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hP₀ hT₀ pT_ov))
        φ₀ g_C₀ := by
  let U_B₀ : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀ := Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hU₀
  let T_B₀ : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀ := Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hT₀
  let P_B₀ : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀ := Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hP₀
  let pU_B₀ : P_B₀ ⟶ U_B₀ := Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hP₀ hU₀ pU_ov
  let pT_B₀ : P_B₀ ⟶ T_B₀ := Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hP₀ hT₀ pT_ov
  let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B₀ S hS₀
  let g_B₀ : yoneda.obj T_B₀ ⟶ overBasePresheaf B₀ hS₀ M_to_S :=
    { app := fun W => TypeCat.ofHom fun v => ⟨g_KM.app (op (ι.obj W.unop)) (ι.map v), by
        have h1 : M_to_S.app (op (ι.obj W.unop)) (g_KM.app (op (ι.obj W.unop)) (ι.map v)) =
            ι.map v ≫ T_ov.hom :=
          congrArg (fun α => α.app (op (ι.obj W.unop)) (ι.map v)) hgKM_S
        exact h1.trans (Stacks.AlgebraicGeometry.BigFppfOver.toScheme_map_comp_hom v)⟩
      naturality := fun {W₁ W₂} f => ConcreteCategory.hom_ext _ _ fun v => Subtype.ext (by
        change g_KM.app (op (ι.obj W₂.unop)) (ι.map (f.unop ≫ v)) =
          M_KM.map (ι.map f.unop).op (g_KM.app (op (ι.obj W₁.unop)) (ι.map v))
        rw [ι.map_comp]
        exact congrArg (fun α => α (ι.map v)) (g_KM.naturality (ι.map f.unop).op)) }
  have hp_app : ∀ (W : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀) (u : W ⟶ U_B₀),
      ((φ₀ ≫ e₀.inv).app (op W) u).1 =
        p_U_KM.app (op (ι.obj W)) (ι.map u) := by
    intro W u
    have hnat1 : (φ₀ ≫ e₀.inv).app (op W) u =
        (overBasePresheaf B₀ hS₀ M_to_S).map u.op ((φ₀ ≫ e₀.inv).app (op U_B₀) (𝟙 U_B₀)) :=
      (congrArg ((φ₀ ≫ e₀.inv).app (op W)) (Category.comp_id u)).symm.trans
        (congrArg (fun α => α (𝟙 U_B₀)) ((φ₀ ≫ e₀.inv).naturality u.op))
    have h1 : ((φ₀ ≫ e₀.inv).app (op W) u).1 =
        M_KM.map (ι.map u).op (p_U_KM.app (op U.left) (𝟙 U.left)) :=
      (congrArg Subtype.val hnat1).trans (congrArg (M_KM.map (ι.map u).op) hpUKM_eq.symm)
    have h2 := congrArg (fun α => α (𝟙 U.left)) (p_U_KM.naturality (ι.map u).op)
    exact h1.trans (h2.symm.trans (congrArg (p_U_KM.app _) (Category.comp_id _)))
  have hpb_ov : IsPullback (yoneda.map pU_B₀) (yoneda.map pT_B₀) (φ₀ ≫ e₀.inv) g_B₀ :=
    isPullback_overBasePresheaf B₀ hS₀ M_to_S hU₀ hT₀ hP₀ pU_ov pT_ov p_U_KM g_KM hpb_KM
      (φ₀ ≫ e₀.inv) g_B₀ hp_app (fun _ _ => rfl)
  exact ⟨g_B₀ ≫ e₀.hom,
    isPullback_postcomp_iso hpb_ov e₀
      ((Category.assoc φ₀ e₀.inv e₀.hom).trans
        ((congrArg (φ₀ ≫ ·) e₀.inv_hom_id).trans (Category.comp_id φ₀)))⟩

/-- Universal closedness of the Keel–Mori coarse moduli map packaged for an opaque
`Stacks.Groupoids.GroupoidScheme S`. -/
private lemma keelMori_universallyClosed_of_groupoidScheme {S : Scheme.{u}}
    (G : Stacks.Groupoids.GroupoidScheme S) [Etale G.source.left] [Etale G.target.left]
    (hfin : IsFinite (pullback.lift G.target.left G.source.left
      (G.target.w.trans G.source.w.symm) :
      G.arrows.left ⟶ pullback G.objects.hom G.objects.hom))
    (M : Scheme.{u}ᵒᵖ ⥤ Type u)
    (hM_sh : Presheaf.IsSheaf Scheme.fppfTopology.{u} M)
    (hM_diag : yoneda.relativelyRepresentable (diag M))
    (hM_atlas : ∃ (U_M : Scheme.{u}) (q_M : yoneda.obj U_M ⟶ M),
      MorphismProperty.presheaf @Etale.{u} q_M ∧
      MorphismProperty.presheaf @Surjective.{u} q_M)
    (p_U : yoneda.obj G.objects.left ⟶ M)
    (hpU_inv : yoneda.map G.target.left ≫ p_U = yoneda.map G.source.left ≫ p_U)
    (hpU_init : ∀ (A : Scheme.{u}ᵒᵖ ⥤ Type u),
      Presheaf.IsSheaf Scheme.fppfTopology.{u} A →
      yoneda.relativelyRepresentable (diag A) →
      (∃ (U_A : Scheme.{u}) (q_A : yoneda.obj U_A ⟶ A),
        MorphismProperty.presheaf @Etale.{u} q_A ∧
        MorphismProperty.presheaf @Surjective.{u} q_A) →
      ∀ (φ : yoneda.obj G.objects.left ⟶ A),
        yoneda.map G.target.left ≫ φ = yoneda.map G.source.left ≫ φ →
        ∃! h : M ⟶ A, p_U ≫ h = φ)
    (T : Scheme.{u}) (g : yoneda.obj T ⟶ M)
    (P : Scheme.{u}) (pU : P ⟶ G.objects.left) (pT : P ⟶ T)
    (hpb : IsPullback (yoneda.map pU) (yoneda.map pT) p_U g)
    (C_P : Set P) (hC_closed : IsClosed C_P)
    (hC_sat : ∀ (K : Type u) [Field K] (z₁ z₂ : Spec (.of K) ⟶ P) (r : Spec (.of K) ⟶ G.arrows.left),
      z₁ ≫ pT = z₂ ≫ pT → r ≫ G.target.left = z₁ ≫ pU → r ≫ G.source.left = z₂ ≫ pU →
      ∀ pt : Spec (.of K), z₁.base pt ∈ C_P ↔ z₂.base pt ∈ C_P) :
    IsClosed (pT.base '' C_P) := by
  classical
  obtain ⟨B₀, hB₀⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing
    ({S, G.objects.left, G.arrows.left, (pullback G.source G.target).left, T, P} : Set Scheme.{u})
  have hS₀ : B₀.Contains S := hB₀ S (by simp)
  have hU₀ : B₀.Contains G.objects.left := hB₀ G.objects.left (by simp)
  have hR₀ : B₀.Contains G.arrows.left := hB₀ G.arrows.left (by simp)
  have hPst₀ : B₀.Contains (pullback G.source G.target).left := hB₀ (pullback G.source G.target).left (by simp)
  have hT₀ : B₀.Contains T := hB₀ T (by simp)
  have hP₀ : B₀.Contains P := hB₀ P (by simp)
  obtain ⟨C₀, hC₀, _, _, hSep₀, _, hUH₀, hu₀⟩ :=
    exists_smallKeelMoriCover_of_realization B₀ hS₀ G hU₀ hR₀ hPst₀ hfin
  obtain ⟨φ₀, hφ₀_inv, hφ₀_init, -⟩ :=
    keelMori_quotient_of_realization B₀ hS₀ G hU₀ hR₀ hPst₀ hC₀ hUH₀ hu₀
  let U_M : Over S := (Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).obj (KeelMoriCover.U hC₀)
  let R_M : Over S := (Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).obj (KeelMoriCover.R hC₀)
  let t_M : R_M ⟶ U_M := (Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).map (KeelMoriCover.sR hC₀)
  let s_M : R_M ⟶ U_M := (Stacks.AlgebraicGeometry.Space.siteToOver B₀ hS₀).map (KeelMoriCover.tR hC₀)
  obtain ⟨M_KM, M_to_S, q_M, hMKM_sh, hMKM_diag, hM_to_S, hq_et, hq_surj, hq_pb,
    _, _, _, _, ⟨e₀⟩⟩ :=
    keelMori_global_space_of_cover B₀ hS₀ hC₀ hSep₀
  let U_B₀ : Stacks.AlgebraicGeometry.BigFppfOver B₀ S hS₀ := Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hU₀
  let p_U_sec := (φ₀ ≫ e₀.inv).app (op U_B₀) (𝟙 U_B₀)
  let p_U_KM : yoneda.obj G.objects.left ⟶ M_KM := yonedaEquiv.symm p_U_sec.1
  obtain ⟨hpUKM_to_S, hpUKM_inv⟩ := keelMori_pU_of_baseIso B₀ hS₀ G.objects G.arrows G.source G.target
    hU₀ hR₀ φ₀ hφ₀_inv M_to_S e₀
  have hSiteIndep := keelMori_siteIndep_of_realization B₀ hS₀ G hU₀ hR₀ hPst₀ hfin
    (KeelMoriCover.isAlgebraicSpace_Mq hC₀) φ₀ hφ₀_inv hφ₀_init
    M_to_S U_M R_M t_M s_M q_M hMKM_sh hMKM_diag hM_to_S hq_et hq_surj hq_pb
    (KeelMoriCover.U hC₀).left.property (KeelMoriCover.R hC₀).left.property e₀ p_U_sec.1 p_U_sec.2 rfl
  have hMKM_init := keelMori_global_initiality B₀ hS₀ G.objects G.arrows G.source G.target hU₀ hR₀
    M_to_S U_M R_M t_M s_M q_M hMKM_sh hMKM_diag hM_to_S hq_et hq_surj hq_pb
    (KeelMoriCover.U hC₀).left.property (KeelMoriCover.R hC₀).left.property p_U_sec.1 p_U_sec.2
    (fun B' hcut => (hSiteIndep B' hcut).1)
  obtain ⟨T_ov, P_ov, eT, eP, pU_ov, pT_ov, g_KM, hpU_eq, hpT_eq, hgKM_S, hpb_KM⟩ :=
    keelMori_iso_moduli_and_overS G.objects G.arrows G.source G.target
      M_to_S hMKM_sh hMKM_diag ⟨U_M.left, q_M, hq_et, hq_surj⟩ p_U_KM hpUKM_to_S hpUKM_inv
      hMKM_init M hM_sh hM_diag hM_atlas p_U hpU_inv hpU_init T g P pU pT hpb
  have hT' : B₀.Contains T_ov.left := eT.symm ▸ hT₀
  have hP' : B₀.Contains P_ov.left := eP.symm ▸ hP₀
  obtain ⟨g_C₀, hpb_C₀⟩ :=
    keelMori_pullback_to_baseSite_of_overS B₀ hS₀ hU₀ hT' hP' pU_ov pT_ov φ₀ M_to_S e₀
      p_U_KM (Equiv.apply_symm_apply yonedaEquiv p_U_sec.1) g_KM hgKM_S hpb_KM
  cases eT
  cases eP
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hpU_eq hpT_eq
  have hcl := keelMori_closedMap_of_realization B₀ hS₀ G hU₀ hR₀ hPst₀ hC₀ hUH₀ hu₀
    (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hT') (Stacks.AlgebraicGeometry.Space.schemeSiteObject B₀ hS₀ hP')
    φ₀ hφ₀_inv hφ₀_init g_C₀
    (Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hP' hU₀ pU_ov) (Stacks.AlgebraicGeometry.Space.schemeSiteMap B₀ hS₀ hP' hT' pT_ov)
    hpb_C₀ C_P hC_closed (by
      intro K _ z₁ z₂ r hzT hrt hrs pt
      change z₁ ≫ pT_ov.left = z₂ ≫ pT_ov.left at hzT
      change r ≫ G.target.left = z₁ ≫ pU_ov.left at hrt
      change r ≫ G.source.left = z₂ ≫ pU_ov.left at hrs
      rw [hpT_eq] at hzT
      rw [hpU_eq] at hrt hrs
      exact hC_sat K z₁ z₂ r hzT hrt hrs pt)
  change IsClosed (pT_ov.left.base '' C_P) at hcl
  rwa [hpT_eq] at hcl

public section

/-- **Pure-Mathlib Keel–Mori coarse moduli space theorem for an étale groupoid scheme with finite
diagonal `(t, s) : R ⟶ U ×_S U`** (Stacks `0DUT` + `0DUX` + `0DUY` + `02WW`).

Takes an étale groupoid scheme `(U, R, s, t, comp, id, inv)` over any base scheme `S` with finite
`(t, s) : R ⟶ U ×_S U`, and produces on all of `Scheme.{u}`:
1. an algebraic space `M` over `S` with étale equivalence-relation presentation
   `(U_M, R_M, s_M, t_M, q_M)`,
2. separatedness over `S` (`(t_M, s_M) : R_M ⟶ U_M ×_S U_M` is a closed immersion),
3. local finite type over `S` whenever `S` is locally Noetherian and `U ⟶ S` is locally of finite
   type,
4. an `R`-invariant morphism `p_U : U ⟶ M` over `S` which is initial among morphisms from `U`
   coequalizing `(t, s)` to ANY algebraic space `A : Scheme.{u}ᵒᵖ ⥤ Type u`,
5. surjectivity and orbit characterization on geometric points `Spec k` for every algebraically
   closed field `k : Type u`. -/
public theorem keelMori_of_etaleGroupoidScheme {S : Scheme.{u}}
    (U R : Over S) (s t : R ⟶ U)
    (comp : pullback s t ⟶ R) (id : U ⟶ R) (inv : R ⟶ R)
    (h_src_id : id ≫ s = 𝟙 U)
    (h_tgt_id : id ≫ t = 𝟙 U)
    (h_src_inv : inv ≫ s = t)
    (h_tgt_inv : inv ≫ t = s)
    (h_src_comp : comp ≫ s = pullback.snd s t ≫ s)
    (h_tgt_comp : comp ≫ t = pullback.fst s t ≫ t)
    (h_left_id : ∀ (T : Over S) (f : T ⟶ R) (w : (f ≫ t ≫ id) ≫ s = f ≫ t),
      pullback.lift (f ≫ t ≫ id) f w ≫ comp = f)
    (h_right_id : ∀ (T : Over S) (f : T ⟶ R) (w : f ≫ s = (f ≫ s ≫ id) ≫ t),
      pullback.lift f (f ≫ s ≫ id) w ≫ comp = f)
    (h_left_inv : ∀ (T : Over S) (f : T ⟶ R) (w : (f ≫ inv) ≫ s = f ≫ t),
      pullback.lift (f ≫ inv) f w ≫ comp = f ≫ s ≫ id)
    (h_right_inv : ∀ (T : Over S) (f : T ⟶ R) (w : f ≫ s = (f ≫ inv) ≫ t),
      pullback.lift f (f ≫ inv) w ≫ comp = f ≫ t ≫ id)
    (h_assoc : ∀ (T : Over S) (f g h : T ⟶ R)
      (wfg : f ≫ s = g ≫ t) (wgh : g ≫ s = h ≫ t)
      (w₁ : (pullback.lift f g wfg ≫ comp) ≫ s = h ≫ t)
      (w₂ : f ≫ s = (pullback.lift g h wgh ≫ comp) ≫ t),
      pullback.lift (pullback.lift f g wfg ≫ comp) h w₁ ≫ comp =
        pullback.lift f (pullback.lift g h wgh ≫ comp) w₂ ≫ comp)
    [Etale s.left] [Etale t.left]
    (hfin : IsFinite (pullback.lift t.left s.left (t.w.trans s.w.symm) :
      R.left ⟶ pullback U.hom U.hom)) :
    ∃ (M : Scheme.{u}ᵒᵖ ⥤ Type u) (M_to_S : M ⟶ yoneda.obj S)
      (U_M R_M : Over S) (s_M t_M : R_M ⟶ U_M) (q_M : yoneda.obj U_M.left ⟶ M)
      (p_U : yoneda.obj U.left ⟶ M),
      Presheaf.IsSheaf Scheme.fppfTopology.{u} M ∧
      yoneda.relativelyRepresentable (diag M) ∧
      q_M ≫ M_to_S = yoneda.map U_M.hom ∧
      MorphismProperty.presheaf @Etale.{u} q_M ∧
      MorphismProperty.presheaf @Surjective.{u} q_M ∧
      IsPullback (yoneda.map t_M.left) (yoneda.map s_M.left) q_M q_M ∧
      IsEquivalenceRelation t_M.left s_M.left ∧
      Etale s_M.left ∧ Etale t_M.left ∧
      IsClosedImmersion (pullback.lift t_M.left s_M.left (t_M.w.trans s_M.w.symm) :
        R_M.left ⟶ pullback U_M.hom U_M.hom) ∧
      (IsLocallyNoetherian S → LocallyOfFiniteType U.hom → LocallyOfFiniteType U_M.hom) ∧
      p_U ≫ M_to_S = yoneda.map U.hom ∧
      yoneda.map t.left ≫ p_U = yoneda.map s.left ≫ p_U ∧
      (∀ (A : Scheme.{u}ᵒᵖ ⥤ Type u),
        Presheaf.IsSheaf Scheme.fppfTopology.{u} A →
        yoneda.relativelyRepresentable (diag A) →
        (∃ (U_A : Scheme.{u}) (q_A : yoneda.obj U_A ⟶ A),
          MorphismProperty.presheaf @Etale.{u} q_A ∧
          MorphismProperty.presheaf @Surjective.{u} q_A) →
        ∀ (φ : yoneda.obj U.left ⟶ A),
          yoneda.map t.left ≫ φ = yoneda.map s.left ≫ φ →
          ∃! h : M ⟶ A, p_U ≫ h = φ) ∧
      (∀ (k : Type u) [Field k] [IsAlgClosed k],
        (∀ m : M.obj (op (Spec (.of k))),
          ∃ u : Spec (.of k) ⟶ U.left, p_U.app (op (Spec (.of k))) u = m) ∧
        (∀ u₁ u₂ : Spec (.of k) ⟶ U.left,
          p_U.app (op (Spec (.of k))) u₁ = p_U.app (op (Spec (.of k))) u₂ →
          ∃ r : Spec (.of k) ⟶ R.left, r ≫ t.left = u₁ ∧ r ≫ s.left = u₂)) := by
  exact keelMori_of_groupoidScheme
    { objects := U
      arrows := R
      source := s
      target := t
      comp := comp
      identity := id
      inverse := inv
      source_identity := h_src_id
      target_identity := h_tgt_id
      source_inverse := h_src_inv
      target_inverse := h_tgt_inv
      source_comp := h_src_comp
      target_comp := h_tgt_comp
      left_identity := h_left_id
      right_identity := h_right_id
      left_inverse := h_left_inv
      right_inverse := h_right_inv
      assoc := h_assoc }
    hfin

/-- **Pure-Mathlib universal closedness of the Keel–Mori coarse moduli map** (Stacks `0DUT`):
for an étale groupoid scheme `(U, R, s, t, comp, id, inv)` over any base scheme `S` with finite
diagonal `(t, s) : R ⟶ U ×_S U`, and ANY categorical moduli space `(M, p_U)` of `(U, R)` among
algebraic spaces, the base change `P = U ×_M T ⟶ T` along any `g : h_T ⟶ M` sends every closed
`R`-saturated subset `C_P ⊆ P` to a closed subset of `T`. -/
public theorem keelMori_universallyClosed_of_etaleGroupoidScheme {S : Scheme.{u}}
    (U R : Over S) (s t : R ⟶ U)
    (comp : pullback s t ⟶ R) (id : U ⟶ R) (inv : R ⟶ R)
    (h_src_id : id ≫ s = 𝟙 U)
    (h_tgt_id : id ≫ t = 𝟙 U)
    (h_src_inv : inv ≫ s = t)
    (h_tgt_inv : inv ≫ t = s)
    (h_src_comp : comp ≫ s = pullback.snd s t ≫ s)
    (h_tgt_comp : comp ≫ t = pullback.fst s t ≫ t)
    (h_left_id : ∀ (T : Over S) (f : T ⟶ R) (w : (f ≫ t ≫ id) ≫ s = f ≫ t),
      pullback.lift (f ≫ t ≫ id) f w ≫ comp = f)
    (h_right_id : ∀ (T : Over S) (f : T ⟶ R) (w : f ≫ s = (f ≫ s ≫ id) ≫ t),
      pullback.lift f (f ≫ s ≫ id) w ≫ comp = f)
    (h_left_inv : ∀ (T : Over S) (f : T ⟶ R) (w : (f ≫ inv) ≫ s = f ≫ t),
      pullback.lift (f ≫ inv) f w ≫ comp = f ≫ s ≫ id)
    (h_right_inv : ∀ (T : Over S) (f : T ⟶ R) (w : f ≫ s = (f ≫ inv) ≫ t),
      pullback.lift f (f ≫ inv) w ≫ comp = f ≫ t ≫ id)
    (h_assoc : ∀ (T : Over S) (f g h : T ⟶ R)
      (wfg : f ≫ s = g ≫ t) (wgh : g ≫ s = h ≫ t)
      (w₁ : (pullback.lift f g wfg ≫ comp) ≫ s = h ≫ t)
      (w₂ : f ≫ s = (pullback.lift g h wgh ≫ comp) ≫ t),
      pullback.lift (pullback.lift f g wfg ≫ comp) h w₁ ≫ comp =
        pullback.lift f (pullback.lift g h wgh ≫ comp) w₂ ≫ comp)
    [Etale s.left] [Etale t.left]
    (hfin : IsFinite (pullback.lift t.left s.left (t.w.trans s.w.symm) :
      R.left ⟶ pullback U.hom U.hom))
    (M : Scheme.{u}ᵒᵖ ⥤ Type u)
    (hM_sh : Presheaf.IsSheaf Scheme.fppfTopology.{u} M)
    (hM_diag : yoneda.relativelyRepresentable (diag M))
    (hM_atlas : ∃ (U_M : Scheme.{u}) (q_M : yoneda.obj U_M ⟶ M),
      MorphismProperty.presheaf @Etale.{u} q_M ∧
      MorphismProperty.presheaf @Surjective.{u} q_M)
    (p_U : yoneda.obj U.left ⟶ M)
    (hpU_inv : yoneda.map t.left ≫ p_U = yoneda.map s.left ≫ p_U)
    (hpU_init : ∀ (A : Scheme.{u}ᵒᵖ ⥤ Type u),
      Presheaf.IsSheaf Scheme.fppfTopology.{u} A →
      yoneda.relativelyRepresentable (diag A) →
      (∃ (U_A : Scheme.{u}) (q_A : yoneda.obj U_A ⟶ A),
        MorphismProperty.presheaf @Etale.{u} q_A ∧
        MorphismProperty.presheaf @Surjective.{u} q_A) →
      ∀ (φ : yoneda.obj U.left ⟶ A),
        yoneda.map t.left ≫ φ = yoneda.map s.left ≫ φ →
        ∃! h : M ⟶ A, p_U ≫ h = φ)
    (T : Scheme.{u}) (g : yoneda.obj T ⟶ M)
    (P : Scheme.{u}) (pU : P ⟶ U.left) (pT : P ⟶ T)
    (hpb : IsPullback (yoneda.map pU) (yoneda.map pT) p_U g)
    (C_P : Set P) (hC_closed : IsClosed C_P)
    (hC_sat : ∀ (K : Type u) [Field K] (z₁ z₂ : Spec (.of K) ⟶ P) (r : Spec (.of K) ⟶ R.left),
      z₁ ≫ pT = z₂ ≫ pT → r ≫ t.left = z₁ ≫ pU → r ≫ s.left = z₂ ≫ pU →
      ∀ pt : Spec (.of K), z₁.base pt ∈ C_P ↔ z₂.base pt ∈ C_P) :
    IsClosed (pT.base '' C_P) :=
  keelMori_universallyClosed_of_groupoidScheme
    { objects := U
      arrows := R
      source := s
      target := t
      comp := comp
      identity := id
      inverse := inv
      source_identity := h_src_id
      target_identity := h_tgt_id
      source_inverse := h_src_inv
      target_inverse := h_tgt_inv
      source_comp := h_src_comp
      target_comp := h_tgt_comp
      left_identity := h_left_id
      right_identity := h_right_id
      left_inverse := h_left_inv
      right_inverse := h_right_inv
      assoc := h_assoc }
    hfin M hM_sh hM_diag hM_atlas p_U hpU_inv hpU_init T g P pU pT hpb C_P hC_closed hC_sat

end

end HodgeAtoms.Stack.StacksKeelMoriBridge
