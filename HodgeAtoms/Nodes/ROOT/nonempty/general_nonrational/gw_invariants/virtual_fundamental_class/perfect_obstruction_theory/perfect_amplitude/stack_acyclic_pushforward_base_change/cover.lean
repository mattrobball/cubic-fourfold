module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.base_change
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamiliesEtaleLocallyHProjective
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.bounded_space_model
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.identified_bounded_model_properties
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.identified_bounded_model_chart_property
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.scheme_model_of_restricted_pullback
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_pullback
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.RelativeDimensionDescent
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartLocality
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.SchemeEtaleZariski
open Opposite

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "DerEt[" X "]" => DerivedCategory.{1} (ModEt[X])
set_option quotPrecheck false in
local notation "single₀[" X "]" => DerivedCategory.singleFunctor (ModEt[X]) 0

/-- A scheme property stable under composition with étale maps and descending along
étale surjections holds for the composite of an étale atlas with a morphism that
has the property on some étale presentation. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.cover.stackAtlasCompProperty"]
theorem stackAtlasCompProperty {P : MorphismProperty Scheme.{0}}
    [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
    (hPcomp : ∀ {S T W : Scheme.{0}} (e : S ⟶ T) (f : T ⟶ W),
      Etale e → P f → P (e ≫ f))
    (hPdesc : ∀ {S T W : Scheme.{0}} (e : S ⟶ T) (f : T ⟶ W),
      Etale e → Surjective e → P (e ≫ f) → P f)
    {X : SchemePresheaf.{0}} {U : Scheme.{0}} (q : X ⟶ yoneda.obj U)
    (hq : HoldsViaSome P q) {A : Scheme.{0}} (a₀ : yoneda.obj A ⟶ X)
    (ha₀ : Spaces.EtaleAtlas a₀) :
    P (yoneda.preimage (a₀ ≫ q)) := by
  classical
  obtain ⟨π₁, hu₁⟩ := (holdsViaSome_iff_exists q).mp hq
  let hr := ha₀.relativelyRepresentable
  let B := hr.pullback π₁.a
  let bA : B ⟶ A := hr.fst' π₁.a
  let bU : B ⟶ π₁.U := hr.snd π₁.a
  have hbU_et : Etale bU := ha₀.etale.property π₁.a _ _ (hr.isPullback' π₁.a)
  have hbA_et : Etale bA :=
    π₁.isEtaleAtlas.etale.property a₀ _ _ (hr.isPullback' π₁.a).flip
  have hbA_surj : Surjective bA :=
    π₁.isEtaleAtlas.surjective.property a₀ _ _ (hr.isPullback' π₁.a).flip
  have key : bA ≫ yoneda.preimage (a₀ ≫ q) =
      bU ≫ yoneda.preimage (π₁.a ≫ q) := by
    apply yoneda.map_injective
    simp only [yoneda.map_comp, yoneda.map_preimage]
    rw [← Category.assoc, ← Category.assoc, hr.map_fst', hr.w]
  have hP1 : P (bU ≫ yoneda.preimage (π₁.a ≫ q)) := hPcomp bU _ hbU_et hu₁
  exact hPdesc bA _ hbA_et hbA_surj (key ▸ hP1)

/-- The composite of an étale atlas of the fibre space over an atlas of the base
with the structure map has relative dimension at most one: its fibre over a point
of the base atlas is étale over the geometric fibre scheme, which has dimension
at most one by hypothesis. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.cover.stackFiberDimensionLEAtlas"]
theorem stackFiberDimensionLEAtlas {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hM : IsDeligneMumford M.X)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    {U : Scheme.{0}} {p : StackInGroupoids.Hom (schemeStack U) M.X}
    (R0 : SpaceRep π.left p) {A : Scheme.{0}} (a₀ : yoneda.obj A ⟶ R0.space)
    (ha₀ : Spaces.EtaleAtlas a₀) :
    Stacks.AlgebraicGeometry.fiberDimensionLE 1 (yoneda.preimage (a₀ ≫ R0.toBase)) := by
  classical
  obtain ⟨rA, hrAmap⟩ : ∃ f : A ⟶ U, yoneda.map f = a₀ ≫ R0.toBase :=
    ⟨_, yoneda.map_preimage _⟩
  have hrAeq : yoneda.preimage (a₀ ≫ R0.toBase) = rA :=
    yoneda.map_injective (by rw [hrAmap]; exact yoneda.map_preimage _)
  rw [hrAeq, Stacks.AlgebraicGeometry.fiberDimensionLE_iff_forall_topologicalKrullDim_fiber_le]
  intro y
  let k := AlgebraicClosure ↥(U.residueField y)
  let gκk : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of ↥(U.residueField y)) :=
    Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k))
  let gk : Spec (CommRingCat.of k) ⟶ U := gκk ≫ U.fromSpecResidueField y
  let sk : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of k))) M.X :=
    (_root_.HodgeAtoms.schemeStackMap gk).vcomp p
  obtain ⟨R, D, d, e, he, hdprop, hdimD, -⟩ := hFibre k sk
  -- The pullback presheaf `P = R0.space ×_U Spec k` is isomorphic to `R.space`,
  -- by base change of representations along the scheme map `gk`.
  obtain ⟨Rc, eRc, heRc⟩ := spaceRep_comp_schemeStackMap π.left p R0 gk
  obtain ⟨e2, he2⟩ := space_representation_iso_over_base Rc R
  let hPiso : pullback R0.toBase (yoneda.map gk) ≅ R.space := eRc.symm.trans e2
  have hPiso_toBase : hPiso.hom ≫ R.toBase = pullback.snd R0.toBase (yoneda.map gk) := by
    have hh : hPiso.hom = eRc.inv ≫ e2.hom := by simp [hPiso]
    rw [hh, Category.assoc, he2, ← heRc, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  -- The scheme-theoretic pullback `Ayk = A ×_U Spec k` and its map to `D`.
  set Ayk := pullback rA gk with hAykdef
  have hPB : IsPullback (yoneda.map (pullback.fst rA gk)) (yoneda.map (pullback.snd rA gk))
      (yoneda.map rA) (yoneda.map gk) := (IsPullback.of_hasPullback rA gk).map yoneda
  let θiso : yoneda.obj Ayk ≅ pullback (yoneda.map rA) (yoneda.map gk) :=
    IsLimit.conePointUniqueUpToIso hPB.isLimit
      (limit.isLimit (cospan (yoneda.map rA) (yoneda.map gk)))
  have hmapcond : yoneda.map (pullback.fst rA gk) ≫ a₀ ≫ R0.toBase =
      yoneda.map (pullback.snd rA gk) ≫ yoneda.map gk := by
    rw [← hrAmap, ← yoneda.map_comp, ← yoneda.map_comp, pullback.condition]
  have heq : pullback.map (yoneda.map rA) (yoneda.map gk) R0.toBase (yoneda.map gk)
      a₀ (𝟙 _) (𝟙 _) (by simp [hrAmap]) (by simp) ≫
      pullback.fst R0.toBase (yoneda.map gk) =
      pullback.fst (yoneda.map rA) (yoneda.map gk) ≫ a₀ := pullback.lift_fst _ _ _
  have hsq1 : IsPullback
      (pullback.map (yoneda.map rA) (yoneda.map gk) R0.toBase (yoneda.map gk)
        a₀ (𝟙 _) (𝟙 _) (by simp [hrAmap]) (by simp))
      (pullback.fst (yoneda.map rA) (yoneda.map gk))
      (pullback.fst R0.toBase (yoneda.map gk)) a₀ := by
    refine ⟨⟨heq⟩, ⟨PullbackCone.IsLimit.mk heq (fun s =>
      pullback.lift s.snd (s.fst ≫ pullback.snd R0.toBase (yoneda.map gk)) ?_) ?_ ?_ ?_⟩⟩
    · have hw : s.fst ≫ pullback.fst R0.toBase (yoneda.map gk) = s.snd ≫ a₀ := (s.w WalkingCospan.Hom.inl).trans (s.w WalkingCospan.Hom.inr).symm
      rw [hrAmap, ← Category.assoc, ← hw, Category.assoc, pullback.condition]
      simp only [Category.assoc]
    · intro s
      have hw : s.fst ≫ pullback.fst R0.toBase (yoneda.map gk) = s.snd ≫ a₀ := (s.w WalkingCospan.Hom.inl).trans (s.w WalkingCospan.Hom.inr).symm
      have hmsnd : pullback.map (yoneda.map rA) (yoneda.map gk) R0.toBase
          (yoneda.map gk) a₀ (𝟙 _) (𝟙 _) (by simp [hrAmap]) (by simp) ≫
          pullback.snd R0.toBase (yoneda.map gk) =
          pullback.snd (yoneda.map rA) (yoneda.map gk) ≫ 𝟙 _ := pullback.lift_snd _ _ _
      apply pullback.hom_ext
      · calc pullback.lift s.snd (s.fst ≫ pullback.snd R0.toBase (yoneda.map gk)) _ ≫
              pullback.map (yoneda.map rA) (yoneda.map gk) R0.toBase (yoneda.map gk)
                a₀ (𝟙 _) (𝟙 _) (by simp [hrAmap]) (by simp) ≫
              pullback.fst R0.toBase (yoneda.map gk)
            = pullback.lift s.snd (s.fst ≫ pullback.snd R0.toBase (yoneda.map gk)) _ ≫
              (pullback.fst (yoneda.map rA) (yoneda.map gk) ≫ a₀) :=
              congrArg _ heq
          _ = (pullback.lift s.snd (s.fst ≫ pullback.snd R0.toBase (yoneda.map gk)) _ ≫
              pullback.fst (yoneda.map rA) (yoneda.map gk)) ≫ a₀ := (Category.assoc _ _ _).symm
          _ = s.snd ≫ a₀ := congrArg (· ≫ a₀) (pullback.lift_fst _ _ _)
          _ = s.fst ≫ pullback.fst R0.toBase (yoneda.map gk) := hw.symm
      · calc pullback.lift s.snd (s.fst ≫ pullback.snd R0.toBase (yoneda.map gk)) _ ≫
              pullback.map (yoneda.map rA) (yoneda.map gk) R0.toBase (yoneda.map gk)
                a₀ (𝟙 _) (𝟙 _) (by simp [hrAmap]) (by simp) ≫
              pullback.snd R0.toBase (yoneda.map gk)
            = pullback.lift s.snd (s.fst ≫ pullback.snd R0.toBase (yoneda.map gk)) _ ≫
              (pullback.snd (yoneda.map rA) (yoneda.map gk) ≫ 𝟙 _) :=
              congrArg _ hmsnd
          _ = pullback.lift s.snd (s.fst ≫ pullback.snd R0.toBase (yoneda.map gk)) _ ≫
              pullback.snd (yoneda.map rA) (yoneda.map gk) :=
              congrArg _ (Category.comp_id _)
          _ = s.fst ≫ pullback.snd R0.toBase (yoneda.map gk) := pullback.lift_snd _ _ _
    · intro s
      exact pullback.lift_fst _ _ _
    · intro s m hm1 hm2
      have hmsnd : pullback.map (yoneda.map rA) (yoneda.map gk) R0.toBase
          (yoneda.map gk) a₀ (𝟙 _) (𝟙 _) (by simp [hrAmap]) (by simp) ≫
          pullback.snd R0.toBase (yoneda.map gk) =
          pullback.snd (yoneda.map rA) (yoneda.map gk) ≫ 𝟙 _ := pullback.lift_snd _ _ _
      apply pullback.hom_ext
      · rw [pullback.lift_fst, hm2]
      · rw [pullback.lift_snd, show m ≫ pullback.snd (yoneda.map rA) (yoneda.map gk) =
          m ≫ pullback.map (yoneda.map rA) (yoneda.map gk) R0.toBase (yoneda.map gk)
            a₀ (𝟙 _) (𝟙 _) (by simp [hrAmap]) (by simp) ≫
            pullback.snd R0.toBase (yoneda.map gk) from by rw [hmsnd, Category.comp_id],
          ← Category.assoc, hm1]
  let θ : Ayk ⟶ D := yoneda.preimage (θiso.hom ≫
    pullback.map (yoneda.map rA) (yoneda.map gk) R0.toBase (yoneda.map gk)
      a₀ (𝟙 _) (𝟙 _) (by simp [hrAmap]) (by simp) ≫ hPiso.hom ≫ e.hom)
  have hθet : Etale θ := by
    have hpresh_iso : ∀ {F G : SchemePresheaf.{0}} (e' : F ≅ G),
        MorphismProperty.presheaf @Etale.{0} e'.hom := by
      intro F G e'
      refine ⟨Functor.relativelyRepresentable.of_isIso _ _, ?_⟩
      intro a b g fst snd h
      haveI : IsIso (yoneda.map snd) := h.isIso_snd_of_isIso
      haveI : IsIso snd :=
        CategoryTheory.Yoneda.fullyFaithful.isIso_of_isIso_map snd
      infer_instance
    have hpresh_map : MorphismProperty.presheaf @Etale.{0}
        (pullback.map (yoneda.map rA) (yoneda.map gk) R0.toBase (yoneda.map gk)
          a₀ (𝟙 _) (𝟙 _) (by simp [hrAmap]) (by simp)) := by
      apply MorphismProperty.relative.of_exists
      intro T β
      let B := ha₀.relativelyRepresentable.pullback (β ≫ pullback.fst R0.toBase (yoneda.map gk))
      let isoB : yoneda.obj B ≅ pullback a₀ (β ≫ pullback.fst R0.toBase (yoneda.map gk)) :=
        IsLimit.conePointUniqueUpToIso
          (ha₀.relativelyRepresentable.isPullback' (β ≫ pullback.fst R0.toBase (yoneda.map gk))).isLimit
          (limit.isLimit (cospan a₀ (β ≫ pullback.fst R0.toBase (yoneda.map gk))))
      have hcondB : yoneda.map (ha₀.relativelyRepresentable.fst'
            (β ≫ pullback.fst R0.toBase (yoneda.map gk))) ≫ yoneda.map rA =
          (yoneda.map (ha₀.relativelyRepresentable.snd
            (β ≫ pullback.fst R0.toBase (yoneda.map gk))) ≫
            β ≫ pullback.snd R0.toBase (yoneda.map gk)) ≫ yoneda.map gk := by
        rw [hrAmap, ← Category.assoc, ha₀.relativelyRepresentable.map_fst',
          ha₀.relativelyRepresentable.w, Category.assoc, Category.assoc, pullback.condition]
        simp only [Category.assoc]
      have hiso_fst : isoB.hom ≫ pullback.fst a₀ (β ≫ pullback.fst R0.toBase (yoneda.map gk)) =
          yoneda.map (ha₀.relativelyRepresentable.fst' (β ≫ pullback.fst R0.toBase (yoneda.map gk))) :=
        IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.left
      have hiso_snd : isoB.hom ≫ pullback.snd a₀ (β ≫ pullback.fst R0.toBase (yoneda.map gk)) =
          yoneda.map (ha₀.relativelyRepresentable.snd (β ≫ pullback.fst R0.toBase (yoneda.map gk))) :=
        IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.right
      have hsqB : IsPullback (pullback.lift
          (yoneda.map (ha₀.relativelyRepresentable.fst' (β ≫ pullback.fst R0.toBase (yoneda.map gk))))
          (yoneda.map (ha₀.relativelyRepresentable.snd (β ≫ pullback.fst R0.toBase (yoneda.map gk))) ≫
            β ≫ pullback.snd R0.toBase (yoneda.map gk)) hcondB)
          (yoneda.map (ha₀.relativelyRepresentable.snd (β ≫ pullback.fst R0.toBase (yoneda.map gk))))
          (pullback.map (yoneda.map rA) (yoneda.map gk) R0.toBase (yoneda.map gk)
            a₀ (𝟙 _) (𝟙 _) (by simp [hrAmap]) (by simp)) β := by
        refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => pullback.lift
          (s.fst ≫ pullback.fst (yoneda.map rA) (yoneda.map gk)) s.snd ?_ ≫ isoB.inv) ?_ ?_ ?_⟩⟩
        · apply pullback.hom_ext <;>
            simp only [pullback.map, Category.assoc, pullback.lift_fst, pullback.lift_snd] <;>
            simp [ha₀.relativelyRepresentable.map_fst', ha₀.relativelyRepresentable.w,
              ← Category.assoc]
        · have hw : s.fst ≫ pullback.map (yoneda.map rA) (yoneda.map gk) R0.toBase
              (yoneda.map gk) a₀ (𝟙 _) (𝟙 _) (by simp [hrAmap]) (by simp) =
              s.snd ≫ β := (s.w WalkingCospan.Hom.inl).trans (s.w WalkingCospan.Hom.inr).symm
          calc (s.fst ≫ pullback.fst (yoneda.map rA) (yoneda.map gk)) ≫ a₀
              = s.fst ≫ (pullback.fst (yoneda.map rA) (yoneda.map gk) ≫ a₀) :=
                Category.assoc _ _ _
            _ = s.fst ≫ (pullback.map (yoneda.map rA) (yoneda.map gk) R0.toBase
                (yoneda.map gk) a₀ (𝟙 _) (𝟙 _) (by simp [hrAmap]) (by simp) ≫
                pullback.fst R0.toBase (yoneda.map gk)) := congrArg _ heq.symm
            _ = (s.fst ≫ pullback.map (yoneda.map rA) (yoneda.map gk) R0.toBase
                (yoneda.map gk) a₀ (𝟙 _) (𝟙 _) (by simp [hrAmap]) (by simp)) ≫
                pullback.fst R0.toBase (yoneda.map gk) := (Category.assoc _ _ _).symm
            _ = (s.snd ≫ β) ≫ pullback.fst R0.toBase (yoneda.map gk) :=
              congrArg (· ≫ pullback.fst R0.toBase (yoneda.map gk)) hw
            _ = s.snd ≫ (β ≫ pullback.fst R0.toBase (yoneda.map gk)) := Category.assoc _ _ _
        · intro s
          have hw : s.fst ≫ pullback.map (yoneda.map rA) (yoneda.map gk) R0.toBase
              (yoneda.map gk) a₀ (𝟙 _) (𝟙 _) (by simp [hrAmap]) (by simp) =
              s.snd ≫ β := (s.w WalkingCospan.Hom.inl).trans (s.w WalkingCospan.Hom.inr).symm
          apply pullback.hom_ext
          · simp only [← hiso_fst]
            simp only [Category.assoc]
            simp only [pullback.lift_fst]
            simp only [← Category.assoc]
            simp only [Category.assoc _ isoB.inv isoB.hom, Iso.inv_hom_id, Category.comp_id]
            simp only [pullback.lift_fst]
          · simp only [← hiso_snd, ← hiso_fst]
            simp only [Category.assoc]
            simp only [pullback.lift_snd]
            simp only [← Category.assoc]
            simp only [Category.assoc _ isoB.inv isoB.hom, Iso.inv_hom_id, Category.comp_id]
            simp only [pullback.lift_snd]
            simp [pullback.map, ← hw, ← Category.assoc]
            simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
        · intro s
          simp only [← hiso_snd, ← Category.assoc, Category.assoc _ isoB.inv isoB.hom,
            Iso.inv_hom_id, Category.comp_id, pullback.lift_snd]
        · intro s m hm1 hm2
          apply (cancel_mono isoB.hom).mp
          simp only [Category.assoc _ isoB.inv isoB.hom, Iso.inv_hom_id, Category.comp_id]
          apply pullback.hom_ext
          · have hfact : m ≫ yoneda.map (ha₀.relativelyRepresentable.fst'
                (β ≫ pullback.fst R0.toBase (yoneda.map gk))) =
                s.fst ≫ pullback.fst (yoneda.map rA) (yoneda.map gk) := by
              have h := congrArg (· ≫ pullback.fst (yoneda.map rA) (yoneda.map gk)) hm1
              simp only [Category.assoc, pullback.lift_fst] at h
              exact h
            simp only [pullback.lift_fst, Category.assoc, hiso_fst]
            exact hfact
          · simp only [pullback.lift_snd, Category.assoc, hiso_snd]
            exact hm2
      exact ⟨B, pullback.lift
          (yoneda.map (ha₀.relativelyRepresentable.fst' (β ≫ pullback.fst R0.toBase (yoneda.map gk))))
          (yoneda.map (ha₀.relativelyRepresentable.snd (β ≫ pullback.fst R0.toBase (yoneda.map gk))) ≫
            β ≫ pullback.snd R0.toBase (yoneda.map gk)) hcondB,
        ha₀.relativelyRepresentable.snd (β ≫ pullback.fst R0.toBase (yoneda.map gk)), hsqB,
        ha₀.etale.property _ _ _ (hsqB.paste_horiz hsq1.flip)⟩
    haveI : (MorphismProperty.presheaf @Etale.{0}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{0})
    apply MorphismProperty.of_relative_map (F := yoneda)
    rw [show yoneda.map θ = θiso.hom ≫
      pullback.map (yoneda.map rA) (yoneda.map gk) R0.toBase (yoneda.map gk)
        a₀ (𝟙 _) (𝟙 _) (by simp [hrAmap]) (by simp) ≫ hPiso.hom ≫ e.hom from
        yoneda.map_preimage _]
    exact MorphismProperty.comp_mem _ _ _ (hpresh_iso θiso)
      (MorphismProperty.comp_mem _ _ _ hpresh_map
        (MorphismProperty.comp_mem _ _ _ (hpresh_iso hPiso) (hpresh_iso e)))
  -- Dimension inequalities.
  haveI : Etale θ := hθet
  have hdimAyk : topologicalKrullDim Ayk ≤ topologicalKrullDim D := by
    rw [Stacks.TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
    refine iSup_le fun a' => ?_
    rw [← Stacks.TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim,
      Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale θ a']
    exact Stacks.topologicalKrullDimAt_le_topologicalKrullDim _
  let φ : Ayk ⟶ rA.fiber y := pullback.lift (pullback.fst rA gk)
    (pullback.snd rA gk ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k)))
    (by rw [Category.assoc]; exact pullback.condition)
  let sB2 : Ayk ≅ pullback (rA.fiberToSpecResidueField y)
      (Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k))) :=
    (pullbackLeftPullbackSndIso rA (U.fromSpecResidueField y)
      (Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k)))).symm
  have hφeq : φ = sB2.hom ≫ pullback.fst (rA.fiberToSpecResidueField y)
      (Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k))) := by
    have hsB2 : sB2.hom = (pullbackLeftPullbackSndIso rA (U.fromSpecResidueField y)
        (Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k)))).inv := rfl
    apply pullback.hom_ext
    · rw [show φ ≫ pullback.fst rA (U.fromSpecResidueField y) = pullback.fst rA gk from
        pullback.lift_fst _ _ _, hsB2]
      calc pullback.fst rA gk = pullback.fst rA gk ≫ 𝟙 A := (Category.comp_id _).symm
        _ = (pullbackLeftPullbackSndIso rA (U.fromSpecResidueField y)
            (Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k)))).inv ≫
            pullback.fst (pullback.snd rA (U.fromSpecResidueField y))
              (Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k))) ≫
            pullback.fst rA (U.fromSpecResidueField y) ≫ 𝟙 A :=
          (pullbackLeftPullbackSndIso_inv_fst_assoc rA (U.fromSpecResidueField y)
            (Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k))) (𝟙 A)).symm
        _ = ((pullbackLeftPullbackSndIso rA (U.fromSpecResidueField y)
            (Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k)))).inv ≫
            pullback.fst (pullback.snd rA (U.fromSpecResidueField y))
              (Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k)))) ≫
            pullback.fst rA (U.fromSpecResidueField y) := by
          rw [Category.comp_id, ← Category.assoc]
    · rw [show φ ≫ pullback.snd rA (U.fromSpecResidueField y) =
        pullback.snd rA gk ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k)) from
        pullback.lift_snd _ _ _, hsB2]
      calc pullback.snd rA gk ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k))
          = pullback.snd rA gk ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k)) ≫
            𝟙 (Spec (CommRingCat.of ↥(U.residueField y))) := (Category.comp_id _).symm
        _ = (pullbackLeftPullbackSndIso rA (U.fromSpecResidueField y)
            (Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k)))).inv ≫
            pullback.fst (pullback.snd rA (U.fromSpecResidueField y))
              (Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k))) ≫
            pullback.snd rA (U.fromSpecResidueField y) ≫
            𝟙 (Spec (CommRingCat.of ↥(U.residueField y))) :=
          (pullbackLeftPullbackSndIso_inv_fst_snd_assoc rA (U.fromSpecResidueField y)
            (Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k)))
            (𝟙 (Spec (CommRingCat.of ↥(U.residueField y))))).symm
        _ = ((pullbackLeftPullbackSndIso rA (U.fromSpecResidueField y)
            (Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k)))).inv ≫
            pullback.fst (pullback.snd rA (U.fromSpecResidueField y))
              (Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k)))) ≫
            pullback.snd rA (U.fromSpecResidueField y) := by
          rw [show pullback.snd rA (U.fromSpecResidueField y) ≫
              𝟙 (Spec (CommRingCat.of ↥(U.residueField y))) =
            pullback.snd rA (U.fromSpecResidueField y) from Category.comp_id _,
            Category.assoc]
  have hSpecSurj : Surjective (Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k))) :=
    ⟨fun b => ⟨default, Subsingleton.elim _ _⟩⟩
  haveI : Surjective (Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k))) := hSpecSurj
  haveI : Flat (Spec.map (CommRingCat.ofHom (algebraMap ↥(U.residueField y) k))) := by infer_instance
  haveI : Flat φ := by
    rw [hφeq]
    infer_instance
  haveI : Surjective φ := by
    rw [hφeq]
    infer_instance
  calc topologicalKrullDim (rA.fiber y) ≤ topologicalKrullDim Ayk :=
        AlgebraicGeometry.Scheme.Hom.topologicalKrullDim_le_of_flat_of_surjective φ
    _ ≤ topologicalKrullDim D := hdimAyk
    _ ≤ ((1 : ℕ) : WithBot ℕ∞) := by exact_mod_cast hdimD

/-- A proper flat finitely presented algebraic space of relative dimension at most
one over a scheme, with the three properties read on étale presentations and on
the composite of every étale atlas, is a family of curves on a bounded big fppf
site over the integers. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.cover.stackCurveFamilyOfSpace"]
theorem stackCurveFamilyOfSpace {X : SchemePresheaf.{0}} {U : Scheme.{0}}
    (hX : Spaces.IsAlgebraicSpace X) (q : X ⟶ yoneda.obj U)
    (hqProper : IsProperHom q) (hqFlat : HoldsViaSome @Flat q)
    (hqLFP : HoldsViaSome @LocallyOfFinitePresentation q)
    (hdim : ∀ {A : Scheme.{0}} (a₀ : yoneda.obj A ⟶ X), Spaces.EtaleAtlas a₀ →
      Stacks.AlgebraicGeometry.fiberDimensionLE 1 (yoneda.preimage (a₀ ≫ q))) :
    ∃ (B : Stacks.AlgebraicGeometry.BigFppfSite.{0})
      (hZ : B.Contains Stacks.AlgebraicGeometry.integerBase)
      (C : Stacks.AlgebraicGeometry.CurveFamily B hZ)
      (eT : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B
        Stacks.AlgebraicGeometry.integerBase hZ).obj C.base ≅ U)
      (eX : C.total.obj ≅
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B
          Stacks.AlgebraicGeometry.integerBase hZ).op ⋙ X)
      (A : Scheme.{0}) (a₀ : yoneda.obj A ⟶ X) (_ : Spaces.EtaleAtlas a₀),
      B.Contains A ∧
      ∀ (V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ)
        (x : C.total.obj.obj (op V)),
        q.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B
          Stacks.AlgebraicGeometry.integerBase hZ).obj V)) (eX.hom.app (op V) x) =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B
            Stacks.AlgebraicGeometry.integerBase hZ).map (C.toBase.hom.app (op V) x) ≫ eT.hom := by
  obtain ⟨B, hZ, T₀, X₀, r, eT, eX, A, a₀, ha₀, hA, hcompat⟩ :=
    bounded_space_model X hX q
  let p : EtalePresentation X := ⟨A, a₀, ha₀⟩
  let rA : A ⟶ U := yoneda.preimage (a₀ ≫ q)
  have hrA : a₀ ≫ q = yoneda.map rA := (yoneda.map_preimage _).symm
  have hflat : Flat rA := stackAtlasCompProperty (P := @Flat)
    (fun e f he hf => by have : Etale e := he; have : Flat f := hf; infer_instance)
    (fun e f he hsurj hf => by
      have : Etale e := he; have : Surjective e := hsurj; have : Flat (e ≫ f) := hf
      exact AlgebraicGeometry.Flat.of_comp_surjective e f)
    q hqFlat a₀ ha₀
  have hlfp : LocallyOfFinitePresentation rA := stackAtlasCompProperty
    (P := @LocallyOfFinitePresentation)
    (fun e f he hf => by
      have : Etale e := he; have : LocallyOfFinitePresentation f := hf; infer_instance)
    (fun e f he hsurj hf => by
      have : Etale e := he; have : Surjective e := hsurj
      have : LocallyOfFinitePresentation (e ≫ f) := hf
      have : Smooth e := inferInstance
      exact AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_surjective e f)
    q hqLFP a₀ ha₀
  have hchart := identified_bounded_model_chart_property B hZ T₀ X₀ r X hX q
    eT eX hcompat p hA
  have hproperTransfer := (identified_bounded_model_properties B hZ T₀ X₀ r
    X hX q eT eX hcompat p hA).2
  have hnflat : Stacks.AlgebraicGeometry.Space.IsFlat B
      Stacks.AlgebraicGeometry.integerBase hZ r.hom :=
    hchart @Flat Stacks.AlgebraicGeometry.Flat.isEtaleLocalOnSourceAndTarget hflat
  have hnlfp : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B
      Stacks.AlgebraicGeometry.integerBase hZ r.hom :=
    hchart @LocallyOfFinitePresentation
      Stacks.AlgebraicGeometry.LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget hlfp
  have hnproper : Stacks.AlgebraicGeometry.Space.IsProper B
      Stacks.AlgebraicGeometry.integerBase hZ r.hom :=
    hproperTransfer hqProper
  have hlocal : Stacks.AlgebraicGeometry.IsEtaleLocalOnSourceAndTarget
      (Stacks.AlgebraicGeometry.fiberDimensionLE.{0} 1) := by
    refine ⟨⟨?_⟩, ?_, ?_⟩
    · intro Y Z W g hg f hf x
      have : Etale g := hg
      change Stacks.topologicalKrullDimAt ((g ≫ f).fiber ((g ≫ f) x))
        ((g ≫ f).asFiber x) ≤ 1
      rw [Stacks.AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_etale_square
        (g ≫ f) g (𝟙 W) f (by simp) x]
      exact hf (g x)
    · intro Y Z W f hf g hg
      have : Etale g := hg
      intro x
      rw [Stacks.AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_etale_square
        (pullback.snd f g) (pullback.fst f g) g f pullback.condition x]
      exact hf _
    · intro Y Z f
      constructor
      · intro hf x
        exact ⟨Y, Z, 𝟙 Y, 𝟙 Z, f, x, inferInstance, inferInstance,
          rfl, by simp, hf⟩
      · intro h x
        obtain ⟨Y', Z', a', b', f', y, ha', hb', hy, hcomm, hf'⟩ := h x
        have : Etale a' := ha'
        have : Etale b' := hb'
        have h := hf' y
        rw [Stacks.AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_etale_square
          f' a' b' f hcomm.symm y, hy] at h
        exact h
  have hbound : Stacks.AlgebraicGeometry.fiberDimensionLE 1 rA := hdim a₀ ha₀
  have hchart2 := identified_bounded_model_chart_property B hZ T₀ X₀ r X hX q
    eT eX hcompat p hA (Stacks.AlgebraicGeometry.fiberDimensionLE 1) hlocal hbound
  have hsurj := (Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_surjectiveChart
    B Stacks.AlgebraicGeometry.integerBase hZ
    (Stacks.AlgebraicGeometry.fiberDimensionLE 1) hlocal X₀.property
    (Stacks.AlgebraicGeometry.schemeSpace T₀).property r.hom).mp hchart2
  let C : Stacks.AlgebraicGeometry.CurveFamily B hZ :=
    { base := T₀
      total := X₀
      toBase := r
      flat := hnflat
      proper := hnproper
      finitePresentation := ⟨hnlfp, hnproper.2.1.2,
        Stacks.AlgebraicGeometry.Space.isQuasiSeparated_of_isSeparated B
          Stacks.AlgebraicGeometry.integerBase hZ hnproper.1⟩
      relativeDimensionLE :=
        Stacks.AlgebraicGeometry.Space.hasRelativeDimensionLE_of_holdsOnSurjectiveEtaleChart
          B Stacks.AlgebraicGeometry.integerBase hZ X₀.property r.hom 1 hsurj }
  exact ⟨B, hZ, C, eT, eX, A, a₀, ha₀, hA, hcompat⟩

/-- Étale locally on an étale atlas of the base, the pulled-back family is a
projective scheme: there is an étale atlas `p : U → M`, a representation `R0` of
the pulled-back family over `U` with proper flat finitely presented projection,
and an étale cover of `U` by schemes `V_i` over each of which the pulled-back
family is represented by a projective scheme `Z_i → V_i`, flat and locally of
finite presentation. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.cover.stackEtaleSchemeCover"]
theorem stackEtaleSchemeCover {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hProper : IsProperStack π.left)
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf))) :
    ∃ (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) M.X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      ∃ (R0 : SpaceRep π.left p), IsProperHom R0.toBase ∧
      ∃ 𝒱 : Scheme.Cover.{0} Scheme.etalePrecoverage U,
        ∀ i : 𝒱.I₀, ∃ (Z : Scheme.{0}) (z : Z ⟶ 𝒱.X i) (b : yoneda.obj Z ⟶ R0.space),
          IsPullback b (yoneda.map z) R0.toBase (yoneda.map (𝒱.f i)) ∧
          Stacks.AlgebraicGeometry.IsProjectiveMorphism z ∧ Flat z ∧
          LocallyOfFinitePresentation z ∧ IsProper z := by
  obtain ⟨U, p, hpEt, hpSurj⟩ := hM.exists_etale_atlas
  obtain ⟨R0, hR0p⟩ := hProper.2.2 U p
  obtain ⟨R1, hR1⟩ := hFlatFP.2.2 U p
  have hqFlat : HoldsViaSome @Flat R0.toBase := by
    have h1 : HoldsViaSome @Flat R1.toBase := by
      obtain ⟨π₁, hπ₁⟩ := (holdsViaSome_iff_exists R1.toBase).mp hR1
      exact (holdsViaSome_iff_exists R1.toBase).mpr ⟨π₁, hπ₁.1⟩
    exact holdsViaSome_toBase_of_spaceRep_iso h1
  have hqLFP : HoldsViaSome @LocallyOfFinitePresentation R0.toBase := by
    have h1 : HoldsViaSome @LocallyOfFinitePresentation R1.toBase := by
      obtain ⟨π₁, hπ₁⟩ := (holdsViaSome_iff_exists R1.toBase).mp hR1
      exact (holdsViaSome_iff_exists R1.toBase).mpr ⟨π₁, hπ₁.2⟩
    exact holdsViaSome_toBase_of_spaceRep_iso h1
  have hpSurj' : IsRepresentableWith (HoldsViaSome @Surjective) p := by
    refine ⟨fun _ => inferInstance, hProper.2.1, fun T t => ?_⟩
    obtain ⟨R, π₁, hπ₁⟩ := hpSurj.2.2 T t
    exact ⟨R, (holdsViaSome_iff_exists R.toBase).mpr ⟨π₁, hπ₁⟩⟩
  obtain ⟨B, hZ, Cfam, eT, eX, A, a₀, ha₀, hA, hcompat⟩ :=
    stackCurveFamilyOfSpace R0.isAlgebraicSpace R0.toBase hR0p hqFlat hqLFP
      (fun a₀ ha₀ => stackFiberDimensionLEAtlas π hM hFibre R0 a₀ ha₀)
  obtain ⟨J, V, φ, hφ, hcoverV, hmodels⟩ :=
    Stacks.AlgebraicGeometry.CurveFamily.exists_etaleCovering_isPullback_isProjectiveMorphism Cfam
  let W : J → Scheme.{0} := fun j =>
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B
      Stacks.AlgebraicGeometry.integerBase hZ).obj (V j)
  let w : ∀ j, W j ⟶ U := fun j =>
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B
      Stacks.AlgebraicGeometry.integerBase hZ).map (φ j) ≫ eT.hom
  have hwet : ∀ j, Etale (w j) := by
    intro j
    have := hφ j
    exact inferInstanceAs (Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B
      Stacks.AlgebraicGeometry.integerBase hZ).map (φ j) ≫ eT.hom))
  have hpoint : ∀ t : U, ∃ j, t ∈ Set.range (w j) := by
    intro t
    obtain ⟨j, u, hu⟩ := hcoverV (eT.inv t)
    refine ⟨j, u, ?_⟩
    change eT.hom ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B
      Stacks.AlgebraicGeometry.integerBase hZ).map (φ j) u) = t
    rw [hu]
    change (eT.inv ≫ eT.hom) t = t
    rw [Iso.inv_hom_id]
    rfl
  refine ⟨U, p, hpEt, hpSurj', R0, hR0p,
    Scheme.Cover.mkOfCovers J W w hpoint hwet, fun j => ?_⟩
  obtain ⟨Z, p', z, hsq, hproj⟩ := hmodels j
  obtain ⟨b, hb⟩ := scheme_model_of_restricted_pullback B hZ Cfam.base
    Cfam.total.obj Cfam.toBase.hom R0.space R0.isAlgebraicSpace R0.toBase eT eX
    hcompat A a₀ ha₀ hA (φ j) z p'.hom
      (Stacks.AlgebraicGeometry.AlgebraicSpaces.isPullback_hom B
        Stacks.AlgebraicGeometry.integerBase hZ hsq)
  let Zs := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B
    Stacks.AlgebraicGeometry.integerBase hZ).obj Z
  let zs : Zs ⟶ W j := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B
    Stacks.AlgebraicGeometry.integerBase hZ).map z
  have hb' : IsPullback b (yoneda.map zs) R0.toBase (yoneda.map (w j)) := hb
  have hflat_rA : Flat (yoneda.preimage (a₀ ≫ R0.toBase)) :=
    stackAtlasCompProperty (P := @Flat)
      (fun e f he hf => by have : Etale e := he; have : Flat f := hf; infer_instance)
      (fun e f he hsurj hf => by
        have : Etale e := he; have : Surjective e := hsurj
        have : Flat (e ≫ f) := hf
        exact AlgebraicGeometry.Flat.of_comp_surjective e f)
      R0.toBase hqFlat a₀ ha₀
  have hlfp_rA : LocallyOfFinitePresentation (yoneda.preimage (a₀ ≫ R0.toBase)) :=
    stackAtlasCompProperty (P := @LocallyOfFinitePresentation)
      (fun e f he hf => by
        have : Etale e := he; have : LocallyOfFinitePresentation f := hf
        infer_instance)
      (fun e f he hsurj hf => by
        have : Etale e := he; have : Surjective e := hsurj
        have : LocallyOfFinitePresentation (e ≫ f) := hf
        have : Smooth e := inferInstance
        exact AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_surjective e f)
      R0.toBase hqLFP a₀ ha₀
  let hr := ha₀.relativelyRepresentable
  let B := hr.pullback b
  let bZ : B ⟶ Zs := hr.snd b
  let bA : B ⟶ A := hr.fst' b
  have hbZ_et : Etale bZ := ha₀.etale.property b _ _ (hr.isPullback' b)
  have hbZ_surj : Surjective bZ := ha₀.surjective.property b _ _ (hr.isPullback' b)
  have hpaste : IsPullback (yoneda.map bA) (yoneda.map (bZ ≫ zs))
      (yoneda.map (yoneda.preimage (a₀ ≫ R0.toBase))) (yoneda.map (w j)) := by
    have h := (hr.isPullback' b).paste_vert hb'
    rw [show a₀ ≫ R0.toBase =
      yoneda.map (yoneda.preimage (a₀ ≫ R0.toBase)) from
        (yoneda.map_preimage (a₀ ≫ R0.toBase)).symm, ← yoneda.map_comp] at h
    exact h
  have hPB : IsPullback
      (yoneda.map (pullback.fst (yoneda.preimage (a₀ ≫ R0.toBase)) (w j)))
      (yoneda.map (pullback.snd (yoneda.preimage (a₀ ≫ R0.toBase)) (w j)))
      (yoneda.map (yoneda.preimage (a₀ ≫ R0.toBase))) (yoneda.map (w j)) :=
    (IsPullback.of_hasPullback _ _).map yoneda
  let hiso : yoneda.obj B ≅ yoneda.obj (pullback (yoneda.preimage (a₀ ≫ R0.toBase)) (w j)) :=
    IsLimit.conePointUniqueUpToIso hpaste.isLimit hPB.isLimit
  let sB : B ≅ pullback (yoneda.preimage (a₀ ≫ R0.toBase)) (w j) :=
    yoneda.preimageIso hiso
  have hkey : bZ ≫ zs =
      sB.hom ≫ pullback.snd (yoneda.preimage (a₀ ≫ R0.toBase)) (w j) := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp]
    have hw := IsLimit.conePointUniqueUpToIso_hom_comp hpaste.isLimit hPB.isLimit
      WalkingCospan.right
    simpa [hiso, sB, PullbackCone.snd] using hw.symm
  have hflat_z : Flat zs := by
    haveI : Flat (yoneda.preimage (a₀ ≫ R0.toBase)) := hflat_rA
    haveI : Flat (bZ ≫ zs) := by rw [hkey]; infer_instance
    haveI : Etale bZ := hbZ_et
    haveI : Surjective bZ := hbZ_surj
    exact AlgebraicGeometry.Flat.of_comp_surjective bZ zs
  have hlfp_z : LocallyOfFinitePresentation zs := by
    haveI : LocallyOfFinitePresentation (yoneda.preimage (a₀ ≫ R0.toBase)) := hlfp_rA
    haveI : LocallyOfFinitePresentation (bZ ≫ zs) := by rw [hkey]; infer_instance
    haveI : Etale bZ := hbZ_et
    haveI : Surjective bZ := hbZ_surj
    haveI : Smooth bZ := inferInstance
    exact AlgebraicGeometry.LocallyOfFinitePresentation.of_comp_surjective bZ zs
  exact ⟨Zs, zs, b, hb', hproj, hflat_z, hlfp_z,
    Stacks.AlgebraicGeometry.IsProjective.isProper hproj.isProjective⟩

end HodgeAtoms.Stack
