module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.fixed_end_noetherian
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Refining a perfect-amplitude étale cover of `M_{0,n}(Y, β)` to a finite affine étale cover
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- Any complex `K` of perfect amplitude in `[-1, 0]` on the Deligne–Mumford stable-map stack
`M = stableMapDMRealization Y n β` admits a finite covering family of affine representable étale
scheme charts covering the small étale site of `M.X`, over each of which `K` admits a local
presentation. -/
theorem exists_finite_affine_etale_cover_with_presentation
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (K : DerivedCategory (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (stableMapDMRealization Y n β).X.toSchPseudofunctor))))
    (hK : PerfectAmplitudeComplex (stableMapDMRealization Y n β).X hM K) :
    ∃ (m : ℕ) (W : Fin m → Scheme.{0})
      (w : ∀ k, StackInGroupoids.Hom (schemeStack (W k)) (stableMapDMRealization Y n β).X)
      (hw_et : ∀ k, IsRepresentableWith (HoldsViaSome @Etale) (w k)),
      (∀ k, IsAffine (W k)) ∧
      (∀ k, HasLocalPresentation hM K (w k)) ∧
      (etaleTopology (stableMapDMRealization Y n β).X.toSchPseudofunctor).CoversTop
        (fun k => ⟨AlgSpace.ofScheme.obj (W k), w k, hw_et k⟩) := by
  classical
  let M := stableMapDMRealization Y n β
  obtain ⟨_, _, hMft⟩ := stableMapDMRealization_dm Y n β
  have hNoeth : TopologicalSpace.NoetherianSpace (StackPoints M.X) :=
    isFiniteTypeStack_noetherianSpace hMft
  have hCompact : IsCompact (Set.univ : Set (StackPoints M.X)) :=
    TopologicalSpace.NoetherianSpace.isCompact Set.univ
  obtain ⟨-, A, -, -⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff M).1 hMft
  have hAsurj : Function.Surjective (StackPoints.ofScheme A.map) := by
    intro p
    obtain ⟨u, hu⟩ := (points_atlas_and_space_agreement.2 A).2.2 p
    exact ⟨u, hu⟩
  -- Unpack the perfect-amplitude cover of `K` and refine each chart by its affine opens.
  obtain ⟨ι, V, v, hv, hsurj, hpres⟩ := hK
  let J := Σ i : ι, (V i).affineOpens
  let W₀ : J → Scheme.{0} := fun ⟨_, O⟩ => ↑O.1
  let w₀ : ∀ j : J, StackInGroupoids.Hom (schemeStack (W₀ j)) M.X :=
    fun ⟨i, O⟩ => (schemeStackMap O.1.ι).vcomp (v i)
  have hAff₀ : ∀ j : J, IsAffine (W₀ j) := fun ⟨_, O⟩ => inferInstance
  have hw₀_et : ∀ j : J, IsRepresentableWith (HoldsViaSome @Etale) (w₀ j) := fun ⟨i, O⟩ =>
    compositionRepresentableEtale _ _ (schemeStackMap_openImmersion_representableEtale O.1.ι) (hv i)
  have hpres₀ : ∀ j : J, HasLocalPresentation hM K (w₀ j) := by
    rintro ⟨i, O⟩
    obtain ⟨hVi, instVi, P, hPz, hPf, ⟨ιP⟩⟩ := hpres i
    have hOdm : IsDeligneMumford (schemeStack (↑O.1 : Scheme.{0})) :=
      schemeStack_isDeligneMumford (↑O.1 : Scheme.{0})
    have hres := @localPresentation_restriction M.X hM (smallEtaleHasDerivedCategory M.X) K
      (V i) (v i) (hv i) hVi instVi P hPz hPf ιP.symm
      (↑O.1 : Scheme.{0}) (w₀ ⟨i, O⟩) (hw₀_et ⟨i, O⟩) hOdm
      (smallEtaleHasDerivedCategory (schemeStack (↑O.1 : Scheme.{0})))
      O.1.ι (Iso.refl _)
    obtain ⟨hP'z, hP'f, ⟨⟨comp, _⟩⟩⟩ := hres
    exact ⟨hOdm, smallEtaleHasDerivedCategory (schemeStack (↑O.1 : Scheme.{0})), _,
      hP'z, hP'f, ⟨comp.symm⟩⟩
  -- Field-spectrum helper facts for `StackPoints.ofScheme` and `Points`.
  have hfield : ∀ {L : Scheme.{0}}, IsSpecOfField L → Subsingleton L ∧ Nonempty L := by
    intro L hL
    exact isSpecOfField_subsingleton hL
  have hfact : ∀ {L S : Scheme.{0}} (hL : IsSpecOfField L) (l : L) (t : L ⟶ S) (s : S),
      t l = s → ∃ i : L ⟶ Spec (S.residueField s), i ≫ S.fromSpecResidueField s = t := by
    intro L S hL l t s ht
    obtain ⟨hsubL, _⟩ := hfield hL
    letI := hsubL
    obtain ⟨F, hF, ⟨eF⟩⟩ := hL
    letI := hF.toField
    let t' : Spec (CommRingCat.of F) ⟶ S := eF.inv ≫ t
    have ht' : t' (IsLocalRing.closedPoint F) = s := by
      have h1 : eF.inv (IsLocalRing.closedPoint F) = l := Subsingleton.elim _ _
      show t (eF.inv (IsLocalRing.closedPoint F)) = s
      rw [h1, ht]
    subst ht'
    refine ⟨eF.hom ≫ Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo t')), ?_⟩
    have hdesc := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField F S t'
    calc (eF.hom ≫ Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo t'))) ≫
            S.fromSpecResidueField (t' (IsLocalRing.closedPoint F))
        = eF.hom ≫ (Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo t')) ≫
            S.fromSpecResidueField (t' (IsLocalRing.closedPoint F))) := Category.assoc _ _ _
      _ = eF.hom ≫ t' := by rw [hdesc]
      _ = t := by
          show eF.hom ≫ eF.inv ≫ t = t
          rw [← Category.assoc, eF.hom_inv_id, Category.id_comp]
  have heqv : ∀ {a b : StackFieldPoint M.X.toSchPseudofunctor},
      Relation.EqvGen StackPoints.Rel a b → StackPoints.Rel a b := by
    intro a b h
    induction h with
    | rel a b hab => exact hab
    | refl a =>
      exact StackPoints.rel_iff.mpr ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨Iso.refl _⟩⟩
    | symm a b _ ih =>
      obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp ih
      exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩
    | trans a b c _ _ ihab ihbc =>
      exact StackPoints.rel_iff.mpr
        (StackPoints.rel_trans (StackPoints.rel_iff.mp ihab) (StackPoints.rel_iff.mp ihbc))
  have hmk : ∀ {S : Scheme.{0}} (f : StackInGroupoids.Hom (schemeStack S) M.X) (s : S),
      StackPoints.ofScheme f s = StackPoints.mk
        ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (M.X.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
            ((f.app (.mk (op S))).toFunctor.obj
              (show ULift.{1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))⟩ := fun _ _ => rfl
  have hpull : ∀ {S₁ S₂ S : Scheme.{0}} (i : S₁ ⟶ S₂) (t : S₂ ⟶ S),
      ((schemeStack S).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
          (show ULift.{1} (Discrete (S₂ ⟶ S)) from ⟨⟨t⟩⟩) =
        (show ULift.{1} (Discrete (S₁ ⟶ S)) from ⟨⟨i ≫ t⟩⟩) := fun _ _ => rfl
  have hpull_id : ∀ {S' S : Scheme.{0}} (t : S' ⟶ S),
      ((schemeStack S).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
          (show ULift.{1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) =
        (show ULift.{1} (Discrete (S' ⟶ S)) from ⟨⟨t⟩⟩) := by
    intro S' S t
    rw [hpull t (𝟙 S), Category.comp_id]
  -- Two-map backward criterion: isomorphic pullbacks over a field spectrum give equal stack points.
  have hEqOfIso : ∀ {S₁ S₂ : Scheme.{0}}
      (f₁ : StackInGroupoids.Hom (schemeStack S₁) M.X)
      (f₂ : StackInGroupoids.Hom (schemeStack S₂) M.X)
      (s₁ : S₁) (s₂ : S₂) (L : Scheme.{0}) (hL : IsSpecOfField L) (l : L)
      (t₁ : L ⟶ S₁) (t₂ : L ⟶ S₂),
      t₁ l = s₁ → t₂ l = s₂ →
      ((f₁.app (.mk (op L))).toFunctor.obj (show ULift.{1} (Discrete (L ⟶ S₁)) from ⟨⟨t₁⟩⟩) ≅
        (f₂.app (.mk (op L))).toFunctor.obj (show ULift.{1} (Discrete (L ⟶ S₂)) from ⟨⟨t₂⟩⟩)) →
      StackPoints.ofScheme f₁ s₁ = StackPoints.ofScheme f₂ s₂ := by
    intro S₁ S₂ f₁ f₂ s₁ s₂ L hL l t₁ t₂ ht₁ ht₂ e
    obtain ⟨i₁, hi₁⟩ := hfact hL l t₁ s₁ ht₁
    obtain ⟨i₂, hi₂⟩ := hfact hL l t₂ s₂ ht₂
    have hobj₁ : (show ULift.{1} (Discrete (L ⟶ S₁)) from ⟨⟨i₁ ≫ S₁.fromSpecResidueField s₁⟩⟩) =
        (show ULift.{1} (Discrete (L ⟶ S₁)) from ⟨⟨t₁⟩⟩) :=
      congrArg (fun g : L ⟶ S₁ => (⟨⟨g⟩⟩ : ULift.{1} (Discrete (L ⟶ S₁)))) hi₁
    have hobj₂ : (show ULift.{1} (Discrete (L ⟶ S₂)) from ⟨⟨i₂ ≫ S₂.fromSpecResidueField s₂⟩⟩) =
        (show ULift.{1} (Discrete (L ⟶ S₂)) from ⟨⟨t₂⟩⟩) :=
      congrArg (fun g : L ⟶ S₂ => (⟨⟨g⟩⟩ : ULift.{1} (Discrete (L ⟶ S₂)))) hi₂
    rw [hmk f₁ s₁, hmk f₂ s₂]
    apply StackPoints.sound
    apply StackPoints.rel_iff.mpr
    refine ⟨L, hL, i₁, i₂, ⟨?_⟩⟩
    exact
      (M.X.toSchPseudofunctor.map i₁.op.toLoc).toFunctor.mapIso
        ((Cat.Hom.toNatIso (f₁.naturality (S₁.fromSpecResidueField s₁).op.toLoc)).symm.app
          (show ULift.{1} (Discrete (S₁ ⟶ S₁)) from ⟨⟨𝟙 S₁⟩⟩) ≪≫
         (f₁.app (.mk (op (Spec (S₁.residueField s₁))))).toFunctor.mapIso
          (eqToIso (hpull_id (S₁.fromSpecResidueField s₁)))) ≪≫
      (Cat.Hom.toNatIso (f₁.naturality i₁.op.toLoc)).symm.app
        (show ULift.{1} (Discrete (Spec (S₁.residueField s₁) ⟶ S₁)) from
          ⟨⟨S₁.fromSpecResidueField s₁⟩⟩) ≪≫
      (f₁.app (.mk (op L))).toFunctor.mapIso
        (eqToIso (hpull i₁ (S₁.fromSpecResidueField s₁)) ≪≫ eqToIso hobj₁) ≪≫
      e ≪≫
      (f₂.app (.mk (op L))).toFunctor.mapIso
        ((eqToIso (hpull i₂ (S₂.fromSpecResidueField s₂)) ≪≫ eqToIso hobj₂).symm) ≪≫
      (Cat.Hom.toNatIso (f₂.naturality i₂.op.toLoc)).app
        (show ULift.{1} (Discrete (Spec (S₂.residueField s₂) ⟶ S₂)) from
          ⟨⟨S₂.fromSpecResidueField s₂⟩⟩) ≪≫
      (M.X.toSchPseudofunctor.map i₂.op.toLoc).toFunctor.mapIso
        ((f₂.app (.mk (op (Spec (S₂.residueField s₂))))).toFunctor.mapIso
          (eqToIso (hpull_id (S₂.fromSpecResidueField s₂))).symm ≪≫
         (Cat.Hom.toNatIso (f₂.naturality (S₂.fromSpecResidueField s₂).op.toLoc)).app
          (show ULift.{1} (Discrete (S₂ ⟶ S₂)) from ⟨⟨𝟙 S₂⟩⟩))
  -- Two-map forward criterion: equal stack points give isomorphic pullbacks over a common field.
  have hIsoOfEq : ∀ {S₁ S₂ : Scheme.{0}}
      (f₁ : StackInGroupoids.Hom (schemeStack S₁) M.X)
      (f₂ : StackInGroupoids.Hom (schemeStack S₂) M.X)
      (s₁ : S₁) (s₂ : S₂),
      StackPoints.ofScheme f₁ s₁ = StackPoints.ofScheme f₂ s₂ →
      ∃ (L : Scheme.{0}) (_ : IsSpecOfField L)
        (i₁ : L ⟶ Spec (S₁.residueField s₁)) (i₂ : L ⟶ Spec (S₂.residueField s₂)),
        Nonempty ((f₁.app (.mk (op L))).toFunctor.obj
            (show ULift.{1} (Discrete (L ⟶ S₁)) from ⟨⟨i₁ ≫ S₁.fromSpecResidueField s₁⟩⟩) ≅
          (f₂.app (.mk (op L))).toFunctor.obj
            (show ULift.{1} (Discrete (L ⟶ S₂)) from ⟨⟨i₂ ≫ S₂.fromSpecResidueField s₂⟩⟩)) := by
    intro S₁ S₂ f₁ f₂ s₁ s₂ h
    rw [hmk f₁ s₁, hmk f₂ s₂, StackPoints.mk_eq_mk] at h
    obtain ⟨L, hL, i₁, i₂, ⟨e⟩⟩ := StackPoints.rel_iff.mp (heqv h)
    refine ⟨L, hL, i₁, i₂, ⟨?_⟩⟩
    exact
      (f₁.app (.mk (op L))).toFunctor.mapIso (eqToIso (hpull i₁ (S₁.fromSpecResidueField s₁))).symm ≪≫
      (Cat.Hom.toNatIso (f₁.naturality i₁.op.toLoc)).app
        (show ULift.{1} (Discrete (Spec (S₁.residueField s₁) ⟶ S₁)) from
          ⟨⟨S₁.fromSpecResidueField s₁⟩⟩) ≪≫
      (M.X.toSchPseudofunctor.map i₁.op.toLoc).toFunctor.mapIso
        ((f₁.app (.mk (op (Spec (S₁.residueField s₁))))).toFunctor.mapIso
          (eqToIso (hpull_id (S₁.fromSpecResidueField s₁))).symm ≪≫
         (Cat.Hom.toNatIso (f₁.naturality (S₁.fromSpecResidueField s₁).op.toLoc)).app
          (show ULift.{1} (Discrete (S₁ ⟶ S₁)) from ⟨⟨𝟙 S₁⟩⟩)) ≪≫
      e ≪≫
      (M.X.toSchPseudofunctor.map i₂.op.toLoc).toFunctor.mapIso
        ((Cat.Hom.toNatIso (f₂.naturality (S₂.fromSpecResidueField s₂).op.toLoc)).symm.app
          (show ULift.{1} (Discrete (S₂ ⟶ S₂)) from ⟨⟨𝟙 S₂⟩⟩) ≪≫
         (f₂.app (.mk (op (Spec (S₂.residueField s₂))))).toFunctor.mapIso
          (eqToIso (hpull_id (S₂.fromSpecResidueField s₂)))) ≪≫
      (Cat.Hom.toNatIso (f₂.naturality i₂.op.toLoc)).symm.app
        (show ULift.{1} (Discrete (Spec (S₂.residueField s₂) ⟶ S₂)) from
          ⟨⟨S₂.fromSpecResidueField s₂⟩⟩) ≪≫
      (f₂.app (.mk (op L))).toFunctor.mapIso (eqToIso (hpull i₂ (S₂.fromSpecResidueField s₂)))
  -- Show that the ranges of `StackPoints.ofScheme (w₀ j)` cover all of `StackPoints M.X`.
  have hCoverUniv : (Set.univ : Set (StackPoints M.X)) ⊆
      ⋃ j : J, Set.range (StackPoints.ofScheme (w₀ j)) := by
    intro p _
    obtain ⟨u, rfl⟩ := hAsurj p
    obtain ⟨i, R, y, hy⟩ := hsurj A.U A.map u
    obtain ⟨⟨L, hL, s⟩, rfl⟩ := Points.exists_rep y
    obtain ⟨_, ⟨l⟩⟩ := hfield hL
    let c := R.objOf s
    let t₁ : L ⟶ V i := c.fst.down.as
    let t₂ : L ⟶ A.U := c.snd.down.as
    have ht₂_base : R.toBase.app (op L) s = t₂ := by
      rw [R.toBase_app (op L) s]
      rfl
    have ht₂_pt : Points.mk (F := yoneda.obj A.U) ⟨L, hL, t₂⟩ = schemePoint A.U (t₂ l) := by
      obtain ⟨j, hj⟩ := hfact hL l t₂ (t₂ l) rfl
      refine Points.sound ⟨L, hL, 𝟙 L, j, ?_⟩
      change 𝟙 L ≫ t₂ = j ≫ A.U.fromSpecResidueField (t₂ l)
      rw [Category.id_comp, hj]
    have ht₂_apply : t₂ l = u := by
      apply schemePoint_injective A.U
      rw [← ht₂_pt, ← ht₂_base]
      simpa [Points.map_mk] using hy
    have hp_eq : StackPoints.ofScheme (v i) (t₁ l) = StackPoints.ofScheme A.map u :=
      hEqOfIso (v i) A.map (t₁ l) u L hL l t₁ t₂ rfl ht₂_apply c.iso
    obtain ⟨U, hU, hmem, _⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (V i).isBasis_affineOpens
        (U := ⊤) (x := t₁ l) trivial
    let O : (V i).affineOpens := ⟨U, hU⟩
    let xO : W₀ ⟨i, O⟩ := ⟨t₁ l, hmem⟩
    refine Set.mem_iUnion.mpr ⟨⟨i, O⟩, xO, ?_⟩
    dsimp only [w₀]
    rw [schemeStackMap_def O.1.ι, StackPoints.ofScheme_precomp (v i) O.1.ι xO]
    exact hp_eq
  -- Extract a finite subcover by compactness of `StackPoints M.X`.
  obtain ⟨s, hs⟩ := hCompact.elim_finite_subcover
    (fun j : J => Set.range (StackPoints.ofScheme (w₀ j)))
    (fun j => (etaleChart_isOpenMap (w₀ j) (hw₀_et j)).isOpen_range)
    hCoverUniv
  let e : Fin s.card ≃ s := (Finset.equivFin s).symm
  let W : Fin s.card → Scheme.{0} := fun k => W₀ (e k).1
  let w : ∀ k : Fin s.card, StackInGroupoids.Hom (schemeStack (W k)) M.X :=
    fun k => w₀ (e k).1
  let hw_et : ∀ k : Fin s.card, IsRepresentableWith (HoldsViaSome @Etale) (w k) :=
    fun k => hw₀_et (e k).1
  -- Deduce joint surjectivity of the finite family and hence `CoversTop`.
  have hjoint_fin : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) M.X) (x : T),
      ∃ (k : Fin s.card) (R : SpaceRep (w k) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x := by
    intro T t x
    have hmem : StackPoints.ofScheme t x ∈ ⋃ j ∈ s, Set.range (StackPoints.ofScheme (w₀ j)) :=
      hs (Set.mem_univ _)
    simp only [Set.mem_iUnion, Set.mem_range] at hmem
    obtain ⟨j, hj, xW, hxW⟩ := hmem
    let k : Fin s.card := e.symm ⟨j, hj⟩
    have hek : (e k).1 = j := by simp [k]
    have hxW' : ∃ xW' : W k, StackPoints.ofScheme (w k) xW' = StackPoints.ofScheme t x := by
      dsimp only [W, w]
      rw [hek]
      exact ⟨xW, hxW⟩
    obtain ⟨xW', hxW'⟩ := hxW'
    obtain ⟨L, hL, i₁, i₂, ⟨iso⟩⟩ := hIsoOfEq (w k) t xW' x hxW'
    obtain ⟨R, -⟩ := (hw_et k).2.2 T t
    let c : CategoricalPullback ((w k).app (.mk (op L))).toFunctor (t.app (.mk (op L))).toFunctor :=
      ⟨⟨⟨i₁ ≫ (W k).fromSpecResidueField xW'⟩⟩, ⟨⟨i₂ ≫ T.fromSpecResidueField x⟩⟩, iso⟩
    let y_raw : R.space.obj (op L) := R.pointOf c
    let y : Points R.space := Points.mk ⟨L, hL, y_raw⟩
    refine ⟨k, R, y, ?_⟩
    obtain ⟨e_c⟩ := R.objOf_pointOf_iso c
    have hbase : R.toBase.app (op L) y_raw = i₂ ≫ T.fromSpecResidueField x := by
      rw [R.toBase_app (op L) y_raw]
      have hsnd : (R.objOf y_raw).snd = c.snd := by
        have h := e_c.hom.snd.eq
        exact congrArg (fun g => ULift.up (Discrete.mk g)) h
      exact congrArg (fun z => z.down.as) hsnd
    rw [Points.map_mk]
    change Points.mk (F := yoneda.obj T) ⟨L, hL, R.toBase.app (op L) y_raw⟩ = schemePoint T x
    rw [hbase]
    refine Points.sound ⟨L, hL, 𝟙 L, i₂, ?_⟩
    change 𝟙 L ≫ i₂ ≫ T.fromSpecResidueField x = i₂ ≫ T.fromSpecResidueField x
    rw [Category.id_comp]
  exact ⟨s.card, W, w, hw_et,
    fun k => hAff₀ (e k).1,
    fun k => hpres₀ (e k).1,
    jointEtaleCharts_coversTop hM W w hw_et hjoint_fin⟩

end HodgeAtoms
