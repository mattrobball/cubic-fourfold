module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_data
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.dimension_difference.level_zero
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.dimension_difference.chart_fibre_dim
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.dimension_difference.lift_fibre_dim
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift.api
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair.api
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition.dimension_independence
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_over_c_independence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.finite_simultaneous_subproduct_refinement.etale_fibre_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.space_dimension_any_presentation.etale_scheme_local_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.dimension_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.pure_relative_dimension_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

set_option backward.isDefEq.respectTransparency false in
/-- Let `B` be smooth of dimension `d` over `ℂ`, with an atlas `U` over an atlas `V` of the base. At
a geometric point of `U`, the relative dimension of `U ⟶ V` minus the relative dimension of
`U ×_{B × V} U ⟶ U` at the diagonal is `d`. -/
theorem relativeDimension_sub_eq_of_smoothAlgebraicStackOfDimension
    {B : StackOver (Spec (CommRingCat.of ℂ))} {d : ℤ}
    (hsm : SmoothAlgebraicStackOfDimension B d) (hB : IsAlgebraicStack B.X)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ))))
    (aS : SmoothAtlas (schemeStack (Spec (CommRingCat.of ℂ))).toSchPseudofunctor)
    (aB : SmoothAtlas B.X.toSchPseudofunctor) (k : aB.U ⟶ aS.U)
    (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ B.toBase)
    (hlift : IsSmoothAtlasLift B.toBase aS aB k comm)
    (n : SemiSimplexCategoryᵒᵖ) (hn : n.unop.len = 0) {K : Type} [Field K] [IsAlgClosed K]
    (ξ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶ (representedSmoothCech B.X hB aB).obj n)
    (r₁ r₂ : ℕ)
    (c₁ : SpaceHomDimensionChart ((smoothAtlasCechMap B.toBase hB hS aS aB k comm).app n) ξ r₁)
    (c₂ : SpaceHomDimensionChart ((smoothAtlasSplitPair B.toBase hB hS aS aB k comm).p₁.app n)
      (ξ ≫ (smoothAtlasSplitPair B.toBase hB hS aS aB k comm).d.app n) r₂) :
    (r₁ : ℤ) - r₂ = d := by
  classical
  let Sbase := schemeStack (Spec (CommRingCat.of ℂ))
  let Y := (representedSmoothCech B.X hB aB).obj n
  let Z := (representedSmoothCech Sbase hS aS).obj n
  let sp := smoothAtlasSplitPair B.toBase hB hS aS aB k comm
  let p₁ := sp.p₁.app n
  let diag := sp.d.app n
  have hdp : diag ≫ p₁ = 𝟙 Y := congrArg (fun α => α.app n) sp.hd₁
  -- Step 1: Unpack the smooth atlas lift and level-0 equivalences.
  obtain ⟨r, eB, eS, hcomm, hrSm, -⟩ := (isSmoothAtlasLift_iff B.toBase aS aB k comm).mp hlift
  obtain ⟨eY, heY⟩ := representedSmoothCech_levelZero_iso hB aB n hn
  obtain ⟨eZ, heZ⟩ := representedSmoothCech_levelZero_iso hS aS n hn
  have hcomm_t : ((smoothAtlasCechMap B.toBase hB hS aS aB k comm).app n).hom ≫ eZ.hom =
      eY.hom ≫ yoneda.map k :=
    smoothAtlasCechMap_levelZero_comm B.toBase hB hS aS aB k comm n hn eY heY eZ heZ
  let i₀ : Fin (n.unop.len + 1) := ⟨0, by omega⟩
  have hI : ∀ i : Fin (n.unop.len + 1), i = i₀ := fun i => Fin.ext (by omega)
  obtain ⟨eQ, heQ⟩ := relativeCechLevel_levelZero_equiv B.toBase aS.map
    (Fin (n.unop.len + 1)) i₀ hI
  -- Step 2: Unpack `relativeAtlasPullback n` and match `q` with `r`.
  obtain ⟨q, hq_pt, P, hApex, hFst, -, δ, l, rDiag, hDiag, hcoh⟩ := sp.relativeAtlasPullback n
  obtain ⟨iso_qr⟩ := smoothAtlasCechQ_levelZero_iso_lift B.toBase hB aS aB k comm
    r eB eS hcomm n hn eY heY eQ heQ q hq_pt
  -- Step 3: Extract the smooth structure morphism `sV : aS.U ⟶ Spec ℂ` and dimension `b`.
  obtain ⟨sV, ⟨iso_aS⟩⟩ := exists_schemeStackMap_iso aS.map
  have hsV_sm : Smooth sV := by
    have hsmV : IsRepresentableWith (HoldsViaSome @Smooth) (HodgeAtoms.schemeStackMap sV) :=
      isRepresentableWith_of_iso iso_aS aS.isSmooth
    rw [HodgeAtoms.schemeStackMap_def] at hsmV
    exact schemeMap_smooth_of_isRepresentableSmooth sV hsmV
  have : Smooth sV := hsV_sm
  let iso_aS' : SchemeMap sV ≅ aS.map := by
    rw [HodgeAtoms.schemeStackMap_def] at iso_aS
    exact iso_aS.symm
  let u₀ : Spec (CommRingCat.of K) ⟶ aB.U :=
    eY.hom.app (op (Spec (CommRingCat.of K))) (ξ.hom.app (op (Spec (CommRingCat.of K))) (𝟙 _))
  obtain ⟨b, hb_aS, hb_VK⟩ := scheme_dim_baseChange_field_of_smooth sV (u₀ ≫ k)
  -- Step 4: Compute `dim_{u₀} aB.U = r₁ + b` using `c₁`, `eY`, `eZ`.
  let gT : c₁.target ⟶ aS.U := yoneda.preimage (c₁.targetMap.hom ≫ eZ.hom)
  have hgT_yon : yoneda.map gT = c₁.targetMap.hom ≫ eZ.hom := yoneda.map_preimage _
  have hgT_etale : Etale gT := by
    have h1 := presheafEtale_of_isEtaleSpaceHom_ofScheme c₁.targetMap c₁.target_etale
    have hpb : IsPullback (yoneda.map gT) (𝟙 (yoneda.obj c₁.target)) eZ.inv c₁.targetMap.hom := by
      refine IsPullback.of_vert_isIso ⟨?_⟩
      rw [hgT_yon, Category.assoc, eZ.hom_inv_id, Category.comp_id, Category.id_comp]
    have hpb' : IsPullback (𝟙 (yoneda.obj c₁.target)) (yoneda.map gT) c₁.targetMap.hom eZ.inv :=
      hpb.flip
    exact h1.property eZ.inv (𝟙 (yoneda.obj c₁.target)) gT hpb'
  let gS : c₁.source ⟶ aB.U := yoneda.preimage (c₁.sourceMap.hom ≫ eY.hom)
  have hgS_yon : yoneda.map gS = c₁.sourceMap.hom ≫ eY.hom := yoneda.map_preimage _
  have hgS_etale : Etale gS := by
    have h1 := presheafEtale_of_isEtaleSpaceHom_ofScheme c₁.sourceMap c₁.source_etale
    have hpb : IsPullback (𝟙 (yoneda.obj c₁.source)) (yoneda.map gS) c₁.sourceMap.hom eY.inv := by
      refine (IsPullback.of_vert_isIso ⟨?_⟩).flip
      rw [hgS_yon, Category.assoc, eY.hom_inv_id, Category.comp_id, Category.id_comp]
    exact h1.property eY.inv (𝟙 (yoneda.obj c₁.source)) gS hpb
  have hlift_gS : c₁.lift ≫ gS = u₀ := by
    have h1 : (yoneda.map (c₁.lift ≫ gS)).app (op (Spec (CommRingCat.of K))) (𝟙 _) =
        c₁.lift ≫ gS := by simp
    rw [← h1, yoneda.map_comp, hgS_yon, ← Category.assoc]
    have hc : (yoneda.map c₁.lift ≫ c₁.sourceMap.hom) = ξ.hom := congrArg (·.hom) c₁.lift_comp
    rw [hc]
    rfl
  have hchart_comm : gS ≫ k = c₁.chart ≫ gT := by
    apply yoneda.map_injective
    have hc : c₁.sourceMap.hom ≫ ((smoothAtlasCechMap B.toBase hB hS aS aB k comm).app n).hom =
        yoneda.map c₁.chart ≫ c₁.targetMap.hom := congrArg (·.hom) c₁.comm
    rw [yoneda.map_comp, yoneda.map_comp, hgS_yon, hgT_yon, Category.assoc, ← hcomm_t,
      ← Category.assoc, hc, Category.assoc]
  have : LocallyOfFiniteType sV := inferInstance
  have : IsLocallyNoetherian aS.U := LocallyOfFiniteType.isLocallyNoetherian sV
  have : Etale gT := hgT_etale
  have : LocallyOfFiniteType gT := inferInstance
  have : IsLocallyNoetherian c₁.target := LocallyOfFiniteType.isLocallyNoetherian gT
  have hsm_c₁ := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension c₁.chart).mp
    c₁.smooth
  have : Smooth c₁.chart := hsm_c₁.1
  have : PureRelativeDimension r₁ c₁.chart := hsm_c₁.2
  have : LocallyOfFiniteType c₁.chart := inferInstance
  have : IsLocallyNoetherian c₁.source := LocallyOfFiniteType.isLocallyNoetherian c₁.chart
  have : Etale gS := hgS_etale
  have hdim_tgt : TauCeti.topologicalKrullDimAt c₁.target
      (c₁.chart (c₁.lift (IsLocalRing.closedPoint K))) = ((b : ℕ∞) : WithBot ℕ∞) := by
    have hpt : gT (c₁.chart (c₁.lift (IsLocalRing.closedPoint K))) =
        (u₀ ≫ k) (IsLocalRing.closedPoint K) := by
      change (c₁.lift ≫ c₁.chart ≫ gT) (IsLocalRing.closedPoint K) = _
      rw [← hchart_comm, ← Category.assoc, hlift_gS]
    have het := HodgeAtoms.SmoothArtin.etale_scheme_local_dimension c₁.target aS.U gT
      (c₁.chart (c₁.lift (IsLocalRing.closedPoint K)))
    rw [het, hpt, hb_aS]
  have hdim_src : TauCeti.topologicalKrullDimAt c₁.source
      (c₁.lift (IsLocalRing.closedPoint K)) = (((r₁ + b : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    have h := krullDimAt_eq_add_of_smooth_of_pureRelativeDimension c₁.chart r₁
      (c₁.lift (IsLocalRing.closedPoint K))
    rw [h, hdim_tgt]
    push_cast
    rw [add_comm]
  have hdim_aBU : TauCeti.topologicalKrullDimAt aB.U (u₀ (IsLocalRing.closedPoint K)) =
      (((r₁ + b : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    have hpt : gS (c₁.lift (IsLocalRing.closedPoint K)) = u₀ (IsLocalRing.closedPoint K) := by
      change (c₁.lift ≫ gS) (IsLocalRing.closedPoint K) = _
      rw [hlift_gS]
    rw [← hpt]
    exact (HodgeAtoms.SmoothArtin.etale_scheme_local_dimension c₁.source aB.U gS
      (c₁.lift (IsLocalRing.closedPoint K))).symm.trans hdim_src
  -- Step 5: Compute the fibre dimension of `p₁` over `ξ` from `c₂`, then transport to `r`.
  have hp₁_sm : IsRepresentableWith (HoldsViaSome @Smooth) (HodgeAtoms.Stack.ofPresheafHom p₁.hom) :=
    smoothAtlasSplitPair_p1_smooth B.toBase hB hS aS aB k comm hlift n
  obtain ⟨R_p1, -⟩ := ((isRepresentableWith_iff _).mp hp₁_sm).2.2
    (Spec (CommRingCat.of K)) (HodgeAtoms.Stack.ofPresheafHom ξ.hom)
  let pt_p1 : CategoricalPullback
      ((HodgeAtoms.Stack.ofPresheafHom p₁.hom).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor
      ((HodgeAtoms.Stack.ofPresheafHom ξ.hom).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor :=
    ⟨⟨⟨(ξ ≫ diag).hom.app (op (Spec (CommRingCat.of K))) (𝟙 _)⟩⟩,
      ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩,
      asIso (HodgeAtoms.Stack.homOfEq Y.obj (by
        change p₁.hom.app (op (Spec (CommRingCat.of K)))
            ((ξ ≫ diag).hom.app (op (Spec (CommRingCat.of K))) (𝟙 _)) =
          ξ.hom.app (op (Spec (CommRingCat.of K))) (𝟙 _)
        have h1 : p₁.hom.app (op (Spec (CommRingCat.of K)))
            ((ξ ≫ diag).hom.app (op (Spec (CommRingCat.of K))) (𝟙 _)) =
            ((ξ ≫ diag) ≫ p₁).hom.app (op (Spec (CommRingCat.of K))) (𝟙 _) := rfl
        rw [h1, Category.assoc, hdp, Category.comp_id]))⟩
  have hdim_p1 : HasSpaceDimensionAt R_p1.space
      (Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), R_p1.pointOf pt_p1⟩) r₂ :=
    hasSpaceDimensionAt_fibre_of_spaceHomDimensionChart p₁ diag hdp ξ c₂ R_p1 pt_p1 rfl rfl
  obtain ⟨R_r, -⟩ := ((isRepresentableWith_iff _).mp hrSm).2.2
    (Spec (CommRingCat.of K)) (SchemeMap u₀ ≫ r)
  have hdim_r : HasSpaceDimensionAt R_r.space
      (Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K),
        R_r.pointOf ⟨⟨⟨u₀⟩⟩, ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩, Iso.refl _⟩⟩) r₂ := by
    have htransport :
        ∀ (A : SchPseudofunctor.{0}) (hA : A = Pseudofunctor.ofPresheaf.{1} (sp.W.obj n).obj)
          (fA : A ⟶ Pseudofunctor.ofPresheaf.{1} Y.obj)
          (hfA : HEq fA (HodgeAtoms.Stack.ofPresheafHom p₁.hom))
          (dA : Pseudofunctor.ofPresheaf.{1} Y.obj ⟶ A)
          (hdA : HEq dA (HodgeAtoms.Stack.ofPresheafHom diag.hom)),
          ∃ (R₁ : SpaceRep fA (HodgeAtoms.Stack.ofPresheafHom ξ.hom))
            (pt₁ : CategoricalPullback
              (fA.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor
              ((HodgeAtoms.Stack.ofPresheafHom ξ.hom).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor),
            pt₁.fst = (dA.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
              ⟨⟨ξ.hom.app (op (Spec (CommRingCat.of K))) (𝟙 _)⟩⟩ ∧
            pt₁.snd = ⟨⟨𝟙 (Spec (CommRingCat.of K))⟩⟩ ∧
            HasSpaceDimensionAt R₁.space
              (Points.mk ⟨Spec (CommRingCat.of K),
                IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), R₁.pointOf pt₁⟩) r₂ := by
      rintro _ rfl _ hfA _ hdA
      cases eq_of_heq hfA
      cases eq_of_heq hdA
      exact ⟨R_p1, pt_p1, rfl, rfl, hdim_p1⟩
    obtain ⟨R₁, pt₁, hpt₁_fst, hpt₁_snd, hdim₁⟩ :=
      htransport P.apex hApex P.fst hFst δ hDiag
    exact hasSpaceDimensionAt_spaceRep_of_twoCartesianSquare_self
      eY q eQ r iso_qr P δ l rDiag hcoh ξ R₁ R_r pt₁ hpt₁_fst hpt₁_snd hdim₁
  -- Step 6: Compute the fibre dimension of `aB.map` over `u₀ ≫ aB.map` and apply `hasDimensionAt_def`.
  obtain ⟨φ, R_U, ξ_U, hξ_U, hdim_RU⟩ :=
    hasSpaceDimensionAt_atlas_fibre_of_smooth_lift aS aB sV iso_aS' k comm
      r eB eS hrSm u₀ hb_VK R_r hdim_r
  let x : GeometricPoint B.X :=
    { K := K, instField := inferInstance, instIsAlgClosed := inferInstance,
      point := SchemeMap u₀ ≫ aB.map }
  have hLFT_aB : LocallyOfFiniteType (B.atlasStr aB) := by
    have : Smooth (B.atlasStr aB) := (isSmoothOver_iff_forall_atlas B hB).mp hsm.2.1 aB
    infer_instance
  have hDim : HasDimensionAt B x ((r₁ : ℤ) - (r₂ : ℤ)) := by
    rw [hasDimensionAt_def]
    refine ⟨aB, hLFT_aB, u₀, φ, R_U, ξ_U, hξ_U, r₁ + b, r₂ + b, hdim_aBU, hdim_RU, ?_⟩
    push_cast
    omega
  exact hasDimensionAt_unique hB hDim (hsm.2.2 x)

end HodgeAtoms.Stack
