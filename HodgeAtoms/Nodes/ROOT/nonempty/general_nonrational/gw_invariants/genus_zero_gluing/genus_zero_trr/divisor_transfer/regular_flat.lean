module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_regular_immersion
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.regular_immersion_fppf_descent
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_test
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.chart_map_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_to_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- Two charts of a fibre product which factor through the same chart of the fibre product agree. -/
theorem nonempty_iso_of_chart_factorizations {𝒞 : Type*} [Bicategory 𝒞] {A B C D E P : 𝒞} {w : A ⟶ C} {v : A ⟶ D} {a : A ⟶ B}
    {s : B ⟶ C} {b : B ⟶ D} {φ : B ⟶ E} {f : E ⟶ C} {g : E ⟶ D} {p : C ⟶ P} {t : D ⟶ P}
    (ew : w ≅ a ≫ s) (ev : v ≅ a ≫ b) (es : φ ≫ f ≅ s) (eb : φ ≫ g ≅ b) (c : f ≫ p ≅ g ≫ t) :
    Nonempty (v ≫ t ≅ w ≫ p) :=
  ⟨Bicategory.whiskerRightIso ev t ≪≫ α_ a b t ≪≫
    Bicategory.whiskerLeftIso a (Bicategory.whiskerRightIso eb.symm t ≪≫ α_ φ g t ≪≫
      Bicategory.whiskerLeftIso φ c.symm ≪≫ (α_ φ f p).symm ≪≫ Bicategory.whiskerRightIso es p) ≪≫
    (α_ a s p).symm ≪≫ Bicategory.whiskerRightIso ew.symm p⟩

/-- A map of schemes given on functors of points by a composite is the composite on stacks. -/
theorem nonempty_schemeStackMap_comp_iso {F : SchemePresheaf.{0}} {V U : Scheme.{0}}
    (a : yoneda.obj V ⟶ F) (s : F ⟶ yoneda.obj U) :
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (schemeStackMap (yoneda.preimage (a ≫ s)))
      ((ofPresheafHom a).vcomp (ofPresheafHom s))) := by
  rw [HodgeAtoms.schemeStackMap_def, yoneda.map_preimage]
  exact ⟨Pseudofunctor.ofPresheafMapComp a s⟩

/-- The two maps of a presented fibre product of charts agree on the target. -/
theorem nonempty_spaceRep_presentation_iso {F : StackInGroupoids.{0}} {U T : Scheme.{0}}
    (p : StackInGroupoids.Hom (schemeStack U) F) (t : StackInGroupoids.Hom (schemeStack T) F)
    (R : SpaceRep p t) (π : EtalePresentation R.space) :
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap (yoneda.preimage (π.a ≫ R.toBase))).vcomp t)
      ((schemeStackMap (yoneda.preimage (π.a ≫ R.toSource))).vcomp p)) := by
  obtain ⟨ew⟩ := nonempty_schemeStackMap_comp_iso π.a R.toSource
  obtain ⟨ev⟩ := nonempty_schemeStackMap_comp_iso π.a R.toBase
  exact nonempty_iso_of_chart_factorizations (𝒞 := SchPseudofunctor.{0}) ew ev R.bicategoricalEquivalenceToSource
    R.bicategoricalEquivalenceToBase (twoFibreProductComm.{0, 1} p t)

/-- A map of stacks which is representable and étale is representable and smooth. -/
theorem isRepresentableWith_smooth_of_etale {F G : SchPseudofunctor.{0}} {m : F.StrongTrans G}
    (hm : IsRepresentableWith (HoldsViaSome @Etale) m) :
    IsRepresentableWith (HoldsViaSome @Smooth) m := by
  refine ⟨hm.1, hm.2.1, fun S s => ?_⟩
  obtain ⟨R, π, hπ⟩ := hm.2.2 S s
  have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
  exact ⟨R, π, inferInstance⟩

/-- The pullback of an étale surjective chart to a scheme is presented by a scheme which is étale
and surjective over the given scheme. -/
theorem exists_etale_surjective_presentation_of_chart {F : StackInGroupoids.{0}} {U T : Scheme.{0}}
    (p : StackInGroupoids.Hom (schemeStack U) F)
    (hE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hS : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (t : StackInGroupoids.Hom (schemeStack T) F) :
    ∃ (R : SpaceRep p t) (π : EtalePresentation R.space),
      Etale (yoneda.preimage (π.a ≫ R.toBase)) ∧ Surjective (yoneda.preimage (π.a ≫ R.toBase)) := by
  obtain ⟨R, π, hπ⟩ := hE.2.2 T t
  obtain ⟨Rj, πj, hπj⟩ := hS.2.2 T t
  refine ⟨R, π, hπ, ?_⟩
  obtain ⟨φ, hφ⟩ := spaceRep_space_iso R Rj
  have hcomp : φ.inv ≫ R.toBase = Rj.toBase := by
    rw [← hφ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hsome : HoldsViaSome @Surjective R.toBase := by
    refine (holdsViaSome_iff_exists _).mpr
      ⟨⟨πj.U, πj.a ≫ φ.inv, πj.isEtaleAtlas.comp_iso φ.symm⟩, ?_⟩
    show Surjective (yoneda.preimage ((πj.a ≫ φ.inv) ≫ R.toBase))
    rw [Category.assoc, hcomp]
    exact hπj
  exact (holdsViaEvery_iff_forall R.toBase).mp ((holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
    R.isAlgebraicSpace R.toBase).mp hsome) π

/-- A flat map of Deligne–Mumford stacks is given on suitable smooth atlases by a flat map of schemes. -/
theorem exists_flat_charts_of_isFlatMorphismDMStacks {Q T : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (hT : IsDeligneMumford T) (v : StackInGroupoids.Hom Q T) (hv : IsFlatMorphismDMStacks v) :
    ∃ (c : SmoothAtlas Q.toSchPseudofunctor) (t : SmoothAtlas T.toSchPseudofunctor) (V : Scheme.{0})
      (v₁ : V ⟶ c.U) (w : V ⟶ t.U), Etale v₁ ∧ Surjective v₁ ∧ Flat w ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (((schemeStackMap v₁).vcomp c.map).vcomp v) ((schemeStackMap w).vcomp t.map)) := by
  obtain ⟨UQ, cQ, hcE, hcS⟩ := hQ.exists_etale_atlas
  obtain ⟨UT, cT, hTE, hTS⟩ := hT.exists_etale_atlas
  obtain ⟨R, π, hE, hS⟩ := exists_etale_surjective_presentation_of_chart cT hTE hTS (cQ.vcomp v)
  obtain ⟨e⟩ := nonempty_spaceRep_presentation_iso cT (cQ.vcomp v) R π
  have e' : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (((schemeStackMap (yoneda.preimage (π.a ≫ R.toBase))).vcomp cQ).vcomp v)
      ((schemeStackMap (yoneda.preimage (π.a ≫ R.toSource))).vcomp cT) :=
    (@Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _ (schemeStackMap (yoneda.preimage (π.a ≫ R.toBase))) cQ v).trans e
  refine ⟨⟨UQ, cQ, isRepresentableWith_smooth_of_etale hcE, hcS⟩, ⟨UT, cT, isRepresentableWith_smooth_of_etale hTE, hTS⟩, π.U,
    yoneda.preimage (π.a ≫ R.toBase), yoneda.preimage (π.a ≫ R.toSource), hE, hS, ?_, ⟨e'⟩⟩
  exact flat_of_isFlatMorphismDMStacks_chart hQ hT v hv _ cT
    (compositionRepresentableEtale _ cQ (schemeStackMap_representableEtale _) hcE) hTE _ e'

/-- The closed chart of a regular closed immersion over a scheme which is flat over a smooth atlas is
a regular immersion. -/
theorem isRegularImmersion_of_flat_over_smoothAtlas {S T : StackInGroupoids.{0}} {j : StackInGroupoids.Hom S T} {d : ℕ}
    (hj : IsStackRegularClosedImmersionOfCodimension d j) (t : SmoothAtlas T.toSchPseudofunctor)
    {V W : Scheme.{0}} (w : V ⟶ t.U) [Flat w] (i : W ⟶ V) [AlgebraicGeometry.IsClosedImmersion i]
    (q : StackInGroupoids.Hom (schemeStack W) S)
    (sq : IsTwoCartesian q (schemeStackMap i) j ((schemeStackMap w).vcomp t.map)) :
    i.IsRegularImmersion d := by
  obtain ⟨hciT, -, -⟩ := (isStackRegularClosedImmersionOfCodimension_iff d j).mp hj
  obtain ⟨UV, jV, qV, hjV, hsqV⟩ := exists_scheme_closed_chart j hciT t.map
  have : AlgebraicGeometry.IsClosedImmersion jV := hjV
  have hjVreg : jV.IsRegularImmersion d :=
    isRegularImmersion_of_isStackRegularClosedImmersionOfCodimension_smooth hj t.map
      t.isSmooth jV qV hsqV
  have hjWreg : (pullback.snd jV w).IsRegularImmersion d :=
    isRegularImmersion_of_isPullback_flat
      (IsPullback.of_hasPullback jV w).flip hjVreg
  have hsqW : IsTwoCartesian ((schemeStackMap (pullback.fst jV w)).vcomp qV)
      (schemeStackMap (pullback.snd jV w)) j ((schemeStackMap w).vcomp t.map) :=
    isTwoCartesian_paste_left hsqV (isTwoCartesian_swap (schemePullbackIsTwoCartesian
      (IsPullback.of_hasPullback jV w).flip)) rfl rfl
  obtain ⟨cV, hcVb, hcV⟩ := hsqW.exists_terminal_arrow
  obtain ⟨cV', hcV'b, hcV'⟩ := sq.exists_terminal_arrow
  obtain ⟨μ, hμ, -⟩ := (terminal_arrow_iff cV).1 hcV (schemePointObject q) cV'
  have hpb0 := isPullback_of_terminal_arrows cV hcV cV' hcV'
    (𝟙 (schemePointObject ((schemeStackMap w).vcomp t.map))) μ ((Category.comp_id cV').trans hμ.symm)
  rw [hcVb, hcV'b] at hpb0
  have hpb : IsPullback i μ.base (𝟙 V) (pullback.snd jV w) := hpb0.flip
  exact isRegularImmersion_of_isPullback_flat hpb hjWreg

/-- **Flat pullback of a regular closed immersion of stacks.** Let `j : S ⟶ T` be a regular closed
immersion of codimension `d` into a Deligne–Mumford stack and `v : Q ⟶ T` a flat map from a separated
Deligne–Mumford stack of finite type. Then the pullback of `S` to `Q` is a regular closed immersion of
codimension `d`. -/
theorem isStackRegularClosedImmersionOfCodimension_twoFibreProductFst_of_flat
    {T S Q : StackOver S₀} (hT : IsDeligneMumford T.X) (hQ : IsSeparatedDMFiniteType Q)
    (j : StackOver.Hom S T) {d : ℕ} (hj : IsStackRegularClosedImmersionOfCodimension d j.left)
    (v : StackOver.Hom Q T) (hv : IsFlatMorphismDMStacks v.left) :
    IsStackRegularClosedImmersionOfCodimension d (StackOver.twoFibreProductFst v j).left := by
  obtain ⟨hciT, -, -⟩ := (isStackRegularClosedImmersionOfCodimension_iff d j.left).mp hj
  have hci₁ : IsClosedImmersion (StackOver.twoFibreProductFst v j).left :=
    isClosedImmersion_twoFibreProductFst j v hciT
  obtain ⟨c, t, V, v₁, w, hE, hS, hw, ⟨e⟩⟩ := exists_flat_charts_of_isFlatMorphismDMStacks hQ.1 hT v.left hv
  obtain ⟨Uc, jc, qc, hjc, hsqc⟩ :=
    exists_scheme_closed_chart (StackOver.twoFibreProductFst v j).left hci₁ c.map
  have : AlgebraicGeometry.IsClosedImmersion jc := hjc
  have hA : IsTwoCartesian (schemeStackMap (pullback.snd jc v₁)) (schemeStackMap (pullback.fst jc v₁))
      (schemeStackMap v₁) (schemeStackMap jc) :=
    schemePullbackIsTwoCartesian (IsPullback.of_hasPullback jc v₁).flip
  have hB : IsTwoCartesian ((schemeStackMap (pullback.fst jc v₁)).vcomp qc)
      (schemeStackMap (pullback.snd jc v₁)) (StackOver.twoFibreProductFst v j).left
      ((schemeStackMap v₁).vcomp c.map) :=
    isTwoCartesian_paste_left hsqc (isTwoCartesian_swap hA) rfl rfl
  have hC := isTwoCartesian_paste_left (isTwoCartesian_swap (twoFibreProduct_cartesian v j)) hB rfl rfl
  have hreg := isRegularImmersion_of_flat_over_smoothAtlas hj t w (pullback.snd jc v₁) _ (isTwoCartesian_of_iso_bottom e hC)
  have hker := (Scheme.Hom.isRegularImmersion_iff_of_isClosedImmersion).mp hreg
  have hcomap : (jc.ker.comap v₁).IsLocallyRegular d := by
    rw [← Stacks.IdealSheaf.ker_pullback_snd]
    exact hker
  have : IsLocallyNoetherian c.U :=
    isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack hQ.2.2 c
  exact isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square c jc qc hsqc
    (HodgeAtoms.isLocallyRegular_of_comap_of_flat v₁ jc.ker d hcomap)
    (fun a => isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack hQ.2.2 a)

end HodgeAtoms.Stack
