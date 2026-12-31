module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_scheme_cotangent_degree_zero
public import HodgeAtoms.Nodes.«def».stack_layer.space_dimension_at_point
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_on_smooth_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_chart_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.atlas_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.fibre_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.composite_space_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.space_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.space_dimension_etale_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.ambient_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.yoneda_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.space_rep_iso_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.extract_tangent_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso.space_rep_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_map_smooth_of_is_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_twoFibreProductFst_proper_steps
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_cover_scheme_space_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleLocalDimension
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.etale_map_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.fibre_rank

/-! # The fibres of a smooth chart have the dimension of the cotangent sheaf

For a smooth representable map from a Deligne–Mumford scheme `P` to an algebraic stack, with
`Ω` a sheaf modelling the degree-zero cotangent complex, the fibre through a point `u` of `P`
has dimension the rank of `Ω` at `u`. -/

public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A presheaf map whose base changes to schemes are étale over the scheme preserves the local
dimension of algebraic spaces. -/
theorem hasSpaceDimensionAt_of_etale_pullbacks_forward {X' X : SchemePresheaf.{u}}
    (hX' : IsAlgebraicSpace X') (hX : IsAlgebraicSpace X) (θ : X' ⟶ X)
    (hθ : ∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ X),
      ∃ (W : SchemePresheaf.{u}) (k : W ⟶ X') (q : W ⟶ yoneda.obj Z),
        IsPullback k q θ z ∧ HoldsViaSome @Etale q)
    {K : Type u} [Field K] [IsAlgClosed K] (ξ' : X'.obj (op (Spec (CommRingCat.of K)))) {b : ℕ}
    (h : HasSpaceDimensionAt X' (Points.mk ⟨Spec (CommRingCat.of K),
      IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), ξ'⟩) b) :
    HasSpaceDimensionAt X (Points.mk ⟨Spec (CommRingCat.of K),
      IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K),
      θ.app (op (Spec (CommRingCat.of K))) ξ'⟩) b := by
  classical
  obtain ⟨A, a, ha⟩ := hX.exists_etaleAtlas
  let π : EtalePresentation X := ⟨A, a, ha⟩
  obtain ⟨w, hw⟩ := algebraicallyClosedEtalePresentationPoint K π
    (θ.app (op (Spec (CommRingCat.of K))) ξ')
  have hw' : a.app (op (Spec (CommRingCat.of K))) w =
      θ.app (op (Spec (CommRingCat.of K))) ξ' := hw
  obtain ⟨W, k, q, hpb, ω, hω⟩ := hθ A a
  obtain ⟨z, hz1, hz2⟩ := Types.exists_of_isPullback
    (hpb.map ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj (op (Spec (CommRingCat.of K)))))
    ξ' w hw'.symm
  obtain ⟨w', hw''⟩ := algebraicallyClosedEtalePresentationPoint K ω z
  let β : ω.U ⟶ A := yoneda.preimage (ω.a ≫ q)
  have hβ : Etale β := hω
  have hβmap : yoneda.map β = ω.a ≫ q := yoneda.map_preimage _
  have hwβ : (w' : Spec (CommRingCat.of K) ⟶ ω.U) ≫ β = w := by
    change (yoneda.map β).app (op (Spec (CommRingCat.of K))) w' = w
    rw [hβmap]
    change q.app _ (ω.a.app _ w') = w
    erw [hw'']
    exact hz2
  have hbc : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange := by
    unfold MorphismProperty.presheaf
    exact MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Etale
  have hcomp : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition := by
    have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      ⟨fun f g hf hg => by
        have : Etale f := hf
        have : Etale g := hg
        exact (inferInstance : Etale (f ≫ g))⟩
    unfold MorphismProperty.presheaf
    exact MorphismProperty.relative_isStableUnderComposition (F := yoneda) @Etale
  have hk : MorphismProperty.presheaf @Etale k :=
    MorphismProperty.of_isPullback hpb.flip ha.etale
  have hθ' : MorphismProperty.presheaf @Etale (ω.a ≫ k) :=
    (MorphismProperty.presheaf @Etale.{u}).comp_mem _ _ ω.isEtaleAtlas.etale hk
  have hval : (ω.a ≫ k).app (op (Spec (CommRingCat.of K))) w' = ξ' := by
    change k.app _ (ω.a.app _ w') = ξ'
    erw [hw'']
    exact hz1
  have hW : HasSpaceDimensionAt (yoneda.obj ω.U) (Points.mk ⟨Spec (CommRingCat.of K),
      IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), w'⟩) b := by
    refine hasSpaceDimensionAt_of_etale_map hX' (ω.a ≫ k) (fun Z t => ?_) w' (by rw [hval]; exact h)
    have hrep : yoneda.relativelyRepresentable (ω.a ≫ k) := hθ'.rep
    refine ⟨yoneda.obj (hrep.pullback t), hrep.fst t, yoneda.map (hrep.snd t),
      hrep.isPullback t, ⟨⟨_, 𝟙 _, EtaleAtlas.of_isIso _⟩, ?_⟩⟩
    have hs : Etale (hrep.snd t) := hθ'.property t _ _ (hrep.isPullback t)
    change Etale (yoneda.preimage (𝟙 _ ≫ yoneda.map (hrep.snd t)))
    rw [Category.id_comp, yoneda.preimage_map]
    exact hs
  have hdimW : TauCeti.topologicalKrullDimAt ω.U
      ((w' : Spec (CommRingCat.of K) ⟶ ω.U) (IsLocalRing.closedPoint K)) =
      ((b : ℕ∞) : WithBot ℕ∞) := by
    refine spaceDimensionAnyPresentation (IsAlgebraicSpace.yoneda_obj ω.U) hW
      ⟨ω.U, 𝟙 _, EtaleAtlas.of_isIso _⟩ _ ?_
    rw [pointsMap_id, points_mk_spec_eq_schemePoint]
  have hdimA : TauCeti.topologicalKrullDimAt A
      ((w : Spec (CommRingCat.of K) ⟶ A) (IsLocalRing.closedPoint K)) =
      ((b : ℕ∞) : WithBot ℕ∞) := by
    have hpt : (w : Spec (CommRingCat.of K) ⟶ A) (IsLocalRing.closedPoint K) =
        β ((w' : Spec (CommRingCat.of K) ⟶ ω.U) (IsLocalRing.closedPoint K)) := by
      rw [← hwβ]
      rfl
    rw [← hdimW, hpt,
      tauCeti_topologicalKrullDimAt_eq_stacks, tauCeti_topologicalKrullDimAt_eq_stacks]
    exact (Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale β _).symm
  refine ⟨π, (w : Spec (CommRingCat.of K) ⟶ A) (IsLocalRing.closedPoint K), ?_, hdimA⟩
  have hsq : yoneda.map (w : Spec (CommRingCat.of K) ⟶ A) ≫ a =
      yoneda.map (𝟙 (Spec (CommRingCat.of K))) ≫
        yonedaEquiv.symm (θ.app (op (Spec (CommRingCat.of K))) ξ') := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply]
    exact hw'
  exact points_map_schemePoint_of_square a (θ.app _ ξ') w (𝟙 _) hsq (IsLocalRing.closedPoint K)

/-- A smooth representable map from a Deligne–Mumford scheme `P` with cotangent model `Ω` has,
through the point `u`, a geometric fibre of dimension the rank of `Ω` at `u`. -/
theorem exists_point_fibre_dimension_of_cotangent_model
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S) {P : Scheme.{0}}
    (p : StackInGroupoids.Hom (schemeStack P) S) (hP : IsDeligneMumford (schemeStack P))
    (hsm : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp : IsRepresentableWith (fun _ _ _ => True) p) (a : SmoothAtlas S.toSchPseudofunctor)
    [HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))]
    (Ω : P.Modules) (hΩ : Scheme.Modules.isFiniteLocallyFree P Ω)
    (model : Nonempty (uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P ((DerivedCategory.homologyFunctor _ 0).obj
        ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hP hS a).cotangentObject
          hP hS))))
    {K : Type} [Field K] [IsAlgClosed K] (u : Spec (CommRingCat.of K) ⟶ P) :
    ∃ (y : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.StrongTrans
        S.toSchPseudofunctor)
      (φ : (p.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
        (y.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of K)))))),
      ∀ (R : SpaceRep p y) (ξ : R.space.obj (op (Spec (CommRingCat.of K)))),
        Nonempty ((R.equiv (op (Spec (CommRingCat.of K)))).obj (ULift.up (Discrete.mk ξ)) ≅
          ⟨ULift.up (Discrete.mk u),
            ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of K)))), φ⟩) →
        HasSpaceDimensionAt R.space (Points.mk ⟨Spec (CommRingCat.of K),
          IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), ξ⟩)
          (FiniteLocallyFreeSheaf.rank (⟨Ω, hΩ⟩ : FiniteLocallyFreeSheaf P)
            (u (IsLocalRing.closedPoint K))) := by
  classical
  obtain ⟨model⟩ := model
  let κ : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op (Spec (CommRingCat.of K))⟩
  -- A point of an affine open `A` of the atlas of `S` over `p u`.
  obtain ⟨w, ⟨hw⟩⟩ := exists_point_lift_of_smooth_surjective a.map a.isSmooth a.isSurjective K
    ((p.app κ).toFunctor.obj (ULift.up (Discrete.mk u)))
  obtain ⟨A, hA, hwA, -⟩ := exists_isAffineOpen_mem_and_subset (X := a.U) (U := ⊤)
    (x := w (IsLocalRing.closedPoint K)) trivial
  have : Subsingleton (Spec (CommRingCat.of K)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hwr : Set.range w ⊆ Set.range A.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    exact hwA
  let w0 : Spec (CommRingCat.of K) ⟶ A := IsOpenImmersion.lift A.ι w hwr
  have hw0 : w0 ≫ A.ι = w := IsOpenImmersion.lift_fac _ _ _
  let v : StackInGroupoids.Hom (schemeStack (A : Scheme)) S := (schemeStackMap A.ι).vcomp a.map
  have hv : IsRepresentableWith (HoldsViaSome @Smooth) v :=
    compositionRepresentable_of_comp (P₁ := @Smooth) (P₂ := @Smooth) (P₃ := @Smooth)
      (fun k l hk hl => by
        have : Smooth k := hk
        have : Smooth l := hl
        exact (inferInstance : Smooth (k ≫ l)))
      _ _ (schemeStackMap_isRepresentableWith_smooth A.ι) a.isSmooth
  let α : (v.app κ).toFunctor.obj (ULift.up (Discrete.mk w0)) ≅
      (p.app κ).toFunctor.obj (ULift.up (Discrete.mk u)) :=
    eqToIso (congrArg (fun k => (a.map.app κ).toFunctor.obj (ULift.up (Discrete.mk k))) hw0) ≪≫ hw
  -- An étale atlas `E` of `A ×_S P`.
  have hW : IsDeligneMumford (twoFibreProductStack v p) :=
    twoFibreProductStack_isDeligneMumford v p (schemeStack_isDeligneMumford (A : Scheme)) hS
      hP.isAlgebraicStack hp
  obtain ⟨E, e, he, hes⟩ := hW.exists_etale_atlas
  have heSm : IsRepresentableWith (HoldsViaSome @Smooth) e := by
    rw [isRepresentableWith_iff] at he ⊢
    refine ⟨he.1, he.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := he.2.2 T t
    refine ⟨R, π, ?_⟩
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact (inferInstance : Smooth (yoneda.preimage (π.a ≫ R.toBase)))
  let obj : CategoricalPullback (v.app κ).toFunctor (p.app κ).toFunctor :=
    ⟨ULift.up (Discrete.mk w0), ULift.up (Discrete.mk u), α⟩
  obtain ⟨q, ⟨h1⟩⟩ := exists_point_lift_of_smooth_surjective e heSm hes K obj
  let fstv := TauCeti.Stack.twoFiberProduct.fst.{1, 0} v p
  let sndv := TauCeti.Stack.twoFiberProduct.snd.{1, 0} v p
  have rep : ∀ {T V : Scheme.{0}}
      (F : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor),
      ∃ s : T ⟶ V, Nonempty (F ≅ schemeStackMap s) := by
    intro T V F
    let s : T ⟶ V := ((F.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))).down.as
    refine ⟨s, ⟨strongTrans_iso_of_schemeStack_id F (schemeStackMap s) (eqToIso ?_)⟩⟩
    change ULift.up (Discrete.mk s) = ULift.up (Discrete.mk (𝟙 T ≫ s))
    rw [Category.id_comp]
  have val : ∀ {T V : Scheme.{0}}
      {F : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor} (s : T ⟶ V)
      (G : F ≅ schemeStackMap s) (Z : Scheme.{0}) (x : Z ⟶ T),
      ((F.app ⟨op Z⟩).toFunctor.obj (ULift.up (Discrete.mk x))).down.as = x ≫ s :=
    fun s G Z x => Pseudofunctor.ofPresheaf.eq_of_hom
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp G ⟨op Z⟩)).app
        (ULift.up (Discrete.mk x))).hom
  obtain ⟨s, ⟨es⟩⟩ := rep (e.vcomp fstv)
  obtain ⟨r, ⟨er⟩⟩ := rep (e.vcomp sndv)
  have hqs : q ≫ s = w0 := by
    rw [← val s es _ q]
    exact Pseudofunctor.ofPresheaf.eq_of_hom
      ((CategoricalPullback.π₁ (v.app κ).toFunctor (p.app κ).toFunctor).mapIso h1).hom
  have hqr : q ≫ r = u := by
    rw [← val r er _ q]
    exact Pseudofunctor.ofPresheaf.eq_of_hom
      ((CategoricalPullback.π₂ (v.app κ).toFunctor (p.app κ).toFunctor).mapIso h1).hom
  have hfst : IsRepresentableWith (HoldsViaSome @Smooth) fstv :=
    twoFibreProductFst_isRepresentableWith v p hsm
  have hsE : IsRepresentableWith (HoldsViaSome @Smooth) (schemeStackMap s) :=
    isRepresentableWith_of_iso es (compositionRepresentableEtaleSmooth e fstv he hfst)
  have : Smooth s := by
    rw [schemeStackMap_def] at hsE
    exact schemeMap_smooth_of_isRepresentableSmooth s hsE
  -- An affine open `Q` of `E` around `q` on which `E → A` has constant relative dimension.
  obtain ⟨V0, d, hx, hd⟩ := s.exists_smoothOfRelativeDimension_ι_comp_of_smooth
    (q (IsLocalRing.closedPoint K))
  obtain ⟨W0, hW0, hqW, -⟩ := exists_isAffineOpen_mem_and_subset (X := V0) (U := ⊤)
    (x := ⟨q (IsLocalRing.closedPoint K), hx⟩) trivial
  let Q : Scheme.{0} := W0
  have : IsAffine Q := hW0
  let ι : Q ⟶ E := W0.ι ≫ V0.ι
  have hdQ : SmoothOfRelativeDimension d (ι ≫ s) := by
    have h := IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension d) hd W0.ι
    rwa [← Category.assoc] at h
  have hqr' : Set.range q ⊆ Set.range ι := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
    have h1 : (⟨q (IsLocalRing.closedPoint K), hx⟩ : V0) ∈ Set.range W0.ι := by
      rw [Scheme.Opens.range_ι]
      exact hqW
    obtain ⟨y, hy⟩ := h1
    refine ⟨y, ?_⟩
    change V0.ι (W0.ι y) = _
    rw [hy]
    rfl
  let q0 : Spec (CommRingCat.of K) ⟶ Q := IsOpenImmersion.lift ι q hqr'
  have hq0 : q0 ≫ ι = q := IsOpenImmersion.lift_fac _ _ _
  let eQ : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack v p) :=
    (schemeStackMap ι).vcomp e
  have hQet : IsRepresentableWith (HoldsViaSome @Etale) eQ :=
    compositionRepresentable_of_comp (P₁ := @Etale) (P₂ := @Etale) (P₃ := @Etale)
      (fun k l hk hl => by
        have : Etale k := hk
        have : Etale l := hl
        exact (inferInstance : Etale (k ≫ l)))
      _ _ (schemeStackMap_representableEtale ι) he
  let swap := TauCeti.Stack.twoFiberProduct.swap.{1, 0} v p
  let chart : StackInGroupoids.Hom (schemeStack Q) (twoFibreProductStack p v) :=
    eQ.vcomp swap
  have hchart : IsRepresentableWith (HoldsViaSome @Etale) chart := by
    let E' : Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{1, 0} v p)
        (TauCeti.Stack.twoFiberProduct.{1, 0} p v) :=
      Bicategory.Equivalence.mkOfAdjointifyCounit
        (dmStacks_twoFiberProduct_swap_comp_swap v p).some.symm
        (dmStacks_twoFiberProduct_swap_comp_swap p v).some
    exact (isRepresentableWith_vcomp_equivalence_hom_iff _ E' eQ).mp hQet
  have eQfst : Nonempty ((show (schemeStack Q).toSchPseudofunctor ⟶
      (schemeStack (A : Scheme)).toSchPseudofunctor from eQ.vcomp fstv) ≅ schemeStackMap (ι ≫ s)) := by
    refine ⟨strongTrans_iso_of_schemeStack_id _ _ ((Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp es ⟨op Q⟩)).app
      (ULift.up (Discrete.mk (𝟙 Q ≫ ι))) ≪≫ eqToIso ?_)⟩
    change ULift.up (Discrete.mk ((𝟙 Q ≫ ι) ≫ s)) =
      ULift.up (Discrete.mk (𝟙 Q ≫ (ι ≫ s)))
    rw [Category.id_comp, Category.id_comp]
  have eQsnd : Nonempty ((show (schemeStack Q).toSchPseudofunctor ⟶
      (schemeStack P).toSchPseudofunctor from
        chart.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p v)) ≅ schemeStackMap (ι ≫ r)) := by
    refine ⟨strongTrans_iso_of_schemeStack_id _ _ ((Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp er ⟨op Q⟩)).app
      (ULift.up (Discrete.mk (𝟙 Q ≫ ι))) ≪≫ eqToIso ?_)⟩
    change ULift.up (Discrete.mk ((𝟙 Q ≫ ι) ≫ r)) =
      ULift.up (Discrete.mk (𝟙 Q ≫ (ι ≫ r)))
    rw [Category.id_comp, Category.id_comp]
  have eQfst' : Nonempty ((show (schemeStack Q).toSchPseudofunctor ⟶
      (schemeStack (A : Scheme)).toSchPseudofunctor from
        chart.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p v)) ≅ schemeStackMap (ι ≫ s)) := by
    refine ⟨strongTrans_iso_of_schemeStack_id _ _ ((Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp es ⟨op Q⟩)).app
      (ULift.up (Discrete.mk (𝟙 Q ≫ ι))) ≪≫ eqToIso ?_)⟩
    change ULift.up (Discrete.mk ((𝟙 Q ≫ ι) ≫ s)) =
      ULift.up (Discrete.mk (𝟙 Q ≫ (ι ≫ s)))
    rw [Category.id_comp, Category.id_comp]
  -- The rank of `Ω` at `u` is the relative dimension of `Q → A`.
  have : IsAffine (A : Scheme) := hA
  have hrank : FiniteLocallyFreeSheaf.rank (⟨Ω, hΩ⟩ : FiniteLocallyFreeSheaf P)
      (u (IsLocalRing.closedPoint K)) = d := by
    obtain ⟨d', hd'⟩ := conormalDifferentialOnSmoothCharts hS p hP hsm hp a (𝟙 P) Ω model
    obtain ⟨eiso, hr, -⟩ := hd' Γ(A, ⊤) (A : Scheme) (A : Scheme).isoSpec v hv Q
      chart hchart (ι ≫ r) (ι ≫ s) eQsnd.some eQfst'.some
    letI : Q.Over (Spec Γ(A, ⊤)) := ⟨(ι ≫ s) ≫ (A : Scheme).isoSpec.hom⟩
    have hsd : SmoothOfRelativeDimension d (Q ↘ Spec (.of Γ(A, ⊤))) := by
      change SmoothOfRelativeDimension d ((ι ≫ s) ≫ (A : Scheme).isoSpec.hom)
      exact (MorphismProperty.cancel_right_of_respectsIso (@SmoothOfRelativeDimension d) _ _).mpr
        hdQ
    have : Smooth (Q ↘ Spec (.of Γ(A, ⊤))) :=
      SmoothOfRelativeDimension.smooth d _
    have hrk : ((FiniteLocallyFreeSheaf.pullback (ι ≫ r)).obj ⟨Ω, hΩ⟩).rank =
        (FiniteLocallyFreeSheaf.relativeDifferentials Γ(A, ⊤) Q).rank :=
      FiniteLocallyFreeSheaf.rank_eq_of_iso
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _) ≪≫ eiso ≪≫
          eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj _ _).symm)
    have hpt : (ι ≫ r) (q0 (IsLocalRing.closedPoint K)) = u (IsLocalRing.closedPoint K) := by
      change (q0 ≫ (ι ≫ r)) (IsLocalRing.closedPoint K) = _
      rw [← Category.assoc, hq0, hqr]
    rw [← hpt, ← FiniteLocallyFreeSheaf.rank_pullback_apply, hrk]
    exact FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply (R := Γ(A, ⊤)) d _
  -- The fibre of `Q → A` over `w0` has dimension `d` everywhere.
  let Pd : BaseHomProperty.{0} := fun {Z _} _ =>
    ∀ ζ : Z.obj (op (Spec (CommRingCat.of K))),
      HasSpaceDimensionAt Z (Points.mk ⟨Spec (CommRingCat.of K),
        IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), ζ⟩) d
  obtain ⟨Rc0, hc, hct⟩ := diagonal_chart_cover_scheme_spaceRep (ι ≫ s)
  obtain ⟨Rc, j, -⟩ := spaceRep_comp_schemeStackMap _ _ Rc0 w0
  have transport : ∀ (X : SchemePresheaf.{0}) (h : X = yoneda.obj Q)
      (g : X ⟶ yoneda.obj (A : Scheme)), g = eqToHom h ≫ yoneda.map (ι ≫ s) →
      Nonempty (pullback g (yoneda.map w0) ≅ yoneda.obj (pullback (ι ≫ s) w0)) := by
    rintro X rfl g hg
    rw [eqToHom_refl, Category.id_comp] at hg
    subst hg
    exact ⟨(PreservesPullback.iso yoneda (ι ≫ s) w0).symm⟩
  obtain ⟨j2⟩ := transport _ hc _ hct
  let j' : Rc.space ≅ yoneda.obj (pullback (ι ≫ s) w0) := j ≪≫ j2
  have hsQ : Smooth (ι ≫ s) := inferInstance
  have : Smooth (pullback.snd (ι ≫ s) w0) :=
    MorphismProperty.of_isPullback (P := @Smooth)
      (IsPullback.of_hasPullback (ι ≫ s) w0) hsQ
  have hdM : SmoothOfRelativeDimension d (pullback.snd (ι ≫ s) w0) :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension d)
      (IsPullback.of_hasPullback (ι ≫ s) w0) hdQ
  have hPc : Pd Rc.toBase := by
    intro ζ
    let zz : Spec (CommRingCat.of K) ⟶ pullback (ι ≫ s) w0 :=
      j'.hom.app (op (Spec (CommRingCat.of K))) ζ
    have hdim := dimAt_of_smoothOfRelativeDimension (pullback.snd (ι ≫ s) w0) ⊤
      ⟨zz (IsLocalRing.closedPoint K), trivial⟩ d
      (IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension d) hdM _)
    have h2 := hasSpaceDimensionAt_of_presheaf_iso j'.symm (j'.hom.app _ ζ)
      (hasSpaceDimensionAt_yoneda zz hdim)
    have h3 : j'.symm.hom.app _ (j'.hom.app (op (Spec (CommRingCat.of K))) ζ) = ζ :=
      j'.hom_inv_id_app_apply _ ζ
    rwa [h3] at h2
  obtain ⟨R1, hR1⟩ := SpaceRep.iso_congr (P := Pd) eQfst.some.symm Rc hPc
  -- Push the dimension along the étale map `Q → A ×_S P`.
  let t := (schemeStackMap w0).vcomp
    (Pseudofunctor.StrongTrans.id (schemeStack (A : Scheme)).toSchPseudofunctor)
  obtain ⟨Rs, -⟩ := hfst.2.2 _ t
  obtain ⟨θ, hθv, hθp⟩ := exists_compositeSpaceMap_of_representable eQ fstv t hQet R1 Rs
  let j0 : obj.fst ≅ (t.app κ).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of K))))) :=
    eqToIso (by
      change ULift.up (Discrete.mk w0) =
        ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of K)) ≫ w0))
      rw [Category.id_comp])
  let m : (eQ.app κ).toFunctor.obj (ULift.up (Discrete.mk q0)) ≅ obj :=
    eqToIso (congrArg (fun k => (e.app κ).toFunctor.obj (ULift.up (Discrete.mk k))) hq0) ≪≫ h1
  let d1 : CategoricalPullback ((eQ.vcomp fstv).app κ).toFunctor (t.app κ).toFunctor :=
    ⟨ULift.up (Discrete.mk q0), ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of K)))),
      (CategoricalPullback.π₁ (v.app κ).toFunctor (p.app κ).toFunctor).mapIso m ≪≫ j0⟩
  let dS : CategoricalPullback (fstv.app κ).toFunctor (t.app κ).toFunctor :=
    ⟨obj, ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of K)))), j0⟩
  have hθξ : θ.app (op (Spec (CommRingCat.of K))) (R1.pointOf d1) = Rs.pointOf dS := by
    rw [hθv]
    apply Rs.pointOf_eq_iff.2
    refine ⟨(compFibreToBase eQ fstv t κ.as).mapIso (R1.objOf_pointOf_iso d1).some ≪≫
      CategoricalPullback.mkIso m (Iso.refl _) ?_⟩
    change (fstv.app κ).toFunctor.map m.hom ≫ j0.hom =
      ((CategoricalPullback.π₁ (v.app κ).toFunctor (p.app κ).toFunctor).mapIso m ≪≫ j0).hom ≫
        (t.app κ).toFunctor.map (𝟙 _)
    exact (Category.comp_id _).symm.trans
      (congrArg _ ((t.app κ).toFunctor.map_id _).symm)
  have hS1 := hasSpaceDimensionAt_of_etale_pullbacks_forward R1.isAlgebraicSpace
    Rs.isAlgebraicSpace θ hθp (R1.pointOf d1) (hR1 _)
  rw [hθξ] at hS1
  -- Compare with the fibre over `y = t ≫ v`.
  obtain ⟨Φ, hΦ, hΦobj⟩ := exists_fibre_comparison v p t
  refine ⟨t.vcomp v, obj.iso.symm ≪≫ (v.app κ).toFunctor.mapIso j0, fun R ξ hξ => ?_⟩
  obtain ⟨θ2, hθ2, hθ2v⟩ := exists_spaceRep_iso_of_fibre_equiv Φ hΦ Rs R
  have hpoint : θ2.app (op (Spec (CommRingCat.of K))) (Rs.pointOf dS) = ξ := by
    rw [hθ2v]
    refine Eq.trans (R.pointOf_eq_iff.2 ?_) (R.pointOf_objOf ξ)
    obtain ⟨h2⟩ := hΦobj κ obj (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of K))))) j0
    exact ⟨(Φ.app κ).toFunctor.mapIso (Rs.objOf_pointOf_iso dS).some ≪≫ h2 ≪≫ hξ.some.symm⟩
  have := hasSpaceDimensionAt_of_presheaf_iso (asIso θ2) (Rs.pointOf dS) hS1
  rw [asIso_hom, hpoint] at this
  rw [hrank]
  exact this

/-- Through every point of `c.U`, the smooth chart `c.toTarget` has a geometric fibre of
dimension the rank of the cotangent module of the chart. -/
theorem exists_point_fibre_dimension_chart_toTarget
    {X B : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X B}
    {Bsch : Scheme.{0}} {pX : StackInGroupoids.Hom X (schemeStack Bsch)}
    (M : CotangentNormalSheafCharts p pX) (c : RelativeConeEmbeddingChart p)
    {K : Type} [Field K] [IsAlgClosed K] (u : Spec (CommRingCat.of K) ⟶ c.U) :
    ∃ (y : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.StrongTrans
        B.toSchPseudofunctor)
      (φ : (c.toTarget.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (u ≫ c.i))) ≅
        (y.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of K)))))),
      ∀ (R : SpaceRep c.toTarget y) (ξ : R.space.obj (op (Spec (CommRingCat.of K)))),
        Nonempty ((R.equiv (op (Spec (CommRingCat.of K)))).obj (ULift.up (Discrete.mk ξ)) ≅
          ⟨ULift.up (Discrete.mk (u ≫ c.i)),
            ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of K)))), φ⟩) →
        HasSpaceDimensionAt R.space (Points.mk ⟨Spec (CommRingCat.of K),
          IsSpecOfField.ofSpec (CommRingCat.of K) (Field.toIsField K), ξ⟩)
          (FiniteLocallyFreeSheaf.rank (⟨(M.cotangent c).obj,
            isFiniteLocallyFree_cotangent_of_chartCotangentDifferential M c⟩ :
              FiniteLocallyFreeSheaf c.U) (u (IsLocalRing.closedPoint K))) := by
  have hS := M.targetAlgebraic
  have hP : IsDeligneMumford (schemeStack c.P) := schemeStack_isDeligneMumford c.P
  have hp : IsRepresentableWith (fun _ _ _ => True) c.toTarget := hS.diagonal c.P c.toTarget
  let R := ringCatSheaf (structureSheafCommRing (schemeStack c.P).toSchPseudofunctor)
  letI := derivedSheafLocallySmall.{1} R
  letI loc : HasDerivedCategory.{1} (SheafOfModules.{1} R) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{1} R) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} R)))
  have hΩ := @smoothSchemeCotangentDegreeZero B hS c.P c.toTarget hP c.smooth hp M.targetAtlas loc
  have hV : (M.cotangent c).obj = (Scheme.Modules.pullback c.i).obj hΩ.choose := by
    have h := M.cotangentModel c
    exact congrArg Sigma.fst h.eq_model
  obtain ⟨y, φ, h⟩ := exists_point_fibre_dimension_of_cotangent_model hS c.toTarget hP c.smooth hp
    M.targetAtlas hΩ.choose hΩ.choose_spec.1 hΩ.choose_spec.2 (u ≫ c.i)
  refine ⟨y, φ, fun R ξ hξ => ?_⟩
  have hrank : FiniteLocallyFreeSheaf.rank (⟨(M.cotangent c).obj,
      isFiniteLocallyFree_cotangent_of_chartCotangentDifferential M c⟩ :
        FiniteLocallyFreeSheaf c.U) (u (IsLocalRing.closedPoint K)) =
      FiniteLocallyFreeSheaf.rank (⟨hΩ.choose, hΩ.choose_spec.1⟩ : FiniteLocallyFreeSheaf c.P)
        ((u ≫ c.i) (IsLocalRing.closedPoint K)) := by
    change _ = FiniteLocallyFreeSheaf.rank _ (c.i (u (IsLocalRing.closedPoint K)))
    rw [← FiniteLocallyFreeSheaf.rank_pullback_apply]
    exact congrFun (congrArg DFunLike.coe (FiniteLocallyFreeSheaf.rank_eq_of_iso
      (eqToIso (hV.trans (FiniteLocallyFreeSheaf.pullback_obj_obj c.i
        (⟨hΩ.choose, hΩ.choose_spec.1⟩ : FiniteLocallyFreeSheaf c.P)).symm)))) _
  rw [hrank]
  exact h R ξ hξ

end HodgeAtoms.Stack
