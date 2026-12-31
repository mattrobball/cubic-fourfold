module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import Mathlib.RingTheory.Localization.FractionRing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical_dvr_scaling
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_generic_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_represented_value
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.closed_chart_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.component_over_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_substack_atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism.points_injective
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step S3 of flat_pullback_normalized_divisor_component_vertical_chart: the stalk map at the E-chart point is injective, read through the generic points of the chart components, so it does not kill a uniformizer of the D-stalk. -/
@[blueprint "flat_pullback_normalized_divisor_component_vertical_chart_s3"]
theorem flat_pullback_normalized_divisor_component_vertical_chart_s3
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (g : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hg : Nonempty
      ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫ ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left))
    (ψ : substackFunctionField ν.source ν.sourceWhole →+*
      substackFunctionField N.source N.sourceWhole)
    (hψ : StackFunctionFieldPullback ν.source N.source ν.sourceWhole N.sourceWhole g ψ)
    (E : IntegralClosedSubstack N.source)
    (hE : E.dimension = if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥)
    (D : IntegralClosedSubstack ν.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (hcont : IsContainedInInverseImage
      ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) D.W
      (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (hmin : ∀ V : ClosedSubstack ν.source.X, V ≤ D.W → V ≠ D.W →
      ¬ IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) V
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (V : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack V) ν.source.X)
    (hqEt : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hqSurj : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (θ : U ⟶ V)
    (r : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q))
    (heθ : (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q) ≅
      schemeStackMap θ)
    (hcompatθ : (r ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q ≫ (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left))) ≅
      (r ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q ≫ q)))
    (hpr : p = r.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q))
    (ZU : Scheme.{u}) (jU : ZU ⟶ U) (zU : ZU)
    (ZV : Scheme.{u}) (jV : ZV ⟶ V) (zV : ZV) (hzVeq : jV zV = θ (jU zU))
    (hDomU : IsDomain (U.presheaf.stalk (jU zU)))
    (hDVRU : IsDiscreteValuationRing (U.presheaf.stalk (jU zU)))
    (hDomV : IsDomain (V.presheaf.stalk (jV zV)))
    (hDVRV : IsDiscreteValuationRing (V.presheaf.stalk (jV zV)))
    : Function.Injective (θ.stalkMap (jU zU)).hom := by
  classical
  -- Read the comparison squares on stack points.
  have hcomp {A B C : StackInGroupoids.{u}} (s : StackInGroupoids.Hom A B)
      (t : StackInGroupoids.Hom B C) (w : StackPoints A) :
      stackPointsMap (s.vcomp t) w = stackPointsMap t (stackPointsMap s w) :=
    (congrFun (stackPointsMap_comp_of_iso s t (s.vcomp t) (Iso.refl _)) w).symm
  have hmod {A B : StackInGroupoids.{u}} {s t : StackInGroupoids.Hom A B}
      (m : Pseudofunctor.StrongTrans.Modification s t) (w : StackPoints A) :
      stackPointsMap s w = stackPointsMap t w := by
    refine StackPoints.ind (fun d => ?_) w
    have e := asIso ((m.app (.mk (Opposite.op d.S))).toNatTrans.app d.x)
    rw [StackPoints.mk_eq_quot_mk, stackPointsMap_mk, stackPointsMap_mk]
    have he := StackPoints.mk_eq_of_pullback_iso (X := B) d.isSpecOfField d.isSpecOfField
      d.isSpecOfField (𝟙 d.S) (𝟙 d.S)
      ((B.toSchPseudofunctor.map (𝟙 d.S).op.toLoc).toFunctor.mapIso e)
    exact (StackPoints.mk_eq_quot_mk _).symm.trans (he.trans (StackPoints.mk_eq_quot_mk _))
  have hpre {M : AlgSpace.{u}} {S T : Scheme.{u}} (l : yoneda.obj T ⟶ M.obj)
      (d : S ⟶ T) (s : S) :
      StackPoints.ofScheme (X := ofAlgSpace M) (ofPresheafHom (yoneda.map d ≫ l)) s =
        StackPoints.ofScheme (X := ofAlgSpace M) (ofPresheafHom l) (d s) := by
    refine Eq.trans ?_ (StackPoints.ofScheme_precomp (X := ofAlgSpace M) (ofPresheafHom l) d s)
    exact StackPoints.ofScheme_eq_of_modification
      (Pseudofunctor.ofPresheafMapComp (yoneda.map d) l).hom.as s
  -- In each chart the zero prime of the stalk maps to the generic point
  -- of the selected coarse open, via the lift to the whole substack.
  have hchart {S : StackOver (Spec (CommRingCat.of K))} {L : IntegralClosedSubstack S}
      (D' : normalizationDatum S L) {T : Scheme.{u}}
      (t : StackInGroupoids.Hom (schemeStack T) D'.source.X)
      (het : IsRepresentableWith (HoldsViaSome @Etale) t)
      (hs : IsRepresentableWith (HoldsViaSome @Surjective) t)
      (x : T) [IsDomain (T.presheaf.stalk x)] :
      let a := selectedCoarseDenseAffineOpen D'.source D'.sourceWhole
      letI : IsIntegral a.2.2.1 :=
        (selectedCoarseDenseAffineOpen_properties D'.source D'.sourceWhole).2.2
      ∃ w : StackPoints D'.sourceWhole.W.toStack,
        stackPointsMap (ClosedSubstack.inclusionOver D'.source D'.sourceWhole.W).left w =
          StackPoints.ofScheme t (T.fromSpecStalk x (⊥ : PrimeSpectrum (T.presheaf.stalk x))) ∧
        stackPointsMap a.2.1.left w =
          StackPoints.ofScheme (X := ofAlgSpace a.1.left) (ofPresheafHom a.2.2.2.1)
            (genericPoint a.2.2.1) := by
    intro a
    have : IsIntegral a.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties D'.source D'.sourceWhole).2.2
    let A := T.presheaf.stalk x
    let F := Spec (.of (FractionRing A))
    let d := Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))
    let η := T.fromSpecStalk x (⊥ : PrimeSpectrum A)
    obtain ⟨_, t', e, he, ⟨mt⟩, ⟨me⟩, _⟩ := chartRationalPullback_genericMap S L D' T t het hs x
    have hd : d (genericPoint F) = (⊥ : PrimeSpectrum A) := by
      let z : PrimeSpectrum (FractionRing A) := genericPoint F
      have hz : z.asIdeal = ⊥ := Ideal.eq_bot_of_prime _
      apply PrimeSpectrum.ext
      change Ideal.comap (algebraMap A (FractionRing A)) z.asIdeal = (⊥ : Ideal A)
      rw [hz]
      exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective A (FractionRing A))
    have hη : (d ≫ T.fromSpecStalk x) (genericPoint F) = η := by
      rw [Scheme.Hom.comp_apply, hd]
    refine ⟨StackPoints.ofScheme t' η, ?_, ?_⟩
    · exact (stackPointsMap_ofScheme_comp t' _ η).trans
        (StackPoints.ofScheme_eq_of_modification mt η)
    · refine (stackPointsMap_ofScheme_comp t' a.2.1.left η).trans ?_
      refine (congrArg (StackPoints.ofScheme (t'.vcomp a.2.1.left)) hη.symm).trans ?_
      refine (StackPoints.ofScheme_precomp (t'.vcomp a.2.1.left)
        (d ≫ T.fromSpecStalk x) (genericPoint F)).symm.trans ?_
      exact (StackPoints.ofScheme_eq_of_modification (Y := ofAlgSpace a.1.left) me
        (genericPoint F)).trans ((hpre (M := a.1.left) a.2.2.2.1 e (genericPoint F)).trans
          (congrArg (StackPoints.ofScheme (X := ofAlgSpace a.1.left) (ofPresheafHom a.2.2.2.1))
            e.genericPoint_eq_of_isDominant))
  let x := jU zU
  let y := θ x
  have : IsDomain (V.presheaf.stalk y) := by
    have hy : jV zV = y := hzVeq
    rw [← hy]
    exact hDomV
  let ξ := U.fromSpecStalk x (⊥ : PrimeSpectrum (U.presheaf.stalk x))
  let υ := V.fromSpecStalk y (⊥ : PrimeSpectrum (V.presheaf.stalk y))
  let a := selectedCoarseDenseAffineOpen ν.source ν.sourceWhole
  let b := selectedCoarseDenseAffineOpen N.source N.sourceWhole
  have : IsIntegral a.2.2.1 := (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).2.2
  have : IsIntegral b.2.2.1 := (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
  let ι := (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left
  let κ := (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
  obtain ⟨w, hw, hw'⟩ := hchart N p hpEt hpSurj x
  obtain ⟨v, hv, hv'⟩ := hchart ν q hqEt hqSurj y
  rw [stackFunctionFieldPullback_eq_substack, substackFunctionFieldPullback_def] at hψ
  obtain ⟨c, T, i, j, ⟨mc⟩, hij, _, _, hT, hi, hj, _⟩ := hψ
  let C : StackInGroupoids.Hom (ofAlgSpace b.1.left) (ofAlgSpace a.1.left) :=
    ofPresheafHom c.left.hom
  let I : StackInGroupoids.Hom (schemeStack b.2.2.1) (ofAlgSpace b.1.left) :=
    ofPresheafHom b.2.2.2.1
  let J : StackInGroupoids.Hom (schemeStack a.2.2.1) (ofAlgSpace a.1.left) :=
    ofPresheafHom a.2.2.2.1
  -- The two dominant legs of the common open identify the coarse images.
  have hgen : stackPointsMap C (StackPoints.ofScheme I (genericPoint b.2.2.1)) =
      StackPoints.ofScheme J (genericPoint a.2.2.1) := by
    rw [← i.genericPoint_eq_of_isDominant, ← j.genericPoint_eq_of_isDominant,
      stackPointsMap_ofScheme_comp]
    have hl := StackPoints.ofScheme_eq_of_modification (Y := ofAlgSpace a.1.left)
      (T := b.2.2.1) (f := ofPresheafHom (b.2.2.2.1 ≫ c.left.hom)) (g := I.vcomp C)
      (Pseudofunctor.ofPresheafMapComp b.2.2.2.1 c.left.hom).hom.as (i (genericPoint T))
    refine hl.symm.trans ((hpre (M := a.1.left) (b.2.2.2.1 ≫ c.left.hom) i
      (genericPoint T)).symm.trans ?_)
    rw [hij]
    exact hpre (M := a.1.left) a.2.2.2.1 j (genericPoint T)
  have hπ : Function.Injective (stackPointsMap a.2.1.left) := by
    have hinj := coarseMap_pointsBijective_injective (Z := ν.sourceWhole.W.toStackOver ν.source)
      ⟨a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1⟩ a.1 a.2.1 a.2.2.2.2.2.2.2.1
    have hval := (stackPoints_map_continuous a.2.1.left).choose_spec.2
    intro z z' e
    refine StackPoints.ind (fun d => ?_) z e
    refine StackPoints.ind (fun d' => ?_) z'
    intro h
    rw [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk] at h ⊢
    have hd := (hval d).trans (stackPointsMap_mk a.2.1.left d.S d.isSpecOfField d.x).symm
    have hd' := (hval d').trans (stackPointsMap_mk a.2.1.left d'.S d'.isSpecOfField d'.x).symm
    exact hinj (hd.trans (h.trans hd'.symm))
  have hgv : stackPointsMap g.left (StackPoints.ofScheme p ξ) = v := by
    have hsq : stackPointsMap (b.2.1.left.vcomp C) w =
        stackPointsMap ((ι.vcomp g.left).vcomp a.2.1.left) w := hmod mc w
    have hg' : stackPointsMap (ι.vcomp g.left) w = stackPointsMap g.left (StackPoints.ofScheme p ξ) :=
      (hcomp ι g.left w).trans (congrArg (stackPointsMap g.left) hw)
    apply hπ
    refine (congrArg (stackPointsMap a.2.1.left) hg'.symm).trans ?_
    refine (hcomp (ι.vcomp g.left) a.2.1.left w).symm.trans (hsq.symm.trans ?_)
    refine (hcomp b.2.1.left C w).trans ((congrArg (stackPointsMap C) hw').trans ?_)
    exact hgen.trans hv'.symm
  have hθ : StackPoints.ofScheme q (θ ξ) = StackPoints.ofScheme q υ := by
    have he : StackPoints.ofScheme (p.vcomp (g.left.vcomp κ)) ξ =
        StackPoints.ofScheme ((schemeStackMap θ).vcomp q) ξ := by
      rw [hpr]
      exact StackPoints.ofScheme_eq_of_modification
        ((α_ _ _ _).hom ≫ hcompatθ.hom ≫ (α_ _ _ _).inv ≫ (heθ.hom ▷ q)).as ξ
    rw [schemeStackMap_def] at he
    refine (StackPoints.ofScheme_precomp q θ ξ).symm.trans (he.symm.trans ?_)
    refine (stackPointsMap_ofScheme_comp p (g.left.vcomp κ) ξ).symm.trans ?_
    refine (hcomp g.left κ (StackPoints.ofScheme p ξ)).trans ?_
    exact (congrArg (stackPointsMap κ) hgv).trans hv
  -- The contraction of the zero prime is a specialization of zero.
  -- Both points have the same image in the étale chart's base.
  let P : PrimeSpectrum (V.presheaf.stalk y) :=
    Spec.map (θ.stalkMap x) (⊥ : PrimeSpectrum (U.presheaf.stalk x))
  have hP : V.fromSpecStalk y P = θ ξ :=
    congrArg (fun m : Spec (U.presheaf.stalk x) ⟶ V =>
      m (⊥ : PrimeSpectrum (U.presheaf.stalk x)))
      (Scheme.SpecMap_stalkMap_fromSpecStalk θ (x := x))
  have hspec : υ ⤳ V.fromSpecStalk y P :=
    ((PrimeSpectrum.le_iff_specializes _ P).mp bot_le).map (V.fromSpecStalk y).continuous
  have hzero : (⊥ : PrimeSpectrum (V.presheaf.stalk y)) = P := by
    apply (V.fromSpecStalk y).isEmbedding.injective
    refine etaleChart_eq_of_specializes_of_map_eq ν.source
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
      q hqEt υ _ hspec ?_
    rw [hP]
    exact hθ.symm
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_comap_bot]
  exact congrArg PrimeSpectrum.asIdeal hzero.symm

end HodgeAtoms.Stack
