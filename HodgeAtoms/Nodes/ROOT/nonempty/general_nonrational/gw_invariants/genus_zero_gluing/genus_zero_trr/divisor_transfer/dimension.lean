module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.dimension_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.scheme_stack_map_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.atlas_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.fibre_dimension
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_over_c_independence
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_pure_dimension_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)

universe u

local instance dimensionStrongTransHomCategory {X Y : SchPseudofunctor.{u}} :
    Category (Pseudofunctor.StrongTrans X Y) :=
  Bicategory.homCategory X Y

/-- A smooth scheme that is flat of relative dimension `n` over a smooth stack of dimension `b` is smooth
of dimension `b + n`. -/
theorem smoothOfDimension_of_flat {B : StackOver S₀} {b : ℤ} (hB : IsSeparatedDMFiniteType B)
    (hBdim : SmoothAlgebraicStackOfDimension B b) (P : Over S₀) (hPsmooth : Smooth P.hom)
    (hP : IsSeparatedDMFiniteType (schemeOverStack P))
    (q : StackOver.Hom (schemeOverStack P) B) (hflat : IsFlatMorphismDMStacks q.left) (n : ℕ)
    (hpure : IsPureRelativeDimensionDMStacks q.left n) :
    SmoothAlgebraicStackOfDimension (schemeOverStack P) (b + n) := by
  haveI : Smooth P.hom := hPsmooth
  have halg : IsAlgebraicStack (schemeOverStack P).X := schemeStack_isAlgebraicStack P.left
  have hsm : IsSmoothOver (schemeOverStack P) := by
    refine ⟨⟨P.left, Pseudofunctor.StrongTrans.id _, ?_, ?_⟩, ?_⟩
    · exact isRepresentableWith_of_fiberwiseEquiv_holdsViaSome
        (P := @AlgebraicGeometry.Smooth) (fun _ => inferInstance)
        (Pseudofunctor.StrongTrans.id (schemeStack P.left).toSchPseudofunctor)
        (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack P.left))
    · exact isRepresentableWith_of_fiberwiseEquiv_holdsViaSome
        (P := @AlgebraicGeometry.Surjective) (fun _ => inferInstance)
        (Pseudofunctor.StrongTrans.id (schemeStack P.left).toSchPseudofunctor)
        (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack P.left))
    · rw [StackOver.ofAlgSpace_str]
      show Smooth (pt (Spaces.AlgSpace.ofScheme.obj P.left).obj
          (((Pseudofunctor.StrongTrans.id (schemeStack P.left).toSchPseudofunctor).app
            ⟨op P.left⟩).toFunctor.obj
            (show ULift.{1} (Discrete (P.left ⟶ P.left)) from ⟨⟨𝟙 P.left⟩⟩)) ≫ P.hom)
      rw [show pt (Spaces.AlgSpace.ofScheme.obj P.left).obj
          (((Pseudofunctor.StrongTrans.id (schemeStack P.left).toSchPseudofunctor).app
            ⟨op P.left⟩).toFunctor.obj
            (show ULift.{1} (Discrete (P.left ⟶ P.left)) from ⟨⟨𝟙 P.left⟩⟩)) = 𝟙 P.left from rfl,
        Category.id_comp]
      exact hPsmooth
  have hover : Nonempty (q.left.vcomp B.toBase ≅ (schemeOverStack P).toBase) :=
    ⟨eqToIso (CategoryTheory.Over.w q)⟩
  refine ⟨halg, hsm, fun x => ?_⟩
  have hz : HasDimensionAt B ⟨x.K, x.point.vcomp q.left⟩ b := hBdim.2.2 _
  obtain ⟨A, _hAft, u, φ, R, ξ, ⟨iξ⟩, a, b', ha, hb, hab⟩ :=
    (hasDimensionAt_def B ⟨x.K, x.point.vcomp q.left⟩ b).mp hz
  obtain ⟨⟨V, p, hpe, hps⟩, hpureV⟩ := hpure A.U A.map
  have hpureβ : PureRelativeDimension n
      (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj A.U)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd q.left A.map)))) :=
    hpureV V p hpe hps
  have hflatβ : Flat
      (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj A.U)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd q.left A.map)))) :=
    hflat.flat_of_test_atlas A.U A.map V p hpe hps
  have hψ : Smooth
      (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj P.left)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.fst q.left A.map)))) :=
    smooth_preimage_homOfStrongTrans _
      (compositionRepresentableEtaleSmooth p _ hpe
        (twoFibreProductFst_isRepresentableWith q.left A.map A.isSmooth))
  have h2 : (schemeOverStack P).str
      (((p.vcomp (TauCeti.Stack.twoFiberProduct.fst q.left A.map)).app
        ⟨op V⟩).toFunctor.obj (show ULift.{1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)) =
      (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj P.left)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.fst q.left A.map)))) ≫ P.hom := by
    have h := comp_preimage_homOfStrongTrans
      (p.vcomp (TauCeti.Stack.twoFiberProduct.fst q.left A.map)) (𝟙 V)
    rw [Category.id_comp] at h
    rw [StackOver.ofAlgSpace_str]
    exact congrArg (· ≫ P.hom) h.symm
  have hcomp : (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj A.U)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd q.left A.map)))) ≫ B.atlasStr A =
      (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj P.left)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.fst q.left A.map)))) ≫ P.hom :=
    (atlasStr_of_baseChange q.left hover A V p).symm.trans h2
  have hAatlas : Smooth (B.atlasStr A) :=
    (isSmoothOver_iff_forall_atlas B hBdim.1).mp hBdim.2.1 A
  have hβlft : LocallyOfFiniteType
      (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj A.U)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd q.left A.map)))) := by
    haveI : Smooth
        ((yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj A.U)
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd q.left A.map)))) ≫ B.atlasStr A) := by
      rw [hcomp]
      haveI : Smooth
          (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj P.left)
            (p.vcomp (TauCeti.Stack.twoFiberProduct.fst q.left A.map)))) := hψ
      infer_instance
    exact locallyOfFiniteType_of_comp _ (B.atlasStr A)
  have hpsm : IsRepresentableWith (HoldsViaSome @Smooth) p :=
    ⟨hpe.1, hpe.2.1, fun T t => by
      obtain ⟨R', π, hπ⟩ := hpe.2.2 T t
      have : Etale (yoneda.preimage (π.a ≫ R'.toBase)) := hπ
      exact ⟨R', π, inferInstance⟩⟩
  have hcompS : ∀ {X₁ X₂ X₃ : Scheme} (k : X₁ ⟶ X₂) (l : X₂ ⟶ X₃),
      Surjective k → Surjective l → Surjective (k ≫ l) := fun k l _ _ => inferInstance
  let B' : SmoothAtlas (schemeOverStack P).X.toSchPseudofunctor :=
    ⟨V, p.vcomp (TauCeti.Stack.twoFiberProduct.fst q.left A.map),
      compositionRepresentableEtaleSmooth p _ hpe
        (twoFibreProductFst_isRepresentableWith q.left A.map A.isSmooth),
      compositionRepresentable_of_comp hcompS p _ hps
        (twoFibreProductFst_isRepresentableWith q.left A.map A.isSurjective)⟩
  have hB'ft : LocallyOfFiniteType ((schemeOverStack P).atlasStr B') := by
    have h1 : (schemeOverStack P).atlasStr B' =
        (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj A.U)
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd q.left A.map)))) ≫ B.atlasStr A :=
      atlasStr_of_baseChange q.left hover A V p
    rw [h1]
    haveI : LocallyOfFiniteType
        (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj A.U)
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd q.left A.map)))) := hβlft
    haveI : Smooth (B.atlasStr A) := hAatlas
    infer_instance
  let κ : LocallyDiscrete Schemeᵒᵖ := ⟨op (Spec (CommRingCat.of x.K))⟩
  let one : (schemeStack (Spec (CommRingCat.of x.K))).toSchPseudofunctor.obj κ :=
    show ULift.{1} (Discrete (Spec (CommRingCat.of x.K) ⟶ Spec (CommRingCat.of x.K))) from
      ⟨⟨𝟙 _⟩⟩
  let uu : (schemeStack A.U).toSchPseudofunctor.obj κ :=
    show ULift.{1} (Discrete (Spec (CommRingCat.of x.K) ⟶ A.U)) from ⟨⟨u⟩⟩
  let c₀ : CategoricalPullback (q.left.app κ).toFunctor (A.map.app κ).toFunctor :=
    ⟨(x.point.app κ).toFunctor.obj one, uu, φ.symm⟩
  obtain ⟨u', ⟨e⟩⟩ := exists_point_lift_of_smooth_surjective p hpsm hps x.K c₀
  let uu' : (schemeStack V).toSchPseudofunctor.obj κ :=
    show ULift.{1} (Discrete (Spec (CommRingCat.of x.K) ⟶ V)) from ⟨⟨u'⟩⟩
  let c : CategoricalPullback (q.left.app κ).toFunctor (A.map.app κ).toFunctor :=
    (p.app κ).toFunctor.obj uu'
  let e' : c ≅ c₀ := e
  let j : c.fst ≅ (x.point.app κ).toFunctor.obj one :=
    (CategoricalPullback.π₁ (q.left.app κ).toFunctor (A.map.app κ).toFunctor).mapIso e'
  let s : c.snd ≅ uu :=
    (CategoricalPullback.π₂ (q.left.app κ).toFunctor (A.map.app κ).toFunctor).mapIso e'
  have hw : (q.left.app κ).toFunctor.map j.hom ≫ φ.inv = c.iso.hom ≫ (A.map.app κ).toFunctor.map s.hom :=
    e'.hom.w
  obtain ⟨Q, -⟩ := B'.isSmooth.2.2 _ x.point
  let d : CategoricalPullback (B'.map.app κ).toFunctor (x.point.app κ).toFunctor := ⟨uu', one, j⟩
  have hξ' : Nonempty (R.objOf ξ ≅ ⟨c.snd, one, c.iso.symm ≪≫ (q.left.app κ).toFunctor.mapIso j⟩) := by
    refine ⟨iξ ≪≫ CategoricalPullback.mkIso s.symm (Iso.refl _) ?_⟩
    have aux : ∀ {x x' z z' : B.X.toSchPseudofunctor.obj κ} (ψ : x ≅ z) (I : z' ≅ x')
        (T : x' ≅ x) (J : z' ⟶ z), J ≫ ψ.inv = I.hom ≫ T.hom →
        T.inv ≫ I.inv ≫ J = ψ.hom := by
      intro x x' z z' ψ I T J h
      have hJ : J = I.hom ≫ T.hom ≫ ψ.hom := by
        rw [← Category.assoc, ← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [hJ, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
    have h1 : (A.map.app κ).toFunctor.map s.inv ≫ c.iso.inv ≫ (q.left.app κ).toFunctor.map j.hom =
        φ.hom := aux φ c.iso ((A.map.app κ).toFunctor.mapIso s) _ hw
    refine h1.trans ?_
    exact ((congrArg (φ.hom ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
      (Category.comp_id _)).symm
  have hdimQ := hasSpaceDimensionAt_fibre_of_etale q.left A.map A.isSmooth p hpe x.point Q R d c rfl j
    HEq.rfl ξ hξ' hb
  have hu' : u' ≫ (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj A.U)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd q.left A.map)))) = u :=
    (comp_preimage_homOfStrongTrans _ u').trans (hom_eq (yoneda.obj A.U) s.hom)
  have hpt : (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj A.U)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd q.left A.map))))
        (u' (IsLocalRing.closedPoint x.K)) = u (IsLocalRing.closedPoint x.K) :=
    congrArg (fun ψ : Spec (CommRingCat.of x.K) ⟶ A.U => ψ (IsLocalRing.closedPoint x.K)) hu'
  have hconv : ∀ {W : Scheme} (w : W),
      Stacks.topologicalKrullDimAt W w = TauCeti.topologicalKrullDimAt W w := by
    intro W w
    rw [TauCeti.topologicalKrullDimAt_eq_iInf]
    show (⨅ U : {U : Set W // w ∈ U ∧ IsOpen U}, topologicalKrullDim U.val) =
      ⨅ U : {U : Set W // IsOpen U ∧ w ∈ U}, topologicalKrullDim U.val
    apply le_antisymm
    · refine le_iInf fun U => ?_
      obtain ⟨U, hU, hx⟩ := U
      exact iInf_le _ (⟨U, hx, hU⟩ : {U : Set W // w ∈ U ∧ IsOpen U})
    · refine le_iInf fun U => ?_
      obtain ⟨U, hx, hU⟩ := U
      exact iInf_le _ (⟨U, hU, hx⟩ : {U : Set W // IsOpen U ∧ w ∈ U})
  have hdimV : TauCeti.topologicalKrullDimAt V (u' (IsLocalRing.closedPoint x.K)) =
      ((a : ℕ∞) : WithBot ℕ∞) + ((n : ℕ∞) : WithBot ℕ∞) := by
    haveI := hflatβ
    haveI := hpureβ
    haveI := hβlft
    haveI : Smooth (B.atlasStr A) := hAatlas
    have h1 := topologicalKrullDimAt_eq_add_of_flat_pure (s := n)
      (yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj A.U)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd q.left A.map)))) (B.atlasStr A)
      (u' (IsLocalRing.closedPoint x.K))
    rw [hpt] at h1
    exact (hconv (u' (IsLocalRing.closedPoint x.K))).symm.trans
      (h1.trans ((congrArg (· + ((n : ℕ∞) : WithBot ℕ∞))
        (hconv (u (IsLocalRing.closedPoint x.K)))).trans
        (congrArg (· + ((n : ℕ∞) : WithBot ℕ∞)) ha)))
  rw [hasDimensionAt_def]
  refine ⟨B', hB'ft, u', j, Q, Q.pointOf d, Q.objOf_pointOf_iso d, a + n, b', ?_, hdimQ, ?_⟩
  · have hdimV' : TauCeti.topologicalKrullDimAt B'.U (u' (IsLocalRing.closedPoint x.K)) =
        ((a : ℕ∞) : WithBot ℕ∞) + ((n : ℕ∞) : WithBot ℕ∞) := hdimV
    rw [hdimV']
    simp
  · push_cast
    omega

end HodgeAtoms.Stack
