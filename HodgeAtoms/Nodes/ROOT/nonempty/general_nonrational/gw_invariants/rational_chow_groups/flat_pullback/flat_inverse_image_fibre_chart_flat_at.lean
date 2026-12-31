module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.PointwiseOpenLocus
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_aux
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_stack_glue_objects
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_surj_rep_of_summands
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_surjective_geom_point_lift
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_specializes
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base
import StacksFrontier.AlgebraicGeometry.Modules.SpecFieldModules
import TauCeti.Topology.Sober
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The fibre-product projection `g` is flat at a point over the generic points: third step
of `dm_stack_flat_inverse_image_fibre_chart`. The local ring of `U_V` at a point over the
generic point of the integral stack `V` under the etale chart `p_V` is a field, so every map
into it is flat there. -/
@[blueprint "dm_stack_flat_inverse_image_fibre_chart_flat_at"]
theorem flat_inverse_image_fibre_chart_flat_at
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (V : IntegralClosedSubstack Y)
    (hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z)
    (U_V : Scheme.{u}) (p_V : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (sV : U_V ⟶ Spec (CommRingCat.of K))
    (hpV : IsRepresentableWith (HoldsViaSome @Etale) p_V)
    (hsV : LocallyOfFiniteType sV)
    (hVgen : ∃ y : U_V,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U_V p_V y) Set.univ)
    (U_Z : Scheme.{u}) (p_Z : StackInGroupoids.Hom (schemeStack U_Z) Z.W.toStack)
    (hpZ : IsRepresentableWith (HoldsViaSome @Etale) p_Z)
    (hUnoeth : IsLocallyNoetherian U_Z)
    (sZ : U_Z ⟶ Spec (CommRingCat.of K)) (hsZ : LocallyOfFiniteType sZ)
    (r : StackInGroupoids.Hom (schemeStack U_Z)
      (twoFibreProductStack
        (ClosedSubstack.liftOver Z.W V.W f (by
          intro T w
          exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V))
    (g : U_Z ⟶ U_V)
    (hr : IsRepresentableWith (HoldsViaSome @Etale) r)
    (hrSurj : IsRepresentableWith (HoldsViaSome @Surjective) r)
    (_eZ : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (ClosedSubstack.liftOver Z.W V.W f (by
        intro T w
        exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ p_Z)
    (_eV : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (ClosedSubstack.liftOver Z.W V.W f (by
        intro T w
        exact (isContainedInInverseImage_iff f.left V.W Z.W).mp hZ.1 T w.obj w.property)).left p_V ≅ schemeStackMap g)
    (heq : g ≫ sV = sZ)
    (hgLFT : LocallyOfFiniteType g) (hgLFP : LocallyOfFinitePresentation g)
    (x : U_Z)
    (hxZ : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack U_Z p_Z x) Set.univ)
    (hxV : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack U_V p_V (g x)) Set.univ) :
    Stacks.AlgebraicGeometry.IsFlatAt g.toLRSHom.toShHom x := by
  classical
  -- The hypothesis `hxV`, in terms of `StackPoints.ofScheme`.
  have hxV' : @IsGenericPoint _
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      (StackPoints.ofScheme p_V (g x)) Set.univ := by
    simpa [dmFiniteTypeProperStacks_pointOfScheme] using hxV
  have hZW := closedSubstack_inherits_stack_properties Y V
  -- Glue `p_V` with a surjective etale atlas of `V` over the coproduct scheme.
  -- The glued chart is a surjective etale atlas, although `p_V` alone need not be surjective.
  obtain ⟨U_at, p_at, hp_et, hp_surj⟩ := V.etaleAtlas_exists
  let Ufam : Bool → Scheme.{u} := fun b => cond b U_at U_V
  let qfam : ∀ i, (schemeStack (Ufam i)).toSchPseudofunctor.StrongTrans
      V.W.toStack.toSchPseudofunctor :=
    fun i => Bool.rec (motive := fun b =>
      (schemeStack (Ufam b)).toSchPseudofunctor.StrongTrans
        V.W.toStack.toSchPseudofunctor) p_V p_at i
  have hEt_fam : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (qfam i) := by
    intro i
    cases i with
    | false => exact hpV
    | true => exact hp_et
  obtain ⟨x₀, hx₀⟩ := coproduct_glueObjects_of_stack V.W.toStack Ufam
    (fun i => (StackInGroupoids.yonedaEquiv (Ufam i) V.W.toStack).functor.obj (qfam i))
  let qσS : (schemeStack (∐ Ufam)).toSchPseudofunctor.StrongTrans
      V.W.toStack.toSchPseudofunctor :=
    (StackInGroupoids.yonedaEquiv (∐ Ufam) V.W.toStack).inverse.obj x₀
  have hcompat : ∀ i, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack (Ufam i)).toSchPseudofunctor)
      (G := V.W.toStack.toSchPseudofunctor))
      (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι Ufam i)) qσS)
      (qfam i)) := by
    intro i
    obtain ⟨i₁⟩ := eval_vcomp_schemeStackMap (Limits.Sigma.ι Ufam i) qσS
    obtain ⟨i₂⟩ := hx₀ i
    exact ⟨(StackInGroupoids.yonedaEquiv (Ufam i) V.W.toStack).fullyFaithfulFunctor.preimageIso
      (i₁ ≪≫ (V.W.toStack.toSchPseudofunctor.map
          (Limits.Sigma.ι Ufam i).op.toLoc).toFunctor.mapIso
        ((StackInGroupoids.yonedaEquiv (∐ Ufam) V.W.toStack).counitIso.app x₀) ≪≫ i₂)⟩
  have hEtσ : IsRepresentableWith (HoldsViaSome @Etale) qσS :=
    coproduct_etaleRep_of_summands V.W.toStack Ufam qfam qσS hcompat hEt_fam
  have hSurjσ : IsRepresentableWith (HoldsViaSome @Surjective) qσS := by
    refine coproduct_surjRep_of_summands V.W.toStack Ufam qfam qσS hcompat ?_ ?_
    · intro i
      obtain ⟨hC, hX, hrep⟩ := hEt_fam i
      refine ⟨hC, hX, fun T t => ?_⟩
      obtain ⟨R, hR⟩ := hrep T t
      obtain ⟨π, -⟩ := hR
      exact ⟨R, ⟨π, trivial⟩⟩
    · intro K' _ _ ypt
      let t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K')))
          V.W.toStack :=
        (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K')) V.W.toStack).inverse.obj ypt
      obtain ⟨y, ⟨hy⟩⟩ := etaleSurjective_geomPointLift p_at hp_et hp_surj K' t
      let a : Spec (CommRingCat.of K') ⟶ U_at :=
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U_at)
          (Opposite.op (Spec (CommRingCat.of K')))
          ((StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K'))
            (schemeStack U_at)).functor.obj y)
      have hEq : (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K') ⟶ U_at))
            from ⟨⟨a⟩⟩) =
          (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K'))
            (schemeStack U_at)).functor.obj y :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U_at)
          (Opposite.op (Spec (CommRingCat.of K')))).symm_apply_apply _
      have e2 : ((p_at.app ⟨Opposite.op (Spec (CommRingCat.of K'))⟩).toFunctor.obj
            ((StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K'))
              (schemeStack U_at)).functor.obj y)) ≅ ypt :=
        (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K'))
          V.W.toStack).functor.mapIso hy ≪≫
          (StackInGroupoids.yonedaEquiv (Spec (CommRingCat.of K'))
            V.W.toStack).counitIso.app ypt
      exact ⟨true, a, ⟨eqToIso (congrArg
        ((p_at.app ⟨Opposite.op (Spec (CommRingCat.of K'))⟩).toFunctor.obj) hEq) ≪≫ e2⟩⟩
  -- Hence the coproduct atlas scheme, and so `U_V`, is reduced.
  have hredCop : AlgebraicGeometry.IsReduced (∐ Ufam) :=
    V.etaleAtlases_reduced (∐ Ufam) qσS hEtσ hSurjσ
  haveI : AlgebraicGeometry.IsReduced (∐ Ufam) := hredCop
  have hιU : IsOpenImmersion (Limits.Sigma.ι Ufam false) := by
    rw [← sigmaOpenCover_f Ufam false]
    exact (sigmaOpenCover Ufam).map_prop false
  haveI : AlgebraicGeometry.IsReduced U_V := isReduced_of_isOpenImmersion (Limits.Sigma.ι Ufam false)
  -- The point `g x` is a generic point of `U_V`: a generization of it has the same
  -- image in `V`, and in the coproduct atlas such comparable points are equal.
  have hcont : Continuous (StackPoints.ofScheme p_V) := by
    rw [continuous_def]
    intro s hs
    exact StackPoints.isOpen_iff_ofScheme.mp hs U_V p_V
  have hpt : ∀ z : U_V,
      StackPoints.ofScheme qσS (Limits.Sigma.ι Ufam false z) =
        StackPoints.ofScheme p_V z := by
    intro z
    let e := (hcompat false).some
    let ea := asIso (((Pseudofunctor.StrongTrans.isoApp e
      (.mk (Opposite.op (Ufam false)))).hom.toNatTrans).app
      (show ULift.{u + 1} (Discrete (Ufam false ⟶ Ufam false)) from ⟨⟨𝟙 _⟩⟩))
    exact (StackPoints.ofScheme_precomp qσS (Limits.Sigma.ι Ufam false) z).symm.trans
      (coarseGenericPoint_eq_of_iso _ _ ea z)
  have hgen : g x ∈ genericPoints U_V := by
    rw [TauCeti.mem_genericPoints_iff]
    intro y hy
    have hspec : StackPoints.ofScheme p_V y ⤳ StackPoints.ofScheme p_V (g x) :=
      hy.map hcont
    have hgeny : @IsGenericPoint _
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (StackPoints.ofScheme p_V y) Set.univ := by
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology V.W.toStack
      refine isGenericPoint_def.mpr ?_
      apply Set.Subset.antisymm (Set.subset_univ _)
      rw [← hxV'.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr hspec.mem_closure) isClosed_closure
    have heq_image : StackPoints.ofScheme p_V y = StackPoints.ofScheme p_V (g x) :=
      stackPoints_generic_eq_qs_base (V.W.toStackOver Y) hZW _ _ hgeny hxV'
    have heqσ : StackPoints.ofScheme qσS (Limits.Sigma.ι Ufam false y) =
        StackPoints.ofScheme qσS (Limits.Sigma.ι Ufam false (g x)) := by
      rw [hpt, hpt, heq_image]
    have hspσ : (Limits.Sigma.ι Ufam false y) ⤳ (Limits.Sigma.ι Ufam false (g x)) :=
      hy.map (Limits.Sigma.ι Ufam false).continuous
    have heqpts := etaleAtlas_eq_of_specializes_of_map_eq (V.W.toStackOver Y) hZW
      qσS hEtσ _ _ hspσ heqσ
    exact Topology.IsEmbedding.injective hιU.base_open.isEmbedding heqpts
  -- The local ring of `U_V` at `g x` is therefore a field, and a map out of a field
  -- is flat.
  have hfield : IsField ↥(U_V.presheaf.stalk (g x)) :=
    AlgebraicGeometry.isField_stalk_of_closure_mem_irreducibleComponents U_V (g x) hgen
  exact Stacks.AlgebraicGeometry.SpecField.flat_of_field hfield _

end HodgeAtoms.Stack
