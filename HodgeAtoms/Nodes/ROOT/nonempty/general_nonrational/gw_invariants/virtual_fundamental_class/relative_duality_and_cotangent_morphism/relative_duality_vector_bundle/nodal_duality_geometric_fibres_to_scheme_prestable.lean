module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.prestable_geometric_stack_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.prestable_geometric_stack_fibres.api
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api.of_iso
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_pullback_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_deg_equals_scheme_degree.cartesian_fiber_rep
import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.smooth_artin_stack_definition
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.GeometricFibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.normalization_generic_fibre_scheme.space_scheme.proper_yoneda
import TauCeti.AlgebraicGeometry.Curves.Node.Fiber
import TauCeti.AlgebraicGeometry.Curves.Node.Ordinary
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic
import Mathlib.CategoryTheory.Yoneda
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

@[blueprint "nodal_duality_geometric_fibres_to_scheme_prestable"]
theorem prestableFamilyOfGeometricFibres
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
    {T C : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) S)
    (k : StackInGroupoids.Hom (schemeStack C) X) (q : C ⟶ T)
    (hcart : Square[(schemeStack C).toSchPseudofunctor;
      k, schemeStackMap q; f, t])
    (hproper : IsProperStack f)
    (hflat : IsRepresentableWith (HoldsViaSome @Flat) f)
    (hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
    (hfibres : HasPrestableGeometricFibres f) : PrestableFamily q := by
  have hcartBase : IsTwoCartesian k (schemeStackMap q) f t := by
    exact ⟨hcart.square, hcart.apex_eq, hcart.fst_heq, hcart.snd_heq⟩
  have hcartSwap : IsTwoCartesian (schemeStackMap q) k t f := by
    exact isTwoCartesian_swap hcartBase
  have hproperRep : IsRepresentableWith IsProperHom (schemeStackMap q) :=
    isRepresentableWith_fst_of_isTwoCartesian hcartSwap
      ((IsProperStack.iff_representable f).mp hproper)
  have hflatRep : IsRepresentableWith (HoldsViaSome @Flat) (schemeStackMap q) :=
    isRepresentableWith_fst_of_isTwoCartesian hcartSwap hflat
  have hfpRep : IsRepresentableWith
      (HoldsViaSome @LocallyOfFinitePresentation) (schemeStackMap q) :=
    isRepresentableWith_fst_of_isTwoCartesian hcartSwap hfp

  obtain ⟨R, e, hRbase⟩ := HodgeAtoms.Stack.spaceRep_schemePullback q (𝟙 T)
  obtain ⟨_, _, hproperTest⟩ :=
    (isRepresentableWith_iff (f := schemeStackMap q)).mp hproperRep
  obtain ⟨Rproper, hRproper⟩ := hproperTest T (schemeStackMap (𝟙 T))
  obtain ⟨φproper, hφproper⟩ := HodgeAtoms.Stack.spaceRep_space_iso R Rproper
  have hRproperBase : IsProperHom R.toBase := by
    exact (isProperHom_iff_of_iso φproper hφproper).2 hRproper
  have hRbaseMap : e.hom ≫ R.toBase =
      yoneda.map (pullback.snd q (𝟙 T)) := by
    calc
      e.hom ≫ R.toBase =
          yoneda.map (yoneda.preimage (e.hom ≫ R.toBase)) := by rw [yoneda.map_preimage]
      _ = yoneda.map (pullback.snd q (𝟙 T)) := by rw [hRbase]
  have hproperPBHom : IsProperHom (yoneda.map (pullback.snd q (𝟙 T))) :=
    (isProperHom_iff_of_iso e hRbaseMap).2 hRproperBase
  have hproperPB : IsProper (pullback.snd q (𝟙 T)) :=
    HodgeAtoms.Stack.normalizationGenericFibre_space_scheme_proper_yoneda _ hproperPBHom

  obtain ⟨_, _, hflatTest⟩ :=
    (isRepresentableWith_iff (f := schemeStackMap q)).mp hflatRep
  obtain ⟨Rflat, hRflat⟩ := hflatTest T (schemeStackMap (𝟙 T))
  obtain ⟨φflat, hφflat⟩ := HodgeAtoms.Stack.spaceRep_space_iso R Rflat
  have hRflatBase : HoldsViaSome @Flat R.toBase := by
    have h := (holdsViaSome_comp_iso_iff_aux φflat Rflat.toBase).2 hRflat
    simpa [hφflat] using h
  have hflatPBsome : HoldsViaSome @Flat (yoneda.map (pullback.snd q (𝟙 T))) := by
    have h := (holdsViaSome_comp_iso_iff_aux e R.toBase).2 hRflatBase
    rw [hRbaseMap] at h
    exact h

  obtain ⟨_, _, hfpTest⟩ :=
    (isRepresentableWith_iff (f := schemeStackMap q)).mp hfpRep
  obtain ⟨Rfp, hRfp⟩ := hfpTest T (schemeStackMap (𝟙 T))
  obtain ⟨φfp, hφfp⟩ := HodgeAtoms.Stack.spaceRep_space_iso R Rfp
  have hRfpBase : HoldsViaSome @LocallyOfFinitePresentation R.toBase := by
    have h := (holdsViaSome_comp_iso_iff_aux φfp Rfp.toBase).2 hRfp
    simpa [hφfp] using h
  have hfpPBsome : HoldsViaSome @LocallyOfFinitePresentation
      (yoneda.map (pullback.snd q (𝟙 T))) := by
    have h := (holdsViaSome_comp_iso_iff_aux e R.toBase).2 hRfpBase
    rw [hRbaseMap] at h
    exact h

  let π : EtalePresentation (yoneda.obj (pullback q (𝟙 T))) :=
    { U := pullback q (𝟙 T)
      a := 𝟙 (yoneda.obj (pullback q (𝟙 T)))
      isEtaleAtlas := TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _ }
  have hspace : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace
      (yoneda.obj (pullback q (𝟙 T))) :=
    TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj _
  have hflatEvery : HoldsViaEvery @Flat (yoneda.map (pullback.snd q (𝟙 T))) :=
    (holdsViaSome_iff_holdsViaEvery (P := @Flat)
      (Or.inr (Or.inr (Or.inl rfl))) hspace (yoneda.map (pullback.snd q (𝟙 T)))).mp hflatPBsome
  have hfpEvery : HoldsViaEvery @LocallyOfFinitePresentation
      (yoneda.map (pullback.snd q (𝟙 T))) :=
    (holdsViaSome_iff_holdsViaEvery (P := @LocallyOfFinitePresentation)
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hspace
      (yoneda.map (pullback.snd q (𝟙 T)))).mp hfpPBsome
  have hflatPB' : Flat (yoneda.preimage
      (π.a ≫ yoneda.map (pullback.snd q (𝟙 T)))) :=
    (holdsViaEvery_iff_forall (q := yoneda.map (pullback.snd q (𝟙 T)))).mp hflatEvery π
  have hfpPB' : LocallyOfFinitePresentation (yoneda.preimage
      (π.a ≫ yoneda.map (pullback.snd q (𝟙 T)))) :=
    (holdsViaEvery_iff_forall (q := yoneda.map (pullback.snd q (𝟙 T)))).mp hfpEvery π
  have hflatPB : Flat (pullback.snd q (𝟙 T)) := by
    simpa [π] using hflatPB'
  have hfpPB : LocallyOfFinitePresentation (pullback.snd q (𝟙 T)) := by
    simpa [π] using hfpPB'

  let pb : IsPullback (pullback.fst q (𝟙 T)) (pullback.snd q (𝟙 T)) q (𝟙 T) :=
    IsPullback.of_hasPullback q (𝟙 T)
  letI : IsIso (pullback.fst q (𝟙 T)) := pb.isIso_fst_of_isIso (by infer_instance)
  let fstIso := asIso (pullback.fst q (𝟙 T))
  have hcancel : q = fstIso.inv ≫ pullback.snd q (𝟙 T) := by
    calc
      q = (fstIso.inv ≫ pullback.fst q (𝟙 T)) ≫ q := by simp [fstIso]
      _ = fstIso.inv ≫
          (pullback.fst q (𝟙 T) ≫ q) := by simp [Category.assoc]
      _ = fstIso.inv ≫
          (pullback.snd q (𝟙 T) ≫ 𝟙 T) := by rw [pb.w]
      _ = fstIso.inv ≫ pullback.snd q (𝟙 T) := by simp
  have hproperQ : IsProper q := by
    rw [hcancel]
    exact MorphismProperty.RespectsIso.precomp _ _ _ hproperPB
  have hflatQ : Flat q := by
    rw [hcancel]
    exact MorphismProperty.RespectsIso.precomp _ _ _ hflatPB
  have hfpQ : LocallyOfFinitePresentation q := by
    rw [hcancel]
    exact MorphismProperty.RespectsIso.precomp _ _ _ hfpPB

  have repOfSquare
      {A B : Scheme.{u}} {Y Z : StackInGroupoids.{u}}
      {aY : StackInGroupoids.Hom (schemeStack A) Y}
      {aZ : StackInGroupoids.Hom (schemeStack B) Z}
      {r : A ⟶ B} {g : StackInGroupoids.Hom Y Z}
      (hsq : IsTwoCartesian aY (schemeStackMap r) g aZ) :
      ∃ R : SpaceRep g aZ, ∃ e : yoneda.obj A ≅ R.space,
        yoneda.preimage (e.hom ≫ R.toBase) = r := by
    classical
    obtain ⟨cell, hL⟩ := hsq.exists_lift_isEquivalence
    let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g aZ aY
      (schemeStackMap r) cell
    let R : SpaceRep g aZ :=
      { space := yoneda.obj A
        isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj A
        equiv := fun b => (L.app ⟨b⟩).toFunctor
        isEquivalence := hL
        naturality := fun u => Cat.Hom.toNatIso (L.naturality u.toLoc) }
    refine ⟨R, Iso.refl _, ?_⟩
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    ext b x
    change R.toBase.app b x = (yoneda.map r).app b x
    rw [SpaceRep.toBase_app]
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj B) b
      (((schemeStackMap r).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk x))) = _
    erw [HodgeAtoms.schemeStackMap_def r,
      Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]

  have hgeom : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (s : Spec (CommRingCat.of K) ⟶ T),
      PrestableFamily (pullback.snd q s) := by
    intro K _ _ s
    let tK := (schemeStackMap s).vcomp t
    obtain ⟨C', k', q', hcart', hprestable⟩ := hfibres.exists_chart K tK
    have hcart'Base : IsTwoCartesian k' (schemeStackMap q') f tK := by
      exact ⟨hcart'.square, hcart'.apex_eq, hcart'.fst_heq, hcart'.snd_heq⟩
    obtain ⟨R', e', hR'base⟩ := repOfSquare hcart'Base
    obtain ⟨Rf, ef, hRfbase⟩ :=
      HodgeAtoms.Stack.twoCartesian_schemePullback_rep hcartBase s
    obtain ⟨φ, hφ⟩ := HodgeAtoms.Stack.spaceRep_space_iso Rf R'
    let eComp : yoneda.obj (pullback q s) ≅ yoneda.obj C' := ef ≪≫ φ ≪≫ e'.symm
    let i := CategoryTheory.Yoneda.fullyFaithful.preimageIso eComp
    have hi : yoneda.map i.hom = eComp.hom := by
      rw [CategoryTheory.Functor.FullyFaithful.preimageIso_hom]
      exact CategoryTheory.Yoneda.fullyFaithful.map_preimage eComp.hom
    have hRfbaseMap : ef.hom ≫ Rf.toBase = yoneda.map (pullback.snd q s) := by
      calc
        ef.hom ≫ Rf.toBase =
            yoneda.map (yoneda.preimage (ef.hom ≫ Rf.toBase)) := by rw [yoneda.map_preimage]
        _ = yoneda.map (pullback.snd q s) := by rw [hRfbase]
    have hR'baseMap : e'.hom ≫ R'.toBase = yoneda.map q' := by
      calc
        e'.hom ≫ R'.toBase =
            yoneda.map (yoneda.preimage (e'.hom ≫ R'.toBase)) := by rw [yoneda.map_preimage]
        _ = yoneda.map q' := by rw [hR'base]
    have heCompBase : eComp.hom ≫ yoneda.map q' = yoneda.map (pullback.snd q s) := by
      calc
        eComp.hom ≫ yoneda.map q' = ef.hom ≫ φ.hom ≫ e'.symm.hom ≫
            yoneda.map q' := by simp [eComp, Category.assoc]
        _ = ef.hom ≫ φ.hom ≫ (e'.symm.hom ≫ e'.hom) ≫ R'.toBase := by
          rw [← hR'baseMap]
          simp [Category.assoc]
        _ = ef.hom ≫ φ.hom ≫ R'.toBase := by simp [Category.assoc]
        _ = ef.hom ≫ Rf.toBase := by rw [hφ]
        _ = yoneda.map (pullback.snd q s) := hRfbaseMap
    have hiBase : i.hom ≫ q' = pullback.snd q s := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, hi]
      exact heCompBase
    have hcomparison : IsPullback i.hom (pullback.snd q s) q' (𝟙 (Spec (CommRingCat.of K))) :=
      IsPullback.of_horiz_isIso ⟨by simp [hiBase]⟩
    letI : PrestableFamily q' := hprestable
    exact PrestableFamily.of_isPullback hcomparison

  have hconnected : GeometricallyConnected q := by
    rw [Stacks.AlgebraicGeometry.geometricallyConnected_iff_forall_isAlgClosed]
    intro K _ _ s
    letI : PrestableFamily (pullback.snd q s) := hgeom K s
    exact AlgebraicGeometry.GeometricallyConnected.connectedSpace_of_subsingleton
      (f := pullback.snd q s)
  have hnodal : AtWorstNodalOfRelativeDimensionOne q := by
    rw [atWorstNodalOfRelativeDimensionOne_iff_flat_and_fiberToSpecResidueField]
    refine ⟨hflatQ, hfpQ, ?_⟩
    intro y
    let F := T.residueField y
    letI : Field F := inferInstance
    letI : Algebra F F := Algebra.id F
    let L := AlgebraicClosure F
    letI : Field L := inferInstance
    letI : Algebra F L := AlgebraicClosure.instAlgebra F
    let a : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of F) :=
      Spec.algebraMap F L
    let r := q.fiberToSpecResidueField y
    have h0 : IsPullback (q.fiberι y) r q (T.fromSpecResidueField y) :=
      IsPullback.of_hasPullback q _
    have hbasechange : IsPullback (pullback.fst r a) (pullback.snd r a) r a :=
      IsPullback.of_hasPullback r a
    have hpaste := hbasechange.paste_horiz h0
    letI : PrestableFamily (pullback.snd q (a ≫ T.fromSpecResidueField y)) :=
      hgeom L (a ≫ T.fromSpecResidueField y)
    have h' : IsPullback hpaste.isoPullback.hom (pullback.snd r a)
        (pullback.snd q (a ≫ T.fromSpecResidueField y)) (𝟙 (Spec (CommRingCat.of L))) :=
      IsPullback.of_horiz_isIso ⟨by rw [hpaste.isoPullback_hom_snd, Category.comp_id]⟩
    have hfiberPrestable : PrestableFamily (pullback.snd r a) :=
      PrestableFamily.of_isPullback h'
    let hpa := IsPullback.of_hasPullback r a
    let hpb := IsPullback.of_hasPullback a r
    let eSwap := hpa.flip.isoIsPullback _ _ hpb
    have hswap : eSwap.hom ≫ pullback.fst a r = pullback.snd r a := by
      exact hpa.flip.isoIsPullback_hom_fst _ _ hpb
    have hinv : eSwap.inv ≫ pullback.snd r a = pullback.fst a r := by
      calc
        eSwap.inv ≫ pullback.snd r a =
            eSwap.inv ≫ (eSwap.hom ≫ pullback.fst a r) := by rw [hswap]
        _ = (eSwap.inv ≫ eSwap.hom) ≫ pullback.fst a r := by rw [Category.assoc]
        _ = pullback.fst a r := by simp
    have hfiberPrestable' : PrestableFamily (pullback.fst a r) := by
      rw [← hinv]
      exact MorphismProperty.RespectsIso.precomp _ eSwap.inv (pullback.snd r a) hfiberPrestable
    refine (atWorstNodalOfRelativeDimensionOne_iff_forall_baseChange_isOrdinaryNodeOrSmoothAt
      (F := F) L r).2 ?_
    intro z
    exact hfiberPrestable'.atWorstNodalOfRelativeDimensionOne.isOrdinaryNodeOrSmoothAt z
  exact
    { toIsProper := hproperQ
      toGeometricallyConnected := hconnected
      atWorstNodalOfRelativeDimensionOne := hnodal }

end HodgeAtoms
