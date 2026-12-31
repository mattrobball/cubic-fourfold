module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.power_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.def.stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Canonical section pair at the pullback to degree zero: every point of `V`
lifts to a point of the pullback chart over the degree-zero Čech level at
which the canonical section pair is defined. -/
@[blueprint "sectionPair_canonical_section_atlas"]
theorem sectionPairCanonicalSectionAtlas
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    ∀ v : Points V.V.obj, ∃ (PW : AlgebraicSpaceEtaleObject
        (ofAlgSpace (D.obj (Opposite.op (SemiSimplexCategory.mk 0)))).toSchPseudofunctor)
      (s0 : ((sectionPairFunctor
        (relativeCechSourceAugmentation hS f hf a (Opposite.op (SemiSimplexCategory.mk 0))) hX
        (algebraicSpace_isDeligneMumford _)).obj V).obj.obj (Opposite.op PW))
      (pw : Points PW.V.obj), Points.map s0.1.hom pw = v := by
  intro D v
  classical
  let n0 : SemiSimplexCategoryᵒᵖ := Opposite.op (SemiSimplexCategory.mk 0)
  let D0 : AlgSpace.{u} := D.obj n0
  let g0 := relativeCechSourceAugmentation hS f hf a n0
  let hD0 : IsDeligneMumford (ofAlgSpace D0) := algebraicSpace_isDeligneMumford _
  obtain ⟨rep, hrep⟩ := Points.exists_rep v
  obtain ⟨K0, hK0, ⟨e0⟩⟩ := rep.isSpecOfField
  have hptK0 : PrimeSpectrum ↥K0 :=
    @IsLocalRing.closedPoint ↥K0 _ (@Field.instIsLocalRing ↥K0 hK0.toField)
  have hFK0 : Field ↥K0 := hK0.toField
  obtain ⟨Uπ, aπ, hπa⟩ := V.V.property.exists_etaleAtlas
  let π : EtalePresentation V.V.obj := ⟨Uπ, aπ, hπa⟩
  let g : yoneda.obj rep.S ⟶ V.V.obj := yonedaEquiv.symm rep.x
  have hrep_pb := π.isEtaleAtlas.relativelyRepresentable
  let Vsch := hrep_pb.pullback g
  let sV : Vsch ⟶ rep.S := hrep_pb.snd g
  let fV : Vsch ⟶ π.U := hrep_pb.fst' g
  have hpb : IsPullback (yoneda.map fV) (yoneda.map sV) π.a g :=
    hrep_pb.isPullback' g
  have hsV : Surjective sV := π.isEtaleAtlas.surjective_snd g
  obtain ⟨xv0, hxv0⟩ : ∃ x : Vsch, sV x = e0.inv
      ((specOrderIsoPrimeSpectrum K0).symm (OrderDual.toDual hptK0)) := by
    exact hsV.surj (e0.inv ((specOrderIsoPrimeSpectrum K0).symm
      (OrderDual.toDual hptK0)))
  let xv := xv0
  let κrep : CommRingCat.{u} := Vsch.residueField xv
  let SKrep : Scheme.{u} := Spec κrep
  have hSKrep : IsSpecOfField SKrep := ⟨κrep, Field.toIsField κrep, ⟨Iso.refl _⟩⟩
  let locrep : SKrep ⟶ rep.S := Vsch.fromSpecResidueField xv ≫ sV
  let wrep : SKrep ⟶ π.U := Vsch.fromSpecResidueField xv ≫ fV
  let xrep : V.V.obj.obj (op SKrep) := V.V.obj.map locrep.op rep.x
  have hwrep : π.a.app (op SKrep) wrep = xrep := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hpb.w (op SKrep))
      (Vsch.fromSpecResidueField xv)
    simpa [g, xrep, locrep, wrep] using h
  have hxrep : Points.mk ⟨SKrep, hSKrep, xrep⟩ = v := by
    rw [← hrep]
    apply Points.sound
    exact ⟨SKrep, hSKrep, 𝟙 SKrep, locrep, by simp [xrep]⟩
  let hπST : (schemeStack π.U).toSchPseudofunctor.StrongTrans
      (ofAlgSpace V.V).toSchPseudofunctor := ofPresheafHom π.a
  let t : (schemeStack π.U).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor :=
    hπST.vcomp V.v
  let uobj : (schemeStack π.U).toSchPseudofunctor.obj ⟨op SKrep⟩ :=
    ULift.up (Discrete.mk wrep)
  let ξ : X.toSchPseudofunctor.obj ⟨op SKrep⟩ :=
    (V.v.app ⟨op SKrep⟩).toFunctor.obj (ULift.up (Discrete.mk xrep))
  have htξ : (t.app ⟨op SKrep⟩).toFunctor.obj uobj = ξ := by
    have hobj : (hπST.app ⟨op SKrep⟩).toFunctor.obj uobj =
        ULift.up (Discrete.mk xrep) := by
      show ULift.up (Discrete.mk (π.a.app (op SKrep) wrep)) =
        ULift.up (Discrete.mk xrep)
      congr 2
    show (V.v.app ⟨op SKrep⟩).toFunctor.obj
      ((hπST.app ⟨op SKrep⟩).toFunctor.obj uobj) = ξ
    rw [hobj]
  let spt : S.toSchPseudofunctor.obj ⟨op SKrep⟩ := (f.app ⟨op SKrep⟩).toFunctor.obj ξ
  let ts : (schemeStack SKrep).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor :=
    pointTrans S.toSchPseudofunctor SKrep spt
  obtain ⟨Ra, hRa⟩ := ((isRepresentableWith_iff a.map).1 a.isSurjective).2.2 SKrep ts
  obtain ⟨πRa, hqsurj⟩ := hRa
  let q : πRa.U ⟶ SKrep := yoneda.preimage (πRa.a ≫ Ra.toBase)
  have hq : Surjective q := hqsurj
  obtain ⟨x0, hx0⟩ := hq.surj (show ↥SKrep from IsLocalRing.closedPoint ↥κrep)
  let x2 := x0
  let κ : CommRingCat.{u} := πRa.U.residueField x2
  let SKκ : Scheme.{u} := Spec κ
  have hSKκ : IsSpecOfField SKκ :=
    ⟨κ, Field.toIsField κ, ⟨Iso.refl _⟩⟩
  let locκ : SKκ ⟶ SKrep := πRa.U.fromSpecResidueField x2 ≫ q
  let raκ : Ra.space.obj (op SKκ) :=
    πRa.a.app (op SKκ) (πRa.U.fromSpecResidueField x2)
  let caκ := Ra.objOf raκ
  let w0obj := caκ.fst
  have htoBaseκ : Ra.toBase.app (op SKκ) raκ = locκ := by
    have hh : (πRa.a ≫ Ra.toBase).app (op SKκ) (πRa.U.fromSpecResidueField x2) =
        locκ := by
      rw [show πRa.a ≫ Ra.toBase = yoneda.map q from (yoneda.map_preimage _).symm]
      rfl
    simpa [raκ] using hh
  have hsnd : caκ.snd =
      (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (op SKκ)).symm locκ := by
    rw [SpaceRep.objOf_snd]
    apply (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (op SKκ)).injective
    rw [objEquiv_schemePt, Equiv.apply_symm_apply]
    exact htoBaseκ
  have hts : (ts.app ⟨op SKκ⟩).toFunctor.obj caκ.snd =
      (S.toSchPseudofunctor.map locκ.op.toLoc).toFunctor.obj spt := by
    rw [hsnd]
    show (CategoryTheory.Pseudofunctor.yonedaPullbackObj.{u + 1} (F :=
      S.toSchPseudofunctor) (X := SKrep) spt |>.app ⟨op SKκ⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (op SKκ)).symm locκ) =
      (S.toSchPseudofunctor.map locκ.op.toLoc).toFunctor.obj spt
    rw [CategoryTheory.Pseudofunctor.yonedaPullbackObj_app,
      CategoryTheory.Pseudofunctor.yonedaPullbackApp_toFunctor_obj,
      Equiv.apply_symm_apply]
  let isoRa : (a.map.app ⟨op SKκ⟩).toFunctor.obj w0obj ≅
      (ts.app ⟨op SKκ⟩).toFunctor.obj caκ.snd := caκ.iso
  let ξκ : X.toSchPseudofunctor.obj ⟨op SKκ⟩ :=
    (X.toSchPseudofunctor.map locκ.op.toLoc).toFunctor.obj ξ
  let ηf := Cat.Hom.toNatIso (f.naturality locκ.op.toLoc)
  let isoCompNat : (f.app ⟨op SKκ⟩).toFunctor.obj ξκ ≅
      (S.toSchPseudofunctor.map locκ.op.toLoc).toFunctor.obj spt :=
    ⟨ηf.hom.app ξ, ηf.inv.app ξ,
      by
        show ηf.hom.app ξ ≫ ηf.inv.app ξ =
          𝟙 ((f.app ⟨op SKκ⟩).toFunctor.obj
            ((X.toSchPseudofunctor.map locκ.op.toLoc).toFunctor.obj ξ))
        have h := NatTrans.congr_app ηf.hom_inv_id ξ
        simp only [NatTrans.comp_app, NatTrans.id_app] at h
        exact h,
      by
        show ηf.inv.app ξ ≫ ηf.hom.app ξ =
          𝟙 ((S.toSchPseudofunctor.map locκ.op.toLoc).toFunctor.obj spt)
        have h := NatTrans.congr_app ηf.inv_hom_id ξ
        simp only [NatTrans.comp_app, NatTrans.id_app] at h
        exact h⟩
  let isoComp : (f.app ⟨op SKκ⟩).toFunctor.obj ξκ ≅
      (a.map.app ⟨op SKκ⟩).toFunctor.obj w0obj :=
    isoCompNat ≪≫ (eqToIso hts).symm ≪≫ isoRa.symm
  let powObj : (Fin 1 → (schemeStack a.U).toSchPseudofunctor.obj ⟨op SKκ⟩) :=
    fun _ => w0obj
  let isoPi : (((f ≫ relativeCechPowerDiagonal (Fin 1) S.toSchPseudofunctor).app
        ⟨op SKκ⟩).toFunctor.obj ξκ ≅
      ((relativeCechPowerHom (Fin 1) a.map).app ⟨op SKκ⟩).toFunctor.obj
        powObj) :=
    ⟨fun _ => isoComp.hom, fun _ => isoComp.inv,
      funext fun _ => isoComp.hom_inv_id, funext fun _ => isoComp.inv_hom_id⟩
  let cD0 : CategoricalPullback
      ((f ≫ relativeCechPowerDiagonal (Fin 1) S.toSchPseudofunctor).app
        ⟨op SKκ⟩).toFunctor
      ((relativeCechPowerHom (Fin 1) a.map).app ⟨op SKκ⟩).toFunctor :=
    ⟨ξκ, powObj, isoPi⟩
  let eqv := (relativeCechAlgebraicSpaceModels hS f hf a n0).1.2
  let d0obj : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} D0.obj).obj
      ⟨op SKκ⟩ :=
    (eqv.hom.app ⟨op SKκ⟩).toFunctor.obj cD0
  let diagObj : ((relativeCechDiagram.{u + 1, u, u, u + 1} f a.map).obj ⟨n0⟩).obj
      ⟨op SKκ⟩ := cD0
  let eiso : (eqv.inv.app ⟨op SKκ⟩).toFunctor.obj d0obj ≅ cD0 :=
    ((eqv.appEquivalence ⟨op SKκ⟩).unitIso.app diagObj).symm
  let g0iso : (g0.app ⟨op SKκ⟩).toFunctor.obj d0obj ≅ ξκ :=
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (f ≫ relativeCechPowerDiagonal (Fin 1) S.toSchPseudofunctor)
      (relativeCechPowerHom (Fin 1) a.map) |>.app ⟨op SKκ⟩).toFunctor.mapIso
      eiso
  have hg0rep : IsRepresentableWith (fun _ _ _ => True) g0 := by
    have hsm := relativeCechPowerHom_smooth a.map a.isSmooth (I := Fin 1)
    have hpow : IsRepresentableWith (fun _ _ _ => True)
        (relativeCechPowerHom (Fin 1) a.map) :=
      ⟨hsm.1, hsm.2.1, fun T t => (hsm.2.2 T t).imp fun R _ => trivial⟩
    have hfst := twoFiberProductFst_isRepresentableWith_gen
      (f ≫ relativeCechPowerDiagonal (Fin 1) S.toSchPseudofunctor)
      (relativeCechPowerHom (Fin 1) a.map) X.isGroupoid hpow.1 hpow
    exact IsRepresentableWith.comp_equivalence eqv.symm hfst
  obtain ⟨R, -⟩ := ((isRepresentableWith_iff g0).1 hg0rep).2.2 π.U t
  have htRep : IsRepresentableWith (HoldsViaSome @Etale) t := by
    have hπ : IsRepresentableWith (HoldsViaSome @Etale) hπST :=
      (isEtaleSpaceHom_iff (ObjectProperty.homMk π.a : AlgSpace.ofScheme.obj π.U ⟶ V.V)).mp (isEtaleSpaceHom_of_etaleAtlas (ObjectProperty.homMk π.a : AlgSpace.ofScheme.obj π.U ⟶ V.V) hπa)
    rw [isRepresentableWith_iff]
    refine ⟨(schemeStack π.U).isGroupoid, X.isGroupoid, fun T tT => ?_⟩
    obtain ⟨Rg, hRg⟩ := ((isRepresentableWith_iff V.v).1 V.isEtale).2.2 T tT
    obtain ⟨Q, hQ⟩ := compositionRepresentableEtale_baseChange hπST V.v hπ T tT Rg hRg
    exact ⟨Q, hQ⟩
  let PWv : (ofAlgSpace ⟨R.space, R.isAlgebraicSpace⟩).toSchPseudofunctor.StrongTrans
      (ofAlgSpace D0).toSchPseudofunctor :=
    R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g0 t)
  have hPWet : IsRepresentableWith (HoldsViaSome @Etale) PWv :=
    SpaceRep.firstProjection_isRepresentableWith R (ofAlgSpace D0).isGroupoid htRep
  let PW : AlgebraicSpaceEtaleObject (ofAlgSpace D0).toSchPseudofunctor :=
    ⟨⟨R.space, R.isAlgebraicSpace⟩, PWv, hPWet⟩
  let φ : PW.V ⟶ V.V := ObjectProperty.homMk (R.toBase ≫ π.a)
  let η := (Bicategory.whiskerRightIso
      (Pseudofunctor.ofPresheafMapComp R.toBase π.a) V.v) ≪≫
    (Bicategory.associator (ofPresheafHom R.toBase) (ofPresheafHom π.a) V.v) ≪≫
    (Bicategory.whiskerRightIso (R.bicategoricalEquivalenceToBase).symm t) ≪≫
    (Bicategory.associator R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g0 t) t) ≪≫
    (Bicategory.whiskerLeftIso R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g0 t).symm) ≪≫
    (Bicategory.associator R.bicategoricalEquivalence.hom
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g0 t) g0).symm
  let s0 : ((sectionPairFunctor g0 hX hD0).obj V).obj.obj (op PW) := ⟨φ, η⟩
  let ures : (schemeStack π.U).toSchPseudofunctor.obj ⟨op SKκ⟩ :=
    ULift.up (Discrete.mk (locκ ≫ wrep))
  have hπaκ : π.a.app (op SKκ) (locκ ≫ wrep) = V.V.obj.map locκ.op xrep := by
    have h := ConcreteCategory.congr_hom (π.a.naturality locκ.op) wrep
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply,
      CategoryTheory.yoneda_obj_map, TypeCat.ofHom_apply, Opposite.unop_op] at h
    rw [hwrep] at h
    exact h
  let ηv := Cat.Hom.toNatIso (V.v.naturality locκ.op.toLoc)
  let isoVnat : (V.v.app ⟨op SKκ⟩).toFunctor.obj
        (ULift.up (Discrete.mk (V.V.obj.map locκ.op xrep))) ≅ ξκ :=
    ⟨ηv.hom.app (ULift.up (Discrete.mk xrep)),
      ηv.inv.app (ULift.up (Discrete.mk xrep)),
      by
        have h := NatTrans.congr_app ηv.hom_inv_id (ULift.up (Discrete.mk xrep))
        simp only [NatTrans.comp_app, NatTrans.id_app] at h
        exact h,
      by
        show ηv.inv.app (ULift.up (Discrete.mk xrep)) ≫
            ηv.hom.app (ULift.up (Discrete.mk xrep)) =
          𝟙 ((X.toSchPseudofunctor.map locκ.op.toLoc).toFunctor.obj ξ)
        have h := NatTrans.congr_app ηv.inv_hom_id (ULift.up (Discrete.mk xrep))
        simp only [NatTrans.comp_app, NatTrans.id_app] at h
        exact h⟩
  let isoT : ξκ ≅ (t.app ⟨op SKκ⟩).toFunctor.obj ures :=
    isoVnat.symm ≪≫
      eqToIso (congrArg (fun y => (V.v.app ⟨op SKκ⟩).toFunctor.obj
        (ULift.up (Discrete.mk y))) hπaκ.symm)
  let cPW : CategoricalPullback (g0.app ⟨op SKκ⟩).toFunctor
      (t.app ⟨op SKκ⟩).toFunctor :=
    ⟨d0obj, ures, g0iso ≪≫ isoT⟩
  let pw : Points PW.V.obj :=
    Points.mk ⟨SKκ, hSKκ, R.pointOf cPW⟩
  refine ⟨PW, s0, pw, ?_⟩
  have hφapp : φ.hom.app (op SKκ) (R.pointOf cPW) =
      V.V.obj.map locκ.op xrep := by
    have hto : R.toBase.app (op SKκ) (R.pointOf cPW) = locκ ≫ wrep := by
      rw [SpaceRep.toBase_app]
      haveI := R.isEquivalence (op SKκ)
      let e : R.objOf (R.pointOf cPW) ≅ cPW :=
        (R.equiv (op SKκ)).asEquivalence.counitIso.app cPW
      have hsndEq : (R.objOf (R.pointOf cPW)).snd = cPW.snd := by
        apply (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (op SKκ)).injective
        exact Discrete.eq_of_hom e.hom.snd
      rw [hsndEq]
      exact rfl
    show π.a.app (op SKκ) (R.toBase.app (op SKκ) (R.pointOf cPW)) =
      V.V.obj.map locκ.op xrep
    rw [hto, hπaκ]
  calc Points.map s0.1.hom pw
      = Points.mk ⟨SKκ, hSKκ, φ.hom.app (op SKκ) (R.pointOf cPW)⟩ :=
        Points.map_mk _ _
    _ = Points.mk ⟨SKκ, hSKκ, V.V.obj.map locκ.op xrep⟩ := by rw [hφapp]
    _ = v := by
        rw [← hxrep]
        apply Points.sound
        exact ⟨SKκ, hSKκ, 𝟙 SKκ, locκ, by simp⟩

end HodgeAtoms.Stack
