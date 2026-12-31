module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import Mathlib.CategoryTheory.Skeletal

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
public import Mathlib.CategoryTheory.Localization.LocallySmall
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api.dmStackDualPicard_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_assignment
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_site_abelian
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_site_iterated_weak_sheafify
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_site_iterated_locally_bijective
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_term_quasi_isomorphism_invariance_slice_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_slices
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_examples_public.trivialQuotientObject_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_local_classes_small.affine_torsor_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_fibrewise_helpers
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH.Basic
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Restrict

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

universe wD

/-- A derived isomorphism of complexes of abelian sheaves induces a fibrewise
equivalence of their derived Picard diagrams. -/
private theorem dualPicardSmall_diagramEquivOfDerivedIso {C0 : Type*} [Category* C0]
    {J0 : GrothendieckTopology C0}
    [hA : Abelian (Sheaf J0 AddCommGrpCat.{1})] [HasDerivedCategory.{wD} (Sheaf J0 AddCommGrpCat.{1})]
    [∀ U : C0, HasWeakSheafify (J0.over U) (Type 1)]
    [∀ U : C0, (J0.over U).WEqualsLocallyBijective (Type 1)]
    {K1 K2 : @CochainComplex (Sheaf J0 AddCommGrpCat.{1}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive) ℤ _ _}
    (i : (DerivedCategory.Q (C := Sheaf J0 AddCommGrpCat.{1})).obj K1 ≅
      (DerivedCategory.Q (C := Sheaf J0 AddCommGrpCat.{1})).obj K2) :
    ∃ G : Pseudofunctor.StrongTrans ((derivedPicardDiagram J0) K1).diagram
        ((derivedPicardDiagram J0) K2).diagram,
      ∀ z : C0, (G.app ⟨op z⟩).toFunctor.IsEquivalence := by
  classical
  obtain ⟨Fassign, chainA, hAssign⟩ := HodgeAtoms.Stack.derivedPicard_assignment J0
  have hφeq : PicardStackDiagram.IsEquivalence (Fassign i.hom) :=
    hAssign.2.2.2.2.2.1 i.hom inferInstance
  obtain ⟨gback, hg1, hg2, hEq⟩ := HodgeAtoms.Stack.diagramEquivalence_fibrewise hφeq
  exact ⟨(Fassign i.hom).toStrongTrans, fun z => (hEq ⟨op z⟩).1⟩

set_option cleanup.letToHave false in
/-- The derived Picard diagram of a complex is the Picard stack of the complex. -/
private theorem dualPicardSmall_diagram_eq {C0 : Type*} [Category* C0]
    {J0 : GrothendieckTopology C0}
    [HasSheafify J0 AddCommGrpCat.{1}]
    [∀ U : C0, HasWeakSheafify (J0.over U) (Type 1)]
    [∀ U : C0, (J0.over U).WEqualsLocallyBijective (Type 1)]
    (K0 : @CochainComplex (Sheaf J0 AddCommGrpCat.{1}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J0 AddCommGrpCat.{1})).toPreadditive) ℤ _ _) :
    ((derivedPicardDiagram J0) K0).diagram = picardStackOfComplex J0 K0 := by
  have h1 := congrArg Sigma.fst (derivedPicardDiagram_agreement J0 K0)
  dsimp only at h1
  rw [h1, HodgeAtoms.Stack.transportedGoodTruncationArrow_obj]
  rfl

/-- Pushforward of quotient objects along an isomorphism of arrows is an
equivalence on every fibre. -/
private theorem dualPicardSmall_slicePushforward_isEquivalence_of_isos {C0 : Type*} [Category* C0]
    {J0 : GrothendieckTopology C0} {A B A' B' : Sheaf J0 AddCommGrpCat.{1}}
    [∀ U : C0, HasWeakSheafify (J0.over U) (Type 1)]
    [∀ U : C0, (J0.over U).WEqualsLocallyBijective (Type 1)]
    {d : A ⟶ B} {d' : A' ⟶ B'} (e0 : A ≅ A') (e1 : B ≅ B')
    (comm : d ≫ e1.hom = e0.hom ≫ d') (U : C0)
    (commR : ((J0.overPullback AddCommGrpCat.{1} U).map d) ≫
        ((J0.overPullback AddCommGrpCat.{1} U).map e1.hom) =
      ((J0.overPullback AddCommGrpCat.{1} U).map e0.hom) ≫
        ((J0.overPullback AddCommGrpCat.{1} U).map d')) :
    (QuotientObject.pushforward (J := J0.over U)
      ((J0.overPullback AddCommGrpCat.{1} U).map e0.hom)
      ((J0.overPullback AddCommGrpCat.{1} U).map e1.hom)
      commR).IsEquivalence := by
  have hcomm' : d' ≫ e1.inv = e0.inv ≫ d := by
    apply (cancel_mono e1.hom).1
    calc (d' ≫ e1.inv) ≫ e1.hom = d' := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      _ = e0.inv ≫ (e0.hom ≫ d') := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = e0.inv ≫ (d ≫ e1.hom) := by rw [comm]
      _ = (e0.inv ≫ d) ≫ e1.hom := (Category.assoc ..).symm
  have commRinv : ((J0.overPullback AddCommGrpCat.{1} U).map d') ≫
        ((J0.overPullback AddCommGrpCat.{1} U).map e1.inv) =
      ((J0.overPullback AddCommGrpCat.{1} U).map e0.inv) ≫
        ((J0.overPullback AddCommGrpCat.{1} U).map d) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hcomm']
  obtain ⟨ι, c, -⟩ := QuotientObject.pushforward_coherence (J := J0.over U)
  have hcomp0 : ((J0.overPullback AddCommGrpCat.{1} U).map e0.hom) ≫
        ((J0.overPullback AddCommGrpCat.{1} U).map e0.inv) =
      𝟙 (((J0.overPullback AddCommGrpCat.{1} U).obj A)) := by
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have hcomp1 : ((J0.overPullback AddCommGrpCat.{1} U).map e1.hom) ≫
        ((J0.overPullback AddCommGrpCat.{1} U).map e1.inv) =
      𝟙 (((J0.overPullback AddCommGrpCat.{1} U).obj B)) := by
    rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  have hcomp0' : ((J0.overPullback AddCommGrpCat.{1} U).map e0.inv) ≫
        ((J0.overPullback AddCommGrpCat.{1} U).map e0.hom) =
      𝟙 (((J0.overPullback AddCommGrpCat.{1} U).obj A')) := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have hcomp1' : ((J0.overPullback AddCommGrpCat.{1} U).map e1.inv) ≫
        ((J0.overPullback AddCommGrpCat.{1} U).map e1.hom) =
      𝟙 (((J0.overPullback AddCommGrpCat.{1} U).obj B')) := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  refine Functor.IsEquivalence.mk' (QuotientObject.pushforward (J := J0.over U)
      ((J0.overPullback AddCommGrpCat.{1} U).map e0.inv)
      ((J0.overPullback AddCommGrpCat.{1} U).map e1.inv)
      commRinv) ?_ ?_
  · exact (ι _).symm.trans ((eqToIso (QuotientObject.pushforward_congr hcomp0 hcomp1 _ _)).symm.trans
      (c _ _ commR _ _ commRinv))
  · exact (c _ _ commRinv _ _ commR).symm.trans
      ((eqToIso (QuotientObject.pushforward_congr hcomp0' hcomp1' _ _)).trans (ι _))

/-- The good truncation arrow of a complex concentrated in degrees `0` and `1`
is the degree-zero-to-one differential. -/
private theorem dualPicardSmall_goodTruncationArrow_iso_of_isZero {A : Type*} [Category* A]
    [Abelian A] (K : CochainComplex A ℤ) (h1 : Limits.IsZero (K.X (-1)))
    (h2 : Limits.IsZero (K.X 2)) :
    Nonempty ((goodTruncationArrow A).obj K ≅ Arrow.mk (K.d 0 1)) := by
  have hd1 : K.d (-1) 0 = 0 := h1.eq_zero_of_src _
  have hd2 : K.d 1 2 = 0 := h2.eq_zero_of_tgt _
  haveI : IsIso (Limits.cokernel.π (K.d (-1) 0)) := by rw [hd1]; infer_instance
  have hlift : Limits.kernel.lift (K.d 1 2) (𝟙 (K.X 1)) (by rw [hd2]; simp) ≫
      Limits.kernel.ι (K.d 1 2) = 𝟙 _ := Limits.kernel.lift_ι _ _ _
  refine ⟨Arrow.isoMk (asIso (Limits.cokernel.π (K.d (-1) 0))).symm
    ⟨Limits.kernel.ι (K.d 1 2), Limits.kernel.lift (K.d 1 2) (𝟙 _) (by rw [hd2]; simp), ?_,
      hlift⟩ ?_⟩
  · apply (cancel_mono (Limits.kernel.ι (K.d 1 2))).1
    calc (Limits.kernel.ι (K.d 1 2) ≫
          Limits.kernel.lift (K.d 1 2) (𝟙 (K.X 1)) (by rw [hd2]; simp)) ≫
          Limits.kernel.ι (K.d 1 2)
        = Limits.kernel.ι (K.d 1 2) ≫
          (Limits.kernel.lift (K.d 1 2) (𝟙 (K.X 1)) (by rw [hd2]; simp) ≫
            Limits.kernel.ι (K.d 1 2)) := Category.assoc ..
      _ = Limits.kernel.ι (K.d 1 2) := by rw [hlift, Category.comp_id]
      _ = 𝟙 _ ≫ Limits.kernel.ι (K.d 1 2) := (Category.id_comp _).symm
  · apply (cancel_epi (Limits.cokernel.π (K.d (-1) 0))).1
    simp [goodTruncationArrow]

/-- Smallness of the skeleton transfers along an equivalence of categories. -/
private theorem dualPicardSmall_small_skeleton_of_equivalence {C D : Type*} [Category* C]
    [Category* D] (e : C ≌ D) (h : Small.{0} (Skeleton C)) : Small.{0} (Skeleton D) := by
  haveI := h
  refine small_of_injective (f := fun s : Skeleton D =>
    toSkeleton (e.inverse.obj ((fromSkeleton D).obj s))) ?_
  intro s1 s2 hs
  obtain ⟨u⟩ := toSkeleton_eq_toSkeleton_iff.mp hs
  have u2 : (fromSkeleton D).obj s1 ≅ (fromSkeleton D).obj s2 :=
    (e.counitIso.app _).symm.trans ((e.functor.mapIso u).trans (e.counitIso.app _))
  rw [← toSkeleton_fromSkeleton_obj s1, ← toSkeleton_fromSkeleton_obj s2]
  exact toSkeleton_eq_toSkeleton_iff.mpr ⟨u2⟩

/-- Sections over the terminal slice object of a realization of a
quasi-coherent sheaf on the underlying scheme form a small type. -/
private theorem dualPicardSmall_small_sections_realization
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (Y : AsSmall.{1} F.CoGrothendieck)
    (GB : FlatSliceVectorModuleRealization F site Y)
    (M : QuasicoherentSheaf (AsSmall.down.obj Y).base.left)
    (X : SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y))
    (eM : X ≅ GB.functor.obj M) :
    Small.{0} (X.val.obj (op (Over.mk (𝟙 Y)))) := by
  let hcomp := (GB.comparison.hom.app M).app (op (Over.mk (𝟙 Y)))
  haveI : IsIso hcomp := by
    show IsIso ((GB.comparison.hom.app M).app (op (Over.mk (𝟙 Y))))
    infer_instance
  have hSmallGB : Small.{0} (((GB.functor.obj M).val).obj (op (Over.mk (𝟙 Y)))) := by
    let e1 := Equiv.ofBijective ⇑(ConcreteCategory.hom hcomp)
      (ConcreteCategory.bijective_of_isIso _)
    have hγ : Small.{0} ↥((((SheafOfModules.isQuasicoherent
        ((AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F).obj Y).left.ringCatSheaf).ι ⋙
      ((AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F).obj Y).left.bigPresheafFunctor ⋙
      PresheafOfModules.toPresheaf
        (((AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F).obj Y).left.bigRingCatSheaf.obj) ⋙
      (Functor.whiskeringLeft _ _ _).obj
        (Over.post (AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F) ⋙
          ((AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F).obj Y).iteratedSliceForward).op ⋙
      (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor).obj
        M).obj (op (Over.mk (𝟙 Y)))) := by
      show Small.{0} (ULift ↥((((SheafOfModules.isQuasicoherent
          ((AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F).obj Y).left.ringCatSheaf).ι ⋙
        ((AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F).obj Y).left.bigPresheafFunctor ⋙
        PresheafOfModules.toPresheaf
          (((AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F).obj Y).left.bigRingCatSheaf.obj) ⋙
        (Functor.whiskeringLeft _ _ _).obj
          (Over.post (AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F) ⋙
            ((AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F).obj Y).iteratedSliceForward).op).obj
          M).obj (op (Over.mk (𝟙 Y)))))
      infer_instance
    exact @small_of_surjective.{0, 1, 1} _ _ hγ _ e1.symm.surjective
  haveI : IsIso (eM.hom.val.app (op (Over.mk (𝟙 Y)))) :=
    ⟨eM.inv.val.app (op (Over.mk (𝟙 Y))), by
      calc eM.hom.val.app (op (Over.mk (𝟙 Y))) ≫ eM.inv.val.app (op (Over.mk (𝟙 Y)))
          = ((eM.hom ≫ eM.inv).val).app (op (Over.mk (𝟙 Y))) := rfl
        _ = 𝟙 _ := by rw [Iso.hom_inv_id eM]; rfl, by
      calc eM.inv.val.app (op (Over.mk (𝟙 Y))) ≫ eM.hom.val.app (op (Over.mk (𝟙 Y)))
          = ((eM.inv ≫ eM.hom).val).app (op (Over.mk (𝟙 Y))) := rfl
        _ = 𝟙 _ := by rw [Iso.inv_hom_id eM]; rfl⟩
  have eFin : (X.val).obj (op (Over.mk (𝟙 Y))) ≃
      ((GB.functor.obj M).val).obj (op (Over.mk (𝟙 Y))) :=
    Equiv.ofBijective ⇑(ConcreteCategory.hom (eM.hom.val.app (op (Over.mk (𝟙 Y)))))
      (ConcreteCategory.bijective_of_isIso _)
  haveI := hSmallGB
  exact small_of_surjective (f := eFin.symm) eFin.symm.surjective

/-- If every quotient object over `U` has a torsor section over the terminal
object of the slice, and the degree-one sections over `U` form a small type,
then the isomorphism classes of quotient objects over `U` form a small type. -/
private theorem dualPicardSmall_small_skeleton_sliceQuotient {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {A B : Sheaf J AddCommGrpCat.{1}} {d : A ⟶ B} {U : C}
    (hB : Small.{0} ((B.over U).obj.obj (op (Over.mk (𝟙 U)))))
    (hsec : ∀ x : sliceQuotientObjects J A B d U,
      Nonempty (x.torsor.sheaf.obj.obj (op (Over.mk (𝟙 U))))) :
    Small.{0} (Skeleton (sliceQuotientObjects J A B d U)) := by
  haveI := hB
  refine small_of_surjective (f := fun b : (B.over U).obj.obj (op (Over.mk (𝟙 U))) =>
    toSkeleton (Classical.choose (trivialQuotientObject_exists J A B d U b))) ?_
  intro s
  set x := (fromSkeleton (sliceQuotientObjects J A B d U)).obj s with hxdef
  obtain ⟨p⟩ := hsec x
  obtain ⟨e⟩ := x.torsor.nonempty_trivial_iso_of_isTerminal_of_section
    (Over.mkIdTerminal) p
  set b : (B.over U).obj.obj (op (Over.mk (𝟙 U))) :=
    x.toB (Over.mk (𝟙 U)) (e.hom.hom.hom.app (op (Over.mk (𝟙 U)))
      (abelianSheafToGrpSheafObjEquiv (A.over U) (op (Over.mk (𝟙 U)))
        (Multiplicative.ofAdd 0))) with hbdef
  refine ⟨b, ?_⟩
  set xb := Classical.choose (trivialQuotientObject_exists J A B d U b) with hxbdef
  obtain ⟨eb, hb⟩ := Classical.choose_spec (trivialQuotientObject_exists J A B d U b)
  have hTrivX : ∀ (W : Over U) (c : (A.over U).obj.obj (op W)),
      x.toB W (e.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd c))) =
        ((J.overPullback AddCommGrpCat.{1} U).map d).hom.app (op W) c +
          (B.over U).obj.map (Over.homMk W.hom (by simp)).op b := by
    intro W c
    have heq : e.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd c)) =
        abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd c) •
          e.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0)) := by
      have h := e.hom.map_smul (op W)
        (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd c))
        (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))
      calc e.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd c))
          = e.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd c) •
              abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0)) :=
          congrArg _ (by simp : abelianSheafToGrpSheafObjEquiv (A.over U) (op W)
              (Multiplicative.ofAdd c) =
            abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd c) •
              abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0))
        _ = abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd c) •
            e.hom.hom.hom.app (op W)
              (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0)) := h
    rw [heq, x.equivariant]
    congr 1
    have hnat := x.toB_natural (Over.homMk W.hom (by simp))
      (e.hom.hom.hom.app (op (Over.mk (𝟙 U)))
        (abelianSheafToGrpSheafObjEquiv (A.over U) (op (Over.mk (𝟙 U)))
          (Multiplicative.ofAdd 0)))
    rw [← hbdef] at hnat
    rw [hnat]
    congr 1
    rw [← e.hom.hom.hom.naturality_apply
      (Over.homMk W.hom (by simp) : W ⟶ Over.mk (𝟙 U)).op
      (abelianSheafToGrpSheafObjEquiv (A.over U) (op (Over.mk (𝟙 U))) (Multiplicative.ofAdd 0))]
    exact congrArg _ (by
      have h := abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (A.over U)
        (Over.homMk W.hom (by simp) : W ⟶ Over.mk (𝟙 U)).op (Multiplicative.ofAdd 0)
      simp only [toAdd_ofAdd, map_zero] at h
      exact h.symm :
      abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd 0) =
        (Sheaf.Torsor.trivial ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U))).sheaf.obj.map
          (Over.homMk W.hom (by simp) : W ⟶ Over.mk (𝟙 U)).op
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op (Over.mk (𝟙 U)))
            (Multiplicative.ofAdd 0)))
  have hcompat : ∀ (W : Over U) (p : xb.torsor.sheaf.obj.obj (op W)),
      x.toB W ((eb.symm.trans e).hom.hom.hom.app (op W) p) = xb.toB W p := by
    intro W p
    obtain ⟨a, ha⟩ : ∃ a : (A.over U).obj.obj (op W),
        abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a) =
          eb.inv.hom.hom.app (op W) p := by
      obtain ⟨m, hm⟩ := (abelianSheafToGrpSheafObjEquiv (A.over U) (op W)).surjective
        (eb.inv.hom.hom.app (op W) p)
      exact ⟨m.toAdd, by simpa using hm⟩
    have hp : p = eb.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a)) := by
      rw [ha]
      exact (Iso.torsor_hom_inv_id_apply eb.symm p).symm
    rw [hp]
    have happ : (eb.symm.trans e).hom.hom.hom.app (op W)
          (eb.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a))) =
        e.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op W) (Multiplicative.ofAdd a)) :=
      congrArg (e.hom.hom.hom.app (op W)) (Iso.torsor_hom_inv_id_apply eb _)
    rw [happ, hTrivX, hb]
  have hiso : xb ≅ x :=
    { hom := { toIso := eb.symm.trans e, compatible := hcompat }
      inv := Groupoid.inv { toIso := eb.symm.trans e, compatible := hcompat }
      hom_inv_id := Groupoid.comp_inv _
      inv_hom_id := Groupoid.inv_comp _ }
  exact (toSkeleton_eq_toSkeleton_iff.mpr ⟨hiso⟩).trans (toSkeleton_fromSkeleton_obj s)

/-- Pushforward along isomorphisms to the good truncation arrow of a complex
is an equivalence on slice quotient categories. -/
private noncomputable def dualPicardSmall_sliceQuotient_equivalence_to_goodTruncation
    {C0 : Type*} [Category* C0] {J0 : GrothendieckTopology C0}
    [HasSheafify J0 AddCommGrpCat.{1}]
    [∀ U : C0, HasWeakSheafify (J0.over U) (Type 1)]
    [∀ U : C0, (J0.over U).WEqualsLocallyBijective (Type 1)]
    {K0 : CochainComplex (Sheaf J0 AddCommGrpCat.{1}) ℤ}
    {A' B' : Sheaf J0 AddCommGrpCat.{1}} {d' : A' ⟶ B'}
    (e0 : A' ≅ ((goodTruncationArrow _).obj K0).left)
    (e1 : B' ≅ ((goodTruncationArrow _).obj K0).right)
    (comm : d' ≫ e1.hom = e0.hom ≫ ((goodTruncationArrow _).obj K0).hom) (U : C0) :
    sliceQuotientObjects J0 A' B' d' U ≌
      sliceQuotientObjects J0 ((goodTruncationArrow _).obj K0).left
        ((goodTruncationArrow _).obj K0).right ((goodTruncationArrow _).obj K0).hom U := by
  have hcommR : ((J0.overPullback AddCommGrpCat.{1} U).map d') ≫
        ((J0.overPullback AddCommGrpCat.{1} U).map e1.hom) =
      ((J0.overPullback AddCommGrpCat.{1} U).map e0.hom) ≫
        ((J0.overPullback AddCommGrpCat.{1} U).map ((goodTruncationArrow _).obj K0).hom) := by
    simp only [← Functor.map_comp]
    exact congrArg _ comm
  haveI := dualPicardSmall_slicePushforward_isEquivalence_of_isos (J0 := J0) e0 e1 comm U hcommR
  exact Functor.asEquivalence (QuotientObject.pushforward (J := J0.over U)
    ((J0.overPullback AddCommGrpCat.{1} U).map e0.hom)
    ((J0.overPullback AddCommGrpCat.{1} U).map e1.hom) hcommR)

/-- Casting a fibrewise equivalence of Picard diagrams along equalities of
diagrams gives a fibrewise equivalence. -/
private theorem dualPicardSmall_exists_castStrongTrans_fibrewise {B : Type*} [Category* B]
    {P P' Q Q' : Pseudofunctor (LocallyDiscrete B) Cat} (hP : P = P') (hQ : Q = Q')
    (G : Pseudofunctor.StrongTrans P Q)
    (hG : ∀ X, ((G.app X).toFunctor).IsEquivalence) :
    ∃ G' : Pseudofunctor.StrongTrans P' Q', ∀ X, ((G'.app X).toFunctor).IsEquivalence := by
  subst hP
  subst hQ
  exact ⟨G, hG⟩

/-- The slice restriction of the derived dual, transported to complexes of
abelian sheaves on the slice, is isomorphic in the derived category to the
transport of the two-term complex `C`, when the slice restriction of the dual
is isomorphic to `C` and `K` is a complex representing the dual. -/
private theorem dualPicardSmall_sliceDerivedIso
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (Y : AsSmall.{1} F.CoGrothendieck)
    (C : CochainComplex
      (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y)) ℤ)
    (K : CochainComplex (Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1}) ℤ)
    (hK : Nonempty ((DerivedCategory.Q
        (C := Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1})).obj K ≅
      (SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))).mapDerivedCategory.obj
        ((DmStackDualComplex F hF hStk site hDM v
          (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E))))
    (hiso : letI := derivedSheafLocallySmall ((ringCatSheaf (FlatRing(site))).over Y)
    letI : HasDerivedCategory.{1}
        (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y)) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
    letI : PreservesFiniteLimits
        (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y) :=
      (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) Y).1.1
    letI : PreservesFiniteColimits
        (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y) :=
      (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) Y).1.2
    letI : (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y).Additive :=
      { map_add := by intros; rfl }
    Nonempty ((SheafOfModules.overFunctor
        (ringCatSheaf (FlatRing(site))) Y).mapDerivedCategory.obj
        ((DmStackDualComplex F hF hStk site hDM v
          (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E)) ≅
      (DerivedCategory.Q
        (C := SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y))).obj C)) :
    let G := (FlatTopology(F, site)).overPullback AddCommGrpCat.{1} Y
    let resK := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
    let forgetC := ((SheafOfModules.toSheaf
      ((ringCatSheaf (FlatRing(site))).over Y)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj C
    letI : HasDerivedCategory.{2}
        (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1}) :=
      HasDerivedCategory.standard _
    Nonempty ((DerivedCategory.Q
        (C := Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1})).obj
        (cast (by congr 1 <;> exact Subsingleton.elim _ _) resK :
          @CochainComplex (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1}) _
            (@Preadditive.preadditiveHasZeroMorphisms _ _
              (inferInstance : Abelian
                (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1})).toPreadditive)
            ℤ _ _) ≅
      (DerivedCategory.Q
        (C := Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1})).obj
        (cast (by congr 1 <;> exact Subsingleton.elim _ _) forgetC :
          @CochainComplex (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1}) _
            (@Preadditive.preadditiveHasZeroMorphisms _ _
              (inferInstance : Abelian
                (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1})).toPreadditive)
            ℤ _ _)) := by
  obtain ⟨hiso⟩ := hiso
  obtain ⟨hKQ⟩ := hK
  classical
  letI := derivedSheafLocallySmall ((ringCatSheaf (FlatRing(site))).over Y)
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y)) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI : PreservesFiniteLimits
      (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y) :=
    (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) Y).1.1
  letI : PreservesFiniteColimits
      (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y) :=
    (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) Y).1.2
  letI : (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y).Additive :=
    { map_add := by intros; rfl }
  set dual := ((DmStackDualComplex F hF hStk site hDM v
    (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E)) with hdualdef
  set forgetFlat := SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site))) with hfFdef
  set G := (FlatTopology(F, site)).overPullback AddCommGrpCat.{1} Y with hGdef
  set resK := ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) with hresKdef
  set forgetSlice := SheafOfModules.toSheaf ((ringCatSheaf (FlatRing(site))).over Y) with hfSdef
  set forgetC := ((forgetSlice.mapHomologicalComplex (ComplexShape.up ℤ)).obj C) with hfCdef
  set resK' : @CochainComplex (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf ((FlatTopology(F, site)).over Y)
          AddCommGrpCat.{1})).toPreadditive) ℤ _ _ :=
    cast (by congr 1 <;> exact Subsingleton.elim _ _) resK with hresK'
  set forgetC' : @CochainComplex (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf ((FlatTopology(F, site)).over Y)
          AddCommGrpCat.{1})).toPreadditive) ℤ _ _ :=
    cast (by congr 1 <;> exact Subsingleton.elim _ _) forgetC with hfC'
  letI : HasDerivedCategory.{2} (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1}) :=
    HasDerivedCategory.standard _
  have hτ : (forgetFlat ⋙ G) ≅
      (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y ⋙ forgetSlice) :=
    NatIso.ofComponents (fun M => Iso.refl _) (fun f => rfl)
  haveI hτapp : ∀ X, IsIso (hτ.hom.mapDerivedCategory.app X) := by
    let eHC : ((forgetFlat ⋙ G).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q) ≅
        ((SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y ⋙
          forgetSlice).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) :=
      { hom := Functor.whiskerRight (NatTrans.mapHomologicalComplex hτ.hom _) DerivedCategory.Q
        inv := Functor.whiskerRight (NatTrans.mapHomologicalComplex hτ.inv _) DerivedCategory.Q
        hom_inv_id := by
          simp only [← Functor.whiskerRight_comp, ← NatTrans.mapHomologicalComplex_comp,
            Iso.hom_inv_id, NatTrans.mapHomologicalComplex_id, Functor.whiskerRight_id']
        inv_hom_id := by
          simp only [← Functor.whiskerRight_comp, ← NatTrans.mapHomologicalComplex_comp,
            Iso.inv_hom_id, NatTrans.mapHomologicalComplex_id, Functor.whiskerRight_id'] }
    let hτiso : (forgetFlat ⋙ G).mapDerivedCategory ≅
        (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y ⋙
          forgetSlice).mapDerivedCategory :=
      Localization.liftNatIso DerivedCategory.Q
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _ _ _ _ eHC
    intro X
    exact CategoryTheory.NatIso.isIso_app_of_isIso hτiso.hom X
  refine ⟨?_⟩
  calc (DerivedCategory.Q (C := Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1})).obj
        resK'
      ≅ (DerivedCategory.Q (C := Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1})).obj
        resK := by rw [hresK']; exact Iso.refl _
    _ ≅ G.mapDerivedCategory.obj
        ((DerivedCategory.Q (C := Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1})).obj K) :=
      ((Functor.mapDerivedCategoryFactors G).app K).symm
    _ ≅ G.mapDerivedCategory.obj (forgetFlat.mapDerivedCategory.obj dual) :=
      G.mapDerivedCategory.mapIso hKQ
    _ ≅ (forgetFlat ⋙ G).mapDerivedCategory.obj dual :=
      (Functor.mapDerivedCategoryCompIso forgetFlat G).app dual
    _ ≅ (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y ⋙
        forgetSlice).mapDerivedCategory.obj dual :=
      asIso (hτ.hom.mapDerivedCategory.app dual)
    _ ≅ forgetSlice.mapDerivedCategory.obj
        ((SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y).mapDerivedCategory.obj
          dual) :=
      ((Functor.mapDerivedCategoryCompIso _ _).app dual).symm
    _ ≅ forgetSlice.mapDerivedCategory.obj
        ((DerivedCategory.Q
          (C := SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y))).obj C) :=
      forgetSlice.mapDerivedCategory.mapIso hiso
    _ ≅ (DerivedCategory.Q (C := Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1})).obj
        forgetC :=
      (Functor.mapDerivedCategoryFactors forgetSlice).app C
    _ ≅ (DerivedCategory.Q (C := Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1})).obj
        forgetC' := by
      rw [hfC']; exact Iso.refl _

/-- Pushforward along isomorphisms from the good truncation arrow of a complex
is an equivalence from its Picard fibre to a slice quotient category. -/
private noncomputable def dualPicardSmall_picard_equivalence_of_isos {C0 : Type*}
    [Category* C0] {J0 : GrothendieckTopology C0}
    [HasSheafify J0 AddCommGrpCat.{1}]
    [∀ U : C0, HasWeakSheafify (J0.over U) (Type 1)]
    [∀ U : C0, (J0.over U).WEqualsLocallyBijective (Type 1)]
    {K0 : CochainComplex (Sheaf J0 AddCommGrpCat.{1}) ℤ}
    {A' B' : Sheaf J0 AddCommGrpCat.{1}} {d' : A' ⟶ B'}
    (e0 : ((goodTruncationArrow _).obj K0).left ≅ A')
    (e1 : ((goodTruncationArrow _).obj K0).right ≅ B')
    (comm : ((goodTruncationArrow _).obj K0).hom ≫ e1.hom = e0.hom ≫ d') (U : C0) :
    (picardStackOfComplex J0 K0).obj ⟨op U⟩ ≌ sliceQuotientObjects J0 A' B' d' U := by
  have comm' : d' ≫ e1.inv = e0.inv ≫ ((goodTruncationArrow _).obj K0).hom := by
    apply (cancel_epi e0.hom).1
    calc e0.hom ≫ (d' ≫ e1.inv)
        = (e0.hom ≫ d') ≫ e1.inv := (Category.assoc ..).symm
      _ = (((goodTruncationArrow _).obj K0).hom ≫ e1.hom) ≫ e1.inv := by
          rw [← comm]
      _ = ((goodTruncationArrow _).obj K0).hom := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = e0.hom ≫ (e0.inv ≫ ((goodTruncationArrow _).obj K0).hom) := by
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  exact (dualPicardSmall_sliceQuotient_equivalence_to_goodTruncation e0.symm e1.symm comm' U).symm

/-- A derived isomorphism of complexes yields a fibrewise equivalence of
their Picard stacks. -/
private theorem dualPicardSmall_exists_picardEquivalence {C0 : Type*} [Category* C0]
    {J0 : GrothendieckTopology C0}
    [HasSheafify J0 AddCommGrpCat.{1}]
    [∀ U : C0, HasWeakSheafify (J0.over U) (Type 1)]
    [∀ U : C0, (J0.over U).WEqualsLocallyBijective (Type 1)]
    [HasDerivedCategory.{wD} (Sheaf J0 AddCommGrpCat.{1})]
    {K1 K2 : @CochainComplex (Sheaf J0 AddCommGrpCat.{1}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J0 AddCommGrpCat.{1})).toPreadditive) ℤ _ _}
    (i : (DerivedCategory.Q (C := Sheaf J0 AddCommGrpCat.{1})).obj K1 ≅
      (DerivedCategory.Q (C := Sheaf J0 AddCommGrpCat.{1})).obj K2) :
    ∃ Gp : Pseudofunctor.StrongTrans (picardStackOfComplex J0 K1)
        (picardStackOfComplex J0 K2),
      ∀ z : C0, ((Gp.app ⟨op z⟩).toFunctor).IsEquivalence := by
  obtain ⟨G1, hG1⟩ := dualPicardSmall_diagramEquivOfDerivedIso i
  have hdiag1 := dualPicardSmall_diagram_eq K1
  have hdiag2 := dualPicardSmall_diagram_eq K2
  obtain ⟨Gp, hGp⟩ := dualPicardSmall_exists_castStrongTrans_fibrewise hdiag1 hdiag2 G1
    (fun X => hG1 X.as.unop)
  exact ⟨Gp, fun z => hGp ⟨op z⟩⟩

/-- First assembly part: the Picard equivalence and the two slice
equivalences, with smallness of the degree-one sections. -/
private theorem dualPicardSmall_tail_first
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (Y : AsSmall.{1} F.CoGrothendieck)
    (haff : IsAffine (AsSmall.down.obj Y).base.left)
    (C : CochainComplex
      (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y)) ℤ)
    (hCz : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → IsZero (C.X n))
    (hCreal : ∀ n : ℤ, n = 0 ∨ n = 1 →
      ∃ M : QuasicoherentSheaf (AsSmall.down.obj Y).base.left,
        Nonempty (C.X n ≅
          ((flatSlice_vectorModuleRealizationBundle F site Y).functor).obj M))
    (K : CochainComplex (Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1}) ℤ)
    (hiS1 : let G := (FlatTopology(F, site)).overPullback AddCommGrpCat.{1} Y
    let resK := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
    let forgetC := ((SheafOfModules.toSheaf
      ((ringCatSheaf (FlatRing(site))).over Y)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj C
    letI : HasDerivedCategory.{2}
        (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1}) :=
      HasDerivedCategory.standard _
    (DerivedCategory.Q
        (C := Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1})).obj
        (cast (by congr 1 <;> exact Subsingleton.elim _ _) resK :
          @CochainComplex (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1}) _
            (@Preadditive.preadditiveHasZeroMorphisms _ _
              (inferInstance : Abelian
                (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1})).toPreadditive)
            ℤ _ _) ≅
      (DerivedCategory.Q
        (C := Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1})).obj
        (cast (by congr 1 <;> exact Subsingleton.elim _ _) forgetC :
          @CochainComplex (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1}) _
            (@Preadditive.preadditiveHasZeroMorphisms _ _
              (inferInstance : Abelian
                (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1})).toPreadditive)
            ℤ _ _)) :
    let G := (FlatTopology(F, site)).overPullback AddCommGrpCat.{1} Y
    let resK := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
    let forgetC := ((SheafOfModules.toSheaf
      ((ringCatSheaf (FlatRing(site))).over Y)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj C
    let resK' : @CochainComplex (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian
            (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1})).toPreadditive)
        ℤ _ _ := cast (by congr 1 <;> exact Subsingleton.elim _ _) resK
    let forgetC' : @CochainComplex (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian
            (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1})).toPreadditive)
        ℤ _ _ := cast (by congr 1 <;> exact Subsingleton.elim _ _) forgetC
    let A' := ((SheafOfModules.toSheaf
      ((ringCatSheaf (FlatRing(site))).over Y)).obj (C.X 0))
    let B' := ((SheafOfModules.toSheaf
      ((ringCatSheaf (FlatRing(site))).over Y)).obj (C.X 1))
    let d' := ((SheafOfModules.toSheaf
      ((ringCatSheaf (FlatRing(site))).over Y)).map (C.d 0 1))
    let A0 := ((goodTruncationArrow _).obj K).left
    let B0 := ((goodTruncationArrow _).obj K).right
    let δ0 := ((goodTruncationArrow _).obj K).hom
    let t : Over Y := Over.mk (𝟙 Y)
    ∃ Gp : Pseudofunctor.StrongTrans
        (picardStackOfComplex ((FlatTopology(F, site)).over Y) resK')
        (picardStackOfComplex ((FlatTopology(F, site)).over Y) forgetC'),
      (∀ z : Over Y, ((Gp.app ⟨op z⟩).toFunctor).IsEquivalence) ∧
      Nonempty ((sliceQuotientObjects ((FlatTopology(F, site)).over Y) (G.obj A0) (G.obj B0)
          (G.map δ0) t) ≌
        (picardStackOfComplex ((FlatTopology(F, site)).over Y) resK).obj ⟨op t⟩) ∧
      Nonempty ((picardStackOfComplex ((FlatTopology(F, site)).over Y) forgetC').obj ⟨op t⟩ ≌
        sliceQuotientObjects ((FlatTopology(F, site)).over Y) A' B' d' t) ∧
      Small.{0} (Skeleton (sliceQuotientObjects ((FlatTopology(F, site)).over Y) A' B' d' t)) := by
  classical
  set t : Over Y := Over.mk (𝟙 Y) with htdef
  set G := (FlatTopology(F, site)).overPullback AddCommGrpCat.{1} Y with hGdef
  set resK := ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) with hresKdef
  set forgetSlice := SheafOfModules.toSheaf ((ringCatSheaf (FlatRing(site))).over Y) with hfSdef
  set forgetC := ((forgetSlice.mapHomologicalComplex (ComplexShape.up ℤ)).obj C) with hfCdef
  set A' := forgetSlice.obj (C.X 0) with hA'def
  set B' := forgetSlice.obj (C.X 1) with hB'def
  set d' := forgetSlice.map (C.d 0 1) with hd'def
  haveI : ∀ U : AsSmall.{1} F.CoGrothendieck,
      HasWeakSheafify ((FlatTopology(F, site)).over U) (Type 1) :=
    fun U => inferInstance
  haveI : ∀ U : AsSmall.{1} F.CoGrothendieck,
      ((FlatTopology(F, site)).over U).WEqualsLocallyBijective (Type 1) :=
    fun U => GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun
      ((FlatTopology(F, site)).over U)
  haveI : ∀ V : Over Y, HasWeakSheafify (((FlatTopology(F, site)).over Y).over V) (Type 1) :=
    derivedPicard_sliceSite_iteratedWeakSheafify (A := Type 1) (FlatTopology(F, site)) Y
  haveI : ∀ V : Over Y, (((FlatTopology(F, site)).over Y).over V).WEqualsLocallyBijective (Type 1) :=
    derivedPicard_sliceSite_iteratedLocallyBijective (FlatTopology(F, site)) Y
  haveI : HasSheafify ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1} :=
    (abelianSheafification_of_slices (C := Over Y)
      (J := (FlatTopology(F, site)).over Y)).1
  letI : HasDerivedCategory.{2} (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1}) :=
    HasDerivedCategory.standard _
  set resK' : @CochainComplex (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf ((FlatTopology(F, site)).over Y)
          AddCommGrpCat.{1})).toPreadditive) ℤ _ _ :=
    cast (by congr 1 <;> exact Subsingleton.elim _ _) resK with hresK'
  set forgetC' : @CochainComplex (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf ((FlatTopology(F, site)).over Y)
          AddCommGrpCat.{1})).toPreadditive) ℤ _ _ :=
    cast (by congr 1 <;> exact Subsingleton.elim _ _) forgetC with hfC'
  obtain ⟨Gp, hGp⟩ := dualPicardSmall_exists_picardEquivalence hiS1
  haveI := hGp t
  have hTorsorSection : ∀ x : sliceQuotientObjects ((FlatTopology(F, site)).over Y) A' B' d' t,
      Nonempty (x.torsor.sheaf.obj.obj (op (Over.mk (𝟙 t)))) := by
    intro x
    obtain ⟨M0, ⟨eM0⟩⟩ := hCreal 0 (Or.inl rfl)
    exact dualPicardSmall_exists_torsorSection F hF site Y haff (C.X 0) M0 eM0 x.torsor
  have hSmallFin : Small.{0}
      (Skeleton (sliceQuotientObjects ((FlatTopology(F, site)).over Y) A' B' d' t)) := by
    obtain ⟨M1, ⟨eM1⟩⟩ := hCreal 1 (Or.inr rfl)
    exact dualPicardSmall_small_skeleton_sliceQuotient
      (dualPicardSmall_small_sections_realization F hF site Y
        (flatSlice_vectorModuleRealizationBundle F site Y) M1 (C.X 1) eM1)
      hTorsorSection
  set A0 := ((goodTruncationArrow _).obj K).left with hA0def
  set B0 := ((goodTruncationArrow _).obj K).right with hB0def
  set δ0 := ((goodTruncationArrow _).obj K).hom with hδ0def
  have eRes := goodTruncationArrowMapIso G K
  set eRes0 : G.obj A0 ≅ ((goodTruncationArrow _).obj resK).left :=
    { hom := eRes.hom.left
      inv := eRes.inv.left
      hom_inv_id := congrArg Arrow.Hom.left eRes.hom_inv_id
      inv_hom_id := congrArg Arrow.Hom.left eRes.inv_hom_id }
  set eRes1 : G.obj B0 ≅ ((goodTruncationArrow _).obj resK).right :=
    { hom := eRes.hom.right
      inv := eRes.inv.right
      hom_inv_id := congrArg Arrow.Hom.right eRes.hom_inv_id
      inv_hom_id := congrArg Arrow.Hom.right eRes.inv_hom_id }
  have eResComm : (G.map δ0) ≫ eRes1.hom = eRes0.hom ≫ ((goodTruncationArrow _).obj resK).hom :=
    eRes.hom.w.symm
  have eResComm' : ((goodTruncationArrow _).obj resK).hom ≫ eRes1.inv =
      eRes0.inv ≫ G.map δ0 := by
    apply (cancel_epi eRes0.hom).1
    calc eRes0.hom ≫ (((goodTruncationArrow _).obj resK).hom ≫ eRes1.inv)
        = (eRes0.hom ≫ ((goodTruncationArrow _).obj resK).hom) ≫ eRes1.inv :=
          (Category.assoc ..).symm
      _ = ((G.map δ0) ≫ eRes1.hom) ≫ eRes1.inv := by
          rw [← eResComm]
      _ = G.map δ0 := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = eRes0.hom ≫ (eRes0.inv ≫ G.map δ0) := by
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have e2 : (sliceQuotientObjects ((FlatTopology(F, site)).over Y) (G.obj A0) (G.obj B0)
        (G.map δ0) t) ≌
      (picardStackOfComplex ((FlatTopology(F, site)).over Y) resK).obj ⟨op t⟩ :=
    (dualPicardSmall_picard_equivalence_of_isos eRes0.symm eRes1.symm eResComm' t).symm
  obtain ⟨eTruncC⟩ := dualPicardSmall_goodTruncationArrow_iso_of_isZero C
    (hCz (-1) (by norm_num) (by norm_num)) (hCz 2 (by norm_num) (by norm_num))
  have eForget : ((goodTruncationArrow _).obj forgetC) ≅ Arrow.mk d' :=
    (goodTruncationArrowMapIso forgetSlice C).symm.trans
      ((forgetSlice.mapArrow).mapIso eTruncC)
  set eForget0 : ((goodTruncationArrow _).obj forgetC).left ≅ A' :=
    { hom := eForget.hom.left
      inv := eForget.inv.left
      hom_inv_id := congrArg Arrow.Hom.left eForget.hom_inv_id
      inv_hom_id := congrArg Arrow.Hom.left eForget.inv_hom_id }
  set eForget1 : ((goodTruncationArrow _).obj forgetC).right ≅ B' :=
    { hom := eForget.hom.right
      inv := eForget.inv.right
      hom_inv_id := congrArg Arrow.Hom.right eForget.hom_inv_id
      inv_hom_id := congrArg Arrow.Hom.right eForget.inv_hom_id }
  have eForgetComm : ((goodTruncationArrow _).obj forgetC).hom ≫ eForget1.hom =
      eForget0.hom ≫ d' :=
    eForget.hom.w.symm
  have e3 : (picardStackOfComplex ((FlatTopology(F, site)).over Y) forgetC').obj ⟨op t⟩ ≌
      sliceQuotientObjects ((FlatTopology(F, site)).over Y) A' B' d' t :=
    dualPicardSmall_picard_equivalence_of_isos eForget0 eForget1 eForgetComm t
  exact ⟨Gp, hGp, ⟨e2⟩, ⟨e3⟩, hSmallFin⟩

/-- Second assembly part: transport smallness across the slice restriction
equivalence to the Picard fibre over `Y`. -/
private theorem dualPicardSmall_tail_second
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (Y : AsSmall.{1} F.CoGrothendieck)
    (C : CochainComplex
      (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y)) ℤ)
    (hCz : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → IsZero (C.X n))
    (K : CochainComplex (Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1}) ℤ)
    (hK : K = cast (by congr 1)
      (((DerivedCategory.Q (C := Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1})).objPreimage
        ((SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))).mapDerivedCategory.obj
          ((DmStackDualComplex F hF hStk site hDM v
            (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E))))))
    :
    let G := (FlatTopology(F, site)).overPullback AddCommGrpCat.{1} Y
    let resK := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
    let forgetC := ((SheafOfModules.toSheaf
      ((ringCatSheaf (FlatRing(site))).over Y)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj C
    let resK' : @CochainComplex (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian
            (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1})).toPreadditive)
        ℤ _ _ := cast (by congr 1 <;> exact Subsingleton.elim _ _) resK
    let forgetC' : @CochainComplex (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian
            (Sheaf ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1})).toPreadditive)
        ℤ _ _ := cast (by congr 1 <;> exact Subsingleton.elim _ _) forgetC
    let A' := ((SheafOfModules.toSheaf
      ((ringCatSheaf (FlatRing(site))).over Y)).obj (C.X 0))
    let B' := ((SheafOfModules.toSheaf
      ((ringCatSheaf (FlatRing(site))).over Y)).obj (C.X 1))
    let d' := ((SheafOfModules.toSheaf
      ((ringCatSheaf (FlatRing(site))).over Y)).map (C.d 0 1))
    let A0 := ((goodTruncationArrow _).obj K).left
    let B0 := ((goodTruncationArrow _).obj K).right
    let δ0 := ((goodTruncationArrow _).obj K).hom
    let t : Over Y := Over.mk (𝟙 Y)
    ∀ (Gp : Pseudofunctor.StrongTrans
        (picardStackOfComplex ((FlatTopology(F, site)).over Y) resK')
        (picardStackOfComplex ((FlatTopology(F, site)).over Y) forgetC')),
      (∀ z : Over Y, ((Gp.app ⟨op z⟩).toFunctor).IsEquivalence) →
      Nonempty ((sliceQuotientObjects ((FlatTopology(F, site)).over Y) (G.obj A0) (G.obj B0)
          (G.map δ0) t) ≌
        (picardStackOfComplex ((FlatTopology(F, site)).over Y) resK).obj ⟨op t⟩) →
      Nonempty ((picardStackOfComplex ((FlatTopology(F, site)).over Y) forgetC').obj ⟨op t⟩ ≌
        sliceQuotientObjects ((FlatTopology(F, site)).over Y) A' B' d' t) →
      Small.{0} (Skeleton (sliceQuotientObjects ((FlatTopology(F, site)).over Y) A' B' d' t)) →
    Small.{0} (Skeleton
      ((dmStackDualPicard F hF hStk site hDM v E).obj ⟨op Y⟩)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ Gp hGp e2 e3 hSmallFin
  obtain ⟨e2⟩ := e2
  obtain ⟨e3⟩ := e3
  classical
  set t : Over Y := Over.mk (𝟙 Y) with htdef
  set G := (FlatTopology(F, site)).overPullback AddCommGrpCat.{1} Y with hGdef
  set A0 := ((goodTruncationArrow _).obj K).left with hA0def
  set B0 := ((goodTruncationArrow _).obj K).right with hB0def
  set δ0 := ((goodTruncationArrow _).obj K).hom with hδ0def
  haveI : ∀ U : AsSmall.{1} F.CoGrothendieck,
      HasWeakSheafify ((FlatTopology(F, site)).over U) (Type 1) :=
    fun U => inferInstance
  haveI : ∀ U : AsSmall.{1} F.CoGrothendieck,
      ((FlatTopology(F, site)).over U).WEqualsLocallyBijective (Type 1) :=
    fun U => GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun
      ((FlatTopology(F, site)).over U)
  haveI : ∀ V : Over Y, HasWeakSheafify (((FlatTopology(F, site)).over Y).over V) (Type 1) :=
    derivedPicard_sliceSite_iteratedWeakSheafify (A := Type 1) (FlatTopology(F, site)) Y
  haveI : ∀ V : Over Y, (((FlatTopology(F, site)).over Y).over V).WEqualsLocallyBijective (Type 1) :=
    derivedPicard_sliceSite_iteratedLocallyBijective (FlatTopology(F, site)) Y
  haveI : HasSheafify ((FlatTopology(F, site)).over Y) AddCommGrpCat.{1} :=
    (abelianSheafification_of_slices (C := Over Y)
      (J := (FlatTopology(F, site)).over Y)).1
  obtain ⟨η, hη⟩ := abelianQuotientStack_sliceRestriction
    (J := FlatTopology(F, site)) (A := A0) (B := B0) (d := δ0) Y
  have e4 : (sliceQuotientObjects (FlatTopology(F, site)) A0 B0 δ0 Y) ≌
      sliceQuotientObjects ((FlatTopology(F, site)).over Y) (G.obj A0) (G.obj B0) (G.map δ0)
        t := by
    exact @Functor.asEquivalence _ _ _ _ ((η.app ⟨op t⟩).toFunctor) (hη ⟨op t⟩)
  have hfin1 := dualPicardSmall_small_skeleton_of_equivalence e3.symm hSmallFin
  have hfin2 := dualPicardSmall_small_skeleton_of_equivalence
    ((Gp.app ⟨op t⟩).toFunctor.asEquivalence).symm hfin1
  have hfin3 := dualPicardSmall_small_skeleton_of_equivalence e2.symm hfin2
  have hfin4 := dualPicardSmall_small_skeleton_of_equivalence e4.symm hfin3
  have hfin5 : ∀ K' : CochainComplex (Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1}) ℤ,
      K = K' → Small.{0} (Skeleton
        ((picardStackOfComplex (FlatTopology(F, site)) K').obj ⟨op Y⟩)) := by
    rintro K' rfl
    exact hfin4
  rw [dmStackDualPicard_eq F hF hStk site hDM v E]
  exact hfin5 _ hK


/-- On an affine big-flat piece, a derived object whose slice restriction is a
two-term complex of realizations of quasi-coherent sheaves has only a small
(set of isomorphism classes in) its Picard fibre: degree-zero torsors are
trivial over an affine, so classes are detected by degree-one sections. -/
@[blueprint "dual_picard_local_classes_small"]
theorem dualPicardLocalClasses_small
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (Y : AsSmall.{1} F.CoGrothendieck)
    (haff : IsAffine (AsSmall.down.obj Y).base.left)
    (C : CochainComplex
      (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y)) ℤ)
    (hCz : ∀ n : ℤ, n ≠ 0 → n ≠ 1 → IsZero (C.X n))
    (hCreal : ∀ n : ℤ, n = 0 ∨ n = 1 →
      ∃ M : QuasicoherentSheaf (AsSmall.down.obj Y).base.left,
        Nonempty (C.X n ≅
          ((flatSlice_vectorModuleRealizationBundle F site Y).functor).obj M)) :
    letI := derivedSheafLocallySmall ((ringCatSheaf (FlatRing(site))).over Y)
    letI : HasDerivedCategory.{1}
        (SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y)) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
    letI : PreservesFiniteLimits
        (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y) :=
      (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) Y).1.1
    letI : PreservesFiniteColimits
        (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y) :=
      (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) Y).1.2
    letI : (SheafOfModules.overFunctor (ringCatSheaf (FlatRing(site))) Y).Additive :=
      { map_add := by intros; rfl }
    Nonempty ((SheafOfModules.overFunctor
        (ringCatSheaf (FlatRing(site))) Y).mapDerivedCategory.obj
        ((DmStackDualComplex F hF hStk site hDM v
          (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E)) ≅
      (DerivedCategory.Q
        (C := SheafOfModules.{1} ((ringCatSheaf (FlatRing(site))).over Y))).obj C) →
    Small.{0} (Skeleton
      ((dmStackDualPicard F hF hStk site hDM v E).obj ⟨op Y⟩)) := by
  intro hiso
  obtain ⟨hiS1⟩ := dualPicardSmall_sliceDerivedIso F hF hStk site hDM v E Y C
    (((DerivedCategory.Q (C := Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1})).objPreimage
      ((SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))).mapDerivedCategory.obj
        ((DmStackDualComplex F hF hStk site hDM v
          (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E)))))
    ⟨CategoryTheory.Functor.objObjPreimageIso _ _⟩ hiso
  set K : CochainComplex (Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1}) ℤ :=
    (DerivedCategory.Q (C := Sheaf (FlatTopology(F, site)) AddCommGrpCat.{1})).objPreimage
      ((SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))).mapDerivedCategory.obj
        ((DmStackDualComplex F hF hStk site hDM v
          (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E))) with hKdef
  obtain ⟨Gp, hGp, ⟨e2⟩, ⟨e3⟩, hSmallFin⟩ :=
    dualPicardSmall_tail_first F hF hStk site hDM v E Y haff C hCz hCreal K hiS1
  exact dualPicardSmall_tail_second F hF hStk site hDM v E Y C hCz K rfl Gp hGp ⟨e2⟩ ⟨e3⟩ hSmallFin
end HodgeAtoms
