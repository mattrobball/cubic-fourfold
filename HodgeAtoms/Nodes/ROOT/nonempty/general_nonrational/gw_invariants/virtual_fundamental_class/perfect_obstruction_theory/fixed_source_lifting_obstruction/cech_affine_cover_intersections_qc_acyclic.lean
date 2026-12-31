module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.chart_fibre_presheaf_is_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_qcoherent_locality
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_h1_vanish
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_etale_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.SmallAffineEtaleBaseChange
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardDenseSubsiteFullyFaithful
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GlobalPresentationOfPresentation
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullbackGlobalPresentation
public import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentCokernels
public import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentDenseSubsiteReflection
public import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentRestrictScalars
import StacksFrontier.CategoryTheory.Sites.Cohomology.ChangeOfTopology.DenseSubsiteCohomology
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToSheafPushforward
import StacksFrontier.CategoryTheory.Sites.SlicePost.Pushforward
import StacksFrontier.AlgebraicGeometry.Descent.Parasitic.FlatCohomologySmallSiteComparison
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_total_augmentations
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.structure_ring_sheaf_public.chartRealizationStructureRingPresheaf_isSheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

universe uC vC

attribute [local instance] HasExt.standard siteCechTotalComplexShape

set_option quotPrecheck false

local notation "SiteCat" X => (InducedCategory (AlgebraicSpaceEtaleObject
    (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))

local notation "J" X => (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
local notation "R" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (J X) RingCat)

/-- Finite products are built from binary products, abstractly over `WithTerminal`: if a
predicate `P` on `C` is closed under binary products read in `WithTerminal C`, then every
nonempty finite family of objects satisfying `P` has a representing object satisfying `P`. -/
private theorem exists_obj_iso_iProd_incl_of_binary_incl_prod
    {C : Type uC} [Category.{vC} C] [HasFiniteProducts (WithTerminal C)]
    {P : C → Prop}
    (hbin : ∀ {A B : C}, P A → P B →
      ∃ Y : C, P Y ∧ Nonempty
        (WithTerminal.incl.obj Y ≅ WithTerminal.incl.obj A ⨯ WithTerminal.incl.obj B))
    (p : ℕ) (F : Fin (p + 1) → C) (hF : ∀ i, P (F i)) :
    ∃ Y : C, P Y ∧ Nonempty (WithTerminal.incl.obj Y ≅ ∏ᶜ (WithTerminal.incl.obj ∘ F)) := by
  induction p with
  | zero =>
      letI : Unique (Fin (0 + 1)) := ⟨⟨0, by omega⟩, fun i => by
        have hi := i.isLt
        apply Fin.ext
        show i.val = 0
        omega⟩
      exact ⟨F default, hF default,
        ⟨(Limits.productUniqueIso (WithTerminal.incl.obj ∘ F)).symm⟩⟩
  | succ p ih =>
      obtain ⟨Yt, hYt, ⟨et⟩⟩ := ih (fun i => F i.succ) (fun i => hF i.succ)
      obtain ⟨Y, hY, ⟨eb⟩⟩ := hbin (hF 0) hYt
      have s : (∏ᶜ (WithTerminal.incl.obj ∘ F)) ≅
          WithTerminal.incl.obj (F 0) ⨯
            ∏ᶜ (WithTerminal.incl.obj ∘ fun i : Fin (p + 1) => F i.succ) := {
        hom := Limits.prod.lift (Limits.Pi.π _ 0)
          (Limits.Pi.lift fun i => Limits.Pi.π _ i.succ)
        inv := Limits.Pi.lift
          (Fin.cons Limits.prod.fst fun i => Limits.prod.snd ≫ Limits.Pi.π _ i)
        hom_inv_id := by
          apply Limits.Pi.hom_ext
          intro i
          cases i using Fin.cases <;> simp
        inv_hom_id := by ext <;> simp }
      exact ⟨Y, hY, ⟨eb.trans ((Limits.prod.mapIso (Iso.refl _) et).trans s.symm)⟩⟩

/-- The intersections of an affine étale cover of a separated algebraic space are represented by
affine charts, and a quasi-coherent sheaf has no positive cohomology on those charts. -/
@[blueprint "cech_affine_cover_intersections_qc_acyclic"]
theorem cechAffineCoverIntersectionsQCAcyclic
    (T : Scheme.{u}) [IsAffine T] (X : AlgSpace.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj T) (hg : HodgeAtoms.Stack.IsSeparatedHom g.hom)
    (hproducts : HasFiniteProducts (WithTerminal (SiteCat X))) :
    let C := SiteCat X
    letI := hproducts
    let K := J X
    letI : HasSheafify K AddCommGrpCat.{u + 1} := by infer_instance
    letI : HasGlobalSectionsFunctor K AddCommGrpCat.{u + 1} := by infer_instance
    letI : HasExt.{u + 1} (Sheaf K AddCommGrpCat.{u + 1}) :=
      hasExt_of_enoughInjectives _
    let incl : C ⥤ WithTerminal C := WithTerminal.incl
    let U := fun (V : FormalCoproduct.{u + 1} C) => incl.obj ∘ V.obj
    let A := fun (V : FormalCoproduct.{u + 1} C) =>
      K.CoversTop V.obj ∧ ∀ i, IsAffine (V.obj i).U
    let underlying : SheafOfModules.{u + 1} (R X) ⥤ Sheaf K AddCommGrpCat.{u + 1} :=
      SheafOfModules.toSheaf (R X)
    let QC := fun (F : SheafOfModules.{u + 1} (R X)) =>
      (SheafOfModules.isQuasicoherent (R X)) F
    ∀ (V : FormalCoproduct.{u + 1} C), A V →
      ∀ (p : ℕ) (t : Fin (p + 1) → V.I),
        ∃ Y : C, Nonempty (incl.obj Y ≅ ∏ᶜ (U V ∘ t)) ∧
          IsAffine Y.U ∧ ∀ (F : SheafOfModules.{u + 1} (R X)), QC F →
            ∀ q : ℕ, 0 < q → Subsingleton (Sheaf.H ((underlying.obj F).over Y) q) := by
  dsimp only
  letI := hproducts
  intro V hV p t
  let C := SiteCat X
  let incl : C ⥤ WithTerminal C := WithTerminal.incl
  let underlying : SheafOfModules.{u + 1} (R X) ⥤ Sheaf (J X) AddCommGrpCat.{u + 1} :=
    SheafOfModules.toSheaf (R X)
  let QC := fun (F : SheafOfModules.{u + 1} (R X)) =>
    (SheafOfModules.isQuasicoherent (R X)) F
  let P : C → Prop := fun A => IsAffine A.U
  have hbin : ∀ {A B : C}, P A → P B →
      ∃ Y : C, P Y ∧ Nonempty
        (incl.obj Y ≅ incl.obj A ⨯ incl.obj B) := by
    intro A B hA hB
    have hDM : IsDeligneMumford (ofAlgSpace X) :=
      algebraicSpace_isDeligneMumford X
    have hW := chartFibrePresheaf_isAlgebraicSpace
      (ofAlgSpace X) hDM A.object B.object
    have hv := compositionRepresentableEtale _ _
      ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale A.object B.object hW))
      A.object.isEtale
    have hRep : (chartFibrePresheaf A.object B.object).IsRepresentable := by
      let α : A.object.V.obj ⟶ X.obj := homOfStrongTrans A.object.v
      let β : B.object.V.obj ⟶ X.obj := homOfStrongTrans B.object.v
      let fA : yoneda.obj A.U ⟶ X.obj := A.chart.inv.hom ≫ α
      let fB : yoneda.obj B.U ⟶ X.obj := B.chart.inv.hom ≫ β
      have hfA : yoneda.relativelyRepresentable fA :=
        X.property.representableDiagonal.relativelyRepresentable fA
      obtain ⟨W, _, _, hpb⟩ := hfA fB
      exact isRepresentable_of_natIso (yoneda.obj W)
        ((chartFibrePresheaf_isPullback A B).isoIsPullback
          (yoneda.obj A.U) (yoneda.obj B.U) hpb).symm
    let F := chartFibrePresheaf A.object B.object
    letI : F.IsRepresentable := hRep
    let S : Scheme.{u} := F.reprX
    let Y : C := {
      object := chartFibreObject hW hv
      U := S
      chart := {
        hom := ObjectProperty.homMk F.reprW.inv
        inv := ObjectProperty.homMk F.reprW.hom
        hom_inv_id := InducedCategory.hom_ext F.reprW.inv_hom_id
        inv_hom_id := InducedCategory.hom_ext F.reprW.hom_inv_id } }
    let p₁ : Y ⟶ A := InducedCategory.homMk (chartFibreProj₁ hW hv)
    let p₂ : Y ⟶ B := InducedCategory.homMk (chartFibreProj₂ hW hv)
    let chartInclusion := inducedFunctor
      (fun C : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => C.object)
    have hlim : IsLimit (BinaryFan.mk p₁ p₂) :=
      isLimitOfReflectsOfMapIsLimit chartInclusion p₁ p₂ (by
        dsimp only [chartInclusion, p₁, p₂]
        exact chartFibreIsLimit hW hv)
    have hYaff : IsAffine Y.U := by
      let α : A.object.V.obj ⟶ X.obj := homOfStrongTrans A.object.v
      let β : B.object.V.obj ⟶ X.obj := homOfStrongTrans B.object.v
      let fA : yoneda.obj A.U ⟶ X.obj := A.chart.inv.hom ≫ α
      let fB : yoneda.obj B.U ⟶ X.obj := B.chart.inv.hom ≫ β
      let i : X.obj ⟶ yoneda.obj T := g.hom
      let uA : A.U ⟶ T := yoneda.preimage (fA ≫ i)
      let uB : B.U ⟶ T := yoneda.preimage (fB ≫ i)
      let W := Limits.pullback uA uB
      have hprodAff : IsAffine W := by
        letI : IsAffine A.U := hA
        letI : IsAffine B.U := hB
        letI : IsAffine T := ‹IsAffine T›
        exact Stacks.AlgebraicGeometry.isAffine_of_isPullback_of_isAffineHom
          (IsPullback.of_hasPullback uA uB)
      let eCF : chartFibrePresheaf A.object B.object ≅ Limits.pullback fA fB :=
        (chartFibrePresheaf_isPullback A B).isoIsPullback
          (yoneda.obj A.U) (yoneda.obj B.U) (IsPullback.of_hasPullback fA fB)
      let eS : yoneda.obj Y.U ≅ Limits.pullback fA fB := F.reprW.trans eCF
      let P_T := Limits.pullback (fA ≫ i) (fB ≫ i)
      let pT : Limits.pullback fA fB ⟶ P_T :=
        Limits.pullback.map fA fB (fA ≫ i) (fB ≫ i) (𝟙 _) (𝟙 _) i
          (Category.id_comp _).symm (Category.id_comp _).symm
      let dT : P_T ⟶ Limits.pullback i i :=
        Limits.pullback.map (fA ≫ i) (fB ≫ i) i i fA fB (𝟙 _)
          (Category.comp_id _).symm (Category.comp_id _).symm
      let hPTop : IsPullback (yoneda.map (Limits.pullback.fst uA uB))
          (yoneda.map (Limits.pullback.snd uA uB)) (fA ≫ i) (fB ≫ i) := by
        simpa [uA, uB] using (IsPullback.of_hasPullback uA uB).map yoneda
      let eT : yoneda.obj W ≅ P_T :=
        hPTop.isoIsPullback (yoneda.obj A.U) (yoneda.obj B.U)
          (IsPullback.of_hasPullback (fA ≫ i) (fB ≫ i))
      have hdiagSq : IsPullback
          (Limits.pullback.fst fA fB ≫ fA) pT (Limits.pullback.diagonal i) dT :=
        Limits.pullback_map_diagonal_isPullback fA fB i
      let s : Y.U ⟶ W := yoneda.preimage (eS.hom ≫ pT ≫ eT.inv)
      have hcart : IsPullback (eS.hom ≫ Limits.pullback.fst fA fB ≫ fA)
          (yoneda.map s) (Limits.pullback.diagonal i) (eT.hom ≫ dT) := by
        refine hdiagSq.of_iso eS.symm (Iso.refl _) eT.symm (Iso.refl _) ?_ ?_ ?_ ?_
        · simp [Category.assoc]
        · simp [s, Category.assoc]
        · simp
        · simp [Category.assoc]
      have hdiag : (MorphismProperty.presheaf @IsClosedImmersion)
          (Limits.pullback.diagonal i) := by
        simpa [HodgeAtoms.Stack.IsSeparatedHom, i] using hg
      haveI : (MorphismProperty.presheaf @IsClosedImmersion).IsStableUnderBaseChange :=
        MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
          (P := @IsClosedImmersion.{u})
      have hsPresheaf : (MorphismProperty.presheaf @IsClosedImmersion) (yoneda.map s) :=
        MorphismProperty.of_isPullback
          (P := MorphismProperty.presheaf @IsClosedImmersion) hcart hdiag
      have hs : IsClosedImmersion s :=
        MorphismProperty.relative.property (P := @IsClosedImmersion) (F := yoneda) hsPresheaf
          (𝟙 (yoneda.obj W)) (𝟙 (yoneda.obj Y.U)) s
          IsPullback.of_id_fst
      letI : IsAffineHom s := (isClosedImmersion_iff_isAffineHom.mp hs).1
      exact AlgebraicGeometry.isAffine_of_isAffineHom s
    have hlimWT : IsLimit (BinaryFan.mk (incl.map p₁) (incl.map p₂)) := by
      refine BinaryFan.IsLimit.mk (BinaryFan.mk (incl.map p₁) (incl.map p₂)) ?_ ?_ ?_ ?_
      · intro Z f g
        cases Z with
        | of Z =>
          exact incl.map
            (BinaryFan.IsLimit.lift hlim (WithTerminal.down f) (WithTerminal.down g))
        | star => exact False.elim (WithTerminal.false_of_from_star f)
      · intro Z f g
        cases Z with
        | of Z =>
          calc
            incl.map (BinaryFan.IsLimit.lift hlim (WithTerminal.down f) (WithTerminal.down g)) ≫
                incl.map p₁ = incl.map (WithTerminal.down f) := by
              simpa only [Functor.map_comp, BinaryFan.mk_fst] using
                congrArg incl.map
                  (BinaryFan.IsLimit.lift_fst hlim (WithTerminal.down f) (WithTerminal.down g))
            _ = f := rfl
        | star => exact False.elim (WithTerminal.false_of_from_star f)
      · intro Z f g
        cases Z with
        | of Z =>
          calc
            incl.map (BinaryFan.IsLimit.lift hlim (WithTerminal.down f) (WithTerminal.down g)) ≫
                incl.map p₂ = incl.map (WithTerminal.down g) := by
              simpa only [Functor.map_comp, BinaryFan.mk_snd] using
                congrArg incl.map
                  (BinaryFan.IsLimit.lift_snd hlim (WithTerminal.down f) (WithTerminal.down g))
            _ = g := rfl
        | star => exact False.elim (WithTerminal.false_of_from_star f)
      · intro Z f g m hm₁ hm₂
        cases Z with
        | of Z =>
          have hm₁' : WithTerminal.down m ≫ p₁ = WithTerminal.down f :=
            congrArg WithTerminal.down hm₁
          have hm₂' : WithTerminal.down m ≫ p₂ = WithTerminal.down g :=
            congrArg WithTerminal.down hm₂
          have hlift₁ := BinaryFan.IsLimit.lift_fst hlim
            (WithTerminal.down f) (WithTerminal.down g)
          have hlift₂ := BinaryFan.IsLimit.lift_snd hlim
            (WithTerminal.down f) (WithTerminal.down g)
          have huniq := BinaryFan.IsLimit.hom_ext hlim
            (hm₁'.trans hlift₁.symm) (hm₂'.trans hlift₂.symm)
          change m = incl.map (BinaryFan.IsLimit.lift hlim
            (WithTerminal.down f) (WithTerminal.down g))
          calc
            m = incl.map (WithTerminal.down m) := rfl
            _ = incl.map (BinaryFan.IsLimit.lift hlim
              (WithTerminal.down f) (WithTerminal.down g)) := congrArg incl.map huniq
        | star => exact False.elim (WithTerminal.false_of_from_star m)
    let hom : incl.obj Y ⟶ incl.obj A ⨯ incl.obj B :=
      Limits.prod.lift (incl.map p₁) (incl.map p₂)
    let inv : incl.obj A ⨯ incl.obj B ⟶ incl.obj Y :=
      BinaryFan.IsLimit.lift hlimWT Limits.prod.fst Limits.prod.snd
    let e : incl.obj Y ≅ incl.obj A ⨯ incl.obj B := {
      hom := hom
      inv := inv
      hom_inv_id := by
        apply BinaryFan.IsLimit.hom_ext hlimWT
        · calc
            (hom ≫ inv) ≫ incl.map p₁ = hom ≫ Limits.prod.fst := by
              rw [Category.assoc]
              simpa using congrArg (fun z => hom ≫ z)
                (BinaryFan.IsLimit.lift_fst hlimWT Limits.prod.fst Limits.prod.snd)
            _ = 𝟙 (incl.obj Y) ≫ (BinaryFan.mk (incl.map p₁) (incl.map p₂)).fst := by
              simp [hom]
        · calc
            (hom ≫ inv) ≫ incl.map p₂ = hom ≫ Limits.prod.snd := by
              rw [Category.assoc]
              simpa using congrArg (fun z => hom ≫ z)
                (BinaryFan.IsLimit.lift_snd hlimWT Limits.prod.fst Limits.prod.snd)
            _ = 𝟙 (incl.obj Y) ≫ (BinaryFan.mk (incl.map p₁) (incl.map p₂)).snd := by
              simp [hom]
      inv_hom_id := by
        apply Limits.prod.hom_ext
        · calc
            (inv ≫ hom) ≫ Limits.prod.fst = inv ≫ incl.map p₁ := by
              rw [Category.assoc]
              simp [hom]
            _ = 𝟙 (incl.obj A ⨯ incl.obj B) ≫ Limits.prod.fst := by
              simpa using BinaryFan.IsLimit.lift_fst hlimWT Limits.prod.fst Limits.prod.snd
        · calc
            (inv ≫ hom) ≫ Limits.prod.snd = inv ≫ incl.map p₂ := by
              rw [Category.assoc]
              simp [hom]
            _ = 𝟙 (incl.obj A ⨯ incl.obj B) ≫ Limits.prod.snd := by
              simpa using BinaryFan.IsLimit.lift_snd hlimWT Limits.prod.fst Limits.prod.snd }
    exact ⟨Y, hYaff, ⟨e⟩⟩
  let F₀ : Fin (p + 1) → C := fun i => V.obj (t i)
  obtain ⟨Y, hY, hprod⟩ :=
    exists_obj_iso_iProd_incl_of_binary_incl_prod hbin p F₀ (fun i => hV.2 (t i))
  refine ⟨Y, hprod, hY, ?_⟩
  intro F hF q hq
  have hvan : Subsingleton (Sheaf.H ((underlying.obj F).over Y) q) := by
    let SX := (ofAlgSpace X).toSchPseudofunctor
    let Kfull := etaleTopology SX
    let G := inducedFunctor (fun A : SchemeChartEtaleObjectData SX => A.object)
    letI : G.IsDenseSubsite (J X) Kfull := schemeChartsDense X
    let RC : Sheaf (J X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf SX,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _
          (forget₂ CommRingCat RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let Rchart : Sheaf (J X) RingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf SX ⋙
        forget₂ CommRingCat RingCat.{u + 1}, chartRealizationStructureRingPresheaf_isSheaf X⟩
    let eComm : RC ≅
        (G.sheafPushforwardContinuous CommRingCat.{u + 1} (J X) Kfull).obj
          (structureSheafCommRing SX) :=
      sheafificationIso RC ≪≫
        (Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility
          (J X) Kfull G CommRingCat.{u + 1}).app (structurePresheaf SX)
    let eRing : (R X) ≅
        (G.sheafPushforwardContinuous RingCat.{u + 1} (J X) Kfull).obj
          (structureSheaf SX) := by
      change (sheafCompose (J X)
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj RC ≅ _
      let eStruct : (sheafCompose Kfull
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
            (structureSheafCommRing SX) ≅ structureSheaf SX :=
        HodgeAtoms.Stack.structureSheafComparison (ofAlgSpace X)
      let ePush :
          (sheafCompose Kfull (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) ⋙
            G.sheafPushforwardContinuous RingCat.{u + 1} (J X) Kfull) ≅
          (G.sheafPushforwardContinuous CommRingCat.{u + 1} (J X) Kfull ⋙
            sheafCompose (J X) (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})) := Iso.refl _
      exact (sheafCompose (J X)
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).mapIso eComm ≪≫
        (ePush.app (structureSheafCommRing SX)).symm ≪≫
        (G.sheafPushforwardContinuous RingCat.{u + 1} (J X) Kfull).mapIso
          eStruct
    letI : (SheafOfModules.pushforward.{u + 1} eRing.hom).EssSurj :=
      Stacks.SheafOfModules.essSurj_pushforward_of_iso G eRing
    obtain ⟨M, ⟨eM⟩⟩ :=
      Functor.EssSurj.mem_essImage (SheafOfModules.pushforward.{u + 1} eRing.hom) F
    have hM : M.IsQuasicoherent := by
      let E := Stacks.Sheaves.RingedPoint.restrictScalarsEquivalenceOfIso eRing.symm
      let Q := (Stacks.DenseSubsiteModules.moduleRestriction (J X) Kfull G
        (structureSheaf SX)).obj M
      let eQF : E.functor.obj Q ≅ F :=
        ((Stacks.SheafOfModules.pushforwardIsoModuleRestriction G eRing).app M).symm ≪≫ eM
      have hFsite : Stacks.SheafOfModules.IsQuasicoherentOnSite F := by
        letI : F.IsQuasicoherent := hF
        exact Stacks.SheafOfModules.IsQuasicoherentOnSite.of_isQuasicoherent F
      have hEsite : Stacks.SheafOfModules.IsQuasicoherentOnSite (E.functor.obj Q) :=
        Stacks.SheafOfModules.IsQuasicoherentOnSite.of_iso eQF.symm hFsite
      have hEinvsite : Stacks.SheafOfModules.IsQuasicoherentOnSite
          (E.inverse.obj (E.functor.obj Q)) :=
        Stacks.SheafOfModules.isQuasicoherentOnSite_restrictScalars_of_isIso
          eRing.symm.hom (E.functor.obj Q) hEsite
      have hQsite : Stacks.SheafOfModules.IsQuasicoherentOnSite Q :=
        Stacks.SheafOfModules.IsQuasicoherentOnSite.of_iso (E.unitIso.app Q).symm hEinvsite
      have hMsite : Stacks.SheafOfModules.IsQuasicoherentOnSite M :=
        Stacks.SheafOfModules.isQuasicoherentOnSite_of_subsiteRestriction.{u + 1, 0}
          (J X) G (structureSheaf SX) M hQsite
      obtain ⟨q⟩ :=
        Stacks.SheafOfModules.nonempty_quasicoherentData_of_isQuasicoherentOnSite M hMsite
      exact ⟨⟨q⟩⟩
    have hMOver : (M.over Y.object).IsQuasicoherent :=
      (etaleQCLocality (ofAlgSpace X) (algebraicSpace_isDeligneMumford X) M).mp hM Y.object
    have hSlice := affineEtaleH1Vanish SX Y.object M Y.U hY Y.chart hMOver q hq
    let Jslice := (J X).over Y
    let Kslice := Kfull.over (G.obj Y)
    let Gslice := Over.post (X := Y) G
    letI : (Over.post (X := Y) G).IsDenseSubsite Jslice Kslice :=
      Stacks.Sites.overPost_isDenseSubsite G Y
    let Hfull := ((SheafOfModules.toSheaf (structureSheaf SX)).obj M).over Y.object
    let hDense := Stacks.Cohomology.DenseSubsite.hAddEquiv
      Jslice Kslice Gslice Hfull q
    let eUnderlying :
        (G.sheafPushforwardContinuous AddCommGrpCat.{u + 1} (J X) Kfull).obj
          ((SheafOfModules.toSheaf (structureSheaf SX)).obj M) ≅ underlying.obj F :=
      (Stacks.SheafOfModules.toSheafPushforwardIso eRing.hom M).symm ≪≫
        (SheafOfModules.toSheaf Rchart).mapIso eM
    let hcomp := Stacks.CategoryTheory.sheafPushforwardContinuous_overPost_eq
      (J X) Kfull G Y AddCommGrpCat.{u + 1}
    let eSlice :
        (Gslice.sheafPushforwardContinuous AddCommGrpCat.{u + 1} Jslice Kslice).obj Hfull ≅
          (underlying.obj F).over Y := by
      have e₁ :
          (Gslice.sheafPushforwardContinuous AddCommGrpCat.{u + 1} Jslice Kslice).obj Hfull ≅
            ((G.sheafPushforwardContinuous AddCommGrpCat.{u + 1} (J X) Kfull).obj
              ((SheafOfModules.toSheaf (structureSheaf SX)).obj M)).over Y := by
        exact eqToIso (congrArg (fun F => F.obj ((SheafOfModules.toSheaf
          (structureSheaf SX)).obj M)) hcomp.symm)
      exact e₁ ≪≫
        ((Over.forget Y).sheafPushforwardContinuous
          AddCommGrpCat.{u + 1} Jslice (J X)).mapIso eUnderlying
    let hIso := Stacks.Cohomology.hAddEquivOfIso Jslice eSlice q
    let hTotal := hDense.trans hIso
    exact ⟨fun a b => hTotal.symm.injective
      (hSlice.elim (hTotal.symm a) (hTotal.symm b))⟩
  exact hvan

end HodgeAtoms.Stack
