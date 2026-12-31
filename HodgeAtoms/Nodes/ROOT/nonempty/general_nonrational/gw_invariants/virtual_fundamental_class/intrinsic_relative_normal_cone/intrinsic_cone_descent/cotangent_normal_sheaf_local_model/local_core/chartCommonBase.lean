module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_atlas_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothStackEtaleChartComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)


-- Adapted from relativeDmCotangentCommonRefinement_of_refinement. Its existential
-- conclusion hides the equality of the entire atlas needed for chart descent.
/-- Both maps out of the common refinement retain the specified maps
of atlases and their comparison cells. -/
@[blueprint "HodgeAtoms.Stack.relativeDmCotangentCommonRefinement_twoMaps"]
theorem relativeDmCotangentCommonRefinement_twoMaps
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (e : @Iso (X'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory X'.toSchPseudofunctor S.toSchPseudofunctor)
      (g.vcomp f) (f'.vcomp h))
    (c : SmoothAtlas S'.toSchPseudofunctor)
    (p : c.U ⟶ A.base.U) (q : c.U ⟶ A'.base.U)
    (ep : (SchemeMap p : (schemeStack c.U).toSchPseudofunctor ⟶
      (schemeStack A.base.U).toSchPseudofunctor) ≫ A.base.map ≅ c.map ≫ h)
    (eq : (SchemeMap q : (schemeStack c.U).toSchPseudofunctor ⟶
      (schemeStack A'.base.U).toSchPseudofunctor) ≫ A'.base.map ≅ c.map)
    (hqSmooth : AlgebraicGeometry.Smooth q) :
    ∃ (B : RelativeDmCotangentPresentation f')
      (P : RelativeDmCotangentPresentationMap
        (X := X) (S := S) (X' := X') (S' := S') A B g h e)
      (F : RelativeDmCotangentPresentationMap
        (X := X') (S := S') (X' := X') (S' := S') A' B
        (𝟙 X'.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
        ((Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').trans
          (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor)
            f').symm)),
      ∃ hb : B.base = c,
        P.baseMap = eqToHom (congrArg SmoothAtlas.U hb) ≫ p ∧
        F.baseMap = eqToHom (congrArg SmoothAtlas.U hb) ≫ q ∧
        HEq P.baseComm ep ∧ HEq F.baseComm (eq.trans
          (Bicategory.rightUnitor (a := (schemeStack c.U).toSchPseudofunctor)
            (b := S'.toSchPseudofunctor) c.map).symm) ∧
        AlgebraicGeometry.Flat F.baseMap ∧
          AlgebraicGeometry.Etale (pullback.lift F.sourceMap B.chartMap F.chartsComm) := by
  -- Step 2: Unpack the étale covers of A and A'.
  rcases A.etaleCover with ⟨rA, exA, esA, hAcoh, hrAEtale, hrASurj⟩
  rcases A'.etaleCover with ⟨rA', exA', esA', hA'coh, hrA'Etale, hrA'Surj⟩
  -- Step 3: Base change Z = X' ×_{S'} h_{c.U}, scheme pullback T0 = A'.source.U ×_{A'.base.U} c.U.
  let Z : StackInGroupoids.{u} := twoFibreProductStack f' c.map
  let πX' : Z.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map
  let πW : Z.toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map
  let θZ : πX' ≫ f' ≅ πW ≫ c.map := twoFibreProductComm.{u, u + 1} f' c.map
  let T0 : Scheme.{u} := pullback A'.chartMap q
  let fst0 : T0 ⟶ A'.source.U := pullback.fst A'.chartMap q
  let snd0 : T0 ⟶ c.U := pullback.snd A'.chartMap q
  let chartCell0 : yoneda.map snd0 ≫ yoneda.map q = yoneda.map fst0 ≫ yoneda.map A'.chartMap := by
    simp only [← Functor.map_comp, fst0, snd0, pullback.condition]
  let d0 : (SchemeMap snd0 : (schemeStack T0).toSchPseudofunctor ⟶
        (schemeStack c.U).toSchPseudofunctor) ≫
      (SchemeMap q : (schemeStack c.U).toSchPseudofunctor ⟶
        (schemeStack A'.base.U).toSchPseudofunctor) ≅
      (SchemeMap fst0 : (schemeStack T0).toSchPseudofunctor ⟶
        (schemeStack A'.source.U).toSchPseudofunctor) ≫
      (SchemeMap A'.chartMap : (schemeStack A'.source.U).toSchPseudofunctor ⟶
        (schemeStack A'.base.U).toSchPseudofunctor) :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp
      (yoneda.map snd0) (yoneda.map q)).symm ≪≫
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        chartCell0) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (yoneda.map fst0) (yoneda.map A'.chartMap)
  let θ0 : ((SchemeMap fst0 : (schemeStack T0).toSchPseudofunctor ⟶
        (schemeStack A'.source.U).toSchPseudofunctor) ≫ A'.source.map) ≫ f' ≅
      (SchemeMap snd0 : (schemeStack T0).toSchPseudofunctor ⟶
        (schemeStack c.U).toSchPseudofunctor) ≫ c.map :=
    (α_ (SchemeMap fst0) A'.source.map f') ≪≫
      Bicategory.whiskerLeftIso (SchemeMap fst0) A'.chartComm.symm ≪≫
      (α_ (SchemeMap fst0) (SchemeMap A'.chartMap) A'.base.map).symm ≪≫
      Bicategory.whiskerRightIso d0.symm A'.base.map ≪≫
      (α_ (SchemeMap snd0) (SchemeMap q) A'.base.map) ≪≫
      Bicategory.whiskerLeftIso (SchemeMap snd0) eq
  -- Step 4: Induced map φ1 : Z ⟶ X ×_S h_{A.base.U} and t0 : h_{T0} ⟶ Z.
  have hφ1 : ∃ (φ1 : Z.toSchPseudofunctor ⟶ (twoFibreProductStack f A.base.map).toSchPseudofunctor)
      (e1 : φ1 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map ≅ πX' ≫ g)
      (e2 : φ1 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.base.map ≅ πW ≫ SchemeMap p),
      e1.hom ▷ f ≫
          ((α_ πX' g f).hom ≫ πX' ◁ e.hom ≫ (α_ πX' f' h).inv ≫
            θZ.hom ▷ h ≫ (α_ πW c.map h).hom ≫ πW ◁ ep.inv ≫
            (α_ πW (SchemeMap p) A.base.map).inv) =
        (α_ φ1 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map) f).hom ≫
          φ1 ◁ (twoFibreProductComm.{u, u + 1} f A.base.map).hom ≫
          (α_ φ1 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.base.map) A.base.map).inv ≫
          e2.hom ▷ A.base.map := by
    let θ1 : (πX' ≫ g) ≫ f ≅ (πW ≫ SchemeMap p) ≫ A.base.map :=
      (α_ πX' g f) ≪≫ Bicategory.whiskerLeftIso πX' e ≪≫ (α_ πX' f' h).symm ≪≫
        Bicategory.whiskerRightIso θZ h ≪≫ (α_ πW c.map h) ≪≫
        Bicategory.whiskerLeftIso πW ep.symm ≪≫ (α_ πW (SchemeMap p) A.base.map).symm
    exact (twoFibreProduct_universal f A.base.map Z.toSchPseudofunctor).1 (πX' ≫ g) (πW ≫ SchemeMap p) θ1
  obtain ⟨φ1, e1, e2, hφ1_coh⟩ := hφ1
  have ht0 : ∃ (t0 : (schemeStack T0).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      (et0X' : t0 ≫ πX' ≅
        (SchemeMap fst0 : (schemeStack T0).toSchPseudofunctor ⟶
          (schemeStack A'.source.U).toSchPseudofunctor) ≫ A'.source.map)
      (et0W : t0 ≫ πW ≅
        (SchemeMap snd0 : (schemeStack T0).toSchPseudofunctor ⟶
          (schemeStack c.U).toSchPseudofunctor)),
      et0X'.hom ▷ f' ≫ θ0.hom =
        (α_ t0 πX' f').hom ≫ t0 ◁ θZ.hom ≫ (α_ t0 πW c.map).inv ≫ et0W.hom ▷ c.map ∧
      IsRepresentableWith (HoldsViaSome @Etale) t0 ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t0 := by
    let sfst0 : (schemeStack T0).toSchPseudofunctor ⟶ (schemeStack A'.source.U).toSchPseudofunctor :=
      SchemeMap fst0
    let ssnd0 : (schemeStack T0).toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor :=
      SchemeMap snd0
    obtain ⟨t0, et0X', et0W, ht0_coh⟩ :=
      (twoFibreProduct_universal.{u, u + 1} f' c.map (schemeStack T0).toSchPseudofunctor).1
        (sfst0 ≫ A'.source.map) ssnd0 θ0
    let sq : (schemeStack c.U).toSchPseudofunctor ⟶ (schemeStack A'.base.U).toSchPseudofunctor :=
      SchemeMap q
    let θ2 : πX' ≫ f' ≅ (πW ≫ sq) ≫ A'.base.map :=
      θZ ≪≫ Bicategory.whiskerLeftIso πW eq.symm ≪≫ (α_ πW sq A'.base.map).symm
    obtain ⟨φ2, e21, e22, hφ2_coh⟩ :=
      (twoFibreProduct_universal.{u, u + 1} f' A'.base.map Z.toSchPseudofunctor).1 πX' (πW ≫ sq) θ2
    obtain ⟨σ, hσ1⟩ :=
      pullbackEtaleCover_comparison A' c q eq rA' exA' esA' hA'coh t0 et0X' et0W ht0_coh
        φ2 e21 e22 hφ2_coh
    exact ⟨t0, et0X', et0W, ht0_coh,
      pullbackEtaleCover_isRepresentableWith A' c q eq rA' exA' esA' hA'coh t0 et0X' et0W ht0_coh
        φ2 e21 e22 hφ2_coh σ hσ1 hrA'Etale,
      pullbackEtaleCover_isRepresentableWith A' c q eq rA' exA' esA' hA'coh t0 et0X' et0W ht0_coh
        φ2 e21 e22 hφ2_coh σ hσ1 hrA'Surj⟩
  -- Step 5: Pull back rA along t0 ≫ φ1 to get a scheme V with étale surjective v0 : V ⟶ T0 and k1 : V ⟶ A.source.U.
  obtain ⟨t0, et0X', et0W, ht0_coh, ht0Etale, ht0Surj⟩ := ht0
  have hV : ∃ (V : Scheme.{u}) (v0 : V ⟶ T0) (k1 : V ⟶ A.source.U),
      Etale v0 ∧ Surjective v0 ∧
      Nonempty (SchemeMap k1 ≫ rA ≅ SchemeMap v0 ≫ (t0 ≫ φ1)) := by
    obtain ⟨R, hREtale⟩ := hrAEtale.2.2 T0 (t0 ≫ φ1)
    obtain ⟨R', hRSurj'⟩ := hrASurj.2.2 T0 (t0 ≫ φ1)
    have hRSurj : HoldsViaSome @Surjective R.toBase :=
      (representation_invariance (Or.inr (Or.inl rfl)) R R').2 hRSurj'
    obtain ⟨π, hv0Etale⟩ := hREtale
    have hv0Surj : Surjective (yoneda.preimage (π.a ≫ R.toBase)) :=
      (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) R.isAlgebraicSpace R.toBase).1
        hRSurj π
    let V : Scheme.{u} := π.U
    let v0 : V ⟶ T0 := yoneda.preimage (π.a ≫ R.toBase)
    let ψ : (schemeStack V).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} rA (t0 ≫ φ1) :=
      HodgeAtoms.Stack.ofPresheafHom π.a ≫ R.bicategoricalEquivalence.hom
    let ψ1 : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack A.source.U).toSchPseudofunctor :=
      ψ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} rA (t0 ≫ φ1)
    let k1 : V ⟶ A.source.U := yoneda.preimage (homOfStrongTrans ψ1)
    have hk1_map : yoneda.map k1 = homOfStrongTrans ψ1 := yoneda.map_preimage _
    let ek1 : SchemeMap k1 ≅ ψ1 :=
      eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) hk1_map) ≪≫
        mapNatTransHomOfStrongTransIso ψ1
    let ψ2 : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack T0).toSchPseudofunctor :=
      ψ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} rA (t0 ≫ φ1)
    let ev0 : ψ2 ≅ SchemeMap v0 :=
      (α_ (HodgeAtoms.Stack.ofPresheafHom π.a)
          R.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} rA (t0 ≫ φ1))) ≪≫
        Bicategory.whiskerLeftIso
          (HodgeAtoms.Stack.ofPresheafHom π.a)
          R.bicategoricalEquivalenceToBase ≪≫
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp π.a R.toBase).symm ≪≫
        eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom)
          (yoneda.map_preimage (π.a ≫ R.toBase)).symm)
    let γ1 : SchemeMap k1 ≫ rA ≅ SchemeMap v0 ≫ (t0 ≫ φ1) :=
      Bicategory.whiskerRightIso ek1 rA ≪≫
        (α_ ψ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} rA (t0 ≫ φ1)) rA) ≪≫
        Bicategory.whiskerLeftIso ψ (twoFibreProductComm.{u, u + 1} rA (t0 ≫ φ1)) ≪≫
        (α_ ψ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} rA (t0 ≫ φ1)) (t0 ≫ φ1)).symm ≪≫
        Bicategory.whiskerRightIso ev0 (t0 ≫ φ1)
    exact ⟨V, v0, k1, hv0Etale, hv0Surj, ⟨γ1⟩⟩
  obtain ⟨V, v0, k1, hv0Etale, hv0Surj, ⟨γ1⟩⟩ := hV
  have hv0EtaleRep : IsRepresentableWith (HoldsViaSome @Etale)
      (SchemeMap v0 : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack T0).toSchPseudofunctor) :=
    schemeMap_isRepresentableWith v0 hv0Etale
  have hv0SurjRep : IsRepresentableWith (HoldsViaSome @Surjective)
      (SchemeMap v0 : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack T0).toSchPseudofunctor) :=
    schemeMap_isRepresentableWith v0 hv0Surj
  have hπX'Smooth : IsRepresentableWith (HoldsViaSome @Smooth) πX' :=
    twoFibreProductFst_isRepresentableWith f' c.map c.isSmooth
  have hπX'Surj : IsRepresentableWith (HoldsViaSome @Surjective) πX' :=
    twoFibreProductFst_isRepresentableWith f' c.map c.isSurjective
  -- Step 6: Assemble B and the two presentation maps.
  let sv0 : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack T0).toSchPseudofunctor := SchemeMap v0
  let rB : (schemeStack V).toSchPseudofunctor ⟶ Z.toSchPseudofunctor := sv0 ≫ t0
  have hrBEtale : IsRepresentableWith (HoldsViaSome @Etale) rB :=
    compositionRepresentableEtale sv0 t0 hv0EtaleRep ht0Etale
  have hrBSurj : IsRepresentableWith (HoldsViaSome @Surjective) rB :=
    compositionRepresentableSurjective sv0 t0 hv0EtaleRep hv0SurjRep ht0Surj
  have hBsrcSmooth : IsRepresentableWith (HoldsViaSome @Smooth) (rB ≫ πX') :=
    smoothStackEtaleChartComp πX' hπX'Smooth ⟨AlgSpace.ofScheme.obj V, rB, hrBEtale⟩
  have hBsrcSurj : IsRepresentableWith (HoldsViaSome @Surjective) (rB ≫ πX') :=
    compositionRepresentableSurjective rB πX' hrBEtale hrBSurj hπX'Surj
  let Bsrc : SmoothAtlas X'.toSchPseudofunctor := ⟨V, rB ≫ πX', hBsrcSmooth, hBsrcSurj⟩
  let m : V ⟶ c.U := v0 ≫ snd0
  let esB : rB ≫ πW ≅ SchemeMap m :=
    (α_ sv0 t0 πW) ≪≫ Bicategory.whiskerLeftIso sv0 et0W ≪≫
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (yoneda.map v0) (yoneda.map snd0)).symm ≪≫
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_comp v0 snd0).symm)
  let BchartComm : (SchemeMap m : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack c.U).toSchPseudofunctor) ≫ c.map ≅ Bsrc.map ≫ f' :=
    ((α_ rB πX' f') ≪≫ Bicategory.whiskerLeftIso rB θZ ≪≫
      (α_ rB πW c.map).symm ≪≫ Bicategory.whiskerRightIso esB c.map).symm
  let B : RelativeDmCotangentPresentation f' :=
    { base := c
      source := Bsrc
      chartMap := m
      chartComm := BchartComm
      etaleCover := ⟨rB, Iso.refl _, esB, by
        apply Iso.ext
        change (Iso.refl (rB ≫ πX') ▷ᵢ f').hom ≫ BchartComm.inv = _
        rw [Bicategory.whiskerRightIso_hom, Iso.refl_hom, Bicategory.id_whiskerRight]
        exact Category.id_comp _, hrBEtale, hrBSurj⟩ }
  -- Map from B to A over (g, h, e).
  let γ1' : (SchemeMap k1 : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack A.source.U).toSchPseudofunctor) ≫ rA ≅ rB ≫ φ1 :=
    γ1 ≪≫ (α_ sv0 t0 φ1).symm
  let mapA_sourceComm : (SchemeMap k1 : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack A.source.U).toSchPseudofunctor) ≫ A.source.map ≅ B.source.map ≫ g :=
    Bicategory.whiskerLeftIso (SchemeMap k1) exA.symm ≪≫
      (α_ (SchemeMap k1) rA (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map)).symm ≪≫
      Bicategory.whiskerRightIso γ1' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map) ≪≫
      (α_ rB φ1 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map)) ≪≫
      Bicategory.whiskerLeftIso rB e1 ≪≫
      (α_ rB πX' g).symm
  have hmapA_chartsComm : k1 ≫ A.chartMap = m ≫ p := by
    let isoChart : (SchemeMap (k1 ≫ A.chartMap) : (schemeStack V).toSchPseudofunctor ⟶
        (schemeStack A.base.U).toSchPseudofunctor) ≅
        (SchemeMap (m ≫ p) : (schemeStack V).toSchPseudofunctor ⟶
          (schemeStack A.base.U).toSchPseudofunctor) :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
          (yoneda.map_comp k1 A.chartMap)) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map k1) (yoneda.map A.chartMap) ≪≫
        Bicategory.whiskerLeftIso (SchemeMap k1) esA.symm ≪≫
        (α_ (SchemeMap k1) rA (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.base.map)).symm ≪≫
        Bicategory.whiskerRightIso γ1' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.base.map) ≪≫
        (α_ rB φ1 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.base.map)) ≪≫
        Bicategory.whiskerLeftIso rB e2 ≪≫
        (α_ rB πW (SchemeMap p)).symm ≪≫
        Bicategory.whiskerRightIso esB (SchemeMap p) ≪≫
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map m) (yoneda.map p)).symm ≪≫
        eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
          (yoneda.map_comp m p).symm)
    have h1 := homOfStrongTrans_functorial.2.2 isoChart
    apply yoneda.map_injective
    have hL : homOfStrongTrans (SchemeMap (k1 ≫ A.chartMap) :
        (schemeStack V).toSchPseudofunctor ⟶ (schemeStack A.base.U).toSchPseudofunctor) =
        yoneda.map (k1 ≫ A.chartMap) := by
      ext b x; rfl
    have hR : homOfStrongTrans (SchemeMap (m ≫ p) :
        (schemeStack V).toSchPseudofunctor ⟶ (schemeStack A.base.U).toSchPseudofunctor) =
        yoneda.map (m ≫ p) := by
      ext b x; rfl
    rw [← hL, ← hR]
    exact h1
  let mapA : RelativeDmCotangentPresentationMap
      (X := X) (S := S) (X' := X') (S' := S') A B g h e :=
    { sourceMap := k1
      baseMap := p
      sourceComm := mapA_sourceComm
      baseComm := ep
      chartsComm := hmapA_chartsComm
      coherent :=
        relativeDmCotangent_mapA_coherent A c p g h e ep rA exA esA hAcoh φ1 e1 e2 hφ1_coh
          rB m esB k1 γ1' hmapA_chartsComm mapA_sourceComm rfl BchartComm rfl }
  -- Map from B to A' over the identity square.
  let k2 : V ⟶ A'.source.U := v0 ≫ fst0
  let mapA'_sourceComm : (SchemeMap k2 : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack A'.source.U).toSchPseudofunctor) ≫ A'.source.map ≅
      B.source.map ≫ 𝟙 X'.toSchPseudofunctor :=
    eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_comp v0 fst0)) ▷ᵢ A'.source.map ≪≫
      (show HodgeAtoms.Stack.ofPresheafHom ((yoneda.map v0) ≫ (yoneda.map fst0)) ≅ HodgeAtoms.Stack.ofPresheafHom (yoneda.map v0) ≫ HodgeAtoms.Stack.ofPresheafHom (yoneda.map fst0) from
          CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} (yoneda.map v0) (yoneda.map fst0)) ▷ᵢ A'.source.map ≪≫
      (α_ sv0 (SchemeMap fst0) A'.source.map) ≪≫
      Bicategory.whiskerLeftIso sv0 et0X'.symm ≪≫
      (α_ sv0 t0 πX').symm ≪≫
      (ρ_ (rB ≫ πX')).symm
  let mapA' : RelativeDmCotangentPresentationMap
      (X := X') (S := S') (X' := X') (S' := S') A' B
      (𝟙 X'.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
      ((Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').trans
        (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor)
          f').symm) :=
    { sourceMap := k2
      baseMap := q
      sourceComm := mapA'_sourceComm
      baseComm := eq.trans
        (Bicategory.rightUnitor (a := (schemeStack c.U).toSchPseudofunctor)
          (b := S'.toSchPseudofunctor) c.map).symm
      chartsComm := by
        change (v0 ≫ fst0) ≫ A'.chartMap = (v0 ≫ snd0) ≫ q
        simp only [fst0, snd0, Category.assoc, pullback.condition]
      coherent :=
        relativeDmCotangent_mapA'_coherent A' c q eq v0 t0 et0X' et0W ht0_coh }
  have hqFlat : AlgebraicGeometry.Flat q := by
    letI : AlgebraicGeometry.Smooth q := hqSmooth
    infer_instance
  have hMapA'Flat : AlgebraicGeometry.Flat mapA'.baseMap := by
    simpa only [mapA'] using hqFlat
  have hLift : pullback.lift mapA'.sourceMap B.chartMap mapA'.chartsComm = v0 := by
    apply pullback.hom_ext
    · simp [mapA', k2, fst0]
    · simp [mapA', B, m, snd0]
  have hMapA'Etale :
      AlgebraicGeometry.Etale (pullback.lift mapA'.sourceMap B.chartMap mapA'.chartsComm) := by
    rw [hLift]
    exact hv0Etale
  exact ⟨B, mapA, mapA', rfl, (Category.id_comp p).symm, (Category.id_comp q).symm,
    HEq.rfl, HEq.rfl, hMapA'Flat, hMapA'Etale⟩

/-- The common refinement at a fixed refined base atlas `c` with maps `p` to
`A.base` and `q` to `A'.base`: the map from `A` has base map `p`, and the map
from `A'` has flat base map and étale chart lift. -/
@[blueprint "HodgeAtoms.Stack.relativeDmCotangentCommonRefinement_exactBase"]
theorem relativeDmCotangentCommonRefinement_exactBase
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (e : @Iso (X'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
      (Bicategory.homCategory X'.toSchPseudofunctor S.toSchPseudofunctor)
      (g.vcomp f) (f'.vcomp h))
    (c : SmoothAtlas S'.toSchPseudofunctor)
    (p : c.U ⟶ A.base.U) (q : c.U ⟶ A'.base.U)
    (ep : (SchemeMap p : (schemeStack c.U).toSchPseudofunctor ⟶
      (schemeStack A.base.U).toSchPseudofunctor) ≫ A.base.map ≅ c.map ≫ h)
    (eq : (SchemeMap q : (schemeStack c.U).toSchPseudofunctor ⟶
      (schemeStack A'.base.U).toSchPseudofunctor) ≫ A'.base.map ≅ c.map)
    (hqSmooth : AlgebraicGeometry.Smooth q) :
    ∃ (B : RelativeDmCotangentPresentation f')
      (P : RelativeDmCotangentPresentationMap
        (X := X) (S := S) (X' := X') (S' := S') A B g h e)
      (F : RelativeDmCotangentPresentationMap
        (X := X') (S := S') (X' := X') (S' := S') A' B
        (𝟙 X'.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
        ((Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').trans
          (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor)
            f').symm)),
      B.base = c ∧ (∃ e : B.base.U ≅ c.U, e.hom ≫ p = P.baseMap) ∧
        AlgebraicGeometry.Flat F.baseMap ∧
          AlgebraicGeometry.Etale (pullback.lift F.sourceMap B.chartMap F.chartsComm) := by
  obtain ⟨B,P,F,hb,hp,_,_,_,hf,he⟩ :=
    relativeDmCotangentCommonRefinement_twoMaps A A' g h e c p q ep eq hqSmooth
  exact ⟨B,P,F,hb,⟨eqToIso (congrArg SmoothAtlas.U hb),hp.symm⟩,hf,he⟩

end HodgeAtoms.Stack
