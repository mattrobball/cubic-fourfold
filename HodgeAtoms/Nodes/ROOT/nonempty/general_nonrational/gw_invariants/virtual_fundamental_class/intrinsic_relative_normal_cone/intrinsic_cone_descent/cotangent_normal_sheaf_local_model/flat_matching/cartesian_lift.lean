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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.unit_cell
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_change_of_first_factor_cartesian
@[expose] public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

set_option backward.isDefEq.respectTransparency false in
theorem cartesianLift_projection {X X' S W : StackInGroupoids.{u}}
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (v : W.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (e : g ≫ f ≅ f' ≫ 𝟙 S.toSchPseudofunctor)
    (b : W.toSchPseudofunctor ⟶ W.toSchPseudofunctor) (u : b ≅ 𝟙 _) :
    let h := 𝟙 S.toSchPseudofunctor
    let ep := Bicategory.whiskerRightIso u v ≪≫ (λ_ v) ≪≫ (ρ_ v).symm
    let Z : StackInGroupoids.{u} := twoFibreProductStack f' v
    let πX' : Z.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' v
    let πW : Z.toSchPseudofunctor ⟶ W.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' v
    let θZ : πX' ≫ f' ≅ πW ≫ v := twoFibreProductComm.{u, u + 1} f' v
    ∃ (φ1 : Z.toSchPseudofunctor ⟶ (twoFibreProductStack f v).toSchPseudofunctor)
      (e1 : φ1 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v ≅ πX' ≫ g)
      (e2 : φ1 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ πW ≫ b),
      (e1.hom ▷ f ≫
          ((α_ πX' g f).hom ≫ πX' ◁ e.hom ≫ (α_ πX' f' h).inv ≫
            θZ.hom ▷ h ≫ (α_ πW v h).hom ≫ πW ◁ ep.inv ≫
            (α_ πW (b) v).inv) =
        (α_ φ1 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v) f).hom ≫
          φ1 ◁ (twoFibreProductComm.{u, u + 1} f v).hom ≫
          (α_ φ1 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v) v).inv ≫
          e2.hom ▷ v) ∧
      IsTwoCartesian (A := Z) (B := X') (C := twoFibreProductStack f v)
        (D := X) πX' φ1 g
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v) := by
  intro h ep Z πX' πW θZ
  have hφ1 : ∃ (φ1 : Z.toSchPseudofunctor ⟶ (twoFibreProductStack f v).toSchPseudofunctor)
      (e1 : φ1 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v ≅ πX' ≫ g)
      (e2 : φ1 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ πW ≫ b),
      e1.hom ▷ f ≫
          ((α_ πX' g f).hom ≫ πX' ◁ e.hom ≫ (α_ πX' f' h).inv ≫
            θZ.hom ▷ h ≫ (α_ πW v h).hom ≫ πW ◁ ep.inv ≫
            (α_ πW (b) v).inv) =
        (α_ φ1 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v) f).hom ≫
          φ1 ◁ (twoFibreProductComm.{u, u + 1} f v).hom ≫
          (α_ φ1 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v) v).inv ≫
          e2.hom ▷ v := by
    let θ1 : (πX' ≫ g) ≫ f ≅ (πW ≫ b) ≫ v :=
      (α_ πX' g f) ≪≫ Bicategory.whiskerLeftIso πX' e ≪≫ (α_ πX' f' h).symm ≪≫
        Bicategory.whiskerRightIso θZ h ≪≫ (α_ πW v h) ≪≫
        Bicategory.whiskerLeftIso πW ep.symm ≪≫ (α_ πW (b) v).symm
    exact (twoFibreProduct_universal f v Z.toSchPseudofunctor).1 (πX' ≫ g) (πW ≫ b) θ1
  obtain ⟨φ1, e1, e2, hφ1_coh⟩ := hφ1
  let ρ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v
  let σ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v
  have hc := cartesianLift_unit_coherence πX' πW g f f' v (b) u φ1 ρ σ
    e θZ (twoFibreProductComm.{u, u + 1} f v) e1 e2 hφ1_coh
  have hcart := twoFibreProduct_changeOfFirstFactor_isTwoCartesian
    (X := X') (Y := X) (Z := S) (B := W)
    f' f v g (e ≪≫ ρ_ f') φ1 e1
    (e2 ≪≫ Bicategory.whiskerLeftIso πW u ≪≫ ρ_ πW) hc
  exact ⟨φ1, e1, e2, hφ1_coh, isTwoCartesian_swap hcart⟩

set_option backward.isDefEq.respectTransparency false in
theorem relativeDmCotangentCartesianBaseLift
    {X X' : Scheme.{u}} {S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom (schemeStack X) S} {f' : StackInGroupoids.Hom (schemeStack X') S}
    (A : RelativeDmCotangentPresentation f) (i : X' ⟶ X)
    (e : schemeStackMap i ≫ f ≅ f' ≫ 𝟙 S.toSchPseudofunctor) :
    let u : (SchemeMap (𝟙 A.base.U) :
        (schemeStack A.base.U).toSchPseudofunctor ⟶ (schemeStack A.base.U).toSchPseudofunctor) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id A.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj A.base.U)
    let ep := Bicategory.whiskerRightIso u A.base.map ≪≫
      (Bicategory.leftUnitor (a := (schemeStack A.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) A.base.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack A.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) A.base.map).symm
    ∃ (B : RelativeDmCotangentPresentation f')
      (P : RelativeDmCotangentPresentationMap A B (schemeStackMap i) (𝟙 S.toSchPseudofunctor) e)
      (hB : B.base = A.base),
      P.baseMap = eqToHom (congrArg SmoothAtlas.U hB) ∧ HEq P.baseComm ep ∧
      IsTwoCartesian B.source.map (schemeStackMap P.sourceMap) (schemeStackMap i) A.source.map := by
  intro u ep
  let c := A.base
  let p := 𝟙 A.base.U
  let h := 𝟙 S.toSchPseudofunctor
  let g : (schemeStack X').toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor := schemeStackMap i
  rcases A.etaleCover with ⟨rA, exA, esA, hAcoh, hrAEtale, hrASurj⟩
  let Z : StackInGroupoids.{u} := twoFibreProductStack f' c.map
  let πX' : Z.toSchPseudofunctor ⟶ (schemeStack X').toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' c.map
  let πW : Z.toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' c.map
  let θZ : πX' ≫ f' ≅ πW ≫ c.map := twoFibreProductComm.{u, u + 1} f' c.map
  obtain ⟨φ1, e1, e2, hφ1_coh, hcart⟩ := cartesianLift_projection (X := schemeStack X) (X' := schemeStack X') (S := S) (W := schemeStack c.U) f f' c.map g e (SchemeMap p) u
  let ρ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map
  obtain ⟨V, k1, rB, ⟨γ1'⟩, hrBEtale, hrBSurj, houter⟩ :=
    exists_cartesian_scheme_refinement (Z := Z) (E := twoFibreProductStack f A.base.map)
      i πX' ρ φ1 hcart rA A.source.map exA hrAEtale hrASurj
  have hπX'Smooth : IsRepresentableWith (HoldsViaSome @Smooth) πX' :=
    twoFibreProductFst_isRepresentableWith f' c.map c.isSmooth
  have hπX'Surj : IsRepresentableWith (HoldsViaSome @Surjective) πX' :=
    twoFibreProductFst_isRepresentableWith f' c.map c.isSurjective
  have hBsrcSmooth : IsRepresentableWith (HoldsViaSome @Smooth) (rB ≫ πX') :=
    smoothStackEtaleChartComp πX' hπX'Smooth ⟨AlgSpace.ofScheme.obj V, rB, hrBEtale⟩
  have hBsrcSurj : IsRepresentableWith (HoldsViaSome @Surjective) (rB ≫ πX') :=
    compositionRepresentableSurjective rB πX' hrBEtale hrBSurj hπX'Surj
  let Bsrc : SmoothAtlas (schemeStack X').toSchPseudofunctor := ⟨V, rB ≫ πX', hBsrcSmooth, hBsrcSurj⟩
  let m : V ⟶ c.U := yoneda.preimage
    (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj c.U) (rB ≫ πW))
  let esB : rB ≫ πW ≅ SchemeMap m := eqToIso
    (schemeStackMap_preimage_homOfStrongTrans (W := V) (S := c.U) (rB ≫ πW)).symm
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
      (X := schemeStack X) (S := S) (X' := schemeStack X') (S' := S) A B g h e :=
    { sourceMap := k1
      baseMap := p
      sourceComm := mapA_sourceComm
      baseComm := ep
      chartsComm := hmapA_chartsComm
      coherent :=
        relativeDmCotangent_mapA_coherent A c p g h e ep rA exA esA hAcoh φ1 e1 e2 hφ1_coh
          rB m esB k1 γ1' hmapA_chartsComm mapA_sourceComm rfl BchartComm rfl }
  exact ⟨B, mapA, rfl, rfl, HEq.rfl, houter⟩

end HodgeAtoms.Stack
