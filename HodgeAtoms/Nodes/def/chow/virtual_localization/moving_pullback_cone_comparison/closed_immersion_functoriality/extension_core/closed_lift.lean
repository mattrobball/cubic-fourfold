module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_atlas_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
public import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothStackEtaleChartComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.unit_cell
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_lift
public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans



attribute [local instance] CategoryTheory.uliftCategory

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)

set_option backward.isDefEq.respectTransparency false in
/-- Base change an étale scheme cover along the pullback of a closed immersion. -/
theorem exists_cartesian_closed_refinement {X X' Z E : StackInGroupoids.{0}} {U : Scheme.{0}}
    {g : StackInGroupoids.Hom X' X} (hi : HodgeAtoms.Stack.IsClosedImmersion g)
    (πX' : StackInGroupoids.Hom Z X') (ρ : StackInGroupoids.Hom E X) (φ1 : StackInGroupoids.Hom Z E)
    (hcart : IsTwoCartesian πX' φ1 g ρ)
    (rA : StackInGroupoids.Hom (schemeStack U) E) (a : StackInGroupoids.Hom (schemeStack U) X)
    (exA : @Iso ((schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (rA.vcomp ρ) a) (hrAEtale : IsRepresentableWith (HoldsViaSome @Etale) rA)
    (hrASurj : IsRepresentableWith (HoldsViaSome @Surjective) rA) :
    ∃ (V : Scheme.{0}) (k1 : V ⟶ U) (rB : (schemeStack V).toSchPseudofunctor ⟶ Z.toSchPseudofunctor),
      Nonempty (@Iso ((schemeStack V).toSchPseudofunctor ⟶ E.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory ((schemeStackMap k1).vcomp rA) (rB.vcomp φ1)) ∧
      IsRepresentableWith (HoldsViaSome @Etale) rB ∧
      IsRepresentableWith (HoldsViaSome @Surjective) rB ∧
      IsTwoCartesian (rB.vcomp πX') (schemeStackMap k1) g a := by
  have hφ : HodgeAtoms.Stack.IsClosedImmersion φ1 :=
    (isClosedImmersion_iff_isRepresentableWith _).mpr
      (isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_swap hcart)
        ((isClosedImmersion_iff_isRepresentableWith _).mp hi))
  let atlas : SmoothAtlas (E).toSchPseudofunctor :=
    ⟨U, rA, isRepresentableWith_smooth_of_etale hrAEtale, hrASurj⟩
  obtain ⟨V, k1, _, rB, hinner, hrBEtale, hrBSurj, _⟩ :=
    HodgeAtoms.exists_isClosedImmersion_chart hφ atlas hrAEtale hrASurj
  obtain ⟨γ, _⟩ := hinner.exists_lift_isEquivalence
  let γ1' := γ.symm
  have pasted : IsTwoCartesian (rB.vcomp πX') (schemeStackMap k1) g (rA.vcomp ρ) :=
    isTwoCartesian_paste_left hcart hinner rfl rfl
  have houter := isTwoCartesian_of_iso_top_bot (Iso.refl (show (schemeStack V).toSchPseudofunctor ⟶ X'.toSchPseudofunctor from rB.vcomp πX')) exA pasted
  exact ⟨V, k1, rB, ⟨γ1'⟩, hrBEtale, hrBSurj, houter⟩

set_option backward.isDefEq.respectTransparency false in
/-- Compatible isomorphisms of projections into a scheme give a strict equality on charts. -/
theorem relativeDmCotangent_chartComm_of_lift {Z E : StackInGroupoids.{0}} {V U W : Scheme.{0}}
    (k1 : V ⟶ U) (j : U ⟶ W) (m : V ⟶ W) (p : W ⟶ W)
    (rA : (schemeStack U).toSchPseudofunctor ⟶ E.toSchPseudofunctor)
    (rB : (schemeStack V).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (φ1 : Z.toSchPseudofunctor ⟶ E.toSchPseudofunctor)
    (ρ : E.toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor)
    (πW : Z.toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor)
    (esA : rA ≫ ρ ≅ SchemeMap j) (esB : rB ≫ πW ≅ SchemeMap m)
    (γ1' : SchemeMap k1 ≫ rA ≅ rB ≫ φ1) (e2 : φ1 ≫ ρ ≅ πW ≫ SchemeMap p) :
    k1 ≫ j = m ≫ p := by
    let isoChart : (SchemeMap (k1 ≫ j) : (schemeStack V).toSchPseudofunctor ⟶
        (schemeStack W).toSchPseudofunctor) ≅
        (SchemeMap (m ≫ p) : (schemeStack V).toSchPseudofunctor ⟶
          (schemeStack W).toSchPseudofunctor) :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
          (yoneda.map_comp k1 j)) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map k1) (yoneda.map j) ≪≫
        Bicategory.whiskerLeftIso (SchemeMap k1) esA.symm ≪≫
        (α_ (SchemeMap k1) rA ρ).symm ≪≫
        Bicategory.whiskerRightIso γ1' ρ ≪≫
        (α_ rB φ1 ρ) ≪≫
        Bicategory.whiskerLeftIso rB e2 ≪≫
        (α_ rB πW (SchemeMap p)).symm ≪≫
        Bicategory.whiskerRightIso esB (SchemeMap p) ≪≫
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (yoneda.map m) (yoneda.map p)).symm ≪≫
        eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
          (yoneda.map_comp m p).symm)
    have h1 := homOfStrongTrans_functorial.2.2 isoChart
    apply yoneda.map_injective
    have hL : homOfStrongTrans (SchemeMap (k1 ≫ j) :
        (schemeStack V).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor) =
        yoneda.map (k1 ≫ j) := by
      ext b x; rfl
    have hR : homOfStrongTrans (SchemeMap (m ≫ p) :
        (schemeStack V).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor) =
        yoneda.map (m ≫ p) := by
      ext b x; rfl
    rw [← hL, ← hR]
    exact h1

set_option backward.isDefEq.respectTransparency false in
/-- Use an étale scheme cover of a base change to supply a relative cotangent presentation. -/
noncomputable def relativeDmCotangentPresentation_of_etale_cover
    {X' S : StackInGroupoids.{0}} {f' : X'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (c : SmoothAtlas S.toSchPseudofunctor) {V : Scheme.{0}}
    (rB : (schemeStack V).toSchPseudofunctor ⟶ (twoFibreProductStack f' c.map).toSchPseudofunctor)
    (hrBEtale : IsRepresentableWith (HoldsViaSome @Etale) rB)
    (hrBSurj : IsRepresentableWith (HoldsViaSome @Surjective) rB) :
    RelativeDmCotangentPresentation f' := by
  let Z : StackInGroupoids.{0} := twoFibreProductStack f' c.map
  let πX' : Z.toSchPseudofunctor ⟶ (X').toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst.{1, 0} f' c.map
  let πW : Z.toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} f' c.map
  let θZ : πX' ≫ f' ≅ πW ≫ c.map := twoFibreProductComm.{0, 1} f' c.map
  have hπX'Smooth : IsRepresentableWith (HoldsViaSome @Smooth) πX' :=
    twoFibreProductFst_isRepresentableWith f' c.map c.isSmooth
  have hπX'Surj : IsRepresentableWith (HoldsViaSome @Surjective) πX' :=
    twoFibreProductFst_isRepresentableWith f' c.map c.isSurjective
  have hBsrcSmooth : IsRepresentableWith (HoldsViaSome @Smooth) (rB ≫ πX') :=
    smoothStackEtaleChartComp πX' hπX'Smooth ⟨AlgSpace.ofScheme.obj V, rB, hrBEtale⟩
  have hBsrcSurj : IsRepresentableWith (HoldsViaSome @Surjective) (rB ≫ πX') :=
    compositionRepresentableSurjective rB πX' hrBEtale hrBSurj hπX'Surj
  let Bsrc : SmoothAtlas (X').toSchPseudofunctor := ⟨V, rB ≫ πX', hBsrcSmooth, hBsrcSurj⟩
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
  exact B

set_option backward.isDefEq.respectTransparency false in
/-- Lift a closed immersion to a Cartesian square of source atlases over the original base atlas. -/
theorem relativeDmCotangentClosedBaseLift
    {X X' S : StackInGroupoids.{0}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f) (i : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hi : HodgeAtoms.Stack.IsClosedImmersion i)
    (e : i ≫ f ≅ f' ≫ 𝟙 S.toSchPseudofunctor) :
    let u : (SchemeMap (𝟙 A.base.U) :
        (schemeStack A.base.U).toSchPseudofunctor ⟶ (schemeStack A.base.U).toSchPseudofunctor) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id A.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj A.base.U)
    let ep := Bicategory.whiskerRightIso u A.base.map ≪≫
      (Bicategory.leftUnitor (a := (schemeStack A.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) A.base.map) ≪≫ (Bicategory.rightUnitor (a := (schemeStack A.base.U).toSchPseudofunctor) (b := S.toSchPseudofunctor) A.base.map).symm
    ∃ (B : RelativeDmCotangentPresentation f')
      (P : RelativeDmCotangentPresentationMap A B (i) (𝟙 S.toSchPseudofunctor) e)
      (hB : B.base = A.base),
      P.baseMap = eqToHom (congrArg SmoothAtlas.U hB) ∧ HEq P.baseComm ep ∧
      IsTwoCartesian B.source.map (schemeStackMap P.sourceMap) (i) A.source.map := by
  intro u ep
  let c := A.base
  let p := 𝟙 A.base.U
  let h := 𝟙 S.toSchPseudofunctor
  let g : (X').toSchPseudofunctor ⟶ (X).toSchPseudofunctor := i
  rcases A.etaleCover with ⟨rA, exA, esA, hAcoh, hrAEtale, hrASurj⟩
  let Z : StackInGroupoids.{0} := twoFibreProductStack f' c.map
  let πX' : Z.toSchPseudofunctor ⟶ (X').toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst.{1, 0} f' c.map
  let πW : Z.toSchPseudofunctor ⟶ (schemeStack c.U).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} f' c.map
  let θZ : πX' ≫ f' ≅ πW ≫ c.map := twoFibreProductComm.{0, 1} f' c.map
  obtain ⟨φ1, e1, e2, hφ1_coh, hcart⟩ := cartesianLift_projection (X := X) (X' := X') (S := S) (W := schemeStack c.U) f f' c.map g e (SchemeMap p) u
  let ρ := TauCeti.Stack.twoFiberProduct.fst.{1, 0} f A.base.map
  obtain ⟨V, k1, rB, ⟨γ1'⟩, hrBEtale, hrBSurj, houter⟩ :=
    exists_cartesian_closed_refinement (Z := Z) (E := twoFibreProductStack f A.base.map)
      hi πX' ρ φ1 hcart rA A.source.map exA hrAEtale hrASurj
  let m : V ⟶ c.U := yoneda.preimage
    (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj c.U) (rB ≫ πW))
  let esB : rB ≫ πW ≅ SchemeMap m := eqToIso
    (schemeStackMap_preimage_homOfStrongTrans (W := V) (S := c.U) (rB ≫ πW)).symm
  let B := relativeDmCotangentPresentation_of_etale_cover (f' := f') c rB hrBEtale hrBSurj
  let BchartComm := B.chartComm
  let mapA_sourceComm : (SchemeMap k1 : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack A.source.U).toSchPseudofunctor) ≫ A.source.map ≅ B.source.map ≫ g :=
    Bicategory.whiskerLeftIso (SchemeMap k1) exA.symm ≪≫
      (α_ (SchemeMap k1) rA (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f A.base.map)).symm ≪≫
      Bicategory.whiskerRightIso γ1' (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f A.base.map) ≪≫
      (α_ rB φ1 (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f A.base.map)) ≪≫
      Bicategory.whiskerLeftIso rB e1 ≪≫
      (α_ rB πX' g).symm
  have hmapA_chartsComm : k1 ≫ A.chartMap = m ≫ p := by
    exact relativeDmCotangent_chartComm_of_lift (Z := Z) (E := twoFibreProductStack f A.base.map)
      k1 A.chartMap m p rA rB φ1 _ πW esA esB γ1' e2
  let mapA : RelativeDmCotangentPresentationMap
      (X := X) (S := S) (X' := X') (S' := S) A B g h e :=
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
