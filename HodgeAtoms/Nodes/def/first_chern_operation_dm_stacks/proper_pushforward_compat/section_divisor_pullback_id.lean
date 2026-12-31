module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.isInvertible_rationalSectionPullbackTarget
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_map_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_map_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullbackUnit.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackIdIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalExteriorPushforward

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u w

/-- Abstract adjunction lemma: for two endoadjunctions `adj : L ⊣ R` and `adj' : L' ⊣ R'` with
isomorphisms `eTwo : R' ≅ R` and `eId : R' ≅ 𝟭 𝒞`, the transpose of the composite left-adjoint
isomorphism `(conjugateIsoEquiv adj' adj).symm eTwo ≪≫ adj'.leftAdjointIdIso eId` under `adj`
is `eId.inv ≫ eTwo.hom`. -/
private theorem adjunction_id_two_homEquiv
    {𝒞 : Type*} [Category* 𝒞]
    {L L' R R' : 𝒞 ⥤ 𝒞}
    (adj : L ⊣ R) (adj' : L' ⊣ R')
    (eTwo : R' ≅ R) (eId : R' ≅ 𝟭 𝒞) (M : 𝒞) :
    adj.unit.app M ≫ R.map (((conjugateIsoEquiv adj' adj).symm eTwo ≪≫
      adj'.leftAdjointIdIso eId).hom.app M) =
      eId.inv.app M ≫ eTwo.hom.app M := by
  have hTwo : adj.unit.app M ≫ R.map (((conjugateIsoEquiv adj' adj).symm eTwo).hom.app M) =
      adj'.unit.app M ≫ eTwo.hom.app (L'.obj M) := by
    have h := unit_conjugateEquiv adj' adj ((conjugateIsoEquiv adj' adj).symm eTwo).hom M
    have hconj : conjugateEquiv adj' adj ((conjugateIsoEquiv adj' adj).symm eTwo).hom =
        eTwo.hom :=
      (conjugateEquiv adj' adj).apply_symm_apply eTwo.hom
    rw [hconj] at h
    exact h.symm
  have hId : adj'.unit.app M ≫ R'.map ((adj'.leftAdjointIdIso eId).hom.app M) =
      eId.inv.app M := by
    have hnat := adj'.unit.naturality (eId.inv.app M)
    simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
    rw [Adjunction.leftAdjointIdIso_hom_app, R'.map_comp, ← Category.assoc, ← hnat,
      Category.assoc, adj'.right_triangle_components, Category.comp_id]
  simp only [Iso.trans_hom, NatTrans.comp_app]
  rw [R.map_comp, ← Category.assoc, hTwo, Category.assoc,
    ← eTwo.hom.naturality ((adj'.leftAdjointIdIso eId).hom.app M),
    ← Category.assoc, hId]
  rfl

/-- For a ringed-topos morphism `ρ : R → R` equipped with an isomorphism `t : ρ ≅ id` to the
identity morphism, the transpose of `modulePullbackTwoIso t ≪≫ modulePullbackIdIso R` under
`modulePullbackDirectImageAdjunction` is `moduleDirectImageIdIso.inv ≫ moduleDirectImageTwoIso.hom`. -/
private theorem modulePullback_id_homEquiv
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}}
    {ρ : CategoryTheory.Sheaf.RingedToposMorphism R R}
    (t : CategoryTheory.Sheaf.RingedToposMorphism.Iso ρ
      (CategoryTheory.Sheaf.RingedToposMorphism.id R))
    (M : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R)) :
    (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction R R ρ).unit.app M ≫
      (CategoryTheory.Sheaf.moduleDirectImage ρ).map
        ((CategoryTheory.Sheaf.modulePullbackTwoIso.{w} t ≪≫
          CategoryTheory.Sheaf.modulePullbackIdIso.{w} R).hom.app M) =
      (CategoryTheory.Sheaf.moduleDirectImageIdIso R).inv.app M ≫
        (CategoryTheory.Sheaf.moduleDirectImageTwoIso t).hom.app M := by
  rw [CategoryTheory.Sheaf.modulePullbackTwoIso_def, CategoryTheory.Sheaf.modulePullbackIdIso_def]
  exact adjunction_id_two_homEquiv
    (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction R R ρ)
    (CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction R R
      (CategoryTheory.Sheaf.RingedToposMorphism.id R))
    (CategoryTheory.Sheaf.moduleDirectImageTwoIso t)
    (CategoryTheory.Sheaf.moduleDirectImageIdIso R) M

/-- For a ringed-topos morphism `ρ : R → R` equipped with an isomorphism `t : ρ ≅ id` to the
identity morphism and an inverse-image comparison `α : ρ.geometric.L ≅ 𝟭 _` inducing `t.beta`,
the extension-of-scalars unit at a sheaf of `R`-modules `M` followed by the underlying map of
`modulePullbackTwoIso t ≪≫ modulePullbackIdIso R` agrees with `α.hom`. -/
private theorem pullbackUnit_comp_id_iso_eq
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}}
    {ρ : CategoryTheory.Sheaf.RingedToposMorphism R R}
    (t : CategoryTheory.Sheaf.RingedToposMorphism.Iso ρ
      (CategoryTheory.Sheaf.RingedToposMorphism.id R))
    (α : ρ.geometric.L ≅ 𝟭 _)
    (hβ : t.toGeometricIso.beta =
      conjugateIsoEquiv ρ.geometric.adj Adjunction.id α.symm)
    (M : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf R)) :
    let U := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
    let Uinv := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf ((CategoryTheory.Sheaf.ringedInverseImage ρ.geometric).obj R)) ⋙
      sheafCompose J (CategoryTheory.forget AddCommGrpCat.{w})
    letI : (PresheafOfModules.pushforward (F := 𝟭 C)
        (CategoryTheory.Sheaf.modulePullbackRingMap ρ).hom).IsRightAdjoint :=
      Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
        (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 C)
          (CategoryTheory.Sheaf.modulePullbackRingMap ρ).hom)
    letI : (SheafOfModules.pushforward
        (CategoryTheory.Sheaf.modulePullbackRingMap ρ)).IsRightAdjoint :=
      (SheafOfModules.PullbackConstruction.adjunction (F := 𝟭 C) (J := J) (K := J)
        (CategoryTheory.Sheaf.modulePullbackRingMap ρ)).isRightAdjoint
    let u : ρ.geometric.L.obj (U.obj M) ⟶
        Uinv.obj ((SheafOfModules.pushforward
          (CategoryTheory.Sheaf.modulePullbackRingMap ρ)).obj
          ((CategoryTheory.Sheaf.modulePullback R R ρ).obj M)) :=
      Uinv.map ((SheafOfModules.pullbackPushforwardAdjunction
        (CategoryTheory.Sheaf.modulePullbackRingMap ρ)).unit.app
        ((CategoryTheory.Sheaf.moduleInverseImage ρ.geometric R).obj M))
    let m := U.map ((CategoryTheory.Sheaf.modulePullbackTwoIso.{w} t ≪≫
        CategoryTheory.Sheaf.modulePullbackIdIso.{w} R).hom.app M)
    u ≫ eqToHom (show Uinv.obj ((SheafOfModules.pushforward
        (CategoryTheory.Sheaf.modulePullbackRingMap ρ)).obj
        ((CategoryTheory.Sheaf.modulePullback R R ρ).obj M)) =
      U.obj ((CategoryTheory.Sheaf.modulePullback R R ρ).obj M) from rfl) ≫ m =
      α.hom.app (U.obj M) := by
  intro U Uinv
  let adjρ := CategoryTheory.Sheaf.modulePullbackDirectImageAdjunction R R ρ
  let θ := (CategoryTheory.Sheaf.modulePullbackTwoIso.{w} t ≪≫
    CategoryTheory.Sheaf.modulePullbackIdIso.{w} R).hom.app M
  have hHomEq : adjρ.unit.app M ≫ (CategoryTheory.Sheaf.moduleDirectImage ρ).map θ =
      (CategoryTheory.Sheaf.moduleDirectImageIdIso R).inv.app M ≫
        (CategoryTheory.Sheaf.moduleDirectImageTwoIso t).hom.app M :=
    modulePullback_id_homEquiv t M
  -- Step 2: Apply the underlying sheaf-of-types functor `U`.
  have hRHS_id : ∀ (V : Cᵒᵖ) (x : (U.obj M).obj.obj V),
      (U.map ((CategoryTheory.Sheaf.moduleDirectImageIdIso R).inv.app M)).hom.app V x = x := by
    intro V x
    have hcomp := (U.map_comp ((CategoryTheory.Sheaf.moduleDirectImageIdIso R).inv.app M)
      ((CategoryTheory.Sheaf.moduleDirectImageIdIso R).hom.app M)).symm
    rw [Iso.inv_hom_id_app, U.map_id] at hcomp
    have h1 : (U.map ((CategoryTheory.Sheaf.moduleDirectImageIdIso R).hom.app M)).hom.app V
        ((U.map ((CategoryTheory.Sheaf.moduleDirectImageIdIso R).inv.app M)).hom.app V x) = x :=
      congrArg (fun f => f.hom.app V x) hcomp
    have hhom : (U.map ((CategoryTheory.Sheaf.moduleDirectImageIdIso R).hom.app M)).hom.app V
        ((U.map ((CategoryTheory.Sheaf.moduleDirectImageIdIso R).inv.app M)).hom.app V x) =
        (U.map ((CategoryTheory.Sheaf.moduleDirectImageIdIso R).inv.app M)).hom.app V x :=
      congrArg (fun f => f.hom.app V
        ((U.map ((CategoryTheory.Sheaf.moduleDirectImageIdIso R).inv.app M)).hom.app V x))
        (CategoryTheory.Sheaf.moduleDirectImageIdIso_hom_app_underlying R M)
    exact hhom.symm.trans h1
  have hRHS_two : ∀ (V : Cᵒᵖ) (x : (U.obj ((CategoryTheory.Sheaf.moduleDirectImage
        (CategoryTheory.Sheaf.RingedToposMorphism.id R)).obj M)).obj.obj V),
      (U.map ((CategoryTheory.Sheaf.moduleDirectImageTwoIso t).hom.app M)).hom.app V x =
        (t.toGeometricIso.beta.inv.app (U.obj M)).hom.app V x := by
    intro V x
    have hinv_u : (U.map ((CategoryTheory.Sheaf.moduleDirectImageTwoIso t).inv.app M)).hom.app V
        ((U.map ((CategoryTheory.Sheaf.moduleDirectImageTwoIso t).hom.app M)).hom.app V x) =
        (t.toGeometricIso.beta.hom.app (U.obj M)).hom.app V
        ((U.map ((CategoryTheory.Sheaf.moduleDirectImageTwoIso t).hom.app M)).hom.app V x) :=
      congrArg (fun f => f.hom.app V
        ((U.map ((CategoryTheory.Sheaf.moduleDirectImageTwoIso t).hom.app M)).hom.app V x))
        (CategoryTheory.Sheaf.moduleDirectImageTwoIso_inv_app_underlying t M)
    have hcomp := (U.map_comp ((CategoryTheory.Sheaf.moduleDirectImageTwoIso t).hom.app M)
      ((CategoryTheory.Sheaf.moduleDirectImageTwoIso t).inv.app M)).symm
    rw [Iso.hom_inv_id_app, U.map_id] at hcomp
    have h1 : (U.map ((CategoryTheory.Sheaf.moduleDirectImageTwoIso t).inv.app M)).hom.app V
        ((U.map ((CategoryTheory.Sheaf.moduleDirectImageTwoIso t).hom.app M)).hom.app V x) = x :=
      congrArg (fun f => f.hom.app V x) hcomp
    have h2 : (t.toGeometricIso.beta.hom.app (U.obj M)).hom.app V
        ((U.map ((CategoryTheory.Sheaf.moduleDirectImageTwoIso t).hom.app M)).hom.app V x) = x :=
      hinv_u.symm.trans h1
    have h3 := congrArg ((t.toGeometricIso.beta.inv.app (U.obj M)).hom.app V) h2
    have hcancel : (t.toGeometricIso.beta.inv.app (U.obj M)).hom.app V
        ((t.toGeometricIso.beta.hom.app (U.obj M)).hom.app V
          ((U.map ((CategoryTheory.Sheaf.moduleDirectImageTwoIso t).hom.app M)).hom.app V x)) =
        (U.map ((CategoryTheory.Sheaf.moduleDirectImageTwoIso t).hom.app M)).hom.app V x :=
      congrArg (fun f => f.hom.app V
        ((U.map ((CategoryTheory.Sheaf.moduleDirectImageTwoIso t).hom.app M)).hom.app V x))
        (Iso.hom_inv_id_app t.toGeometricIso.beta (U.obj M))
    exact hcancel.symm.trans h3
  have hU_rhs : U.map ((CategoryTheory.Sheaf.moduleDirectImageIdIso R).inv.app M ≫
        (CategoryTheory.Sheaf.moduleDirectImageTwoIso t).hom.app M) =
      t.toGeometricIso.beta.inv.app (U.obj M) := by
    ext V x
    have hcomp : (U.map ((CategoryTheory.Sheaf.moduleDirectImageIdIso R).inv.app M ≫
        (CategoryTheory.Sheaf.moduleDirectImageTwoIso t).hom.app M)).hom.app V x =
      (U.map ((CategoryTheory.Sheaf.moduleDirectImageTwoIso t).hom.app M)).hom.app V
        ((U.map ((CategoryTheory.Sheaf.moduleDirectImageIdIso R).inv.app M)).hom.app V x) :=
      congrArg (fun f => f.hom.app V x)
        (U.map_comp ((CategoryTheory.Sheaf.moduleDirectImageIdIso R).inv.app M)
          ((CategoryTheory.Sheaf.moduleDirectImageTwoIso t).hom.app M))
    exact hcomp.trans ((hRHS_two V _).trans
      (congrArg ((t.toGeometricIso.beta.inv.app (U.obj M)).hom.app V) (hRHS_id V x)))
  -- Step 3: Unpack `U.map (adjρ.unit.app M)` via `modulePullbackDirectImageUnitApp_eq`.
  letI : (PresheafOfModules.pushforward (F := 𝟭 C)
      (CategoryTheory.Sheaf.modulePullbackRingMap ρ).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 C)
        (CategoryTheory.Sheaf.modulePullbackRingMap ρ).hom)
  letI : (SheafOfModules.pushforward
      (CategoryTheory.Sheaf.modulePullbackRingMap ρ)).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction (F := 𝟭 C) (J := J) (K := J)
      (CategoryTheory.Sheaf.modulePullbackRingMap ρ)).isRightAdjoint
  let u : ρ.geometric.L.obj (U.obj M) ⟶
      Uinv.obj ((SheafOfModules.pushforward
        (CategoryTheory.Sheaf.modulePullbackRingMap ρ)).obj
        ((CategoryTheory.Sheaf.modulePullback R R ρ).obj M)) :=
    Uinv.map ((SheafOfModules.pullbackPushforwardAdjunction
      (CategoryTheory.Sheaf.modulePullbackRingMap ρ)).unit.app
      ((CategoryTheory.Sheaf.moduleInverseImage ρ.geometric R).obj M))
  have hEqPull : Uinv.obj ((SheafOfModules.pushforward
        (CategoryTheory.Sheaf.modulePullbackRingMap ρ)).obj
        ((CategoryTheory.Sheaf.modulePullback R R ρ).obj M)) =
      U.obj ((CategoryTheory.Sheaf.modulePullback R R ρ).obj M) := rfl
  have hUnitSplit : U.map ((CategoryTheory.Sheaf.modulePullbackCompAdjunction R R ρ).unit.app M) =
      ρ.geometric.adj.unit.app (U.obj M) ≫ ρ.geometric.R.map u := by
    have hcomp : (CategoryTheory.Sheaf.modulePullbackCompAdjunction R R ρ).unit.app M =
        (CategoryTheory.Sheaf.moduleInverseImageDirectImageAdjunction ρ).unit.app M ≫
          (CategoryTheory.Sheaf.moduleDirectImage
            { geometric := ρ.geometric, structureMap := 𝟙 _ }).map
            ((SheafOfModules.pullbackPushforwardAdjunction
              (CategoryTheory.Sheaf.modulePullbackRingMap ρ)).unit.app
              ((CategoryTheory.Sheaf.moduleInverseImage ρ.geometric R).obj M)) := by
      unfold CategoryTheory.Sheaf.modulePullbackCompAdjunction
      exact Adjunction.comp_unit_app _ _ M
    have h1 : U.map ((CategoryTheory.Sheaf.moduleInverseImageDirectImageAdjunction ρ).unit.app M) =
        ρ.geometric.adj.unit.app (U.obj M) := rfl
    have h2 : U.map ((CategoryTheory.Sheaf.moduleDirectImage
          { geometric := ρ.geometric, structureMap := 𝟙 _ }).map
          ((SheafOfModules.pullbackPushforwardAdjunction
            (CategoryTheory.Sheaf.modulePullbackRingMap ρ)).unit.app
            ((CategoryTheory.Sheaf.moduleInverseImage ρ.geometric R).obj M))) =
        ρ.geometric.R.map u := by
      ext V x
      rfl
    exact (congrArg U.map hcomp).trans ((U.map_comp _ _).trans (congrArg₂ (· ≫ ·) h1 h2))
  have hU_eqToHom : U.map (eqToHom (CategoryTheory.Sheaf.modulePullbackDirectImageComparisonObj ρ
        ((CategoryTheory.Sheaf.modulePullback R R ρ).obj M))) =
      ρ.geometric.R.map (eqToHom hEqPull) := by
    simp only [eqToHom_map]
    rfl
  have hdm : U.map ((CategoryTheory.Sheaf.moduleDirectImage ρ).map θ) =
      ρ.geometric.R.map (U.map θ) := by
    ext V x
    rfl
  have hU_lhs : U.map (adjρ.unit.app M ≫ (CategoryTheory.Sheaf.moduleDirectImage ρ).map θ) =
      ρ.geometric.adj.unit.app (U.obj M) ≫
        ρ.geometric.R.map (u ≫ eqToHom hEqPull ≫ U.map θ) := by
    have hunit : adjρ.unit.app M =
        (CategoryTheory.Sheaf.modulePullbackCompAdjunction R R ρ).unit.app M ≫
          eqToHom (CategoryTheory.Sheaf.modulePullbackDirectImageComparisonObj ρ
            ((CategoryTheory.Sheaf.modulePullback R R ρ).obj M)) :=
      CategoryTheory.Sheaf.modulePullbackDirectImageUnitApp_eq R R ρ M
    have hstep1 : U.map (adjρ.unit.app M ≫ (CategoryTheory.Sheaf.moduleDirectImage ρ).map θ) =
        U.map (adjρ.unit.app M) ≫ U.map ((CategoryTheory.Sheaf.moduleDirectImage ρ).map θ) :=
      U.map_comp _ _
    have hstep2 : U.map (adjρ.unit.app M) =
        U.map ((CategoryTheory.Sheaf.modulePullbackCompAdjunction R R ρ).unit.app M) ≫
          U.map (eqToHom (CategoryTheory.Sheaf.modulePullbackDirectImageComparisonObj ρ
            ((CategoryTheory.Sheaf.modulePullback R R ρ).obj M))) :=
      (congrArg U.map hunit).trans (U.map_comp
        ((CategoryTheory.Sheaf.modulePullbackCompAdjunction R R ρ).unit.app M)
        (eqToHom (CategoryTheory.Sheaf.modulePullbackDirectImageComparisonObj ρ
          ((CategoryTheory.Sheaf.modulePullback R R ρ).obj M))))
    have hstep3 : ρ.geometric.R.map u ≫ ρ.geometric.R.map (eqToHom hEqPull) =
        ρ.geometric.R.map (u ≫ eqToHom hEqPull) :=
      (ρ.geometric.R.map_comp u (eqToHom hEqPull)).symm
    have hstep4 : ρ.geometric.R.map (u ≫ eqToHom hEqPull) ≫ ρ.geometric.R.map (U.map θ) =
        ρ.geometric.R.map (u ≫ eqToHom hEqPull ≫ U.map θ) :=
      ((ρ.geometric.R.map_comp (u ≫ eqToHom hEqPull) (U.map θ)).symm).trans
        (congrArg ρ.geometric.R.map (Category.assoc u (eqToHom hEqPull) (U.map θ)))
    have hassoc : ∀ {A B C D : Sheaf J (Type w)}
        (p : A ⟶ B) (q : B ⟶ C) (r : C ⟶ D),
        ((p ≫ q) ≫ r) = p ≫ (q ≫ r) := fun p q r => Category.assoc p q r
    rw [hstep1, hstep2, hUnitSplit, hU_eqToHom, hdm]
    calc ((ρ.geometric.adj.unit.app (U.obj M) ≫ ρ.geometric.R.map u) ≫
            ρ.geometric.R.map (eqToHom hEqPull)) ≫ ρ.geometric.R.map (U.map θ)
        = (ρ.geometric.adj.unit.app (U.obj M) ≫
            (ρ.geometric.R.map u ≫ ρ.geometric.R.map (eqToHom hEqPull))) ≫
            ρ.geometric.R.map (U.map θ) :=
          congrArg (· ≫ ρ.geometric.R.map (U.map θ)) (hassoc _ _ _)
      _ = ρ.geometric.adj.unit.app (U.obj M) ≫
            ((ρ.geometric.R.map u ≫ ρ.geometric.R.map (eqToHom hEqPull)) ≫
              ρ.geometric.R.map (U.map θ)) := by
          rw [hassoc]
      _ = ρ.geometric.adj.unit.app (U.obj M) ≫
            ρ.geometric.R.map (u ≫ eqToHom hEqPull ≫ U.map θ) := by
          rw [hstep3, hstep4]
  have hCombined : ρ.geometric.adj.unit.app (U.obj M) ≫
        ρ.geometric.R.map (u ≫ eqToHom hEqPull ≫ U.map θ) =
      t.toGeometricIso.beta.inv.app (U.obj M) := by
    rw [← hU_lhs, hHomEq, hU_rhs]
  -- Step 4: Take the mate under `ρ.geometric.adj`.
  have hMate := congrArg (fun f => ρ.geometric.L.map f ≫ ρ.geometric.adj.counit.app (U.obj M))
    hCombined
  have hMateL : ρ.geometric.L.map (ρ.geometric.adj.unit.app (U.obj M) ≫
        ρ.geometric.R.map (u ≫ eqToHom hEqPull ≫ U.map θ)) ≫
        ρ.geometric.adj.counit.app (U.obj M) =
      u ≫ eqToHom hEqPull ≫ U.map θ := by
    let g : ρ.geometric.L.obj (U.obj M) ⟶ U.obj M := u ≫ eqToHom hEqPull ≫ U.map θ
    have hnat : ρ.geometric.L.map (ρ.geometric.R.map g) ≫
        ρ.geometric.adj.counit.app (U.obj M) =
        ρ.geometric.adj.counit.app (ρ.geometric.L.obj (U.obj M)) ≫ g := by
      simpa only [Functor.comp_map, Functor.id_map] using
        ρ.geometric.adj.counit.naturality g
    rw [ρ.geometric.L.map_comp, Category.assoc, hnat, ← Category.assoc,
      ρ.geometric.adj.left_triangle_components (U.obj M)]
    exact Category.id_comp g
  have hMateR : ρ.geometric.L.map (t.toGeometricIso.beta.inv.app (U.obj M)) ≫
        ρ.geometric.adj.counit.app (U.obj M) =
      α.hom.app (U.obj M) := by
    have hβinv : t.toGeometricIso.beta.inv =
        conjugateEquiv Adjunction.id ρ.geometric.adj α.hom := by
      rw [hβ]
      rfl
    have hc : ρ.geometric.L.map ((conjugateEquiv Adjunction.id ρ.geometric.adj α.hom).app
          (U.obj M)) ≫ ρ.geometric.adj.counit.app (U.obj M) =
        α.hom.app (U.obj M) ≫ Adjunction.id.counit.app (U.obj M) :=
      conjugateEquiv_counit Adjunction.id ρ.geometric.adj α.hom (U.obj M)
    rw [hβinv]
    exact hc.trans (Category.comp_id _)
  exact hMateL.symm.trans (hMate.trans hMateR)

/-- Cancelling restriction of scalars along the inverse and forward directions of
`structureSheafComparison X` yields an isomorphism with the original sheaf of modules,
identity on underlying sections. -/
private noncomputable def structureSheafComparisonCancelIso
    (X : StackInGroupoids.{u})
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) :
    (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).obj F) ≅ F :=
  Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
    (structureSheafComparison X).inv
    (structureSheafComparison X).hom
    (structureSheafComparison X).inv_hom_id
    F

/-- The canonical isomorphism `id^* F ≅ F` for a sheaf of modules on a Deligne-Mumford stack. -/
private noncomputable def rationalSectionPullbackIdIso
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) :
    rationalSectionPullbackTarget (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
      hX hX F ≅ F :=
  (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).mapIso
    ((CategoryTheory.Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposIdentityIso X hX) ≪≫
      CategoryTheory.Sheaf.modulePullbackIdIso.{u + 1}
        (structureSheafCommRing X.toSchPseudofunctor)).app
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).obj F)) ≪≫
  structureSheafComparisonCancelIso X F

/-- Pulling a rational section back along the identity morphism of a Deligne-Mumford stack
agrees with transporting it along `(rationalSectionPullbackIdIso hX F).symm`. -/
private theorem rationalSectionPullback_id_eq_mapIso
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (F : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points X)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology X) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp t (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)) x)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A))
    (s : rationalSection X F) :
    rationalSectionPullback (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX F
      fPts hfPts hfPtsEq hPullDense s =
      rationalSectionMapIso (rationalSectionPullbackIdIso hX F).symm s := by
  let φId : StackInGroupoids.Hom X X := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
  let ρ := inducedEtaleRingedToposMorphism φId hX hX
  let M := (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom).obj F
  let eId := rationalSectionPullbackIdIso hX F
  have hfPts_id : fPts = id :=
    (points_map_continuous_existsUnique φId).unique ⟨hfPts, hfPtsEq⟩
      ⟨@continuous_id _ (dmFiniteTypeProperStacks.pointsTopology X), fun _ _ _ => rfl⟩
  have hUnitId := pullbackUnit_comp_id_iso_eq (etaleRingedToposIdentityIso X hX)
    (etaleIdentityInverseImageIso hX)
    (CategoryTheory.Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections
      (f := ρ.geometric)
      (g := (CategoryTheory.Sheaf.RingedToposMorphism.id
        (structureSheafCommRing X.toSchPseudofunctor)).geometric)
      (etaleIdentityInverseImageIso hX)).2 M
  have hPullEqMap : rationalSectionMapIso eId
      (rationalSectionPullback φId hX hX F fPts hfPts hfPtsEq hPullDense s) = s := by
    refine rationalSection.inductionOn s (fun r => ?_)
    have hPullMk : rationalSectionPullback φId hX hX F fPts hfPts hfPtsEq hPullDense
          (rationalSection.mk r) =
        rationalSection.mk (rationalSectionRepresentative.pullback φId hX hX F
          fPts hfPts hfPtsEq hPullDense r) := by
      simp only [rationalSectionPullback, rationalSection.lift_mk]
    rw [hPullMk, rationalSectionMapIso_mk]
    apply rationalSection.sound
    let hMem : ∀ x, x ∈ r.1.1 →
        x ∈ (rationalSectionRepresentative.pullback φId hX hX F
          fPts hfPts hfPtsEq hPullDense r).1.1 ∧ x ∈ r.1.1 :=
      fun x hx => ⟨by simpa [rationalSectionRepresentative.pullback, hfPts_id] using hx, hx⟩
    refine ⟨r.1, hMem, fun V => ?_⟩
    let w := op V.unop.1
    let H := inverseImage_denseOpenSubterminal_unique φId hX hX fPts hfPtsEq
      r.1.1 r.1.2.1
    let HV : Unique ((ρ.geometric.L.obj
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (denseOpenSubterminal X r.1.1))).obj.obj w) :=
      Classical.choice (H V.unop.1 (fun T g t => by simpa [hfPts_id] using V.unop.2 T g t))
    let subA := (presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
      (denseOpenSubterminal X r.1.1)
    let Uinv := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        ((CategoryTheory.Sheaf.ringedInverseImage ρ.geometric).obj
          (structureSheafCommRing X.toSchPseudofunctor))) ⋙
      sheafCompose (etaleTopology X.toSchPseudofunctor) (CategoryTheory.forget AddCommGrpCat.{u + 1})
    let UM := (sheafCompose (etaleTopology X.toSchPseudofunctor)
        (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj
      ((SheafOfModules.toSheaf _).obj M)
    let zDef : (ρ.geometric.L.obj subA).obj.obj w := HV.default
    let gSec := rationalSectionRepresentative.toSheafHom hX F r
    let y : (ρ.geometric.L.obj UM).obj.obj w := (ρ.geometric.L.map gSec).hom.app w zDef
    have hVmem : ∀ (T : Scheme.{u}) (g : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ V.unop.1.V)
        (t : T), dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) V.unop.1.v) t ∈
        (rationalSectionRepresentative.pullback φId hX hX F
          fPts hfPts hfPtsEq hPullDense r).1.1 :=
      fun T g t => by simpa [rationalSectionRepresentative.pullback, hfPts_id] using V.unop.2 T g t
    have hLHS : (eId.hom.val.app w).hom
        ((rationalSectionRepresentative.pullback φId hX hX F
          fPts hfPts hfPtsEq hPullDense r).2.1 (op ⟨V.unop.1, hVmem⟩)) =
        ((etaleIdentityInverseImageIso hX).hom.app UM).hom.app w y := by
      have hpr : (rationalSectionRepresentative.pullback φId hX hX F
          fPts hfPts hfPtsEq hPullDense r).2.1 (op ⟨V.unop.1, hVmem⟩) =
          (rationalSectionPullbackUnit φId hX hX F).app w y := rfl
      have h1 : (eId.hom.val.app w).hom
          ((rationalSectionPullbackUnit φId hX hX F).app w y) =
          (((CategoryTheory.Sheaf.modulePullbackTwoIso.{u + 1}
              (etaleRingedToposIdentityIso X hX) ≪≫
            CategoryTheory.Sheaf.modulePullbackIdIso.{u + 1}
              (structureSheafCommRing X.toSchPseudofunctor)).hom.app M).val.app w).hom
            ((rationalSectionPullbackUnit φId hX hX F).app w y) := rfl
      rw [hpr]
      refine h1.trans ?_
      letI : (PresheafOfModules.pushforward (F := 𝟭 _)
          (CategoryTheory.Sheaf.modulePullbackRingMap ρ).hom).IsRightAdjoint :=
        Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
          (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _)
            (CategoryTheory.Sheaf.modulePullbackRingMap ρ).hom)
      letI : (SheafOfModules.pushforward
          (CategoryTheory.Sheaf.modulePullbackRingMap ρ)).IsRightAdjoint :=
        (SheafOfModules.PullbackConstruction.adjunction (F := 𝟭 _)
          (J := etaleTopology X.toSchPseudofunctor)
          (K := etaleTopology X.toSchPseudofunctor)
          (CategoryTheory.Sheaf.modulePullbackRingMap ρ)).isRightAdjoint
      have hbridge : (rationalSectionPullbackUnit φId hX hX F).app w y =
          (Uinv.map ((SheafOfModules.pullbackPushforwardAdjunction
              (CategoryTheory.Sheaf.modulePullbackRingMap ρ)).unit.app
              ((CategoryTheory.Sheaf.moduleInverseImage ρ.geometric
                (structureSheafCommRing X.toSchPseudofunctor)).obj M))).hom.app w y := by
        rw [rationalSectionPullbackUnit_eq]
        rfl
      rw [hbridge]
      exact congrArg (fun f => f.hom.app w y) hUnitId
    have hnat : ((etaleIdentityInverseImageIso hX).hom.app UM).hom.app w
          ((ρ.geometric.L.map gSec).hom.app w zDef) =
        gSec.hom.app w (((etaleIdentityInverseImageIso hX).hom.app subA).hom.app w zDef) :=
      congrArg (fun f => f.hom.app w zDef)
        ((etaleIdentityInverseImageIso hX).hom.naturality gSec)
    have hSub : Subsingleton (subA.obj.obj w) := by
      constructor
      intro x y
      have hinvx : (((etaleIdentityInverseImageIso hX).hom.app subA).hom.app w)
          (((etaleIdentityInverseImageIso hX).inv.app subA).hom.app w x) = x :=
        congrArg (fun f => f.hom.app w x)
          ((etaleIdentityInverseImageIso hX).inv_hom_id_app subA)
      have hinvy : (((etaleIdentityInverseImageIso hX).hom.app subA).hom.app w)
          (((etaleIdentityInverseImageIso hX).inv.app subA).hom.app w y) = y :=
        congrArg (fun f => f.hom.app w y)
          ((etaleIdentityInverseImageIso hX).inv_hom_id_app subA)
      rw [← hinvx, ← hinvy]
      exact congrArg _ (@Subsingleton.elim _ (@Unique.instSubsingleton _ HV) _ _)
    let z0 : subA.obj.obj w :=
      ((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).unit.app
        (denseOpenSubterminal X r.1.1)).app w ⟨⟨V.unop.2⟩⟩
    have hz : ((etaleIdentityInverseImageIso hX).hom.app subA).hom.app w zDef = z0 :=
      @Subsingleton.elim _ hSub _ _
    have hEval : gSec.hom.app w z0 = r.2.1 (op ⟨V.unop.1, V.unop.2⟩) :=
      congrArg (fun f => f.app w ⟨⟨V.unop.2⟩⟩)
        (((sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).homEquiv
          (denseOpenSubterminal X r.1.1) UM).apply_symm_apply
          (rationalSectionRepresentative.toSubterminalHom hX F r))
    exact hLHS.trans (hnat.trans ((congrArg (gSec.hom.app w) hz).trans hEval))
  have h := congrArg (rationalSectionMapIso eId.symm) hPullEqMap
  have hcancelGen : ∀ {L₁ L₂ : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)}
      (e : L₁ ≅ L₂) (t : rationalSection X L₁),
      rationalSectionMapIso e.symm (rationalSectionMapIso e t) = t := by
    intro L₁ L₂ e t
    refine rationalSection.inductionOn t (fun r => ?_)
    rw [rationalSectionMapIso_mk, rationalSectionMapIso_mk]
    refine rationalSection.sound ⟨r.1, fun x hx => ⟨hx, hx⟩, fun V => ?_⟩
    exact ConcreteCategory.congr_hom
      (congrArg (fun f : L₁ ⟶ L₁ => f.val.app (op V.unop.1)) e.hom_inv_id) _
  rw [hcancelGen eId] at h
  exact h

/-- If two nonzero rational sections of invertible sheaves on the normalization source are
identified along an isomorphism `ι : MF ≅ MG`, then their section divisors agree in every
degree `d`. -/
private theorem sectionDivisor_of_iso_eq
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (MF MG : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf a.source.X.toSchPseudofunctor) MF]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf a.source.X.toSchPseudofunctor) MG]
    (ι : MF ≅ MG)
    (u : rationalSection a.source.X MF)
    (hu : u ≠ zeroRationalSection a.source.X MF)
    (v : rationalSection a.source.X MG)
    (hv : v ≠ zeroRationalSection a.source.X MG)
    (huv : v = rationalSectionMapIso ι u)
    (d : ℤ) :
    sectionDivisor Y W a MG v hv d = sectionDivisor Y W a MF u hu d := by
  ext D
  simp only [sectionDivisor, Finsupp.ofSupportFinite_coe]
  congr 1
  have hOrdEq : ∀ (t₁ t₂ : rationalSection a.source.X MG)
      (ht₁ : t₁ ≠ zeroRationalSection a.source.X MG)
      (ht₂ : t₂ ≠ zeroRationalSection a.source.X MG),
      t₁ = t₂ →
      sectionOrder Y W a MG t₁ ht₁ D.val = sectionOrder Y W a MG t₂ ht₂ D.val := by
    rintro t₁ _ ht₁ ht₂ rfl
    rfl
  exact (hOrdEq v (rationalSectionMapIso ι u) hv _ huv).trans
    (sectionOrder_rationalSectionMapIso Y W a MF MG ι u hu D.val)

/-- If `t = rationalSectionMapIso ψ s` for an isomorphism `ψ : F ≅ G` of invertible sheaves on
`W`, then `t` and `s` have the same normalized section divisor for every normalization datum `a`
and every degree `d`. -/
private theorem firstChernNormalizedDivisor_of_eq_mapIso
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (F G : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hFInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (hGInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) G)
    (ψ : F ≅ G)
    (s : rationalSection W.W.toStack F)
    (hs : s ≠ zeroRationalSection W.W.toStack F)
    (t : rationalSection W.W.toStack G)
    (ht : t ≠ zeroRationalSection W.W.toStack G)
    (hst : t = rationalSectionMapIso ψ s)
    (a : normalizationDatum Y W) (d : ℤ) :
    firstChernNormalizedDivisor Y W hWDM G hGInv t ht a d =
      firstChernNormalizedDivisor Y W hWDM F hFInv s hs a d := by
  subst t
  dsimp only [firstChernNormalizedDivisor]
  exact (rationalSectionPullback_rationalSectionMapIso
    (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
    a.sourceWhole.isDeligneMumford hWDM ψ _ _ _ _ s).elim
    fun ι hι => @sectionDivisor_of_iso_eq _ _ _ _ Y W a _ _
      (isInvertible_rationalSectionPullbackTarget
        (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
        a.sourceWhole.isDeligneMumford hWDM F hFInv)
      (isInvertible_rationalSectionPullbackTarget
        (a.nu.left : StackInGroupoids.Hom a.source.X W.W.toStack)
        a.sourceWhole.isDeligneMumford hWDM G hGInv)
      ι _ _ _ _ hι d

/-- Identity pullback invariance of `firstChernNormalizedDivisor`: pulling a nonzero rational
section `s` of an invertible sheaf `F` back along the identity morphism of `W` (with any
compatible continuous point-space identity data) does not change its normalized section
divisor, for every normalization datum `a` of `W` and every degree `d`. -/
@[blueprint "section_divisor_pullback_id"]
theorem sectionDivisor_pullback_id
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (hWDM : IsDeligneMumford W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hFInv : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F)
    (hs : s ≠ zeroRationalSection W.W.toStack F)
    (φ : StackInGroupoids.Hom W.W.toStack W.W.toStack)
    (hφ : φ = ((𝟙 (W.W.toStackOver Y).toOver :
      StackOver.Hom (W.W.toStackOver Y) (W.W.toStackOver Y)).left))
    (fPts : dmFiniteTypeProperStacks.points W.W.toStack →
      dmFiniteTypeProperStacks.points W.W.toStack)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack) (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T t x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
          (Pseudofunctor.StrongTrans.vcomp t φ) x)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points W.W.toStack),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) (fPts ⁻¹' A))
    (hsPull : rationalSectionPullback φ hWDM hWDM F
        fPts hfPts hfPtsEq hPullDense s ≠
      zeroRationalSection W.W.toStack
        (rationalSectionPullbackTarget φ hWDM hWDM F))
    (a : normalizationDatum Y W) (d : ℤ) :
    firstChernNormalizedDivisor Y W hWDM
        (rationalSectionPullbackTarget φ hWDM hWDM F)
        (isInvertible_rationalSectionPullbackTarget φ
          hWDM hWDM F hFInv)
        (rationalSectionPullback φ hWDM hWDM F
          fPts hfPts hfPtsEq hPullDense s)
        hsPull a d =
      firstChernNormalizedDivisor Y W hWDM F hFInv s hs a d := by
  have hφId : φ = Pseudofunctor.StrongTrans.id W.W.toStack.toSchPseudofunctor := hφ
  subst hφId
  exact firstChernNormalizedDivisor_of_eq_mapIso Y W hWDM F _ hFInv _
    (rationalSectionPullbackIdIso hWDM F).symm s hs _ hsPull
    (rationalSectionPullback_id_eq_mapIso hWDM F fPts hfPts hfPtsEq hPullDense s) a d

end HodgeAtoms.Stack
