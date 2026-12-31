module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.obstructionConeEmbeddingData
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_dual_picard_algebraic_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_linear_picard_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescentAux
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_cone_chart_picard_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_derived_extension
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import Mathlib.Analysis.Complex.Basic

import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.normal_small_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_action_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.reindexTotal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.projection_lift.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.target_projection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option cleanup.letToHave false in
/-- Given a linear Picard stack and a comparison of its total category over the slice with a projected stack, realize scalar multiplication on that stack with the specified change of site. -/
theorem obstructionTargetActionOnSite
    {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    (D : IntrinsicConeDescentSiteData F hF hStk site)
    (V : StackInGroupoids.{0})
    (π : StackInGroupoids.Hom V (StackOver.ofSlice F hF hStk).X)
    (P : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (model : V.toSchPseudofunctor.CoGrothendieck ≌ P.CoGrothendieck)
    (linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) P)
    (_j : model.functor ⋙ Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ≅
        Pseudofunctor.CoGrothendieck.map π ⋙ sliceExtensionTotalComparison F) :
    ∃ action : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X V π (StackOver.ofSlice F hF hStk).toBase,
    let O := FlatRing(site)
    let Fbig := (F.comp (catULift.{1})).comp (catObjectULift.{2})
    let eSite := D.eSite
    let Pic := eSite.functor.op.toPseudofunctor.comp P
    let linearPicard :=
        (linearPicard_siteEquivalence eSite D.hSite ⟨_, D.hR⟩ O D.rSite P linearFlat).choose
    let projection := totalStackProj Pic
    ∃ nativeModel : V.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck,
        Nonempty (nativeModel.functor ⋙ totalStackComparison (X := Fbig) Pic ⋙
          coGrothendieckPrecomp eSite.functor P ≅ model.functor) ∧
        Nonempty (nativeModel.functor ⋙ Pseudofunctor.CoGrothendieck.map projection ≅
          Pseudofunctor.CoGrothendieck.map π ⋙ sliceExtensionTotalComparison F ⋙
            AsSmall.up ⋙ eSite.inverse) ∧
        comparesIntrinsicConeScalarAction action linearPicard
          (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ eSite.inverse) nativeModel := by
  let O := FlatRing(site)
  let Fbig := (F.comp (catULift.{1})).comp (catObjectULift.{2})
  let eSite := D.eSite
  let Pic := eSite.functor.op.toPseudofunctor.comp P
  let linearPicard :=
    (linearPicard_siteEquivalence eSite D.hSite ⟨_, D.hR⟩ O D.rSite P linearFlat).choose
  let E₀ : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.CoGrothendieck ⥤
      Fbig.CoGrothendieck :=
    sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ eSite.inverse
  have strictifyBase : ∀ {B D' : Type 1} [Category.{0} B] [Category.{0} D']
      (Q : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{1, 2})
      (M : D' ⥤ Q.CoGrothendieck) (K : D' ⥤ B)
      (ζ : M ⋙ Pseudofunctor.CoGrothendieck.forget Q ≅ K),
      ∃ (M' : D' ⥤ Q.CoGrothendieck), Nonempty (M' ≅ M) ∧
        M' ⋙ Pseudofunctor.CoGrothendieck.forget Q = K := by
    intro B D' _ _ Q M K ζ
    let sObj (d : D') : Q.CoGrothendieck :=
      Pseudofunctor.CoGrothendieck.domainCartesianLift (M.obj d).fiber (ζ.inv.app d)
    let sK (d : D') : sObj d ⟶ M.obj d :=
      Pseudofunctor.CoGrothendieck.cartesianLift (M.obj d).fiber (ζ.inv.app d)
    have hsIso (d : D') : IsIso (sK d) := by
      have : Functor.IsStronglyCartesian (Pseudofunctor.CoGrothendieck.forget Q)
          (ζ.inv.app d) (sK d) :=
        Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift
          (M.obj d).fiber (ζ.inv.app d)
      exact Functor.IsStronglyCartesian.isIso_of_base_isIso
        (Pseudofunctor.CoGrothendieck.forget Q) (ζ.inv.app d) (sK d)
    let sIso (d : D') : sObj d ≅ M.obj d := @asIso _ _ _ _ (sK d) (hsIso d)
    let M' : D' ⥤ Q.CoGrothendieck := M.copyObj sObj (fun d => (sIso d).symm)
    let i : M' ≅ M := (M.isoCopyObj sObj (fun d => (sIso d).symm)).symm
    have hsInvBase (d : D') : ((sIso d).inv).base = ζ.hom.app d := by
      have h1 : (sK d).base ≫ ((sIso d).inv).base = 𝟙 (K.obj d) := by
        have h := congrArg (Pseudofunctor.CoGrothendieck.forget Q).map (sIso d).hom_inv_id
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h
        exact h
      change ζ.inv.app d ≫ ((sIso d).inv).base = 𝟙 (K.obj d) at h1
      exact ((Iso.inv_comp_eq (ζ.app d)).mp h1).trans (Category.comp_id _)
    refine ⟨M', ⟨i⟩, CategoryTheory.Functor.ext (fun _ => rfl) (fun {d d'} u => ?_)⟩
    change (sK d).base ≫ (M.map u).base ≫ ((sIso d').inv).base =
      eqToHom rfl ≫ K.map u ≫ eqToHom rfl
    simp only [hsInvBase d', eqToHom_refl, Category.id_comp, Category.comp_id]
    change ζ.inv.app d ≫ (M ⋙ Pseudofunctor.CoGrothendieck.forget Q).map u ≫ ζ.hom.app d' =
      K.map u
    rw [← Category.assoc, ← ζ.inv.naturality u, Category.assoc, Iso.inv_hom_id_app,
      Category.comp_id]
  have strictifyLift : ∀ {D' : Type 1} [Category.{0} D'] {A B : Type 2} [Category.{1} A]
      [Category.{1} B] (M : D' ≌ A) (Q : A ⥤ B) (P' : D' ⥤ B) (eProj : P' ≅ M.functor ⋙ Q),
      (∀ (b : A) (c : B) (e : c ≅ Q.obj b),
        ∃ b' : A, ∃ h : Q.obj b' = c, ∃ j : b' ≅ b, Q.map j.hom = eqToHom h ≫ e.hom) →
      ∃ (m : D' ≌ A), Nonempty (m.functor ≅ M.functor) ∧ m.functor ⋙ Q = P' := by
    intro D' _ A B _ _ M Q P' eProj lift
    choose a hObj jLift hjLift using fun x => lift (M.functor.obj x) (P'.obj x) (eProj.app x)
    let M' := M.functor.copyObj a (fun x => (jLift x).symm)
    let k : M' ≅ M.functor := (M.functor.isoCopyObj a (fun x => (jLift x).symm)).symm
    refine ⟨M.changeFunctor k.symm, ⟨k⟩, CategoryTheory.Functor.ext hObj ?_⟩
    intro x y f
    change Q.map (M'.map f) = eqToHom (hObj x) ≫ P'.map f ≫ eqToHom (hObj y).symm
    apply (cancel_mono (Q.map (jLift y).hom)).mp
    have nat : M'.map f ≫ (jLift y).hom = (jLift x).hom ≫ M.functor.map f :=
      k.hom.naturality f
    erw [← Q.map_comp, nat, Q.map_comp, hjLift x, hjLift y]
    have ni : P'.map f ≫ eProj.hom.app y = eProj.hom.app x ≫ Q.map (M.functor.map f) :=
      eProj.hom.naturality f
    have square : ∀ {a b u v t w : B} (ha : a = u) (hb : b = v)
        (l : u ⟶ t) (r : v ⟶ w) (f : u ⟶ v) (g : t ⟶ w),
        f ≫ r = l ≫ g →
        (eqToHom ha ≫ l) ≫ g = (eqToHom ha ≫ f ≫ eqToHom hb.symm) ≫ eqToHom hb ≫ r := by
      intro a b u v t w ha hb l r f g hn
      subst ha hb
      simpa using hn.symm
    exact square (hObj x) (hObj y) (eProj.hom.app x) (eProj.hom.app y)
      (P'.map f) (Q.map (M.functor.map f)) ni
  have transportActionBase : ∀ {X N : StackInGroupoids.{0}}
      {baseMap : StackInGroupoids.Hom X (schemeStack Base)}
      {πN : StackInGroupoids.Hom N X}
      (actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap)
      {F' : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
      {Pic' : Pseudofunctor (LocallyDiscrete F'.CoGrothendieckᵒᵖ) Cat.{1, 2}}
      {J' : GrothendieckTopology F'.CoGrothendieck}
      {hR' : Presheaf.IsSheaf J' ((Pseudofunctor.CoGrothendieck.forget F').op ⋙
        (commRingSheafUniverseLift.{1, 0, 0, 1}
          (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)}
      (L' : StructureSheafLinearPicardStack J' ⟨_, hR'⟩ Pic')
      {E₁ E₂ : X.toSchPseudofunctor.CoGrothendieck ⥤ F'.CoGrothendieck}
      (iE : E₁ ≅ E₂)
      (mN : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic').CoGrothendieck),
      comparesIntrinsicConeScalarAction actN L' E₁ mN →
      comparesIntrinsicConeScalarAction actN L' E₂ mN := by
    intro X N baseMap πN actN F' Pic' J' hR' L' E₁ E₂ iE mN ⟨C, hUZ, hMul⟩
    let C₀ : IntrinsicConeActionComparisonMaps actN L' E₂ mN :=
      { domain := C.domain
        scalars := C.scalars
        scalarOverBase := Functor.isoWhiskerLeft _ iE.symm ≪≫ C.scalarOverBase
        scalarsOverTests := C.scalarsOverTests
        coordinate := C.coordinate
        scalarProjection := C.scalarProjection
        projection := Functor.isoWhiskerLeft _ iE.symm ≪≫ C.projection
        zero := C.zero ≪≫ Functor.isoWhiskerRight iE _
        action := C.action
        actedOn := C.actedOn
        domainOverTests := C.domainOverTests }
    have hAtEq : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : N.toSchPseudofunctor.obj ⟨op T⟩),
        intrinsicConeActionCompareAt C₀ T s z = intrinsicConeActionCompareAt C T s z := fun T s z =>
      (intrinsicConeActionCompareAt_eq C₀ T s z).trans
        (intrinsicConeActionCompareAt_eq C T s z).symm
    have hMul₀ : intrinsicConeScalarMulComparison C₀ :=
      intrinsicConeScalarMul_of_clauseAt C₀ fun T z s t => by
        rw [hAtEq T t z, hAtEq T (s * t) z, hAtEq T s ((actN.m T t).obj z)]
        exact intrinsicConeScalarMul_clauseAt C hMul T z s t
    have zeroClauseBaseIso : ∀ {D₁ E₁ E₂ : Type 2} [Category.{1} D₁] [Category.{1} E₁]
        [Category.{1} E₂]
        (m : N.toSchPseudofunctor.CoGrothendieck ⥤ E₁)
        (d : (HodgeAtoms.Cones.actionDomain X N πN baseMap).CoGrothendieck ⥤ E₂)
        (qA qS : E₂ ⥤ E₁) (sec : E₁ → E₂) (σ : ∀ y : E₁, y ⟶ qS.obj (sec y))
        (c₁ c₂ : X.toSchPseudofunctor.CoGrothendieck ⥤ D₁) (iC : c₁ ≅ c₂)
        (zs : D₁ ⥤ E₁) (p : E₁ ⥤ D₁)
        (ζ : ∀ y : E₁, qA.obj (sec y) ⟶ zs.obj (p.obj y))
        (κA : Pseudofunctor.CoGrothendieck.map actN.action ⋙ m ≅ d ⋙ qA)
        (κS : Pseudofunctor.CoGrothendieck.map
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} _ πN) ⋙ m ≅ d ⋙ qS)
        (zero₁ : Pseudofunctor.CoGrothendieck.map actN.zeroSection ⋙ m ≅ c₁ ⋙ zs)
        (proj₁ : Pseudofunctor.CoGrothendieck.map πN ⋙ c₁ ≅ m ⋙ p),
        HodgeAtoms.ZeroClauseFor (A := actN) m d qA qS sec σ c₁ zs p ζ κA κS zero₁ proj₁ →
        HodgeAtoms.ZeroClauseFor (A := actN) m d qA qS sec σ c₂ zs p ζ κA κS
          (zero₁ ≪≫ Functor.isoWhiskerRight iC zs)
          (Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map πN) iC.symm ≪≫ proj₁) := by
      intro D₁ E₁ E₂ _ _ _ m d qA qS sec σ c₁ c₂ iC zs p ζ κA κS zero₁ proj₁ h
      refine ⟨fun T y => ?_⟩
      obtain ⟨u, hu1, hu2⟩ := h.out T y
      refine ⟨u, hu1, ?_⟩
      let z := (Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor T).obj y
      let p0 := (Pseudofunctor.CoGrothendieck.map πN).obj z
      have hmid :
          (zero₁.hom.app p0 ≫ zs.map (iC.hom.app p0)) ≫
            zs.map (iC.inv.app p0 ≫ proj₁.hom.app z) =
          zero₁.hom.app p0 ≫ zs.map (proj₁.hom.app z) := by
        rw [CategoryTheory.Functor.map_comp, Category.assoc,
          ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id_app,
          CategoryTheory.Functor.map_id, Category.id_comp]
      exact hu2.trans (congrArg
        (m.map ((Pseudofunctor.CoGrothendieck.ι N.toSchPseudofunctor T).map
          ((actN.zeroIso T).hom.app y)) ≫ ·) hmid.symm)
    refine ⟨C₀, ⟨hUZ.unit, zeroClauseBaseIso mN.functor C.domain.functor _ _ _ _ E₁ E₂ iE _ _ _
      C.action C.actedOn C.zero C.projection hUZ.zero⟩, hMul₀⟩
  obtain ⟨E', ⟨i⟩, hE'_forget⟩ : ∃ E' : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor.CoGrothendieck ⥤
      Fbig.CoGrothendieck, Nonempty (E' ≅ E₀) ∧
      E' ⋙ Pseudofunctor.CoGrothendieck.forget Fbig =
        sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.forget F := by
    let ζ₀ : eSite.inverse ⋙ Pseudofunctor.CoGrothendieck.forget Fbig ≅
        AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F :=
      Functor.isoWhiskerLeft eSite.inverse (eqToIso D.forgetEq.symm) ≪≫
        (Functor.associator eSite.inverse eSite.functor
          (AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F)).symm ≪≫
        Functor.isoWhiskerRight eSite.counitIso
          (AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F) ≪≫
        Functor.leftUnitor (AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F)
    let ζ₁ : (AsSmall.up ⋙ eSite.inverse) ⋙ Pseudofunctor.CoGrothendieck.forget Fbig ≅
        Pseudofunctor.CoGrothendieck.forget F :=
      Functor.associator AsSmall.up eSite.inverse (Pseudofunctor.CoGrothendieck.forget Fbig) ≪≫
        Functor.isoWhiskerLeft AsSmall.up ζ₀ ≪≫
        (Functor.associator AsSmall.up AsSmall.down (Pseudofunctor.CoGrothendieck.forget F)).symm ≪≫
        Functor.isoWhiskerRight (AsSmall.equiv (C := F.CoGrothendieck)).unitIso.symm
          (Pseudofunctor.CoGrothendieck.forget F) ≪≫
        Functor.leftUnitor (Pseudofunctor.CoGrothendieck.forget F)
    let ζ : E₀ ⋙ Pseudofunctor.CoGrothendieck.forget Fbig ≅
        sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.forget F :=
      Functor.associator (sliceExtensionTotalComparison F) (AsSmall.up ⋙ eSite.inverse)
        (Pseudofunctor.CoGrothendieck.forget Fbig) ≪≫
        Functor.isoWhiskerLeft (sliceExtensionTotalComparison F) ζ₁
    exact strictifyBase Fbig E₀
      (sliceExtensionTotalComparison F ⋙ Pseudofunctor.CoGrothendieck.forget F) ζ
  have hE'_tests : E' ⋙ Pseudofunctor.CoGrothendieck.forget Fbig ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor := by
    change (E' ⋙ Pseudofunctor.CoGrothendieck.forget Fbig) ⋙ Over.forget Base = _
    rw [hE'_forget]
    exact HodgeAtoms.sliceComparison_forget_test F
  have : (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0, 1, 1}).IsEquivalence :=
    sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence F
  have : E₀.IsEquivalence :=
    Functor.isEquivalence_trans (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0, 1, 1})
      eSite.inverse
  have : E'.IsEquivalence := Functor.isEquivalence_of_iso i.symm
  let hE'_ff : E'.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful E'
  obtain ⟨M₀, ⟨hModel₀⟩, ⟨eProj⟩⟩ :
      ∃ M₀ : V.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck,
        Nonempty (M₀.functor ⋙ totalStackComparison (X := Fbig) Pic ⋙
          coGrothendieckPrecomp eSite.functor P ≅ model.functor) ∧
        Nonempty (Pseudofunctor.CoGrothendieck.map π ⋙ E' ≅
          M₀.functor ⋙ Pseudofunctor.CoGrothendieck.map (totalStackProj Pic)) := by
    obtain ⟨re, hre_fun, hre_forget⟩ := coGrothendieckPrecompEquivalenceOfEquivalence eSite P
    have : (totalStackComparison (X := Fbig) Pic).IsEquivalence :=
      totalStackComparison_isEquivalence Pic
    let TEquiv : (totalStack Pic).CoGrothendieck ≌ Pic.CoGrothendieck :=
      (totalStackComparison (X := Fbig) Pic).asEquivalence
    let M₀ : V.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck :=
      model.trans (re.symm.trans TEquiv.symm)
    let hM₀T : M₀.functor ⋙ totalStackComparison (X := Fbig) Pic ≅ model.functor ⋙ re.inverse :=
      Functor.associator model.functor (re.inverse ⋙ TEquiv.inverse) TEquiv.functor ≪≫
        Functor.isoWhiskerLeft model.functor
          (Functor.associator re.inverse TEquiv.inverse TEquiv.functor ≪≫
            Functor.isoWhiskerLeft re.inverse TEquiv.counitIso ≪≫
            Functor.rightUnitor re.inverse)
    let hModel₀ : M₀.functor ⋙ totalStackComparison (X := Fbig) Pic ⋙
        coGrothendieckPrecomp eSite.functor P ≅ model.functor :=
      (Functor.associator M₀.functor (totalStackComparison (X := Fbig) Pic)
        (coGrothendieckPrecomp eSite.functor P)).symm ≪≫
        Functor.isoWhiskerRight hM₀T (coGrothendieckPrecomp eSite.functor P) ≪≫
        Functor.isoWhiskerLeft (model.functor ⋙ re.inverse) (eqToIso hre_fun.symm) ≪≫
        Functor.associator model.functor re.inverse re.functor ≪≫
        Functor.isoWhiskerLeft model.functor re.counitIso ≪≫
        Functor.rightUnitor model.functor
    let hReInvForget : re.inverse ⋙ Pseudofunctor.CoGrothendieck.forget Pic ≅
        Pseudofunctor.CoGrothendieck.forget P ⋙ eSite.inverse :=
      (Functor.rightUnitor _).symm ≪≫
        Functor.isoWhiskerLeft (re.inverse ⋙ Pseudofunctor.CoGrothendieck.forget Pic)
          eSite.unitIso ≪≫
        (Functor.associator (re.inverse ⋙ Pseudofunctor.CoGrothendieck.forget Pic)
          eSite.functor eSite.inverse).symm ≪≫
        Functor.isoWhiskerRight
          (Functor.associator re.inverse (Pseudofunctor.CoGrothendieck.forget Pic) eSite.functor ≪≫
            Functor.isoWhiskerLeft re.inverse (eqToIso hre_forget.symm) ≪≫
            (Functor.associator re.inverse re.functor (Pseudofunctor.CoGrothendieck.forget P)).symm ≪≫
            Functor.isoWhiskerRight re.counitIso (Pseudofunctor.CoGrothendieck.forget P) ≪≫
            Functor.leftUnitor (Pseudofunctor.CoGrothendieck.forget P))
          eSite.inverse
    let hM₀Proj₁ : M₀.functor ⋙ Pseudofunctor.CoGrothendieck.map (totalStackProj Pic) ≅
        model.functor ⋙ Pseudofunctor.CoGrothendieck.forget P ⋙ eSite.inverse :=
      Functor.isoWhiskerLeft M₀.functor (eqToIso (totalStackComparison_over Pic).symm) ≪≫
        (Functor.associator M₀.functor (totalStackComparison (X := Fbig) Pic)
          (Pseudofunctor.CoGrothendieck.forget Pic)).symm ≪≫
        Functor.isoWhiskerRight hM₀T (Pseudofunctor.CoGrothendieck.forget Pic) ≪≫
        Functor.associator model.functor re.inverse (Pseudofunctor.CoGrothendieck.forget Pic) ≪≫
        Functor.isoWhiskerLeft model.functor hReInvForget
    let hM₀Proj₂ : model.functor ⋙ Pseudofunctor.CoGrothendieck.forget P ⋙ eSite.inverse ≅
        Pseudofunctor.CoGrothendieck.map π ⋙ E₀ :=
      Functor.isoWhiskerLeft model.functor
        (Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.forget P)
          ((Functor.leftUnitor eSite.inverse).symm ≪≫
            Functor.isoWhiskerRight (AsSmall.equiv (C := F.CoGrothendieck)).counitIso.symm
              eSite.inverse ≪≫
            Functor.associator AsSmall.down AsSmall.up eSite.inverse)) ≪≫
        (Functor.associator model.functor (Pseudofunctor.CoGrothendieck.forget P)
          (AsSmall.down ⋙ AsSmall.up ⋙ eSite.inverse)).symm ≪≫
        (Functor.associator (model.functor ⋙ Pseudofunctor.CoGrothendieck.forget P)
          AsSmall.down (AsSmall.up ⋙ eSite.inverse)).symm ≪≫
        Functor.isoWhiskerRight
          (Functor.associator model.functor (Pseudofunctor.CoGrothendieck.forget P) AsSmall.down ≪≫
            _j)
          (AsSmall.up ⋙ eSite.inverse) ≪≫
        Functor.associator (Pseudofunctor.CoGrothendieck.map π)
          (sliceExtensionTotalComparison F) (AsSmall.up ⋙ eSite.inverse)
    exact ⟨M₀, ⟨hModel₀⟩, ⟨(hM₀Proj₁ ≪≫ hM₀Proj₂ ≪≫
      Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map π) i.symm).symm⟩⟩
  obtain ⟨nativeModel, ⟨k⟩, hStrict⟩ :=
    strictifyLift M₀ (Pseudofunctor.CoGrothendieck.map (totalStackProj Pic))
      (Pseudofunctor.CoGrothendieck.map π ⋙ E') eProj (totalStackProjectionLift Pic)
  obtain ⟨action, s, c, z0, zero, hval, hz0, hcoh, hum⟩ :=
    normalSmallAction π (StackOver.ofSlice F hF hStk).toBase linearPicard E' nativeModel
      hStrict hE'_ff hE'_tests
  obtain ⟨C, hUZ, hMul⟩ :=
    normalSmallIntrinsicComparison action linearPicard E' hE'_tests nativeModel hStrict
      s c z0 zero hval hz0 hcoh hum
  refine ⟨action, nativeModel, ?_, ?_,
    transportActionBase action linearPicard i nativeModel ⟨C, hUZ, hMul⟩⟩
  · exact ⟨Functor.isoWhiskerRight k
      (totalStackComparison (X := Fbig) Pic ⋙ coGrothendieckPrecomp eSite.functor P) ≪≫ hModel₀⟩
  · exact ⟨eqToIso hStrict ≪≫ Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map π) i⟩

end HodgeAtoms.Stack
