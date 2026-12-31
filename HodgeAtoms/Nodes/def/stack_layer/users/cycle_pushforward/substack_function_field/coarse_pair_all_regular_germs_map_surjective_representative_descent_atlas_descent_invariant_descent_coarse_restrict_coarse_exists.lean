module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.stacks_keel_mori_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.stacks_keel_mori_hodge_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.stack_etale_descent_to_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_surjective_geom_point_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.separated_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.separated_hom_of_presheaf_is_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Keel--Mori existence for the pulled-back stack: in the coarse-pair setting over an
arbitrary base scheme `B` (no separatedness, quasi-compactness or Noetherian hypothesis on
`B`), with `π` a coarse moduli space of the separated finite-type Deligne--Mumford stack
`X` and `k : A ⟶ M` a representable open immersion of algebraic spaces, the 2-fibre
product `X ×_M A` (a separated finite-type Deligne--Mumford stack over `B`, since an open
immersion is flat and the first projection is its base change, so finite inertia is
preserved) admits a coarse moduli space `(M', π')` in the absolute sense: initiality among
morphisms to algebraic spaces together with the geometric-point bijection. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_surjective.representative_descent.atlas_descent.invariant_descent.coarse_restrict.coarse_exists"]
theorem coarseRestrict_coarseExists {B : Scheme.{u}}
    {X : StackOver B}
    (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {M A : AlgSpace.{u}} (π : StackInGroupoids.Hom X.X (ofAlgSpace M))
    (hπ : coarseModuliSpaceDMStack X hDM hSep hFT M π)
    (k : A ⟶ M) (hk : (@IsOpenImmersion).presheaf k.hom) :
    ∃ (M' : AlgSpace.{u})
      (π' : StackInGroupoids.Hom
        (twoFibreProductStack π
          (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
            HodgeAtoms.Stack.ofPresheafHom k.hom))
        (ofAlgSpace M')),
      (∀ (C : AlgSpace.{u})
        (g : StackInGroupoids.Hom
          (twoFibreProductStack π
            (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
              HodgeAtoms.Stack.ofPresheafHom k.hom))
          (ofAlgSpace C)),
        ∃! φ : M' ⟶ C, Nonempty (Pseudofunctor.StrongTrans.Modification
          (π'.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)) g)) ∧
      IsGeometricPointBijection
        (twoFibreProductStack π
          (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
            HodgeAtoms.Stack.ofPresheafHom k.hom))
        M' π' := by
  classical
  set kStack : StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) :=
    HodgeAtoms.Stack.ofPresheafHom k.hom with hkStack
  have pt_inj : ∀ {F : SchemePresheaf.{u}} {S : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨S⟩},
      pt F x = pt F y → x = y := by
    intro F S x y h; rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩; cases h; rfl
  have pt_ofPresheafHom : ∀ {F G : SchemePresheaf.{u}} (α : F ⟶ G) (W : Scheme.{u})
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨op W⟩),
      pt G (((HodgeAtoms.Stack.ofPresheafHom α).app ⟨op W⟩).toFunctor.obj x) =
        α.app (op W) (pt F x) := fun _ _ _ => rfl
  -- Step 0: the structure map `q : M ⟶ B` from initiality of `π` applied to `X ⟶ B`.
  obtain ⟨q, hqmod, -⟩ := hπ.1 (AlgSpace.ofScheme.obj B) X.toBase
  have hqSep : IsSeparatedHom q.hom :=
    coarseModuliSpace_isSeparatedHom X hDM hSep hFT M π hπ q hqmod
  -- The morphisms `π` and `k` over `B`, landing in `M` over `B`.
  let πOver : StackOver.Hom X (StackOver.ofAlgSpace (Over.mk q)) :=
    StackOver.Hom.mk' π (by
      intro T x
      obtain ⟨m⟩ := hqmod
      have h := hom_eq (yoneda.obj B) ((m.app ⟨op T⟩).toNatTrans.app x)
      exact (pt_ofPresheafHom q.hom T _).trans h)
  let kOver : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (k ≫ q)))
      (StackOver.ofAlgSpace (Over.mk q)) :=
    StackOver.Hom.mk' kStack (by
      intro T x
      exact (pt_ofPresheafHom q.hom T ((kStack.app ⟨op T⟩).toFunctor.obj x)).trans
        ((congrArg (q.hom.app (op T)) (pt_ofPresheafHom k.hom T x)).trans
          (pt_ofPresheafHom (k ≫ q).hom T x).symm))
  -- The pulled-back stack over `B`.
  let YB : StackOver B := StackOver.twoFibreProduct πOver kOver
  have strongTrans_eq_of_mod : ∀ {C : AlgSpace.{u}}
      {η θ : StackInGroupoids.Hom YB.X (ofAlgSpace C)},
      Nonempty (Pseudofunctor.StrongTrans.Modification η θ) → η = θ := by
    rintro C η θ ⟨m⟩
    exact strongTrans_eq_of_pt (fun W x => hom_eq C.obj ((m.app ⟨op W⟩).toNatTrans.app x))
  -- Step 1: `YB` is Deligne--Mumford and separated over `B`.
  have hDM_YB : IsDeligneMumford YB.X :=
    product_separated_dm_stack_dm πOver kOver hDM
      (algebraicSpace_isDeligneMumford M) (algebraicSpace_isDeligneMumford A)
  have hSepM : dmFiniteTypeProperStacks.IsSeparatedStack
      (StackOver.ofAlgSpace (Over.mk q)) :=
    (algebraic_space_agreement_separated (Over.mk q)).mpr hqSep
  have hSepA : dmFiniteTypeProperStacks.IsSeparatedStack
      (StackOver.ofAlgSpace (Over.mk (k ≫ q))) := by
    have hSep_open : ∀ {W Z : Scheme.{u}} (f : W ⟶ Z), IsOpenImmersion f → IsSeparated f := by
      intro W Z f hf
      letI : IsOpenImmersion f := hf
      infer_instance
    have hφsep_snd : ∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ M.obj),
        IsSeparatedHom (pullback.snd k.hom z) := by
      intro Z z
      apply isSeparatedHom_of_presheaf_isSeparated
      refine ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback k.hom z) hk.rep, ?_⟩
      intro a b g fst snd hpb
      have hpaste : IsPullback (fst ≫ pullback.fst k.hom z) (yoneda.map snd) k.hom (g ≫ z) :=
        hpb.paste_horiz (IsPullback.of_hasPullback k.hom z)
      exact hSep_open snd (hk.property (g ≫ z) (fst ≫ pullback.fst k.hom z) snd hpaste)
    have hcompSep : IsSeparatedHom (k.hom ≫ q.hom) := by
      apply isSeparatedHom_comp_of_pullbacks k.hom q.hom _ hqSep
      intro Z z
      exact ⟨pullback k.hom z, pullback.fst k.hom z, pullback.snd k.hom z,
        IsPullback.of_hasPullback k.hom z, hφsep_snd Z z⟩
    exact (algebraic_space_agreement_separated (Over.mk (k ≫ q))).mpr hcompSep
  have hDiagSep := product_separated_dm_stack_separated πOver kOver hSep hSepM hSepA
  have hSep_YB : dmFiniteTypeProperStacks.IsSeparatedStack YB :=
    ⟨hDM_YB.isAlgebraicStack, hDiagSep⟩
  -- Step 2: an étale surjective atlas `p : h_U ⟶ YB` over `B`.
  obtain ⟨U₀, p₀, hp_et, hp_surj⟩ := hDM_YB.exists_etale_atlas
  let u₀ : U₀ ⟶ B :=
    YB.str ((p₀.app (.mk (op U₀))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩))
  let U : Over B := Over.mk u₀
  let p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ YB :=
    StackOver.Hom.mk' p₀ (by
      intro T x
      obtain ⟨⟨g⟩⟩ := x
      have hobj : ((schemeStack U₀).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩) =
          (show ULift.{u + 1} (Discrete (T ⟶ U₀)) from ⟨⟨g⟩⟩) := by
        apply pt_inj
        change g ≫ 𝟙 U₀ = g
        exact Category.comp_id g
      let e₁ := (Cat.Hom.toNatIso (p₀.naturality g.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩)
      let e₂ := (Cat.Hom.toNatIso (YB.toBase.naturality g.op.toLoc)).app
        ((p₀.app (.mk (op U₀))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩))
      let e₃ := (YB.toBase.app (.mk (op T))).toFunctor.mapIso e₁ ≪≫ e₂
      have heq := hom_eq (yoneda.obj B) e₃.hom
      change YB.str ((p₀.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ U₀)) from ⟨⟨g⟩⟩)) = g ≫ u₀
      rw [← hobj]
      exact heq)
  -- Step 3: the finite-diagonal étale groupoid scheme of `YB`.
  obtain ⟨R, s, t, comp, id_m, inv_m, isoOfR,
    h_src_id, h_tgt_id, h_src_inv, h_tgt_inv, h_src_comp, h_tgt_comp,
    h_left_id, h_right_id, h_left_inv, h_right_inv, h_assoc,
    hEt_s, hEt_t, hfin, _hr_nat, hr_surj_spec, _hr_inj, _hr_id, _hr_inv, _hr_comp⟩ :=
    StacksKeelMoriHodgeBridge.etaleGroupoidScheme_of_etaleAtlas YB hDM_YB hSep_YB U p hp_et
  have hr_iso : ∀ (W : Scheme.{u}) (r : W ⟶ R.left),
      Nonempty ((p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨r ≫ t.left⟩⟩ ≅
        (p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨r ≫ s.left⟩⟩) :=
    fun W r => ⟨isoOfR r⟩
  have hr_surj : ∀ (W : Scheme.{u}) (u₁ u₂ : W ⟶ U.left),
      Nonempty ((p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨u₁⟩⟩ ≅
        (p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨u₂⟩⟩) →
      ∃ r : W ⟶ R.left, r ≫ t.left = u₁ ∧ r ≫ s.left = u₂ := by
    intro W u₁ u₂ ⟨e⟩
    obtain ⟨r, ht, hs, -⟩ := hr_surj_spec u₁ u₂ e
    exact ⟨r, ht, hs⟩
  -- Step 4: the Keel--Mori bridge over the arbitrary base `B`.
  obtain ⟨M₀, M₀_to_B, U_M, R_M, s_M, t_M, q_M, p_U,
    hM₀_sh, hM₀_diag, _hM₀_to_B, hq_et, hq_surj, _hq_pb,
    _hEq_M, _hEt_sM, _hEt_tM, _hClosed_M, _hLFT_M, _hpU_to_B, hpU_inv,
    hInit, hPts⟩ :=
    StacksKeelMoriBridge.keelMori_of_etaleGroupoidScheme U R s t comp id_m inv_m
      h_src_id h_tgt_id h_src_inv h_tgt_inv h_src_comp h_tgt_comp
      h_left_id h_right_id h_left_inv h_right_inv h_assoc hfin
  have hAtlas_M : EtaleAtlas q_M := ⟨hq_et, hq_surj⟩
  let M_alg : AlgSpace.{u} :=
    ⟨M₀, ⟨hM₀_sh, representableDiagonal_iff_diag.2 hM₀_diag, ⟨U_M.left, q_M, hAtlas_M⟩⟩⟩
  -- Step 5: descend `p_U` along the atlas to `π' : YB ⟶ M_alg`.
  let pU_stack : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M_alg) :=
    HodgeAtoms.Stack.ofPresheafHom p_U
  have hpU_overlap :
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left).vcomp pU_stack =
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left).vcomp pU_stack := by
    apply strongTrans_eq_of_pt
    intro W z
    let u₁ : W ⟶ U.left := pt (yoneda.obj U.left) z.fst
    let u₂ : W ⟶ U.left := pt (yoneda.obj U.left) z.snd
    have h1 : (⟨⟨u₁⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = z.fst :=
      pt_inj rfl
    have h2 : (⟨⟨u₂⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = z.snd :=
      pt_inj rfl
    have he : Nonempty ((p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨u₁⟩⟩ ≅
        (p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨u₂⟩⟩) :=
      ⟨(p.left.app ⟨op W⟩).toFunctor.mapIso (eqToIso h1) ≪≫ z.iso ≪≫
        (p.left.app ⟨op W⟩).toFunctor.mapIso (eqToIso h2).symm⟩
    obtain ⟨r, hrt, hrs⟩ := hr_surj W u₁ u₂ he
    change p_U.app (op W) u₁ = p_U.app (op W) u₂
    rw [← hrt, ← hrs]
    exact congrArg (fun η : yoneda.obj R.left ⟶ M₀ => η.app (op W) r) hpU_inv
  obtain ⟨π', hπ', hπ'_uniq⟩ :=
    stackEtaleDescent_toAlgSpace p.left hp_et hp_surj M_alg pU_stack hpU_overlap
  -- Step 6: the geometric-point bijection for `π'`.
  have hSurj_obj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (m : M_alg.obj.obj (op (Spec (.of K)))),
      ∃ x : YB.X.toSchPseudofunctor.obj (.mk (op (Spec (.of K)))),
        pt M_alg.obj ((π'.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) = m := by
    intro K _ _ m
    obtain ⟨u, hu⟩ := (hPts K).1 m
    refine ⟨(p.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj ⟨⟨u⟩⟩, ?_⟩
    have hfac := congrArg (fun φ : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M_alg) =>
      pt M_alg.obj ((φ.app ⟨op (Spec (.of K))⟩).toFunctor.obj ⟨⟨u⟩⟩)) hπ'
    exact hfac.trans hu
  have hInj_obj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      {x₁ x₂ : YB.X.toSchPseudofunctor.obj (.mk (op (Spec (.of K))))},
      pt M_alg.obj ((π'.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₁) =
        pt M_alg.obj ((π'.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₂) →
      Nonempty (x₁ ≅ x₂) := by
    intro K _ _ x₁ x₂ heq
    let T_K := Spec (.of K)
    let E := StackInGroupoids.yonedaEquiv T_K YB.X
    obtain ⟨y₁, ⟨ey₁⟩⟩ := etaleSurjective_geomPointLift p.left hp_et hp_surj K (E.inverse.obj x₁)
    obtain ⟨y₂, ⟨ey₂⟩⟩ := etaleSurjective_geomPointLift p.left hp_et hp_surj K (E.inverse.obj x₂)
    let u₁ : T_K ⟶ U.left := pt (yoneda.obj U.left) ((y₁.app ⟨op T_K⟩).toFunctor.obj ⟨⟨𝟙 T_K⟩⟩)
    let u₂ : T_K ⟶ U.left := pt (yoneda.obj U.left) ((y₂.app ⟨op T_K⟩).toFunctor.obj ⟨⟨𝟙 T_K⟩⟩)
    have hu₁_eq : (⟨⟨u₁⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op T_K⟩) =
        (y₁.app ⟨op T_K⟩).toFunctor.obj ⟨⟨𝟙 T_K⟩⟩ := pt_inj rfl
    have hu₂_eq : (⟨⟨u₂⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op T_K⟩) =
        (y₂.app ⟨op T_K⟩).toFunctor.obj ⟨⟨𝟙 T_K⟩⟩ := pt_inj rfl
    let _ : Category (StackInGroupoids.Hom (schemeStack T_K) YB.X) :=
      Pseudofunctor.StrongTrans.homCategory
    let α₁ : (p.left.app ⟨op T_K⟩).toFunctor.obj ⟨⟨u₁⟩⟩ ≅ x₁ :=
      (p.left.app ⟨op T_K⟩).toFunctor.mapIso (eqToIso hu₁_eq) ≪≫
        E.functor.mapIso ey₁ ≪≫ E.counitIso.app x₁
    let α₂ : (p.left.app ⟨op T_K⟩).toFunctor.obj ⟨⟨u₂⟩⟩ ≅ x₂ :=
      (p.left.app ⟨op T_K⟩).toFunctor.mapIso (eqToIso hu₂_eq) ≪≫
        E.functor.mapIso ey₂ ≪≫ E.counitIso.app x₂
    have hp₁ : p_U.app (op T_K) u₁ = pt M_alg.obj ((π'.app ⟨op T_K⟩).toFunctor.obj x₁) := by
      have hfac := congrArg (fun φ : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M_alg) =>
        pt M_alg.obj ((φ.app ⟨op T_K⟩).toFunctor.obj ⟨⟨u₁⟩⟩)) hπ'.symm
      exact hfac.trans (hom_eq M_alg.obj ((π'.app ⟨op T_K⟩).toFunctor.map α₁.hom))
    have hp₂ : p_U.app (op T_K) u₂ = pt M_alg.obj ((π'.app ⟨op T_K⟩).toFunctor.obj x₂) := by
      have hfac := congrArg (fun φ : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M_alg) =>
        pt M_alg.obj ((φ.app ⟨op T_K⟩).toFunctor.obj ⟨⟨u₂⟩⟩)) hπ'.symm
      exact hfac.trans (hom_eq M_alg.obj ((π'.app ⟨op T_K⟩).toFunctor.map α₂.hom))
    obtain ⟨r, hrt, hrs⟩ := (hPts K).2 u₁ u₂ (hp₁.trans (heq.trans hp₂.symm))
    obtain ⟨β⟩ := hr_iso T_K r
    exact ⟨α₁.symm ≪≫
      (p.left.app ⟨op T_K⟩).toFunctor.mapIso (eqToIso (congrArg (fun v : T_K ⟶ U.left =>
        (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op T_K⟩)) hrt.symm)) ≪≫
      β ≪≫
      (p.left.app ⟨op T_K⟩).toFunctor.mapIso (eqToIso (congrArg (fun v : T_K ⟶ U.left =>
        (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op T_K⟩)) hrs)) ≪≫
      α₂⟩
  have hBij : IsGeometricPointBijection YB.X M_alg π' :=
    IsGeometricPointBijection.of_obj hSurj_obj hInj_obj
  -- Step 7: initiality of `π'` and conclusion.
  refine ⟨M_alg, π', ?_, hBij⟩
  intro C g
  let pg : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace C) := p.left.vcomp g
  let φ : yoneda.obj U.left ⟶ C.obj :=
    yonedaEquiv.symm (pt C.obj ((pg.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩))
  have hφ_app : ∀ (W : Scheme.{u}) (u : W ⟶ U.left),
      φ.app (op W) u = pt C.obj ((pg.app ⟨op W⟩).toFunctor.obj ⟨⟨u⟩⟩) := by
    intro W u
    have hnat : pt C.obj ((pg.app ⟨op W⟩).toFunctor.obj
        (((schemeStack U.left).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩)) =
        pt C.obj (((ofAlgSpace C).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
          ((pg.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩)) :=
      hom_eq C.obj ((pg.naturality u.op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 U.left⟩⟩)
    change C.obj.map u.op (pt C.obj ((pg.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩)) = _
    have h1 : pt C.obj (((ofAlgSpace C).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
        ((pg.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩)) =
        C.obj.map u.op (pt C.obj ((pg.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩)) :=
      pt_map C.obj u _
    have h2 : ((schemeStack U.left).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩ =
        ⟨⟨u⟩⟩ := by
      change (⟨⟨u ≫ 𝟙 U.left⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = ⟨⟨u⟩⟩
      rw [Category.comp_id]
    rw [h2] at hnat
    exact h1.symm.trans hnat.symm
  have hφ_inv : yoneda.map t.left ≫ φ = yoneda.map s.left ≫ φ := by
    apply yonedaEquiv.injective
    change φ.app (op R.left) (𝟙 R.left ≫ t.left) = φ.app (op R.left) (𝟙 R.left ≫ s.left)
    rw [hφ_app, hφ_app]
    obtain ⟨e⟩ := hr_iso R.left (𝟙 R.left)
    exact hom_eq C.obj ((g.app ⟨op R.left⟩).toFunctor.map e.hom)
  obtain ⟨U_C, q_C, hqC⟩ := C.property.exists_etaleAtlas
  obtain ⟨h, hh, hh_uniq⟩ := hInit C.obj C.property.isSheaf
    (representableDiagonal_iff_diag.1 C.property.representableDiagonal)
    ⟨U_C, q_C, hqC.1, hqC.2⟩ φ hφ_inv
  have hpg_overlap :
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left).vcomp pg =
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left).vcomp pg := by
    apply strongTrans_eq_of_pt
    intro W z
    exact hom_eq C.obj ((g.app ⟨op W⟩).toFunctor.map z.iso.hom)
  obtain ⟨_, _, hg_uniq⟩ :=
    stackEtaleDescent_toAlgSpace p.left hp_et hp_surj C pg hpg_overlap
  let f : M_alg ⟶ C := ObjectProperty.homMk h
  have hf_eq : π'.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom) = g := by
    have hcomp : p.left.vcomp (π'.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom)) = pg := by
      apply strongTrans_eq_of_pt
      intro W x
      have hfac := congrArg (fun k : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M_alg) =>
        h.app (op W) (pt M₀ ((k.app ⟨op W⟩).toFunctor.obj x))) hπ'
      have h1 : pt C.obj
          (((p.left.vcomp (π'.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom))).app ⟨op W⟩).toFunctor.obj x) =
          (p_U ≫ h).app (op W) (pt (yoneda.obj U.left) x) :=
        (pt_ofPresheafHom h W _).trans
          (hfac.trans (congrArg (h.app (op W)) (pt_ofPresheafHom p_U W x)))
      rw [h1, hh, hφ_app]
      rcases x with ⟨⟨_⟩⟩; rfl
    exact (hg_uniq _ hcomp).trans (hg_uniq g rfl).symm
  refine ⟨f, ?_, fun f' hf' => ?_⟩
  · have hmod : ∀ {η θ : StackInGroupoids.Hom YB.X (ofAlgSpace C)},
        η = θ → Nonempty (Pseudofunctor.StrongTrans.Modification η θ) := by
      rintro η _ rfl; exact ⟨Pseudofunctor.StrongTrans.Modification.id η⟩
    exact hmod hf_eq
  · have hf'_eq : π'.vcomp (HodgeAtoms.Stack.ofPresheafHom f'.hom) = g :=
      strongTrans_eq_of_mod hf'
    apply ObjectProperty.hom_ext
    apply hh_uniq f'.hom
    apply yonedaEquiv.injective
    change f'.hom.app (op U.left) (p_U.app (op U.left) (𝟙 U.left)) = φ.app (op U.left) (𝟙 U.left)
    have hfac := congrArg (fun k : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M_alg) =>
      f'.hom.app (op U.left) (pt M₀ ((k.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩))) hπ'.symm
    have h2 := congrArg (fun k : StackInGroupoids.Hom YB.X (ofAlgSpace C) =>
      pt C.obj ((k.app ⟨op U.left⟩).toFunctor.obj
        ((p.left.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩))) hf'_eq
    exact hfac.trans (h2.trans (hφ_app U.left (𝟙 U.left)).symm)

end HodgeAtoms.Stack
