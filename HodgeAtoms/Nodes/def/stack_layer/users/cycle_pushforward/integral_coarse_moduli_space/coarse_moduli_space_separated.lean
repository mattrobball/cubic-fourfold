module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.stacks_keel_mori_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.stacks_keel_mori_hodge_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_quotient_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.stack_etale_descent_to_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

/-!
# Coarse moduli space of a separated Deligne–Mumford stack is separated over the base

For a Deligne–Mumford stack `Y`, separated and of finite type over a scheme `B`, the induced
morphism `q : M ⟶ B` from any coarse moduli space `(M, π)` of `Y` to `B` is separated.

Proved via the Stacks Keel–Mori bridge (`StacksKeelMoriBridge.keelMori_of_etaleGroupoidScheme`
and `StacksKeelMoriHodgeBridge.etaleGroupoidScheme_of_etaleAtlas`, Stacks 0DUT + 0DUY): build
an étale groupoid scheme presentation `(U, R, s, t)` of `Y` over `B` with finite `(t, s)` from
any étale atlas of `Y`, construct the separated categorical moduli space `(M₀, π₀)` over `B`,
and transport `IsSeparatedHom` across the canonical isomorphism `M ≅ M₀` over `B`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `Y` be a Deligne–Mumford stack, separated and of finite type over a scheme `B`, and let
`(M, π)` be a coarse moduli space of `Y`. If `q : M ⟶ B` is a morphism of algebraic spaces whose
composite with `π` is related by a modification to the structure morphism `Y ⟶ B`, then
`q.hom : M ⟶ h_B` is separated. -/
@[blueprint "coarse_moduli_space_separated"]
theorem coarseModuliSpace_isSeparatedHom {B : Scheme.{u}} (Y : StackOver B)
    (hDM : IsDeligneMumford Y.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (M : AlgSpace.{u}) (π : StackInGroupoids.Hom Y.X (ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack Y hDM hSep hFT M π)
    (q : M ⟶ AlgSpace.ofScheme.obj B)
    (hq : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π.vcomp (HodgeAtoms.Stack.ofPresheafHom q.hom)) Y.toBase)) :
    IsSeparatedHom q.hom := by
  classical
  let _ := hFT
  have pt_inj : ∀ {F : SchemePresheaf.{u}} {S : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨S⟩},
      pt F x = pt F y → x = y := by
    intro F S x y h; rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩; cases h; rfl
  have pt_ofPresheafHom : ∀ {F G : SchemePresheaf.{u}} (α : F ⟶ G) (W : Scheme.{u})
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨op W⟩),
      pt G (((HodgeAtoms.Stack.ofPresheafHom α).app ⟨op W⟩).toFunctor.obj x) =
        α.app (op W) (pt F x) := fun _ _ _ => rfl
  have strongTrans_eq_of_mod : ∀ {A : AlgSpace.{u}}
      {η θ : StackInGroupoids.Hom Y.X (ofAlgSpace A)},
      Nonempty (Pseudofunctor.StrongTrans.Modification η θ) → η = θ := by
    rintro A η θ ⟨m⟩
    exact strongTrans_eq_of_pt (fun W x => hom_eq A.obj ((m.app ⟨op W⟩).toNatTrans.app x))
  -- Step 1: Take any étale surjective atlas `p₀ : h_{U₀} ⟶ Y.X` and lift it over `B`.
  obtain ⟨U₀, p₀, hp_et, hp_surj⟩ := hDM.exists_etale_atlas
  let u₀ : U₀ ⟶ B :=
    Y.str ((p₀.app (.mk (op U₀))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩))
  let U : Over B := Over.mk u₀
  let p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ Y :=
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
      let e₂ := (Cat.Hom.toNatIso (Y.toBase.naturality g.op.toLoc)).app
        ((p₀.app (.mk (op U₀))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U₀ ⟶ U₀)) from ⟨⟨𝟙 U₀⟩⟩))
      let e₃ := (Y.toBase.app (.mk (op T))).toFunctor.mapIso e₁ ≪≫ e₂
      have heq := hom_eq (yoneda.obj B) e₃.hom
      change Y.str ((p₀.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ U₀)) from ⟨⟨g⟩⟩)) = g ≫ u₀
      rw [← hobj]
      exact heq)
  -- Step 2: Build the finite-diagonal étale groupoid scheme `(U, R, s, t)` over `B`.
  obtain ⟨R, s, t, comp, id_m, inv_m, isoOfR,
    h_src_id, h_tgt_id, h_src_inv, h_tgt_inv, h_src_comp, h_tgt_comp,
    h_left_id, h_right_id, h_left_inv, h_right_inv, h_assoc,
    hEt_s, hEt_t, hfin, _hr_nat, hr_surj_spec, _hr_inj, _hr_id, _hr_inv, _hr_comp⟩ :=
    StacksKeelMoriHodgeBridge.etaleGroupoidScheme_of_etaleAtlas Y hDM hSep U p hp_et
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
  -- Step 3: Apply the Stacks Keel–Mori bridge over the arbitrary base scheme `B`.
  obtain ⟨M₀, M₀_to_B, U_M, R_M, s_M, t_M, q_M, p_U,
    hM₀_sh, hM₀_diag, hM₀_to_B, hq_et, hq_surj, hq_pb,
    hEq_M, hEt_sM, hEt_tM, hClosed_M, _hLFT_M, hpU_to_B, hpU_inv,
    hInit, _hPts⟩ :=
    StacksKeelMoriBridge.keelMori_of_etaleGroupoidScheme U R s t comp id_m inv_m
      h_src_id h_tgt_id h_src_inv h_tgt_inv h_src_comp h_tgt_comp
      h_left_id h_right_id h_left_inv h_right_inv h_assoc hfin
  -- Step 4: Package `M₀` as an `AlgSpace` over `B` and descend `p_U` to `π₀ : Y ⟶ M₀`.
  have hAtlas_M : EtaleAtlas q_M := ⟨hq_et, hq_surj⟩
  let M₀_alg : AlgSpace.{u} :=
    ⟨M₀, ⟨hM₀_sh, representableDiagonal_iff_diag.2 hM₀_diag, ⟨U_M.left, q_M, hAtlas_M⟩⟩⟩
  let M₀_ov : Over (AlgSpace.ofScheme.obj B) :=
    Over.mk (ObjectProperty.homMk M₀_to_B : M₀_alg ⟶ AlgSpace.ofScheme.obj B)
  let q_ov : (Over.post AlgSpace.ofScheme).obj U_M ⟶ M₀_ov :=
    Over.homMk (ObjectProperty.homMk q_M) (ObjectProperty.hom_ext _ hM₀_to_B)
  have hRel_M : EtaleEquivRel s_M.left t_M.left := ⟨hEq_M, hEt_sM, hEt_tM⟩
  let pU_stack : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M₀_ov.left) :=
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
  obtain ⟨π₀_left, hπ₀_left, _hπ₀_uniq⟩ :=
    stackEtaleDescent_toAlgSpace p.left hp_et hp_surj M₀_ov.left pU_stack hpU_overlap
  have hπ₀_str_eq : π₀_left.vcomp (StackOver.ofAlgSpace M₀_ov).toBase = Y.toBase := by
    have hp_toBase : p.left.vcomp (π₀_left.vcomp (StackOver.ofAlgSpace M₀_ov).toBase) =
        p.left.vcomp Y.toBase := by
      apply strongTrans_eq_of_pt
      intro W x
      have h1 : pt (yoneda.obj B)
          (((p.left.vcomp (π₀_left.vcomp (StackOver.ofAlgSpace M₀_ov).toBase)).app ⟨op W⟩).toFunctor.obj x) =
          (p_U ≫ M₀_to_B).app (op W) (pt (yoneda.obj U.left) x) := by
        have hfac := congrArg (fun φ : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M₀_ov.left) =>
          M₀_to_B.app (op W) (pt M₀ ((φ.app ⟨op W⟩).toFunctor.obj x))) hπ₀_left
        exact (pt_ofPresheafHom M₀_to_B W _).trans
          (hfac.trans (congrArg (M₀_to_B.app (op W)) (pt_ofPresheafHom p_U W x)))
      have h2 : pt (yoneda.obj B) (((p.left.vcomp Y.toBase).app ⟨op W⟩).toFunctor.obj x) =
          pt (yoneda.obj U.left) x ≫ U.hom := p.str_app W x
      rw [h1, h2, hpU_to_B]; rfl
    have hB_overlap :
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left).vcomp (p.left.vcomp Y.toBase) =
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left).vcomp (p.left.vcomp Y.toBase) := by
      apply strongTrans_eq_of_pt
      intro W z
      exact hom_eq (yoneda.obj B) ((Y.toBase.app ⟨op W⟩).toFunctor.map z.iso.hom)
    obtain ⟨_, _, hk_uniq⟩ :=
      stackEtaleDescent_toAlgSpace p.left hp_et hp_surj (AlgSpace.ofScheme.obj B)
        (p.left.vcomp Y.toBase) hB_overlap
    exact (hk_uniq _ hp_toBase).trans (hk_uniq _ rfl).symm
  -- Step 5: `M₀_ov.hom.hom` is separated over `B`.
  have hSepM₀_stack : dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₀_ov) :=
    chartDescent_etaleQuotientSeparated U_M R_M s_M t_M hRel_M hClosed_M M₀_ov q_ov hAtlas_M hq_pb
  have hSepM₀ : IsSeparatedHom M₀_ov.hom.hom :=
    (algebraic_space_agreement_separated M₀_ov).mp hSepM₀_stack
  -- Step 6: Initiality of `(M₀_ov.left, π₀_left)` among morphisms from `Y.X` to algebraic spaces.
  have hInit_M₀ : ∀ (A : AlgSpace.{u}) (g : StackInGroupoids.Hom Y.X (ofAlgSpace A)),
      ∃! f : M₀_ov.left ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (π₀_left.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom)) g) := by
    intro A g
    let pg : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace A) := p.left.vcomp g
    let φ : yoneda.obj U.left ⟶ A.obj :=
      yonedaEquiv.symm (pt A.obj ((pg.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩))
    have hφ_app : ∀ (W : Scheme.{u}) (u : W ⟶ U.left),
        φ.app (op W) u = pt A.obj ((pg.app ⟨op W⟩).toFunctor.obj ⟨⟨u⟩⟩) := by
      intro W u
      have hnat : pt A.obj ((pg.app ⟨op W⟩).toFunctor.obj
          (((schemeStack U.left).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩)) =
          pt A.obj (((ofAlgSpace A).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
          ((pg.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩)) :=
        hom_eq A.obj ((pg.naturality u.op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 U.left⟩⟩)
      change A.obj.map u.op (pt A.obj ((pg.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩)) = _
      have h1 : pt A.obj (((ofAlgSpace A).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
          ((pg.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩)) =
          A.obj.map u.op (pt A.obj ((pg.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩)) :=
        pt_map A.obj u _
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
      exact hom_eq A.obj ((g.app ⟨op R.left⟩).toFunctor.map e.hom)
    obtain ⟨U_A, q_A, hqA⟩ := A.property.exists_etaleAtlas
    obtain ⟨h, hh, hh_uniq⟩ := hInit A.obj A.property.isSheaf
      (representableDiagonal_iff_diag.1 A.property.representableDiagonal)
      ⟨U_A, q_A, hqA.1, hqA.2⟩ φ hφ_inv
    have hpg_overlap :
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left).vcomp pg =
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left).vcomp pg := by
      apply strongTrans_eq_of_pt
      intro W z
      exact hom_eq A.obj ((g.app ⟨op W⟩).toFunctor.map z.iso.hom)
    obtain ⟨_, _, hg_uniq⟩ :=
      stackEtaleDescent_toAlgSpace p.left hp_et hp_surj A pg hpg_overlap
    let f : M₀_ov.left ⟶ A := ObjectProperty.homMk h
    have hf_eq : π₀_left.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom) = g := by
      have hcomp : p.left.vcomp (π₀_left.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom)) = pg := by
        apply strongTrans_eq_of_pt
        intro W x
        have hfac := congrArg (fun k : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M₀_ov.left) =>
          h.app (op W) (pt M₀ ((k.app ⟨op W⟩).toFunctor.obj x))) hπ₀_left
        have h1 : pt A.obj
            (((p.left.vcomp (π₀_left.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom))).app ⟨op W⟩).toFunctor.obj x) =
            (p_U ≫ h).app (op W) (pt (yoneda.obj U.left) x) :=
          (pt_ofPresheafHom h W _).trans
            (hfac.trans (congrArg (h.app (op W)) (pt_ofPresheafHom p_U W x)))
        rw [h1, hh, hφ_app]
        rcases x with ⟨⟨_⟩⟩; rfl
      exact (hg_uniq _ hcomp).trans (hg_uniq g rfl).symm
    refine ⟨f, ?_, fun f' hf' => ?_⟩
    · have hmod : ∀ {η θ : StackInGroupoids.Hom Y.X (ofAlgSpace A)},
          η = θ → Nonempty (Pseudofunctor.StrongTrans.Modification η θ) := by
        rintro η _ rfl; exact ⟨Pseudofunctor.StrongTrans.Modification.id η⟩
      exact hmod hf_eq
    · have hf'_eq : π₀_left.vcomp (HodgeAtoms.Stack.ofPresheafHom f'.hom) = g :=
        strongTrans_eq_of_mod hf'
      apply ObjectProperty.hom_ext
      apply hh_uniq f'.hom
      apply yonedaEquiv.injective
      change f'.hom.app (op U.left) (p_U.app (op U.left) (𝟙 U.left)) = φ.app (op U.left) (𝟙 U.left)
      have hfac := congrArg (fun k : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M₀_ov.left) =>
        f'.hom.app (op U.left) (pt M₀ ((k.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩))) hπ₀_left.symm
      have h2 := congrArg (fun k : StackInGroupoids.Hom Y.X (ofAlgSpace A) =>
        pt A.obj ((k.app ⟨op U.left⟩).toFunctor.obj
          ((p.left.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩))) hf'_eq
      exact hfac.trans (h2.trans (hφ_app U.left (𝟙 U.left)).symm)
  -- Step 7: Compare `(M, π)` and `(M₀_ov.left, π₀_left)` via initiality of both to get `e : M ≅ M₀_ov.left` over `B`.
  have hmod_of_eq : ∀ {A : AlgSpace.{u}} {η θ : StackInGroupoids.Hom Y.X (ofAlgSpace A)},
      η = θ → Nonempty (Pseudofunctor.StrongTrans.Modification η θ) := by
    rintro _ η _ rfl; exact ⟨Pseudofunctor.StrongTrans.Modification.id η⟩
  obtain ⟨φ, hφ_mod, _⟩ := hCoarse.1 M₀_ov.left π₀_left
  obtain ⟨ψ, hψ_mod, _⟩ := hInit_M₀ M π
  have hφ_eq : π.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom) = π₀_left :=
    strongTrans_eq_of_mod (A := M₀_ov.left) hφ_mod
  have hψ_eq : π₀_left.vcomp (HodgeAtoms.Stack.ofPresheafHom ψ.hom) = π :=
    strongTrans_eq_of_mod (A := M) hψ_mod
  have hφψ : φ ≫ ψ = 𝟙 M := by
    have hcomp : π.vcomp (HodgeAtoms.Stack.ofPresheafHom (φ ≫ ψ).hom) = π := by
      apply strongTrans_eq_of_pt
      intro W x
      have h1 := pt_ofPresheafHom (φ ≫ ψ).hom W ((π.app ⟨op W⟩).toFunctor.obj x)
      have h2 : ((φ ≫ ψ).hom.app (op W)) (pt M.obj ((π.app ⟨op W⟩).toFunctor.obj x)) =
          ψ.hom.app (op W) (pt M₀_ov.left.obj ((π₀_left.app ⟨op W⟩).toFunctor.obj x)) := by
        have := congrArg (fun k : StackInGroupoids.Hom Y.X (ofAlgSpace M₀_ov.left) =>
          ψ.hom.app (op W) (pt M₀_ov.left.obj ((k.app ⟨op W⟩).toFunctor.obj x))) hφ_eq
        exact (congrArg (ψ.hom.app (op W)) (pt_ofPresheafHom φ.hom W _).symm).trans this
      have h3 : ψ.hom.app (op W) (pt M₀_ov.left.obj ((π₀_left.app ⟨op W⟩).toFunctor.obj x)) =
          pt M.obj ((π.app ⟨op W⟩).toFunctor.obj x) := by
        have := congrArg (fun k : StackInGroupoids.Hom Y.X (ofAlgSpace M) =>
          pt M.obj ((k.app ⟨op W⟩).toFunctor.obj x)) hψ_eq
        exact (pt_ofPresheafHom ψ.hom W _).symm.trans this
      exact h1.trans (h2.trans h3)
    have h1 := (hCoarse.1 M π).choose_spec.2 (φ ≫ ψ) (hmod_of_eq hcomp)
    have h2 := (hCoarse.1 M π).choose_spec.2 (𝟙 M) (hmod_of_eq (by
      apply strongTrans_eq_of_pt; intro W x; exact pt_ofPresheafHom (𝟙 M.obj) W _))
    exact h1.trans h2.symm
  have hψφ : ψ ≫ φ = 𝟙 M₀_ov.left := by
    have hcomp : π₀_left.vcomp (HodgeAtoms.Stack.ofPresheafHom (ψ ≫ φ).hom) = π₀_left := by
      apply strongTrans_eq_of_pt
      intro W x
      have h1 := pt_ofPresheafHom (ψ ≫ φ).hom W ((π₀_left.app ⟨op W⟩).toFunctor.obj x)
      have h2 : ((ψ ≫ φ).hom.app (op W)) (pt M₀_ov.left.obj ((π₀_left.app ⟨op W⟩).toFunctor.obj x)) =
          φ.hom.app (op W) (pt M.obj ((π.app ⟨op W⟩).toFunctor.obj x)) := by
        have := congrArg (fun k : StackInGroupoids.Hom Y.X (ofAlgSpace M) =>
          φ.hom.app (op W) (pt M.obj ((k.app ⟨op W⟩).toFunctor.obj x))) hψ_eq
        exact (congrArg (φ.hom.app (op W)) (pt_ofPresheafHom ψ.hom W _).symm).trans this
      have h3 : φ.hom.app (op W) (pt M.obj ((π.app ⟨op W⟩).toFunctor.obj x)) =
          pt M₀_ov.left.obj ((π₀_left.app ⟨op W⟩).toFunctor.obj x) := by
        have := congrArg (fun k : StackInGroupoids.Hom Y.X (ofAlgSpace M₀_ov.left) =>
          pt M₀_ov.left.obj ((k.app ⟨op W⟩).toFunctor.obj x)) hφ_eq
        exact (pt_ofPresheafHom φ.hom W _).symm.trans this
      exact h1.trans (h2.trans h3)
    have h1 := (hInit_M₀ M₀_ov.left π₀_left).choose_spec.2 (ψ ≫ φ) (hmod_of_eq (A := M₀_ov.left) hcomp)
    have h2 := (hInit_M₀ M₀_ov.left π₀_left).choose_spec.2 (𝟙 M₀_ov.left) (hmod_of_eq (A := M₀_ov.left) (by
      apply strongTrans_eq_of_pt; intro W x; exact pt_ofPresheafHom (𝟙 M₀_ov.left.obj) W _))
    exact h1.trans h2.symm
  have hφ_to_B : φ ≫ M₀_ov.hom = q := by
    have hcomp : π.vcomp (HodgeAtoms.Stack.ofPresheafHom (φ ≫ M₀_ov.hom).hom) = Y.toBase := by
      apply strongTrans_eq_of_pt
      intro W x
      have h1 := pt_ofPresheafHom (φ ≫ M₀_ov.hom).hom W ((π.app ⟨op W⟩).toFunctor.obj x)
      have h2 : ((φ ≫ M₀_ov.hom).hom.app (op W)) (pt M.obj ((π.app ⟨op W⟩).toFunctor.obj x)) =
          M₀_ov.hom.hom.app (op W) (pt M₀_ov.left.obj ((π₀_left.app ⟨op W⟩).toFunctor.obj x)) := by
        have := congrArg (fun k : StackInGroupoids.Hom Y.X (ofAlgSpace M₀_ov.left) =>
          M₀_ov.hom.hom.app (op W) (pt M₀_ov.left.obj ((k.app ⟨op W⟩).toFunctor.obj x))) hφ_eq
        exact (congrArg (M₀_ov.hom.hom.app (op W)) (pt_ofPresheafHom φ.hom W _).symm).trans this
      have h3 : M₀_ov.hom.hom.app (op W) (pt M₀_ov.left.obj ((π₀_left.app ⟨op W⟩).toFunctor.obj x)) =
          pt (yoneda.obj B) ((Y.toBase.app ⟨op W⟩).toFunctor.obj x) := by
        have := congrArg (fun k : StackInGroupoids.Hom Y.X (schemeStack B) =>
          pt (yoneda.obj B) ((k.app ⟨op W⟩).toFunctor.obj x)) hπ₀_str_eq
        exact (pt_ofPresheafHom M₀_ov.hom.hom W _).symm.trans this
      exact h1.trans (h2.trans h3)
    have h1 := (hCoarse.1 (AlgSpace.ofScheme.obj B) Y.toBase).choose_spec.2
      (φ ≫ M₀_ov.hom) (hmod_of_eq (A := AlgSpace.ofScheme.obj B) hcomp)
    have h2 := (hCoarse.1 (AlgSpace.ofScheme.obj B) Y.toBase).choose_spec.2 q hq
    exact h1.trans h2.symm
  -- Step 8: Transport `IsSeparatedHom M₀_ov.hom.hom` across `e : M.obj ≅ M₀_ov.left.obj`.
  let e : M.obj ≅ M₀_ov.left.obj :=
    ⟨φ.hom, ψ.hom, congrArg (fun f : M ⟶ M => f.hom) hφψ,
      congrArg (fun f : M₀_ov.left ⟶ M₀_ov.left => f.hom) hψφ⟩
  have he : e.hom ≫ M₀_ov.hom.hom = q.hom :=
    congrArg (fun f : M ⟶ AlgSpace.ofScheme.obj B => f.hom) hφ_to_B
  have he_inv : e.inv ≫ q.hom = M₀_ov.hom.hom := by
    rw [← he, Iso.inv_hom_id_assoc]
  unfold IsSeparatedHom at hSepM₀ ⊢
  let pbIso : pullback q.hom q.hom ≅ pullback M₀_ov.hom.hom M₀_ov.hom.hom :=
    { hom := pullback.map q.hom q.hom M₀_ov.hom.hom M₀_ov.hom.hom e.hom e.hom (𝟙 _)
        (by simpa using he.symm) (by simpa using he.symm)
      inv := pullback.map M₀_ov.hom.hom M₀_ov.hom.hom q.hom q.hom e.inv e.inv (𝟙 _)
        (by simpa using he_inv.symm) (by simpa using he_inv.symm)
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  have hdiag : e.hom ≫ pullback.diagonal M₀_ov.hom.hom = pullback.diagonal q.hom ≫ pbIso.hom := by
    apply pullback.hom_ext <;> simp [pbIso]
  have : (MorphismProperty.presheaf @IsClosedImmersion).RespectsIso :=
    MorphismProperty.relative_respectsIso (P := @IsClosedImmersion) (F := yoneda)
  exact (MorphismProperty.arrow_mk_iso_iff
    (P := MorphismProperty.presheaf @IsClosedImmersion) (Arrow.isoMk e pbIso hdiag)).mpr hSepM₀

end HodgeAtoms.Stack
