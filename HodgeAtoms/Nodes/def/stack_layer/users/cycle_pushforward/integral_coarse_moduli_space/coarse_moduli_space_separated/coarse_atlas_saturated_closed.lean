module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.stacks_keel_mori_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.stacks_keel_mori_hodge_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.stack_etale_descent_to_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

/-!
# Saturated closed sets over the coarse space

For an étale surjective atlas `U ⟶ Y` of a separated finite type Deligne–Mumford stack with coarse
moduli space `M`, the base change `P = U ×_M T ⟶ T` sends closed sets that are saturated for the
isomorphism relation of `Y` to closed sets (Keel–Mori, Stacks Project Theorem 106.13.9, Tag 0DUT,
read on the atlas).
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Let `Y` be a Deligne–Mumford stack, separated and of finite type over a scheme `B`, with coarse
moduli space `(M, π)` and étale surjective atlas `p : h_U ⟶ Y`. Let `P` be the fibre product of `U`
and a scheme `T` over `M`. A closed subset `C` of `P` has closed image in `T` when it is saturated:
two points of `P` with values in a field, equal in `T` and with isomorphic images in `Y`, lie in
`C` together. -/
theorem coarseAtlas_isClosed_image_of_saturated {B : Scheme.{u}} (Y : StackOver B)
    (hDM : IsDeligneMumford Y.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (M : AlgSpace.{u}) (π : StackInGroupoids.Hom Y.X (ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack Y hDM hSep hFT M π)
    {U_sch : Scheme.{u}} (p_left : StackInGroupoids.Hom (schemeStack U_sch) Y.X)
    (hp_et : IsRepresentableWith (HoldsViaSome @Etale) p_left)
    (hp_surj : IsRepresentableWith (HoldsViaSome @Surjective) p_left)
    {T P : Scheme.{u}} (g : yoneda.obj T ⟶ M.obj) (pU : P ⟶ U_sch) (pT : P ⟶ T)
    (hpb : IsPullback (yoneda.map pU) (yoneda.map pT) (homOfStrongTrans (p_left.vcomp π)) g)
    (C : Set P) (hC : IsClosed C)
    (hsat : ∀ (K : Type u) [Field K] (z₁ z₂ : Spec (.of K) ⟶ P), z₁ ≫ pT = z₂ ≫ pT →
      Nonempty ((p_left.app ⟨op (Spec (.of K))⟩).toFunctor.obj ⟨⟨z₁ ≫ pU⟩⟩ ≅
        (p_left.app ⟨op (Spec (.of K))⟩).toFunctor.obj ⟨⟨z₂ ≫ pU⟩⟩) →
      ∀ x : Spec (.of K), z₁ x ∈ C ↔ z₂ x ∈ C) :
    IsClosed (pT '' C) := by
  classical
  open Limits in
  have discSub : ∀ (F : SchemePresheaf.{u}) (S : Scheme.{u})
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨op S⟩) (f g : x ⟶ y), f = g := by
    intro F S x y f g; cases f; cases g; congr
  let mk : ∀ {F : SchemePresheaf.{u}} {d : Scheme.{u}ᵒᵖ}, F.obj d →
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨d⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
  have mkMod : ∀ {X : StackInGroupoids.{u}} {A : AlgSpace.{u}}
      {α β : StackInGroupoids.Hom X (ofAlgSpace A)},
      (∀ (S : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op S⟩),
        pt A.obj ((α.app ⟨op S⟩).toFunctor.obj x) = pt A.obj ((β.app ⟨op S⟩).toFunctor.obj x)) →
      Nonempty (Pseudofunctor.StrongTrans.Modification α β) := by
    intro X A α β hpt
    refine ⟨{
      app := fun d => Cat.Hom₂.ofNatTrans
        { app := fun x => homOfEq A.obj (hpt d.as.unop x)
          naturality := fun _ _ _ => discSub A.obj d.as.unop _ _ _ _ }
      naturality := fun {a b} f => by
        ext x
        exact discSub A.obj b.as.unop _ _ _ _ }⟩
  let fU : U_sch ⟶ B := yoneda.preimage (homOfStrongTrans (p_left.vcomp Y.toBase))
  have hfU : yoneda.map fU = homOfStrongTrans (p_left.vcomp Y.toBase) := yoneda.map_preimage _
  let U : Over B := Over.mk fU
  let p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ Y :=
    StackOver.Hom.mk' p_left (fun W x => by
      have hx : x = mk (F := yoneda.obj U.left) (pt (yoneda.obj U.left) x) := by
        cases x with | up x' => cases x' with | mk u => rfl
      rw [hx]
      exact (congrArg (fun (α : yoneda.obj U.left ⟶ yoneda.obj B) =>
        α.app (op W) (pt (yoneda.obj U.left) x)) hfU).symm)
  -- Step 2: Build the finite-diagonal étale groupoid scheme `(U, R, s, t_G, comp, id_m, inv_m)` over `B`.
  obtain ⟨R, s, t_G, comp, id_m, inv_m, isoOfR,
    h_src_id, h_tgt_id, h_src_inv, h_tgt_inv, h_src_comp, h_tgt_comp,
    h_left_id, h_right_id, h_left_inv, h_right_inv, h_assoc,
    hEt_s, hEt_t, hfin, _hr_nat, hr_surj_spec, _hr_inj, _hr_id, _hr_inv, _hr_comp⟩ :=
    StacksKeelMoriHodgeBridge.etaleGroupoidScheme_of_etaleAtlas Y hDM hSep U p hp_et
  have hr_iso : ∀ (W : Scheme.{u}) (r : W ⟶ R.left),
      Nonempty ((p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨r ≫ t_G.left⟩⟩ ≅
        (p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨r ≫ s.left⟩⟩) :=
    fun W r => ⟨isoOfR r⟩
  have hr_surj : ∀ (W : Scheme.{u}) (u₁ u₂ : W ⟶ U.left),
      Nonempty ((p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨u₁⟩⟩ ≅
        (p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨u₂⟩⟩) →
      ∃ r : W ⟶ R.left, r ≫ t_G.left = u₁ ∧ r ≫ s.left = u₂ := by
    intro W u₁ u₂ ⟨e⟩
    obtain ⟨r, ht, hs, -⟩ := hr_surj_spec u₁ u₂ e
    exact ⟨r, ht, hs⟩
  let _ : Etale s.left := hEt_s
  let _ : Etale t_G.left := hEt_t
  -- Step 3: Show `(M.obj, p_U)` is a categorical moduli space of `(U, R)` among all algebraic spaces.
  let p_U : yoneda.obj U.left ⟶ M.obj := homOfStrongTrans (p.left.vcomp π)
  have hpU_pt : ∀ (W : Scheme.{u}) (u : W ⟶ U.left),
      p_U.app (op W) u =
        pt M.obj ((π.app ⟨op W⟩).toFunctor.obj ((p.left.app ⟨op W⟩).toFunctor.obj (mk u))) :=
    fun _ _ => rfl
  have hpU_inv : yoneda.map t_G.left ≫ p_U = yoneda.map s.left ≫ p_U := by
    apply yonedaEquiv.injective
    change p_U.app (op R.left) (𝟙 R.left ≫ t_G.left) = p_U.app (op R.left) (𝟙 R.left ≫ s.left)
    rw [hpU_pt, hpU_pt]
    obtain ⟨e⟩ := hr_iso R.left (𝟙 R.left)
    exact hom_eq M.obj ((π.app ⟨op R.left⟩).toFunctor.map e.hom)
  have hpU_init : ∀ (A : Scheme.{u}ᵒᵖ ⥤ Type u),
      Presheaf.IsSheaf Scheme.fppfTopology.{u} A →
      yoneda.relativelyRepresentable (diag A) →
      (∃ (U_A : Scheme.{u}) (q_A : yoneda.obj U_A ⟶ A),
        MorphismProperty.presheaf @Etale.{u} q_A ∧
        MorphismProperty.presheaf @Surjective.{u} q_A) →
      ∀ (φ : yoneda.obj U.left ⟶ A),
        yoneda.map t_G.left ≫ φ = yoneda.map s.left ≫ φ →
        ∃! h : M.obj ⟶ A, p_U ≫ h = φ := by
    intro A hA_sh hA_diag ⟨U_A, q_A, hqA_et, hqA_surj⟩ φ hφ_inv
    let A_sp : AlgSpace.{u} :=
      ⟨A, ⟨hA_sh, representableDiagonal_iff_diag.2 hA_diag, ⟨U_A, q_A, ⟨hqA_et, hqA_surj⟩⟩⟩⟩
    let φ_st : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace A_sp) :=
      HodgeAtoms.Stack.ofPresheafHom φ
    have hφ_overlap :
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left).vcomp φ_st =
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left).vcomp φ_st := by
      apply strongTrans_eq_of_pt
      intro W z
      let u₁ : W ⟶ U.left := pt (yoneda.obj U.left) z.fst
      let u₂ : W ⟶ U.left := pt (yoneda.obj U.left) z.snd
      have h1 : (mk (F := yoneda.obj U.left) u₁) = z.fst := pt_injective rfl
      have h2 : (mk (F := yoneda.obj U.left) u₂) = z.snd := pt_injective rfl
      have he : Nonempty ((p.left.app ⟨op W⟩).toFunctor.obj (mk u₁) ≅
          (p.left.app ⟨op W⟩).toFunctor.obj (mk u₂)) :=
        ⟨(p.left.app ⟨op W⟩).toFunctor.mapIso (eqToIso h1) ≪≫ z.iso ≪≫
          (p.left.app ⟨op W⟩).toFunctor.mapIso (eqToIso h2).symm⟩
      obtain ⟨r, hrt, hrs⟩ := hr_surj W u₁ u₂ he
      change φ.app (op W) u₁ = φ.app (op W) u₂
      rw [← hrt, ← hrs]
      exact congrArg (fun (η : yoneda.obj R.left ⟶ A) => η.app (op W) r) hφ_inv
    obtain ⟨ψ, hψ_comp, hψ_uniq⟩ :=
      stackEtaleDescent_toAlgSpace p.left hp_et hp_surj A_sp φ_st hφ_overlap
    obtain ⟨h_alg, ⟨mod_h⟩, hh_uniq⟩ := hCoarse.1 A_sp ψ
    have h_fac : p_U ≫ h_alg.hom = φ := by
      apply yonedaEquiv.injective
      change h_alg.hom.app (op U.left) (p_U.app (op U.left) (𝟙 U.left)) = φ.app (op U.left) (𝟙 U.left)
      have h1 : h_alg.hom.app (op U.left) (p_U.app (op U.left) (𝟙 U.left)) =
          pt A ((ψ.app ⟨op U.left⟩).toFunctor.obj ((p.left.app ⟨op U.left⟩).toFunctor.obj (mk (𝟙 U.left)))) :=
        hom_eq A ((mod_h.app ⟨op U.left⟩).toNatTrans.app ((p.left.app ⟨op U.left⟩).toFunctor.obj (mk (𝟙 U.left))))
      have h2 : pt A ((ψ.app ⟨op U.left⟩).toFunctor.obj ((p.left.app ⟨op U.left⟩).toFunctor.obj (mk (𝟙 U.left)))) =
          φ.app (op U.left) (𝟙 U.left) :=
        congrArg (fun (k : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace A_sp)) =>
          pt A ((k.app ⟨op U.left⟩).toFunctor.obj (mk (𝟙 U.left)))) hψ_comp
      exact h1.trans h2
    refine ⟨h_alg.hom, h_fac, fun h' hh' => ?_⟩
    let h'_alg : M ⟶ A_sp := ObjectProperty.homMk h'
    have hcomp_eq : p.left.vcomp (π.vcomp (HodgeAtoms.Stack.ofPresheafHom h'_alg.hom)) = φ_st := by
      apply strongTrans_eq_of_pt
      intro W x
      have hx : x = mk (F := yoneda.obj U.left) (pt (yoneda.obj U.left) x) := by
        cases x with | up x' => cases x' with | mk u => rfl
      rw [hx]
      exact congrArg (fun (α : yoneda.obj U.left ⟶ A) => α.app (op W) (pt (yoneda.obj U.left) x)) hh'
    have hπh'_eq : π.vcomp (HodgeAtoms.Stack.ofPresheafHom h'_alg.hom) = ψ :=
      (hψ_uniq _ hcomp_eq).trans (hψ_uniq ψ hψ_comp).symm
    have hmod' : Nonempty (Pseudofunctor.StrongTrans.Modification
        (π.vcomp (HodgeAtoms.Stack.ofPresheafHom h'_alg.hom)) ψ) :=
      mkMod (fun W y => congrArg (fun (k : StackInGroupoids.Hom Y.X (ofAlgSpace A_sp)) =>
        pt A ((k.app ⟨op W⟩).toFunctor.obj y)) hπh'_eq)
    exact congrArg (fun k : M ⟶ A_sp => k.hom) (hh_uniq h'_alg hmod')
  obtain ⟨U_M, q_M, hqM⟩ := M.property.exists_etaleAtlas
  exact StacksKeelMoriBridge.keelMori_universallyClosed_of_etaleGroupoidScheme
    U R s t_G comp id_m inv_m
    h_src_id h_tgt_id h_src_inv h_tgt_inv h_src_comp h_tgt_comp
    h_left_id h_right_id h_left_inv h_right_inv h_assoc
    hfin M.obj M.property.isSheaf
    (representableDiagonal_iff_diag.1 M.property.representableDiagonal)
    ⟨U_M, q_M, hqM.1, hqM.2⟩
    p_U hpU_inv hpU_init T g P pU pT hpb C hC (fun K _ z₁ z₂ r h h₁ h₂ x =>
      hsat K z₁ z₂ h (by
        obtain ⟨e⟩ := hr_iso _ r
        rw [h₁, h₂] at e
        exact ⟨e⟩) x)

end HodgeAtoms.Stack
