module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_scheme_iso_hom_bijection.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_pullback_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.strict_fiber_hom_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iota_map_comp_cg_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cg_hom_comp_iota_map
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms.Stack.StacksBridge
universe u
set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the explicit hom and object comparisons for a commuting square of
total-category morphisms. There is no chosen pullback or valuative hypothesis here. -/
@[blueprint "strict_fiber_pullback_naturality"]
theorem strictFiberPullbackIso_naturality
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S)
    (U V : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (Z W : Scheme.{u})
    (eU : Z ≅ U.left.obj) (eV : W ≅ V.left.obj) (k : Z ⟶ W)
    (r : U ⟶ V) (hr : eU.hom ≫ r.left.hom = k ≫ eV.hom)
    (A C : (toBigFppfProj B S hS 𝒳).Fiber V)
    (L M : (toBigFppfProj B S hS 𝒳).Fiber U)
    (α : L.val ⟶ A.val) (β : M.val ⟶ C.val)
    (hα : (toBigFppfProj B S hS 𝒳).IsHomLift r α)
    (hβ : (toBigFppfProj B S hS 𝒳).IsHomLift r β)
    (f : A ⟶ C) (g : L ⟶ M) (hsq : g.val ≫ β = α ≫ f.val) :
    strictFiberSchemeHomEquiv B S hS 𝒳 U Z eU L M g ≪≫
      strictFiberPullbackIso B S hS 𝒳 U V Z W eU eV k r hr C M β hβ =
    strictFiberPullbackIso B S hS 𝒳 U V Z W eU eV k r hr A L α hα ≪≫
      (𝒳.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.mapIso
        (strictFiberSchemeHomEquiv B S hS 𝒳 V W eV A C f) := by
  obtain ⟨⟨⟨Va, a⟩, ha⟩, hA⟩ := A
  obtain ⟨⟨⟨Vc, c⟩, hc⟩, hC⟩ := C
  obtain ⟨⟨⟨Ul, l⟩, hl⟩, hL⟩ := L
  obtain ⟨⟨⟨Um, m⟩, hm⟩, hM⟩ := M
  have hVa : Va = V := (toBigFppfProj_obj B S hS 𝒳 _).symm.trans hA
  have hVc : Vc = V := (toBigFppfProj_obj B S hS 𝒳 _).symm.trans hC
  have hUl : Ul = U := (toBigFppfProj_obj B S hS 𝒳 _).symm.trans hL
  have hUm : Um = U := (toBigFppfProj_obj B S hS 𝒳 _).symm.trans hM
  subst Va
  subst Vc
  subst Ul
  subst Um
  have base_eq {a b : ToBigFppfObj B S hS 𝒳} (h : a.base = U) (h' : b.base = V)
      (γ : a ⟶ b) (hγ : (toBigFppfProj B S hS 𝒳).IsHomLift r γ) :
      γ.base = eqToHom h ≫ r ≫ eqToHom h'.symm := by
    have := hγ
    have H := IsHomLift.fac' (toBigFppfProj B S hS 𝒳) r γ
    rw [toBigFppfProj_map] at H
    cases h
    cases h'
    exact (cancel_mono (eqToHom (toBigFppfProj_obj B S hS 𝒳 _).symm)).mp
      ((cancel_epi (eqToHom (toBigFppfProj_obj B S hS 𝒳 _))).mp H)
  have hαbase : α.base = r := by simpa using base_eq rfl rfl α hα
  have hβbase : β.base = r := by simpa using base_eq rfl rfl β hβ
  obtain ⟨rα, α₀⟩ := α
  obtain ⟨rβ, β₀⟩ := β
  dsimp only at hαbase hβbase
  subst rα
  subst rβ
  let G := 𝒳.X.toSchPseudofunctor
  let f₀ := strictFiberHomEquiv B S hS 𝒳 V a c ha hc f
  let g₀ := strictFiberHomEquiv B S hS 𝒳 U l m hl hm g
  have hf : f.val = (⟨𝟙 V, f₀ ≫ (Cat.Hom.toNatIso (G.mapId (.mk (op V.left.obj)))).inv.app c⟩ :
      ToBigFppfHom ⟨⟨V,a⟩,ha⟩ ⟨⟨V,c⟩,hc⟩) := by
    have H := strictFiberHomEquiv_symm_val B S hS 𝒳 V a c ha hc f₀
    exact (congrArg Subtype.val ((strictFiberHomEquiv B S hS 𝒳 V a c ha hc).symm_apply_apply f)).symm.trans H
  have hg : g.val = (⟨𝟙 U, g₀ ≫ (Cat.Hom.toNatIso (G.mapId (.mk (op U.left.obj)))).inv.app m⟩ :
      ToBigFppfHom ⟨⟨U,l⟩,hl⟩ ⟨⟨U,m⟩,hm⟩) := by
    have H := strictFiberHomEquiv_symm_val B S hS 𝒳 U l m hl hm g₀
    exact (congrArg Subtype.val ((strictFiberHomEquiv B S hS 𝒳 U l m hl hm).symm_apply_apply g)).symm.trans H
  have hcore : g₀ ≫ β₀ = α₀ ≫ (G.map r.left.hom.op.toLoc).toFunctor.map f₀ := by
    let H : ToBigFppfObj B S hS 𝒳 ⥤ Pseudofunctor.CoGrothendieck G :=
      { obj := fun a => ⟨a.base.left.obj, a.fiber⟩
        map := fun φ => ⟨φ.base.left.hom, φ.fiber⟩
        map_id := by
          intro a
          fapply Pseudofunctor.CoGrothendieck.Hom.ext
          · exact congrArg (fun f => f.left.hom) (toBigFppfObj_id_base B S hS a)
          · exact (toBigFppfObj_id_fiber B S hS a).trans (by simp [G])
        map_comp := by
          intro a b c φ ψ
          fapply Pseudofunctor.CoGrothendieck.Hom.ext
          · exact congrArg (fun f => f.left.hom) (toBigFppfObj_comp_base B S hS φ ψ)
          · exact (toBigFppfObj_comp_fiber B S hS φ ψ).trans (by simp [G]) }
    have hG := H.congr_map hsq
    rw [Functor.map_comp, Functor.map_comp, hf, hg] at hG
    change (Pseudofunctor.CoGrothendieck.ι G U.left.obj).map g₀ ≫
        (⟨r.left.hom, β₀⟩ : (⟨U.left.obj,m⟩ : Pseudofunctor.CoGrothendieck G) ⟶ ⟨V.left.obj,c⟩) =
      (⟨r.left.hom, α₀⟩ : (⟨U.left.obj,l⟩ : Pseudofunctor.CoGrothendieck G) ⟶ ⟨V.left.obj,a⟩) ≫
        (Pseudofunctor.CoGrothendieck.ι G V.left.obj).map f₀ at hG
    rw [HodgeAtoms.Stack.ι_map_comp_cgHom, HodgeAtoms.Stack.cgHom_comp_ι_map] at hG
    obtain ⟨hb, hfib⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp hG
    simpa using hfib
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  have hEU := strictFiberSchemeHomEquiv_apply_hom B S hS 𝒳 U Z eU l m hl hm g
  have hER := strictFiberSchemeHomEquiv_apply_hom B S hS 𝒳 V W eV a c ha hc f
  have hJβ := strictFiberPullbackIso_hom_canonical B S hS 𝒳 U V Z W eU eV k r hr c m hc hm β₀ hβ
  have hJα := strictFiberPullbackIso_hom_canonical B S hS 𝒳 U V Z W eU eV k r hr a l ha hl α₀ hα
  refine (congrArg₂ (fun u v => u ≫ v) hEU hJβ).trans ?_
  refine Eq.trans ?_ (congrArg₂ (fun u v => u ≫ v) hJα
    (congrArg (G.map k.op.toLoc).toFunctor.map hER)).symm
  let P := (G.map eU.hom.op.toLoc).toFunctor
  let Q := (G.map r.left.hom.op.toLoc).toFunctor
  let μ := Cat.Hom.toNatIso (G.mapComp r.left.hom.op.toLoc eU.hom.op.toLoc)
  let ν := Cat.Hom.toNatIso (G.mapComp eV.hom.op.toLoc k.op.toLoc)
  have heqnat {p q : Z ⟶ V.left.obj} (h : p = q) (v : a ⟶ c) :
      (G.map p.op.toLoc).toFunctor.map v ≫
          eqToHom (congrArg (fun t : Z ⟶ V.left.obj => (G.map t.op.toLoc).toFunctor.obj c) h) =
      eqToHom (congrArg (fun t : Z ⟶ V.left.obj => (G.map t.op.toLoc).toFunctor.obj a) h) ≫
          (G.map q.op.toLoc).toFunctor.map v := by
    subst q
    simp
  let Ea := eqToHom (congrArg (fun t : Z ⟶ V.left.obj => (G.map t.op.toLoc).toFunctor.obj a) hr)
  let Ec := eqToHom (congrArg (fun t : Z ⟶ V.left.obj => (G.map t.op.toLoc).toFunctor.obj c) hr)
  have hchain : P.map (Q.map f₀) ≫ μ.inv.app c ≫ Ec ≫ ν.hom.app c =
      μ.inv.app a ≫ Ea ≫ ν.hom.app a ≫
        (G.map k.op.toLoc).toFunctor.map ((G.map eV.hom.op.toLoc).toFunctor.map f₀) := by
    calc
      _ = μ.inv.app a ≫ (G.map (eU.hom ≫ r.left.hom).op.toLoc).toFunctor.map f₀ ≫ Ec ≫
          ν.hom.app c := μ.inv.naturality_assoc f₀ _
      _ = μ.inv.app a ≫ Ea ≫ (G.map (k ≫ eV.hom).op.toLoc).toFunctor.map f₀ ≫
          ν.hom.app c := by
        simpa only [Category.assoc] using
          congrArg (fun t => μ.inv.app a ≫ t ≫ ν.hom.app c) (heqnat hr f₀)
      _ = _ := by
        simpa only [Category.assoc, Cat.Hom.comp_toFunctor, Functor.comp_map,
          op_comp, Quiver.Hom.comp_toLoc] using
          congrArg (fun t => μ.inv.app a ≫ Ea ≫ t) (ν.hom.naturality f₀)
  change P.map g₀ ≫ (P.map β₀ ≫ μ.inv.app c ≫ Ec ≫ ν.hom.app c) =
    (P.map α₀ ≫ μ.inv.app a ≫ Ea ≫ ν.hom.app a) ≫
      (G.map k.op.toLoc).toFunctor.map ((G.map eV.hom.op.toLoc).toFunctor.map f₀)
  calc
    _ = P.map (g₀ ≫ β₀) ≫ μ.inv.app c ≫ Ec ≫ ν.hom.app c := by
      rw [Functor.map_comp]
      simp only [Category.assoc]
    _ = P.map (α₀ ≫ Q.map f₀) ≫ μ.inv.app c ≫ Ec ≫ ν.hom.app c := by rw [hcore]
    _ = P.map α₀ ≫ (P.map (Q.map f₀) ≫ μ.inv.app c ≫ Ec ≫ ν.hom.app c) := by
      rw [Functor.map_comp]
      simp only [Category.assoc]
    _ = _ := by
      simpa only [Category.assoc] using congrArg (fun t => P.map α₀ ≫ t) hchain
end HodgeAtoms.Stack.StacksBridge
