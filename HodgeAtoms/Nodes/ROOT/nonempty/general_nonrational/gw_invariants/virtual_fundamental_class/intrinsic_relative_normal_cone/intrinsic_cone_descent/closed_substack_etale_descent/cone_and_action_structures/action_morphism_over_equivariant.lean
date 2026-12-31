module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_restriction_coherence

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)
local notation "onIso(" φ ", " T ", " x ")" =>
  Iso.mk ((((φ).hom.as.app ⟨op T⟩).toNatTrans.app) x) ((((φ).inv.as.app ⟨op T⟩).toNatTrans.app) x)
    (congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app x) (Iso.hom_inv_id φ))
    (congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app x) (Iso.inv_hom_id φ))
local notation "res(" Z ", " f ")" => ((Z).toSchPseudofunctor.map (f).op.toLoc).toFunctor
local notation "resNat(" φ ", " f ")" => (((φ).naturality (f).op.toLoc).hom.toNatTrans.app)

/-- The square of a modification of strong transformations, at an object. -/
private theorem modification_app {F G : SchPseudofunctor.{u}} {η θ : F ⟶ G} (m : η ≅ θ)
    {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) (x : F.obj a) :
    (m.hom.as.app b).toNatTrans.app ((F.map f).toFunctor.obj x) ≫
        (θ.naturality f).hom.toNatTrans.app x =
      (η.naturality f).hom.toNatTrans.app x ≫
        (G.map f).toFunctor.map ((m.hom.as.app a).toNatTrans.app x) :=
  congrArg (fun t => t.toNatTrans.app x) (m.hom.as.naturality f)

/-- Two modifications lift along a jointly faithful pair of strong transformations. -/
private theorem exists_iso_of_joint {F G H₁ H₂ : SchPseudofunctor.{u}} (Q : G ⟶ H₁) (R : G ⟶ H₂)
    (faithful : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ) (x y : G.obj a) (f g : x ⟶ y),
      (Q.app a).toFunctor.map f = (Q.app a).toFunctor.map g →
      (R.app a).toFunctor.map f = (R.app a).toFunctor.map g → f = g)
    (η θ : F ⟶ G) (m₁ : η ≫ Q ≅ θ ≫ Q) (m₂ : η ≫ R ≅ θ ≫ R)
    (lift : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj a),
      ∃ z : (η.app a).toFunctor.obj x ≅ (θ.app a).toFunctor.obj x,
        (Q.app a).toFunctor.map z.hom = (m₁.hom.as.app a).toNatTrans.app x ∧
          (R.app a).toFunctor.map z.hom = (m₂.hom.as.app a).toNatTrans.app x) :
    ∃ M : η ≅ θ, ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj a),
      (Q.app a).toFunctor.map ((M.hom.as.app a).toNatTrans.app x) =
          (m₁.hom.as.app a).toNatTrans.app x ∧
        (R.app a).toFunctor.map ((M.hom.as.app a).toNatTrans.app x) =
          (m₂.hom.as.app a).toNatTrans.app x := by
  choose z hQ hR using lift
  have natural : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ) {x y : F.obj a} (f : x ⟶ y),
      (η.app a).toFunctor.map f ≫ (z a y).hom = (z a x).hom ≫ (θ.app a).toFunctor.map f := by
    intro a x y f
    apply faithful
    · rw [Functor.map_comp, Functor.map_comp, hQ, hQ]
      exact (m₁.hom.as.app a).toNatTrans.naturality f
    · rw [Functor.map_comp, Functor.map_comp, hR, hR]
      exact (m₂.hom.as.app a).toNatTrans.naturality f
  have square : ∀ {H : SchPseudofunctor.{u}} (P : G ⟶ H) (m : η ≫ P ≅ θ ≫ P)
      (_ : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : F.obj a),
        (P.app a).toFunctor.map (z a x).hom = (m.hom.as.app a).toNatTrans.app x)
      {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) (x : F.obj a),
      (P.app b).toFunctor.map ((z b ((F.map f).toFunctor.obj x)).hom ≫
          (θ.naturality f).hom.toNatTrans.app x) =
        (P.app b).toFunctor.map ((η.naturality f).hom.toNatTrans.app x ≫
          (G.map f).toFunctor.map (z a x).hom) := by
    intro H P m hP a b f x
    rw [← cancel_mono ((P.naturality f).hom.toNatTrans.app ((θ.app a).toFunctor.obj x))]
    have h1 := modification_app m f x
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app, ← hP, ← hP] at h1
    have h2 := (P.naturality f).hom.toNatTrans.naturality (z a x).hom
    change (P.app b).toFunctor.map ((G.map f).toFunctor.map (z a x).hom) ≫
        (P.naturality f).hom.toNatTrans.app ((θ.app a).toFunctor.obj x) =
      (P.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj x) ≫
        (H.map f).toFunctor.map ((P.app a).toFunctor.map (z a x).hom) at h2
    simp only [Functor.map_comp, Category.assoc]
    rw [h2]
    exact h1.trans (Category.assoc _ _ _)
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (fun a => Cat.Hom.isoMk (NatIso.ofComponents (fun x => z a x) (fun f => natural a f)))
    (fun {a b} f => ?_), fun a x => ⟨hQ a x, hR a x⟩⟩
  ext x
  exact faithful b _ _ _ _ (square Q m₁ hQ f x) (square R m₂ hR f x)

/-- The square of a modification out of a composite of strong transformations. -/
private theorem comp_square {F G H : SchPseudofunctor.{u}} {α : F ⟶ G} {β : G ⟶ H} {γ : F ⟶ H}
    (m : α ≫ β ≅ γ) {a b : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : a ⟶ b) (x : F.obj a) :
    (β.app b).toFunctor.map ((α.naturality f).hom.toNatTrans.app x) ≫
        (β.naturality f).hom.toNatTrans.app ((α.app a).toFunctor.obj x) =
      (m.hom.as.app b).toNatTrans.app ((F.map f).toFunctor.obj x) ≫
        (γ.naturality f).hom.toNatTrans.app x ≫
          (H.map f).toFunctor.map ((m.inv.as.app a).toNatTrans.app x) := by
  have h₁ := modification_app m f x
  have h₂ : (m.hom.as.app a).toNatTrans.app x ≫ (m.inv.as.app a).toNatTrans.app x = 𝟙 _ :=
    congrArg (fun n => (n.as.app a).toNatTrans.app x) m.hom_inv_id
  refine Eq.symm ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Functor.map_comp _ _ _).symm.trans
    ((congrArg _ h₂).trans (CategoryTheory.Functor.map_id _ _)))).trans ?_
  exact (Category.comp_id _).trans (Pseudofunctor.StrongTrans.comp_naturality_hom_app α β f x)

/-- The unit law, after the first projection. -/
private theorem unit_q {C : Type*} [Category C] (K : C ⥤ C) (uA : ∀ y : C, y ⟶ K.obj y)
    (uAn : ∀ {y y' : C} (g : y ⟶ y'), g ≫ uA y' = uA y ≫ K.map g) {a₀ a b₀ b c : C}
    (x : a₀ ⟶ a) (n₁ : a ⟶ b) (m : a₀ ≅ b₀) (bu : b₀ ⟶ b) (act₁ : b ⟶ K.obj b₀)
    (act₂ : c ≅ K.obj a₀) (cu : a₀ ⟶ c) {zz : a ⟶ c} (hz : zz = n₁ ≫ act₁ ≫ K.map m.inv ≫ act₂.inv)
    (hn : x ≫ n₁ = m.hom ≫ bu) (eB : bu ≫ act₁ = uA b₀) (eC : cu ≫ act₂.hom = uA a₀) :
    x ≫ zz = cu := by
  rw [hz, reassoc_of% hn, reassoc_of% eB, ← reassoc_of% (uAn m.inv), m.hom_inv_id_assoc,
    Iso.comp_inv_eq, eC]

/-- The unit law, after the projection to the base. -/
private theorem unit_π {C : Type*} [Category C] {a₀ a b₀ b c : C} (x : a₀ ⟶ a) (p₁ : a ⟶ b)
    (p : a₀ ≅ b₀) (bu : b₀ ⟶ b) (sB : b ⟶ b₀) (sC : c ≅ a₀) (cu : a₀ ⟶ c)
    {zz : a ⟶ c} (hz : zz = p₁ ≫ sB ≫ p.inv ≫ sC.inv)
    (hn : x ≫ p₁ = p.hom ≫ bu) (eB : bu ≫ sB = 𝟙 _) (eC : cu ≫ sC.hom = 𝟙 _) :
    x ≫ zz = cu := by
  rw [hz, reassoc_of% hn, reassoc_of% eB, p.hom_inv_id_assoc, ← cancel_mono sC.hom,
    sC.inv_hom_id, eC]

/-- The zero law, after the first projection. -/
private theorem zero_q {C D E : Type*} [Category C] [Category D] [Category E] (P : C ⥤ D)
    (H : E ⥤ D) (Z : D ⥤ C) (K : C ⥤ C) (Az : ∀ y : C, K.obj y ⟶ Z.obj (P.obj y))
    (AzN : ∀ {y y' : C} (g : y ⟶ y'), K.map g ≫ Az y' = Az y ≫ Z.map (P.map g))
    {a b qB qC qm c₀ c₁ : C} {e₁ e₂ : E} (x : a ⟶ b) (n₀ : b ⟶ c₀) (n₁ : a ⟶ qm)
    (bz : qm ⟶ c₀) (zm₁ : c₀ ⟶ Z.obj (H.obj e₁)) (PCz : c₁ ≅ Z.obj (H.obj e₁)) (m : qC ≅ qB)
    (act₁ : qm ⟶ K.obj qB) {c : C} (act₂ : c ≅ K.obj qC) {c' : C} (PCzφ : c' ≅ Z.obj (H.obj e₂))
    (oB : P.obj qB ⟶ H.obj e₁) (oC : P.obj qC ⟶ H.obj e₂) (p : e₂ ≅ e₁)
    {cz' : c ⟶ c'} (c₃ : c' ⟶ c₁) {zz : a ⟶ c} {zm : b ⟶ c₁}
    (hz : zz = n₁ ≫ act₁ ≫ K.map m.inv ≫ act₂.inv) (hzm : zm = n₀ ≫ zm₁ ≫ PCz.inv)
    (hn : x ≫ n₀ = n₁ ≫ bz)
    (eB : bz ≫ zm₁ = act₁ ≫ Az qB ≫ Z.map oB) (eC : cz' ≫ PCzφ.hom = act₂.hom ≫ Az qC ≫ Z.map oC)
    (hZn : c₃ ≫ PCz.hom = PCzφ.hom ≫ Z.map (H.map p.hom))
    (hc : P.map m.hom ≫ oB = oC ≫ H.map p.hom) :
    x ≫ zm = zz ≫ cz' ≫ c₃ := by
  subst hz hzm
  have h : P.map m.inv ≫ oC ≫ H.map p.hom = oB := by
    rw [← hc, ← P.map_comp_assoc, m.inv_hom_id, P.map_id, Category.id_comp]
  rw [← cancel_mono PCz.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hn, eB, hZn, reassoc_of% eC, act₂.inv_hom_id_assoc, reassoc_of% (AzN m.inv),
    ← Z.map_comp, ← Z.map_comp, h]

/-- The zero law, after the projection to the base. -/
private theorem zero_π {C : Type*} [Category C] {a b c₀ c₁ d qB qC qm e : C} (x : a ⟶ b)
    (p₀ : b ⟶ c₀) (p₁ : a ⟶ qm) (bz : qm ⟶ c₀) (bzso : c₀ ⟶ qB) (czso : c₁ ≅ qB)
    (p : qC ≅ qB) (sC : d ≅ qC) (sB : qm ⟶ qB) (cz : d ⟶ e) (czsoφ : e ≅ qC) (c₂ : e ⟶ c₁)
    {zz : a ⟶ d} {zm : b ⟶ c₁} (hz : zz = p₁ ≫ sB ≫ p.inv ≫ sC.inv)
    (hzm : zm = p₀ ≫ bzso ≫ czso.inv)
    (hn : x ≫ p₀ = p₁ ≫ bz) (eB : bz ≫ bzso = sB) (eC : cz ≫ czsoφ.hom = sC.hom)
    (hN : c₂ ≫ czso.hom = czsoφ.hom ≫ p.hom) :
    x ≫ zm = zz ≫ cz ≫ c₂ := by
  subst hz hzm
  rw [← cancel_mono czso.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hn, eB, hN, reassoc_of% eC, sC.inv_hom_id_assoc, p.inv_hom_id, Category.comp_id]

/-- The associativity law, after the first projection. -/
private theorem assoc_q {R : Type*} [Mul R] {WB WC Z : Type*} [Category WB] [Category WC]
    [Category Z] (φ : WB ⥤ WC) (qC : WC ⥤ Z) (qB : WB ⥤ Z)
    (m : ∀ w, qC.obj (φ.obj w) ≅ qB.obj w)
    (mn : ∀ {x y : WB} (k : x ⟶ y), qC.map (φ.map k) ≫ (m y).hom = (m x).hom ≫ qB.map k)
    (Bm : R → WB ⥤ WB) (Cm : R → WC ⥤ WC) (Am : R → Z ⥤ Z)
    (actB : ∀ s, Bm s ⋙ qB ≅ qB ⋙ Am s) (actC : ∀ s, Cm s ⋙ qC ≅ qC ⋙ Am s)
    (assB : ∀ s t, Bm (s * t) ≅ Bm t ⋙ Bm s) (assC : ∀ s t, Cm (s * t) ≅ Cm t ⋙ Cm s)
    (assA : ∀ s t, Am (s * t) ≅ Am t ⋙ Am s)
    (respB : ∀ s t w, (actB (s * t)).hom.app w ≫ (assA s t).hom.app (qB.obj w) =
      qB.map ((assB s t).hom.app w) ≫ (actB s).hom.app ((Bm t).obj w) ≫
        (Am s).map ((actB t).hom.app w))
    (respC : ∀ s t w, (actC (s * t)).hom.app w ≫ (assA s t).hom.app (qC.obj w) =
      qC.map ((assC s t).hom.app w) ≫ (actC s).hom.app ((Cm t).obj w) ≫
        (Am s).map ((actC t).hom.app w))
    (z : ∀ s w, φ.obj ((Bm s).obj w) ≅ (Cm s).obj (φ.obj w))
    (hz : ∀ s w, qC.map (z s w).hom = (m ((Bm s).obj w)).hom ≫ (actB s).hom.app w ≫
      (Am s).map (m w).inv ≫ ((actC s).app (φ.obj w)).inv)
    (s t : R) (w : WB) :
    qC.map ((z (s * t) w).hom ≫ (assC s t).hom.app (φ.obj w)) =
      qC.map (φ.map ((assB s t).hom.app w) ≫ (z s ((Bm t).obj w)).hom ≫
        (Cm s).map (z t w).hom) := by
  have hCs : qC.map ((Cm s).map (z t w).hom) =
      (actC s).hom.app (φ.obj ((Bm t).obj w)) ≫ (Am s).map (qC.map (z t w).hom) ≫
        (actC s).inv.app ((Cm t).obj (φ.obj w)) := by
    have h := (actC s).hom.naturality (z t w).hom
    simp only [Functor.comp_map] at h
    rw [reassoc_of% h.symm, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  have hC : qC.map ((assC s t).hom.app (φ.obj w)) =
      (actC (s * t)).hom.app (φ.obj w) ≫ (assA s t).hom.app (qC.obj (φ.obj w)) ≫
        (Am s).map ((actC t).inv.app (φ.obj w)) ≫ (actC s).inv.app ((Cm t).obj (φ.obj w)) := by
    have h := (assC s t).hom.app (φ.obj w)
    have hr := respC s t (φ.obj w)
    rw [reassoc_of% hr]
    have e : (Am s).map ((actC t).hom.app (φ.obj w)) ≫ (Am s).map ((actC t).inv.app (φ.obj w)) =
        𝟙 _ := by
      rw [← (Am s).map_comp, Iso.hom_inv_id_app]
      exact (Am s).map_id _
    rw [reassoc_of% e, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  have hA := (assA s t).hom.naturality (m w).inv
  simp only [Functor.comp_map] at hA
  rw [qC.map_comp, qC.map_comp, qC.map_comp, hz, hz, hCs, hz, hC]
  simp only [Category.assoc, Iso.app_inv, Iso.inv_hom_id_app_assoc]
  rw [reassoc_of% (mn ((assB s t).hom.app w))]
  congr 1
  rw [reassoc_of% hA, reassoc_of% (respB s t w)]
  simp only [Functor.map_comp, Category.assoc]
  have e : (Am s).map (m ((Bm t).obj w)).inv ≫ (Am s).map (m ((Bm t).obj w)).hom = 𝟙 _ := by
    rw [← (Am s).map_comp, (m ((Bm t).obj w)).inv_hom_id]
    exact (Am s).map_id _
  rw [reassoc_of% e]

/-- The associativity law, after the projection to the base. -/
private theorem assoc_π {C : Type*} [Category C] {a qst qB qC cst x₀ qsz z₃ z₄ w z₂ v : C}
    (pm : a ⟶ qst) (sBst : qst ⟶ qB) (p : qC ≅ qB) (cas : cst ⟶ z₂) (sCst : cst ≅ qC)
    (x : a ⟶ x₀) (pm_s : x₀ ⟶ qsz) (bas : qst ⟶ qsz) (sBs : qsz ⟶ z₃) (pz : z₄ ≅ z₃)
    (sCsz : w ≅ z₄) (sCs' : z₂ ≅ v) (sCt : v ≅ qC) (sBt : z₃ ⟶ qB) (at_ : w ⟶ z₂) (pat : z₄ ⟶ v)
    (hn : x ≫ pm_s = pm ≫ bas) (eB : bas ≫ sBs ≫ sBt = sBst)
    (eC : cas ≫ sCs'.hom ≫ sCt.hom = sCst.hom) (hN : at_ ≫ sCs'.hom = sCsz.hom ≫ pat)
    (hpt : pat = pz.hom ≫ sBt ≫ p.inv ≫ sCt.inv) {zz : a ⟶ cst} {zz' : x₀ ⟶ w}
    (hz : zz = pm ≫ sBst ≫ p.inv ≫ sCst.inv) (hz' : zz' = pm_s ≫ sBs ≫ pz.inv ≫ sCsz.inv) :
    zz ≫ cas = x ≫ zz' ≫ at_ := by
  subst hz hz'
  rw [← cancel_mono (sCs'.hom ≫ sCt.hom)]
  simp only [Category.assoc]
  rw [eC, sCst.inv_hom_id, Category.comp_id, reassoc_of% hN, sCsz.inv_hom_id_assoc, hpt]
  simp only [Category.assoc, pz.inv_hom_id_assoc, sCt.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hn, reassoc_of% eB]

/-- The restriction law, after the first projection. -/
private theorem restrict_q {C C' D D' : Type*} [Category C] [Category C'] [Category D]
    [Category D'] (F' : D' ⥤ C') (R : C ⥤ C') (R' : D ⥤ D') (F : D ⥤ C) (H' : D' ⥤ D')
    (K' : C' ⥤ C') (K : C ⥤ C) (pA : ∀ y : C, K'.obj (R.obj y) ⟶ R.obj (K.obj y))
    (pAn : ∀ {y y' : C} (g : y ⟶ y'), K'.map (R.map g) ≫ pA y' = pA y ≫ R.map (K.map g))
    {x₀ x₁ x₂ : D'} {y y' : D} (a' : x₀ ⟶ H'.obj x₁) (Hg : H'.obj x₁ ⟶ H'.obj (R'.obj y))
    (pC : H'.obj (R'.obj y) ⟶ R'.obj y') (g : x₁ ⟶ R'.obj y)
    (pB : x₀ ⟶ x₂) {t : D} (φf : x₂ ⟶ R'.obj t) (act₂' : F'.obj (H'.obj (R'.obj y)) ≅ K'.obj (F'.obj (R'.obj y)))
    (act₂ : F.obj y' ≅ K.obj (F.obj y))
    {b c : C} (n : F.obj y ≅ b) {n₁ q₁ : C'} (m₁ : F'.obj x₀ ⟶ n₁) (act₁' : n₁ ⟶ K'.obj q₁)
    (nu : F'.obj x₁ ≅ q₁) (act₂'' : F'.obj (H'.obj x₁) ≅ K'.obj (F'.obj x₁))
    (qn : F'.obj (R'.obj y') ⟶ R.obj (F.obj y')) (qn₀ : F'.obj (R'.obj y) ⟶ R.obj (F.obj y))
    (qnB : q₁ ⟶ R.obj b) (a : t ⟶ y') (nBm : F.obj t ≅ c) (act₁ : c ⟶ K.obj b)
    {n₂ : C'} (nu₂ : F'.obj x₂ ≅ n₂) {qnB' : n₂ ⟶ R.obj c}
    (h₁ : F'.map a' = m₁ ≫ act₁' ≫ K'.map nu.inv ≫ act₂''.inv)
    (h₂ : F'.map Hg ≫ act₂'.hom = act₂''.hom ≫ K'.map (F'.map g))
    (h₃ : F'.map pC ≫ qn ≫ R.map act₂.hom = act₂'.hom ≫ K'.map qn₀ ≫ pA (F.obj y))
    (h₄ : F'.map g ≫ qn₀ = nu.hom ≫ qnB ≫ R.map n.inv)
    {qnt : F'.obj (R'.obj t) ⟶ R.obj (F.obj t)}
    (h₆ : F'.map (R'.map a) ≫ qn = qnt ≫ R.map (F.map a))
    (h₇ : F.map a = nBm.hom ≫ act₁ ≫ K.map n.inv ≫ act₂.inv)
    (h₈ : F'.map φf ≫ qnt = nu₂.hom ≫ qnB' ≫ R.map nBm.inv)
    {mB : n₁ ⟶ n₂} (h₉ : F'.map pB ≫ nu₂.hom = m₁ ≫ mB)
    (h₁₀ : mB ≫ qnB' ≫ R.map act₁ = act₁' ≫ K'.map qnB ≫ pA b)
    [Mono (qn ≫ R.map act₂.hom)] :
    F'.map a' ≫ F'.map Hg ≫ F'.map pC = F'.map pB ≫ F'.map φf ≫ F'.map (R'.map a) := by
  have l : F'.map a' ≫ F'.map Hg ≫ F'.map pC ≫ qn ≫ R.map act₂.hom =
      m₁ ≫ act₁' ≫ K'.map qnB ≫ pA b ≫ R.map (K.map n.inv) := by
    rw [h₃, reassoc_of% h₂, h₁]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← K'.map_comp_assoc, ← K'.map_comp_assoc, Category.assoc, h₄, nu.inv_hom_id_assoc,
      K'.map_comp, Category.assoc, pAn]
  have r : F'.map pB ≫ F'.map φf ≫ F'.map (R'.map a) ≫ qn ≫ R.map act₂.hom =
      m₁ ≫ act₁' ≫ K'.map qnB ≫ pA b ≫ R.map (K.map n.inv) := by
    have e : nBm.inv ≫ F.map a ≫ act₂.hom = act₁ ≫ K.map n.inv := by
      rw [h₇]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h₆, reassoc_of% h₈, ← R.map_comp, ← R.map_comp, e, R.map_comp,
      reassoc_of% h₉, reassoc_of% h₁₀]
  rw [← cancel_mono (qn ≫ R.map act₂.hom)]
  simp only [Category.assoc]
  exact l.trans r.symm

/-- The restriction law, after the projection to the base. -/
private theorem restrict_π {C C' D D' : Type*} [Category C] [Category C'] [Category D]
    [Category D'] (F' : D' ⥤ C') (R : C ⥤ C') (R' : D ⥤ D') (F : D ⥤ C) (H' : D' ⥤ D')
    {x₀ x₁ x₂ : D'} {y y' : D} (a' : x₀ ⟶ H'.obj x₁) (Hg : H'.obj x₁ ⟶ H'.obj (R'.obj y))
    (pC : H'.obj (R'.obj y) ⟶ R'.obj y') (g : x₁ ⟶ R'.obj y) (pB : x₀ ⟶ x₂)
    (sC' : F'.obj (H'.obj (R'.obj y)) ≅ F'.obj (R'.obj y)) (sC : F.obj y' ≅ F.obj y)
    {b c : C} (n : F.obj y ≅ b) {t : D} (φf : x₂ ⟶ R'.obj t) {n₁ q₁ : C'}
    (m₁ : F'.obj x₀ ⟶ n₁) (sC'' : F'.obj (H'.obj x₁) ≅ F'.obj x₁) (sB' : n₁ ⟶ q₁)
    (nu : F'.obj x₁ ≅ q₁) (qn : F'.obj (R'.obj y') ⟶ R.obj (F.obj y'))
    (qn₀ : F'.obj (R'.obj y) ⟶ R.obj (F.obj y)) (qnB : q₁ ⟶ R.obj b) (a : t ⟶ y')
    (nBm : F.obj t ≅ c) (sB : c ⟶ b) {n₂ : C'} (nu₂ : F'.obj x₂ ≅ n₂) {qnB' : n₂ ⟶ R.obj c}
    (h₁ : F'.map a' = m₁ ≫ sB' ≫ nu.inv ≫ sC''.inv)
    (h₂ : F'.map Hg ≫ sC'.hom = sC''.hom ≫ F'.map g)
    (h₃ : F'.map pC ≫ qn ≫ R.map sC.hom = sC'.hom ≫ qn₀)
    (h₄ : F'.map g ≫ qn₀ = nu.hom ≫ qnB ≫ R.map n.inv)
    {qnt : F'.obj (R'.obj t) ⟶ R.obj (F.obj t)}
    (h₆ : F'.map (R'.map a) ≫ qn = qnt ≫ R.map (F.map a))
    (h₇ : F.map a = nBm.hom ≫ sB ≫ n.inv ≫ sC.inv)
    (h₈ : F'.map φf ≫ qnt = nu₂.hom ≫ qnB' ≫ R.map nBm.inv)
    {mB : n₁ ⟶ n₂} (h₉ : F'.map pB ≫ nu₂.hom = m₁ ≫ mB)
    (h₁₀ : mB ≫ qnB' ≫ R.map sB = sB' ≫ qnB)
    [Mono (qn ≫ R.map sC.hom)] :
    F'.map a' ≫ F'.map Hg ≫ F'.map pC = F'.map pB ≫ F'.map φf ≫ F'.map (R'.map a) := by
  have l : F'.map a' ≫ F'.map Hg ≫ F'.map pC ≫ qn ≫ R.map sC.hom =
      m₁ ≫ sB' ≫ qnB ≫ R.map n.inv := by
    rw [h₃, reassoc_of% h₂, h₁]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [h₄, nu.inv_hom_id_assoc]
  have r : F'.map pB ≫ F'.map φf ≫ F'.map (R'.map a) ≫ qn ≫ R.map sC.hom =
      m₁ ≫ sB' ≫ qnB ≫ R.map n.inv := by
    have e : nBm.inv ≫ F.map a ≫ sC.hom = sB ≫ n.inv := by
      rw [h₇]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h₆, reassoc_of% h₈, ← R.map_comp, ← R.map_comp, e, R.map_comp,
      reassoc_of% h₉, reassoc_of% h₁₀]
  rw [← cancel_mono (qn ≫ R.map sC.hom)]
  simp only [Category.assoc]
  exact l.trans r.symm

/-- Splitting an image of a composite on the left. -/
private theorem map_two_one {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {a b c : C}
    (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c) (H : F.map f ≫ F.map g = F.map h) :
    F.map (f ≫ g) = F.map h :=
  (F.map_comp f g).trans H

/-- Splitting images of composites of two and of three morphisms. -/
private theorem map_two_three {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {a b b' c' c : C} (f : a ⟶ b) (g : b ⟶ c) (f' : a ⟶ b') (g' : b' ⟶ c') (h' : c' ⟶ c)
    (H : F.map f ≫ F.map g = F.map f' ≫ F.map g' ≫ F.map h') :
    F.map (f ≫ g) = F.map (f' ≫ g' ≫ h') := by
  rw [F.map_comp, H, F.map_comp, F.map_comp]

/-- Splitting images of composites of three morphisms. -/
private theorem map_three_three {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {a b₁ b₂ b' c' c : C} (f : a ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ c) (f' : a ⟶ b') (g' : b' ⟶ c')
    (h' : c' ⟶ c) (H : F.map f ≫ F.map g ≫ F.map h = F.map f' ≫ F.map g' ≫ F.map h') :
    F.map (f ≫ g ≫ h) = F.map (f' ≫ g' ≫ h') := by
  rw [F.map_comp, F.map_comp, H, F.map_comp, F.map_comp]

/-- The restriction comparison of an action lies over the base. -/
private theorem pullback_over {S : Scheme.{u}} {X Z : StackInGroupoids.{u}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z π p) {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    (z : Z.toSchPseudofunctor.obj ⟨op T⟩) :
    atTest(π, T').map (scalarActionPullbackAt π p A.action f s (A.restrictSection f s) z) ≫
        resNat(π, f) ((A.m T s).obj z) ≫
          res(X, f).map (scalarOverAt π p A.action A.action_over T s z) =
      scalarOverAt π p A.action A.action_over T' (f.appTop s) (res(Z, f).obj z) ≫
        resNat(π, f) z := by
  have hSection : ((A.restrictSection f s).hom.app z).snd = 𝟙 _ :=
    A.coherence.2.2.2.2.2.2.1 f s z
  let x := (scalarSectionOnTest π p T s).obj z
  have hMod := modification_app A.action_over f.op.toLoc x
  have hNat := (A.action_over.hom.as.app ⟨op T'⟩).toNatTrans.naturality
    ((A.restrictSection f s).hom.app z)
  have hSnd : (atTest(TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) π ≫ π, T')).map
      ((A.restrictSection f s).hom.app z) = 𝟙 _ := by
    change atTest(π, T').map ((A.restrictSection f s).hom.app z).snd = 𝟙 _
    rw [hSection]
    exact CategoryTheory.Functor.map_id _ _
  replace hNat := hNat.trans ((congrArg (_ ≫ ·) hSnd).trans (Category.comp_id _))
  have hTarget : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)) p) π ≫ π).naturality
          f.op.toLoc).hom.toNatTrans.app x = resNat(π, f) z := by
    refine (Pseudofunctor.StrongTrans.comp_naturality_hom_app _ π f.op.toLoc x).trans ?_
    change atTest(π, T').map (𝟙 _) ≫ resNat(π, f) z = resNat(π, f) z
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  replace hMod := (congrArg (_ ≫ ·) hTarget.symm).trans (hMod.trans
    (congrArg (· ≫ _)
      (Pseudofunctor.StrongTrans.comp_naturality_hom_app A.action π f.op.toLoc x)))
  dsimp only [scalarActionPullbackAt, scalarOverAt]
  rw [Functor.map_comp, Category.assoc]
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans hMod.symm)).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hNat)

/-- The zero-section lift is compatible over the base. -/
private theorem compat_zero {C D E : Type*} [Category C] [Category D] [Category E] (P : D ⥤ C)
    (H : E ⥤ C) {a b c d : D} (q : a ⟶ b) (z₁ : b ⟶ d) (z₂ : c ≅ d)
    {y₁ y₂ y₃ y₄ : E} (s : P.obj d ⟶ H.obj y₃) (oB : P.obj b ⟶ H.obj y₂) (bz : y₂ ⟶ y₃)
    (cz : y₄ ≅ y₃) (oC : P.obj c ⟶ H.obj y₄) (oφ : P.obj a ⟶ H.obj y₁) (p : y₁ ⟶ y₂)
    (e₁ : P.map z₁ ≫ s = oB ≫ H.map bz) (e₂ : P.map z₂.hom ≫ s = oC ≫ H.map cz.hom)
    (hc : P.map q ≫ oB = oφ ≫ H.map p) :
    P.map (q ≫ z₁ ≫ z₂.inv) ≫ oC = oφ ≫ H.map (p ≫ bz ≫ cz.inv) := by
  have h₂ : P.map z₂.inv ≫ oC = s ≫ H.map cz.inv := by
    rw [← cancel_epi (P.map z₂.hom), ← P.map_comp_assoc, z₂.hom_inv_id, P.map_id,
      Category.id_comp, reassoc_of% e₂, ← H.map_comp, cz.hom_inv_id, H.map_id, Category.comp_id]
  simp only [P.map_comp, H.map_comp, Category.assoc]
  rw [h₂, reassoc_of% e₁, reassoc_of% hc]

/-- The action lift is compatible over the base. -/
private theorem compat_act {C D E : Type*} [Category C] [Category D] [Category E] (P : D ⥤ C)
    (H : E ⥤ C) (K : D ⥤ D) (sA : ∀ y : D, P.obj (K.obj y) ⟶ P.obj y)
    (sAn : ∀ {y y' : D} (g : y ⟶ y'), P.map (K.map g) ≫ sA y' = sA y ≫ P.map g)
    {a b qB qC qm : D} (q₁ : a ⟶ b) (act₁ : b ⟶ K.obj qB) (q₂ : qC ≅ qB)
    (act₂ : qm ≅ K.obj qC) {yB yC yBm yCm yφm : E} (oB : P.obj qB ⟶ H.obj yB)
    (oCφ : P.obj qC ⟶ H.obj yC) (p : yC ≅ yB) (oBm : P.obj b ⟶ H.obj yBm)
    (sC : yCm ≅ yC) (oCm : P.obj qm ⟶ H.obj yCm) (oφm : P.obj a ⟶ H.obj yφm) (pm : yφm ⟶ yBm)
    {sB : yBm ⟶ yB}
    (eB : P.map act₁ ≫ sA qB ≫ oB = oBm ≫ H.map sB)
    (eC : P.map act₂.hom ≫ sA qC ≫ oCφ = oCm ≫ H.map sC.hom)
    (hc : P.map q₂.hom ≫ oB = oCφ ≫ H.map p.hom) (hcm : P.map q₁ ≫ oBm = oφm ≫ H.map pm) :
    P.map (q₁ ≫ act₁ ≫ K.map q₂.inv ≫ act₂.inv) ≫ oCm =
      oφm ≫ H.map (pm ≫ sB ≫ p.inv ≫ sC.inv) := by
  have h₁ : P.map q₂.inv ≫ oCφ = oB ≫ H.map p.inv := by
    rw [← cancel_epi (P.map q₂.hom), ← P.map_comp_assoc, q₂.hom_inv_id, P.map_id,
      Category.id_comp, reassoc_of% hc, ← H.map_comp, p.hom_inv_id, H.map_id, Category.comp_id]
  have h₂ : P.map act₂.inv ≫ oCm = sA qC ≫ oCφ ≫ H.map sC.inv := by
    rw [← cancel_epi (P.map act₂.hom), ← P.map_comp_assoc, act₂.hom_inv_id, P.map_id,
      Category.id_comp, reassoc_of% eC, ← H.map_comp, sC.hom_inv_id, H.map_id, Category.comp_id]
  simp only [P.map_comp, H.map_comp, Category.assoc]
  rw [h₂, reassoc_of% (sAn q₂.inv), reassoc_of% h₁, reassoc_of% eB, reassoc_of% hcm]

/-- The action lift is natural in the object, after the first projection. -/
private theorem natural_q {C D E : Type*} [Category C] [Category D] [Category E] (Q : D ⥤ C)
    (F : E ⥤ D) (QB : E ⥤ C) (KB : E ⥤ E) (KC : D ⥤ D) (K : C ⥤ C) {w w' : E} (g : w ⟶ w')
    (n : Q.obj (F.obj (KB.obj w)) ≅ QB.obj (KB.obj w))
    (n' : Q.obj (F.obj (KB.obj w')) ≅ QB.obj (KB.obj w'))
    (act₁ : QB.obj (KB.obj w) ⟶ K.obj (QB.obj w)) (act₁' : QB.obj (KB.obj w') ⟶ K.obj (QB.obj w'))
    (m : Q.obj (F.obj w) ≅ QB.obj w) (m' : Q.obj (F.obj w') ≅ QB.obj w')
    (act₂ : Q.obj (KC.obj (F.obj w)) ≅ K.obj (Q.obj (F.obj w)))
    (act₂' : Q.obj (KC.obj (F.obj w')) ≅ K.obj (Q.obj (F.obj w')))
    (h₁ : Q.map (F.map (KB.map g)) ≫ n'.hom = n.hom ≫ QB.map (KB.map g))
    (h₂ : QB.map (KB.map g) ≫ act₁' = act₁ ≫ K.map (QB.map g))
    (h₃ : Q.map (F.map g) ≫ m'.hom = m.hom ≫ QB.map g)
    (h₄ : Q.map (KC.map (F.map g)) ≫ act₂'.hom = act₂.hom ≫ K.map (Q.map (F.map g))) :
    Q.map (F.map (KB.map g)) ≫ n'.hom ≫ act₁' ≫ K.map m'.inv ≫ act₂'.inv =
      (n.hom ≫ act₁ ≫ K.map m.inv ≫ act₂.inv) ≫ Q.map (KC.map (F.map g)) := by
  have h₅ : QB.map g ≫ m'.inv = m.inv ≫ Q.map (F.map g) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, h₃]
  rw [← cancel_mono act₂'.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h₄, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, ← K.map_comp, h₅, K.map_comp]

/-- The action lift is natural in the object, after the projection to the base. -/
private theorem natural_π {C D E : Type*} [Category C] [Category D] [Category E] (Q : D ⥤ C)
    (F : E ⥤ D) (QB : E ⥤ C) (KB : E ⥤ E) (KC : D ⥤ D) {w w' : E} (g : w ⟶ w')
    (n : Q.obj (F.obj (KB.obj w)) ≅ QB.obj (KB.obj w))
    (n' : Q.obj (F.obj (KB.obj w')) ≅ QB.obj (KB.obj w'))
    (sB : QB.obj (KB.obj w) ⟶ QB.obj w) (sB' : QB.obj (KB.obj w') ⟶ QB.obj w')
    (m : Q.obj (F.obj w) ≅ QB.obj w) (m' : Q.obj (F.obj w') ≅ QB.obj w')
    (sC : Q.obj (KC.obj (F.obj w)) ≅ Q.obj (F.obj w))
    (sC' : Q.obj (KC.obj (F.obj w')) ≅ Q.obj (F.obj w'))
    (h₁ : Q.map (F.map (KB.map g)) ≫ n'.hom = n.hom ≫ QB.map (KB.map g))
    (h₂ : QB.map (KB.map g) ≫ sB' = sB ≫ QB.map g)
    (h₃ : Q.map (F.map g) ≫ m'.hom = m.hom ≫ QB.map g)
    (h₄ : Q.map (KC.map (F.map g)) ≫ sC'.hom = sC.hom ≫ Q.map (F.map g)) :
    Q.map (F.map (KB.map g)) ≫ n'.hom ≫ sB' ≫ m'.inv ≫ sC'.inv =
      (n.hom ≫ sB ≫ m.inv ≫ sC.inv) ≫ Q.map (KC.map (F.map g)) := by
  have h₅ : QB.map g ≫ m'.inv = m.inv ≫ Q.map (F.map g) := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, h₃]
  rw [← cancel_mono sC'.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h₄, Iso.inv_hom_id_assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, h₅]

/-- The comparison of the zero sections. -/
private theorem exists_zero_lift
    {S : Scheme.{u}}
    {X Y Z ZB ZC : StackInGroupoids.{u}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {πB : ZB.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {πC : ZC.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π p} {h : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {B : PointedContractingA1Action Y ZB πB pY} {C : PointedContractingA1Action Y ZC πC pY}
    (PB : ActionMorphismOver A h B) (PC : ActionMorphismOver A h C)
    (φ : ZB.toSchPseudofunctor ⟶ ZC.toSchPseudofunctor) (φq : φ ≫ PC.q ≅ PB.q)
    (φπ : φ ≫ πC ≅ πB)
    (hcompat : ∀ (T : Scheme.{u}) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(π, T).map (onTest(φq, T) w) ≫ onTest(PB.over, T) w =
        onTest(PC.over, T) (atTest(φ, T).obj w) ≫ atTest(h, T).map (onTest(φπ, T) w))
    (faithful : ∀ (T : Scheme.{u}) (a b : ZC.toSchPseudofunctor.obj ⟨op T⟩) (f g : a ⟶ b),
      atTest(PC.q, T).map f = atTest(PC.q, T).map g → atTest(πC, T).map f = atTest(πC, T).map g →
        f = g)
    (full : ∀ (T : Scheme.{u}) (a b : ZC.toSchPseudofunctor.obj ⟨op T⟩)
      (f₁ : atTest(PC.q, T).obj a ⟶ atTest(PC.q, T).obj b)
      (f₂ : atTest(πC, T).obj a ⟶ atTest(πC, T).obj b),
      atTest(π, T).map f₁ ≫ onTest(PC.over, T) b = onTest(PC.over, T) a ≫ atTest(h, T).map f₂ →
        ∃ f : a ≅ b, atTest(PC.q, T).map f.hom = f₁ ∧ atTest(πC, T).map f.hom = f₂)
    : ∃ M : B.zeroSection ≫ φ ≅ C.zeroSection,
    ∀ (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(PC.q, T).map (onTest(M, T) y) =
          onTest(φq, T) (atTest(B.zeroSection, T).obj y) ≫ onTest(PB.zeroMod, T) y ≫
            (onIso(PC.zeroMod, T, y)).inv ∧
        atTest(πC, T).map (onTest(M, T) y) =
          onTest(φπ, T) (atTest(B.zeroSection, T).obj y) ≫ onTest(B.zeroSection_over, T) y ≫
            (onIso(C.zeroSection_over, T, y)).inv := by
  let m₁ : (B.zeroSection ≫ φ) ≫ PC.q ≅ C.zeroSection ≫ PC.q :=
    α_ B.zeroSection φ PC.q ≪≫ whiskerLeftIso B.zeroSection φq ≪≫ PB.zeroMod ≪≫
      PC.zeroMod.symm
  let m₂ : (B.zeroSection ≫ φ) ≫ πC ≅ C.zeroSection ≫ πC :=
    α_ B.zeroSection φ πC ≪≫ whiskerLeftIso B.zeroSection φπ ≪≫ B.zeroSection_over ≪≫
      C.zeroSection_over.symm
  have h₁ : ∀ (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩), onTest(m₁, T) y =
      onTest(φq, T) (atTest(B.zeroSection, T).obj y) ≫ onTest(PB.zeroMod, T) y ≫
        (onIso(PC.zeroMod, T, y)).inv := by
    intro T y
    dsimp only [m₁]
    simp
    rfl
  have h₂ : ∀ (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩), onTest(m₂, T) y =
      onTest(φπ, T) (atTest(B.zeroSection, T).obj y) ≫ onTest(B.zeroSection_over, T) y ≫
        (onIso(C.zeroSection_over, T, y)).inv := by
    intro T y
    dsimp only [m₂]
    simp
    rfl
  obtain ⟨M, hM⟩ := exists_iso_of_joint PC.q πC (fun a => faithful a.as.unop)
    (B.zeroSection ≫ φ) C.zeroSection m₁ m₂ (fun a y => by
      obtain ⟨T⟩ := a
      obtain ⟨z, hz₁, hz₂⟩ := full T.unop (atTest(φ, T.unop).obj (atTest(B.zeroSection, T.unop).obj y))
        (atTest(C.zeroSection, T.unop).obj y) _ _
        (compat_zero (atTest(π, T.unop)) (atTest(h, T.unop))
          (onTest(φq, T.unop) (atTest(B.zeroSection, T.unop).obj y))
          (onTest(PB.zeroMod, T.unop) y) (onIso(PC.zeroMod, T.unop, y)) _ _ _
          (onIso(C.zeroSection_over, T.unop, y)) _ _ _
          (PB.zeroMod_over T.unop y) (PC.zeroMod_over T.unop y)
          (hcompat T.unop (atTest(B.zeroSection, T.unop).obj y)))
      exact ⟨z, hz₁.trans (h₁ T.unop y).symm, hz₂.trans (h₂ T.unop y).symm⟩)
  exact ⟨M, fun T y => ⟨(hM ⟨op T⟩ y).1.trans (h₁ T y), (hM ⟨op T⟩ y).2.trans (h₂ T y)⟩⟩

/-- The comparisons of the scalar actions. -/
private theorem exists_act_lift
    {S : Scheme.{u}}
    {X Y Z ZB ZC : StackInGroupoids.{u}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {πB : ZB.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {πC : ZC.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π p} {h : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {B : PointedContractingA1Action Y ZB πB pY} {C : PointedContractingA1Action Y ZC πC pY}
    (PB : ActionMorphismOver A h B) (PC : ActionMorphismOver A h C)
    (φ : ZB.toSchPseudofunctor ⟶ ZC.toSchPseudofunctor) (φq : φ ≫ PC.q ≅ PB.q)
    (φπ : φ ≫ πC ≅ πB)
    (hcompat : ∀ (T : Scheme.{u}) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(π, T).map (onTest(φq, T) w) ≫ onTest(PB.over, T) w =
        onTest(PC.over, T) (atTest(φ, T).obj w) ≫ atTest(h, T).map (onTest(φπ, T) w))
    (full : ∀ (T : Scheme.{u}) (a b : ZC.toSchPseudofunctor.obj ⟨op T⟩)
      (f₁ : atTest(PC.q, T).obj a ⟶ atTest(PC.q, T).obj b)
      (f₂ : atTest(πC, T).obj a ⟶ atTest(πC, T).obj b),
      atTest(π, T).map f₁ ≫ onTest(PC.over, T) b = onTest(PC.over, T) a ≫ atTest(h, T).map f₂ →
        ∃ f : a ≅ b, atTest(PC.q, T).map f.hom = f₁ ∧ atTest(πC, T).map f.hom = f₂)
    : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
    ∃ z : atTest(φ, T).obj ((B.m T s).obj w) ≅ (C.m T s).obj (atTest(φ, T).obj w),
      atTest(PC.q, T).map z.hom =
          onTest(φq, T) ((B.m T s).obj w) ≫ (PB.actMod T s).hom.app w ≫
            (A.m T s).map (onIso(φq, T, w)).inv ≫
              ((PC.actMod T s).app (atTest(φ, T).obj w)).inv ∧
        atTest(πC, T).map z.hom =
          onTest(φπ, T) ((B.m T s).obj w) ≫
            scalarOverAt πB pY B.action B.action_over T s w ≫ (onIso(φπ, T, w)).inv ≫
              (onIso(C.action_over, T,
                (scalarSectionOnTest πC pY T s).obj (atTest(φ, T).obj w))).inv := by
  intro T s w
  exact full T _ _ _ _
    (compat_act (atTest(π, T)) (atTest(h, T)) (A.m T s)
      (fun y => scalarOverAt π p A.action A.action_over T s y)
      (fun g => (A.action_over.hom.as.app ⟨op T⟩).toNatTrans.naturality
        ((scalarSectionOnTest π p T s).map g))
      (onTest(φq, T) ((B.m T s).obj w)) ((PB.actMod T s).hom.app w) (onIso(φq, T, w))
      ((PC.actMod T s).app (atTest(φ, T).obj w)) _ _ (onIso(φπ, T, w)) _
      (onIso(C.action_over, T, (scalarSectionOnTest πC pY T s).obj (atTest(φ, T).obj w))) _ _ _
      (PB.actMod_over T s w) (PC.actMod_over T s (atTest(φ, T).obj w)) (hcompat T w)
      (hcompat T ((B.m T s).obj w)))

/-- The comparisons of the scalar actions are natural in the object. -/
private theorem act_lift_natural
    {S : Scheme.{u}}
    {X Y Z ZB ZC : StackInGroupoids.{u}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {πB : ZB.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {πC : ZC.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π p} {h : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {B : PointedContractingA1Action Y ZB πB pY} {C : PointedContractingA1Action Y ZC πC pY}
    (PB : ActionMorphismOver A h B) (PC : ActionMorphismOver A h C)
    (φ : ZB.toSchPseudofunctor ⟶ ZC.toSchPseudofunctor) (φq : φ ≫ PC.q ≅ PB.q)
    (φπ : φ ≫ πC ≅ πB)
    (faithful : ∀ (T : Scheme.{u}) (a b : ZC.toSchPseudofunctor.obj ⟨op T⟩) (f g : a ⟶ b),
      atTest(PC.q, T).map f = atTest(PC.q, T).map g → atTest(πC, T).map f = atTest(πC, T).map g →
        f = g)
    (z : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(φ, T).obj ((B.m T s).obj w) ≅ (C.m T s).obj (atTest(φ, T).obj w))
    (hzq : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(PC.q, T).map (z T s w).hom =
            onTest(φq, T) ((B.m T s).obj w) ≫ (PB.actMod T s).hom.app w ≫
              (A.m T s).map (onIso(φq, T, w)).inv ≫
                ((PC.actMod T s).app (atTest(φ, T).obj w)).inv)
    (hzπ : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(πC, T).map (z T s w).hom =
            onTest(φπ, T) ((B.m T s).obj w) ≫
              scalarOverAt πB pY B.action B.action_over T s w ≫ (onIso(φπ, T, w)).inv ≫
                (onIso(C.action_over, T,
                  (scalarSectionOnTest πC pY T s).obj (atTest(φ, T).obj w))).inv)
    : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤))
    {w w' : ZB.toSchPseudofunctor.obj ⟨op T⟩} (g : w ⟶ w'),
    atTest(φ, T).map ((B.m T s).map g) ≫ (z T s w').hom =
      (z T s w).hom ≫ (C.m T s).map (atTest(φ, T).map g) := by
  intro T s w w' g
  have hn := fun {a b : ZB.toSchPseudofunctor.obj ⟨op T⟩} (k : a ⟶ b) =>
    (φq.hom.as.app ⟨op T⟩).toNatTrans.naturality k
  have hp := fun {a b : ZB.toSchPseudofunctor.obj ⟨op T⟩} (k : a ⟶ b) =>
    (φπ.hom.as.app ⟨op T⟩).toNatTrans.naturality k
  apply faithful T
  · rw [Functor.map_comp, Functor.map_comp, hzq, hzq]
    exact natural_q (atTest(PC.q, T)) (atTest(φ, T)) (atTest(PB.q, T)) (B.m T s) (C.m T s)
      (A.m T s) g (onIso(φq, T, (B.m T s).obj w)) (onIso(φq, T, (B.m T s).obj w'))
      _ _ (onIso(φq, T, w)) (onIso(φq, T, w'))
      ((PC.actMod T s).app (atTest(φ, T).obj w)) ((PC.actMod T s).app (atTest(φ, T).obj w'))
      (hn ((B.m T s).map g)) ((PB.actMod T s).hom.naturality g) (hn g)
      ((PC.actMod T s).hom.naturality (atTest(φ, T).map g))
  · rw [Functor.map_comp, Functor.map_comp, hzπ, hzπ]
    exact natural_π (atTest(πC, T)) (atTest(φ, T)) (atTest(πB, T)) (B.m T s) (C.m T s)
      g (onIso(φπ, T, (B.m T s).obj w)) (onIso(φπ, T, (B.m T s).obj w'))
      _ _ (onIso(φπ, T, w)) (onIso(φπ, T, w'))
      (onIso(C.action_over, T, (scalarSectionOnTest πC pY T s).obj (atTest(φ, T).obj w)))
      (onIso(C.action_over, T, (scalarSectionOnTest πC pY T s).obj (atTest(φ, T).obj w')))
      (hp ((B.m T s).map g))
      ((B.action_over.hom.as.app ⟨op T⟩).toNatTrans.naturality
        ((scalarSectionOnTest πB pY T s).map g)) (hp g)
      ((C.action_over.hom.as.app ⟨op T⟩).toNatTrans.naturality
        ((scalarSectionOnTest πC pY T s).map (atTest(φ, T).map g)))

/-- The comparisons of the scalar actions commute with restriction. -/
private theorem act_lift_restrict
    {S : Scheme.{u}}
    {X Y Z ZB ZC : StackInGroupoids.{u}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {πB : ZB.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {πC : ZC.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π p} {h : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {B : PointedContractingA1Action Y ZB πB pY} {C : PointedContractingA1Action Y ZC πC pY}
    (PB : ActionMorphismOver A h B) (PC : ActionMorphismOver A h C)
    (φ : ZB.toSchPseudofunctor ⟶ ZC.toSchPseudofunctor) (φq : φ ≫ PC.q ≅ PB.q)
    (φπ : φ ≫ πC ≅ πB)
    (faithful : ∀ (T : Scheme.{u}) (a b : ZC.toSchPseudofunctor.obj ⟨op T⟩) (f g : a ⟶ b),
      atTest(PC.q, T).map f = atTest(PC.q, T).map g → atTest(πC, T).map f = atTest(πC, T).map g →
        f = g)
    (z : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(φ, T).obj ((B.m T s).obj w) ≅ (C.m T s).obj (atTest(φ, T).obj w))
    (hzq : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(PC.q, T).map (z T s w).hom =
            onTest(φq, T) ((B.m T s).obj w) ≫ (PB.actMod T s).hom.app w ≫
              (A.m T s).map (onIso(φq, T, w)).inv ≫
                ((PC.actMod T s).app (atTest(φ, T).obj w)).inv)
    (hzπ : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(πC, T).map (z T s w).hom =
            onTest(φπ, T) ((B.m T s).obj w) ≫
              scalarOverAt πB pY B.action B.action_over T s w ≫ (onIso(φπ, T, w)).inv ≫
                (onIso(C.action_over, T,
                  (scalarSectionOnTest πC pY T s).obj (atTest(φ, T).obj w))).inv)
    : ∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      (z T' (f.appTop s) (res(ZB, f).obj w)).hom ≫
      (C.m T' (f.appTop s)).map (resNat(φ, f) w) ≫
        scalarActionPullbackAt πC pY C.action f s (C.restrictSection f s) (atTest(φ, T).obj w) =
    atTest(φ, T').map (scalarActionPullbackAt πB pY B.action f s (B.restrictSection f s) w) ≫
      resNat(φ, f) ((B.m T s).obj w) ≫ res(ZC, f).map (z T s w).hom := by
  intro T T' f s w
  apply faithful T'
  · refine map_three_three _ _ _ _ _ _ _ ?_
    exact restrict_q (atTest(PC.q, T')) (res(Z, f)) (res(ZC, f)) (atTest(PC.q, T))
      (C.m T' (f.appTop s)) (A.m T' (f.appTop s)) (A.m T s)
      (fun y => scalarActionPullbackAt π p A.action f s (A.restrictSection f s) y)
      (fun g => (scalarActionPullbackAt_naturality A f s g).symm) _ _ _ _ _ _
      ((PC.actMod T' (f.appTop s)).app (res(ZC, f).obj (atTest(φ, T).obj w)))
      ((PC.actMod T s).app (atTest(φ, T).obj w))
      (onIso(φq, T, w)) _ _ (onIso(φq, T', res(ZB, f).obj w)) _ _ _ _ _
      (onIso(φq, T, (B.m T s).obj w)) _
      (onIso(φq, T', res(ZB, f).obj ((B.m T s).obj w)))
      (hzq T' (f.appTop s) (res(ZB, f).obj w))
      ((PC.actMod T' (f.appTop s)).hom.naturality (resNat(φ, f) w))
      (PC.actMod_natural f s (atTest(φ, T).obj w)) (comp_square φq f.op.toLoc w)
      ((PC.q.naturality f.op.toLoc).hom.toNatTrans.naturality (z T s w).hom) (hzq T s w)
      (comp_square φq f.op.toLoc ((B.m T s).obj w))
      ((φq.hom.as.app ⟨op T'⟩).toNatTrans.naturality
        (scalarActionPullbackAt πB pY B.action f s (B.restrictSection f s) w))
      (PB.actMod_natural f s w)
  · refine map_three_three _ _ _ _ _ _ _ ?_
    exact restrict_π (atTest(πC, T')) (res(Y, f)) (res(ZC, f)) (atTest(πC, T))
      (C.m T' (f.appTop s)) _ _ _ _ _
      (onIso(C.action_over, T', (scalarSectionOnTest πC pY T' (f.appTop s)).obj
        (res(ZC, f).obj (atTest(φ, T).obj w))))
      (onIso(C.action_over, T, (scalarSectionOnTest πC pY T s).obj (atTest(φ, T).obj w)))
      (onIso(φπ, T, w)) _ _
      (onIso(C.action_over, T', (scalarSectionOnTest πC pY T' (f.appTop s)).obj
        (atTest(φ, T').obj (res(ZB, f).obj w))))
      _ _ _ _ _ _ (onIso(φπ, T, (B.m T s).obj w)) _
      (onIso(φπ, T', res(ZB, f).obj ((B.m T s).obj w)))
      (hzπ T' (f.appTop s) (res(ZB, f).obj w))
      ((C.action_over.hom.as.app ⟨op T'⟩).toNatTrans.naturality
        ((scalarSectionOnTest πC pY T' (f.appTop s)).map (resNat(φ, f) w)))
      (pullback_over C f s (atTest(φ, T).obj w)) (comp_square φπ f.op.toLoc w)
      ((πC.naturality f.op.toLoc).hom.toNatTrans.naturality (z T s w).hom) (hzπ T s w)
      (comp_square φπ f.op.toLoc ((B.m T s).obj w))
      ((φπ.hom.as.app ⟨op T'⟩).toNatTrans.naturality
        (scalarActionPullbackAt πB pY B.action f s (B.restrictSection f s) w))
      (pullback_over B f s w)

/-- The comparisons of the scalar actions respect the unit. -/
private theorem act_lift_unit
    {S : Scheme.{u}}
    {X Y Z ZB ZC : StackInGroupoids.{u}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {πB : ZB.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {πC : ZC.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π p} {h : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {B : PointedContractingA1Action Y ZB πB pY} {C : PointedContractingA1Action Y ZC πC pY}
    (PB : ActionMorphismOver A h B) (PC : ActionMorphismOver A h C)
    (φ : ZB.toSchPseudofunctor ⟶ ZC.toSchPseudofunctor) (φq : φ ≫ PC.q ≅ PB.q)
    (φπ : φ ≫ πC ≅ πB)
    (faithful : ∀ (T : Scheme.{u}) (a b : ZC.toSchPseudofunctor.obj ⟨op T⟩) (f g : a ⟶ b),
      atTest(PC.q, T).map f = atTest(PC.q, T).map g → atTest(πC, T).map f = atTest(πC, T).map g →
        f = g)
    (z : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(φ, T).obj ((B.m T s).obj w) ≅ (C.m T s).obj (atTest(φ, T).obj w))
    (hzq : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(PC.q, T).map (z T s w).hom =
            onTest(φq, T) ((B.m T s).obj w) ≫ (PB.actMod T s).hom.app w ≫
              (A.m T s).map (onIso(φq, T, w)).inv ≫
                ((PC.actMod T s).app (atTest(φ, T).obj w)).inv)
    (hzπ : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(πC, T).map (z T s w).hom =
            onTest(φπ, T) ((B.m T s).obj w) ≫
              scalarOverAt πB pY B.action B.action_over T s w ≫ (onIso(φπ, T, w)).inv ≫
                (onIso(C.action_over, T,
                  (scalarSectionOnTest πC pY T s).obj (atTest(φ, T).obj w))).inv)
    : ∀ (T : Scheme.{u}) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(φ, T).map ((B.unitIso T).hom.app w) ≫ (z T 1 w).hom =
  (C.unitIso T).hom.app (atTest(φ, T).obj w) := by
  intro T w
  apply faithful T
  · refine map_two_one _ _ _ _ ?_
    exact unit_q (A.m T 1) (fun y => (A.unitIso T).hom.app y)
      (fun g => (A.unitIso T).hom.naturality g) _ _ (onIso(φq, T, w)) _ _
      ((PC.actMod T 1).app (atTest(φ, T).obj w)) _ (hzq T 1 w)
      ((φq.hom.as.app ⟨op T⟩).toNatTrans.naturality ((B.unitIso T).hom.app w))
      (PB.respectUnit T w) (PC.respectUnit T (atTest(φ, T).obj w))
  · refine map_two_one _ _ _ _ ?_
    exact unit_π _ _ (onIso(φπ, T, w)) _ _
      (onIso(C.action_over, T, (scalarSectionOnTest πC pY T 1).obj (atTest(φ, T).obj w))) _
      (hzπ T 1 w)
      ((φπ.hom.as.app ⟨op T⟩).toNatTrans.naturality ((B.unitIso T).hom.app w))
      (B.coherence.1 T w) (C.coherence.1 T (atTest(φ, T).obj w))

/-- The comparisons of the scalar actions respect the zero. -/
private theorem act_lift_zero
    {S : Scheme.{u}}
    {X Y Z ZB ZC : StackInGroupoids.{u}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {πB : ZB.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {πC : ZC.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π p} {h : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {B : PointedContractingA1Action Y ZB πB pY} {C : PointedContractingA1Action Y ZC πC pY}
    (PB : ActionMorphismOver A h B) (PC : ActionMorphismOver A h C)
    (φ : ZB.toSchPseudofunctor ⟶ ZC.toSchPseudofunctor) (φq : φ ≫ PC.q ≅ PB.q)
    (φπ : φ ≫ πC ≅ πB)
    (hcompat : ∀ (T : Scheme.{u}) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(π, T).map (onTest(φq, T) w) ≫ onTest(PB.over, T) w =
        onTest(PC.over, T) (atTest(φ, T).obj w) ≫ atTest(h, T).map (onTest(φπ, T) w))
    (faithful : ∀ (T : Scheme.{u}) (a b : ZC.toSchPseudofunctor.obj ⟨op T⟩) (f g : a ⟶ b),
      atTest(PC.q, T).map f = atTest(PC.q, T).map g → atTest(πC, T).map f = atTest(πC, T).map g →
        f = g)
    (z : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(φ, T).obj ((B.m T s).obj w) ≅ (C.m T s).obj (atTest(φ, T).obj w))
    (hzq : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(PC.q, T).map (z T s w).hom =
            onTest(φq, T) ((B.m T s).obj w) ≫ (PB.actMod T s).hom.app w ≫
              (A.m T s).map (onIso(φq, T, w)).inv ≫
                ((PC.actMod T s).app (atTest(φ, T).obj w)).inv)
    (hzπ : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(πC, T).map (z T s w).hom =
            onTest(φπ, T) ((B.m T s).obj w) ≫
              scalarOverAt πB pY B.action B.action_over T s w ≫ (onIso(φπ, T, w)).inv ≫
                (onIso(C.action_over, T,
                  (scalarSectionOnTest πC pY T s).obj (atTest(φ, T).obj w))).inv)
    (zeroMod : B.zeroSection ≫ φ ≅ C.zeroSection)
    (hzero : ∀ (T : Scheme.{u}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩),
        atTest(PC.q, T).map (onTest(zeroMod, T) y) =
            onTest(φq, T) (atTest(B.zeroSection, T).obj y) ≫ onTest(PB.zeroMod, T) y ≫
              (onIso(PC.zeroMod, T, y)).inv ∧
          atTest(πC, T).map (onTest(zeroMod, T) y) =
            onTest(φπ, T) (atTest(B.zeroSection, T).obj y) ≫ onTest(B.zeroSection_over, T) y ≫
              (onIso(C.zeroSection_over, T, y)).inv)
    : ∀ (T : Scheme.{u}) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(φ, T).map ((B.zeroIso T).hom.app w) ≫ onTest(zeroMod, T) (atTest(πB, T).obj w) =
  (z T 0 w).hom ≫ (C.zeroIso T).hom.app (atTest(φ, T).obj w) ≫
    atTest(C.zeroSection, T).map (onTest(φπ, T) w) := by
  intro T w
  apply faithful T
  · refine map_two_three _ _ _ _ _ _ ?_
    exact zero_q (atTest(π, T)) (atTest(h, T)) (atTest(A.zeroSection, T)) (A.m T 0)
      (fun y => (A.zeroIso T).hom.app y) (fun g => (A.zeroIso T).hom.naturality g)
      _ _ _ _ _ (onIso(PC.zeroMod, T, atTest(πB, T).obj w)) (onIso(φq, T, w)) _
      ((PC.actMod T 0).app (atTest(φ, T).obj w))
      (onIso(PC.zeroMod, T, atTest(πC, T).obj (atTest(φ, T).obj w))) _ _ (onIso(φπ, T, w)) _
      (hzq T 0 w) (hzero T _).1
      ((φq.hom.as.app ⟨op T⟩).toNatTrans.naturality ((B.zeroIso T).hom.app w))
      (PB.respectZero T w) (PC.respectZero T (atTest(φ, T).obj w))
      ((PC.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.naturality (onTest(φπ, T) w)) (hcompat T w)
  · refine map_two_three _ _ _ _ _ _ ?_
    exact zero_π _ _ _ _ _ (onIso(C.zeroSection_over, T, atTest(πB, T).obj w))
      (onIso(φπ, T, w))
      (onIso(C.action_over, T, (scalarSectionOnTest πC pY T 0).obj (atTest(φ, T).obj w))) _ _
      (onIso(C.zeroSection_over, T, atTest(πC, T).obj (atTest(φ, T).obj w))) _
      (hzπ T 0 w) (hzero T _).2
      ((φπ.hom.as.app ⟨op T⟩).toNatTrans.naturality ((B.zeroIso T).hom.app w))
      (B.coherence.2.1 T w) (C.coherence.2.1 T (atTest(φ, T).obj w))
      ((C.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.naturality (onTest(φπ, T) w))

/-- Associativity of the comparisons, after the first projection. -/
private theorem act_lift_assoc_q
    {S : Scheme.{u}}
    {X Y Z ZB ZC : StackInGroupoids.{u}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {πB : ZB.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {πC : ZC.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π p} {h : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {B : PointedContractingA1Action Y ZB πB pY} {C : PointedContractingA1Action Y ZC πC pY}
    (PB : ActionMorphismOver A h B) (PC : ActionMorphismOver A h C)
    (φ : ZB.toSchPseudofunctor ⟶ ZC.toSchPseudofunctor) (φq : φ ≫ PC.q ≅ PB.q)
    (z : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(φ, T).obj ((B.m T s).obj w) ≅ (C.m T s).obj (atTest(φ, T).obj w))
    (hzq : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(PC.q, T).map (z T s w).hom =
            onTest(φq, T) ((B.m T s).obj w) ≫ (PB.actMod T s).hom.app w ≫
              (A.m T s).map (onIso(φq, T, w)).inv ≫
                ((PC.actMod T s).app (atTest(φ, T).obj w)).inv)
    : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(PC.q, T).map ((z T (s * t) w).hom ≫ (C.assocIso T s t).hom.app (atTest(φ, T).obj w)) =
        atTest(PC.q, T).map (atTest(φ, T).map ((B.assocIso T s t).hom.app w) ≫
          (z T s ((B.m T t).obj w)).hom ≫ (C.m T s).map (z T t w).hom) := by
  intro T s t w
  exact assoc_q (atTest(φ, T)) (atTest(PC.q, T)) (atTest(PB.q, T)) (fun w => onIso(φq, T, w))
    (fun k => (φq.hom.as.app ⟨op T⟩).toNatTrans.naturality k) (B.m T) (C.m T) (A.m T)
    (PB.actMod T) (PC.actMod T) (B.assocIso T) (C.assocIso T) (A.assocIso T)
    (PB.respectAssoc T) (PC.respectAssoc T) (z T) (hzq T) s t w

/-- Associativity of the comparisons, after the projection to the base. -/
private theorem act_lift_assoc_π
    {S : Scheme.{u}}
    {Y ZB ZC : StackInGroupoids.{u}}
    {πB : ZB.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {πC : ZC.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {B : PointedContractingA1Action Y ZB πB pY} {C : PointedContractingA1Action Y ZC πC pY}
    (φ : ZB.toSchPseudofunctor ⟶ ZC.toSchPseudofunctor) (φπ : φ ≫ πC ≅ πB)
    (z : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(φ, T).obj ((B.m T s).obj w) ≅ (C.m T s).obj (atTest(φ, T).obj w))
    (hzπ : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(πC, T).map (z T s w).hom =
            onTest(φπ, T) ((B.m T s).obj w) ≫
              scalarOverAt πB pY B.action B.action_over T s w ≫ (onIso(φπ, T, w)).inv ≫
                (onIso(C.action_over, T,
                  (scalarSectionOnTest πC pY T s).obj (atTest(φ, T).obj w))).inv)
    : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(πC, T).map ((z T (s * t) w).hom ≫ (C.assocIso T s t).hom.app (atTest(φ, T).obj w)) =
        atTest(πC, T).map (atTest(φ, T).map ((B.assocIso T s t).hom.app w) ≫
          (z T s ((B.m T t).obj w)).hom ≫ (C.m T s).map (z T t w).hom) := by
  intro T s t w
  refine map_two_three _ _ _ _ _ _ ?_
  exact assoc_π _ _ (onIso(φπ, T, w)) _
    (onIso(C.action_over, T, (scalarSectionOnTest πC pY T (s * t)).obj (atTest(φ, T).obj w)))
    _ _ _ _ (onIso(φπ, T, (B.m T t).obj w))
    (onIso(C.action_over, T,
      (scalarSectionOnTest πC pY T s).obj (atTest(φ, T).obj ((B.m T t).obj w))))
    (onIso(C.action_over, T,
      (scalarSectionOnTest πC pY T s).obj ((C.m T t).obj (atTest(φ, T).obj w))))
    (onIso(C.action_over, T, (scalarSectionOnTest πC pY T t).obj (atTest(φ, T).obj w)))
    _ _ _
    ((φπ.hom.as.app ⟨op T⟩).toNatTrans.naturality ((B.assocIso T s t).hom.app w))
    (B.coherence.2.2.1 T s t w) (C.coherence.2.2.1 T s t (atTest(φ, T).obj w))
    ((C.action_over.hom.as.app ⟨op T⟩).toNatTrans.naturality
      ((scalarSectionOnTest πC pY T s).map (z T t w).hom))
    (hzπ T t w) (hzπ T (s * t) w) (hzπ T s ((B.m T t).obj w))

/-- The comparisons of the scalar actions respect associativity. -/
private theorem act_lift_assoc
    {S : Scheme.{u}}
    {X Y Z ZB ZC : StackInGroupoids.{u}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {πB : ZB.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {πC : ZC.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π p} {h : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {B : PointedContractingA1Action Y ZB πB pY} {C : PointedContractingA1Action Y ZC πC pY}
    (PB : ActionMorphismOver A h B) (PC : ActionMorphismOver A h C)
    (φ : ZB.toSchPseudofunctor ⟶ ZC.toSchPseudofunctor) (φq : φ ≫ PC.q ≅ PB.q)
    (φπ : φ ≫ πC ≅ πB)
    (faithful : ∀ (T : Scheme.{u}) (a b : ZC.toSchPseudofunctor.obj ⟨op T⟩) (f g : a ⟶ b),
      atTest(PC.q, T).map f = atTest(PC.q, T).map g → atTest(πC, T).map f = atTest(πC, T).map g →
        f = g)
    (z : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(φ, T).obj ((B.m T s).obj w) ≅ (C.m T s).obj (atTest(φ, T).obj w))
    (hzq : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(PC.q, T).map (z T s w).hom =
            onTest(φq, T) ((B.m T s).obj w) ≫ (PB.actMod T s).hom.app w ≫
              (A.m T s).map (onIso(φq, T, w)).inv ≫
                ((PC.actMod T s).app (atTest(φ, T).obj w)).inv)
    (hzπ : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(πC, T).map (z T s w).hom =
            onTest(φπ, T) ((B.m T s).obj w) ≫
              scalarOverAt πB pY B.action B.action_over T s w ≫ (onIso(φπ, T, w)).inv ≫
                (onIso(C.action_over, T,
                  (scalarSectionOnTest πC pY T s).obj (atTest(φ, T).obj w))).inv)
    : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      (z T (s * t) w).hom ≫ (C.assocIso T s t).hom.app (atTest(φ, T).obj w) =
  atTest(φ, T).map ((B.assocIso T s t).hom.app w) ≫
    (z T s ((B.m T t).obj w)).hom ≫ (C.m T s).map (z T t w).hom := by
  intro T s t w
  exact faithful T _ _ _ _
    (act_lift_assoc_q PB PC φ φq z hzq T s t w)
    (act_lift_assoc_π φ φπ z hzπ T s t w)

/-- Two actions lying over the same action, the second jointly faithful and full with respect to
its projections, are equivariantly comparable along any compatible map. -/
@[blueprint "action_morphism_over_equivariant"]
theorem exists_equivariantMorphism_of_actionMorphismOver {S : Scheme.{u}}
    {X Y Z ZB ZC : StackInGroupoids.{u}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {πB : ZB.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {πC : ZC.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z π p} {h : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {B : PointedContractingA1Action Y ZB πB pY} {C : PointedContractingA1Action Y ZC πC pY}
    (PB : ActionMorphismOver A h B) (PC : ActionMorphismOver A h C)
    (φ : ZB.toSchPseudofunctor ⟶ ZC.toSchPseudofunctor) (φq : φ ≫ PC.q ≅ PB.q)
    (φπ : φ ≫ πC ≅ πB)
    (hcompat : ∀ (T : Scheme.{u}) (w : ZB.toSchPseudofunctor.obj ⟨op T⟩),
      atTest(π, T).map (onTest(φq, T) w) ≫ onTest(PB.over, T) w =
        onTest(PC.over, T) (atTest(φ, T).obj w) ≫ atTest(h, T).map (onTest(φπ, T) w))
    (faithful : ∀ (T : Scheme.{u}) (a b : ZC.toSchPseudofunctor.obj ⟨op T⟩) (f g : a ⟶ b),
      atTest(PC.q, T).map f = atTest(PC.q, T).map g → atTest(πC, T).map f = atTest(πC, T).map g →
        f = g)
    (full : ∀ (T : Scheme.{u}) (a b : ZC.toSchPseudofunctor.obj ⟨op T⟩)
      (f₁ : atTest(PC.q, T).obj a ⟶ atTest(PC.q, T).obj b)
      (f₂ : atTest(πC, T).obj a ⟶ atTest(πC, T).obj b),
      atTest(π, T).map f₁ ≫ onTest(PC.over, T) b = onTest(PC.over, T) a ≫ atTest(h, T).map f₂ →
        ∃ f : a ≅ b, atTest(PC.q, T).map f.hom = f₁ ∧ atTest(πC, T).map f.hom = f₂) :
    ∃ M : EquivariantMorphism B C, M.φ = φ := by
  obtain ⟨zeroMod, hzero⟩ := exists_zero_lift PB PC φ φq φπ hcompat faithful full
  choose z hzq hzπ using exists_act_lift PB PC φ φq φπ hcompat full
  exact ⟨
    { φ := φ
      overX := φπ
      zeroMod := zeroMod
      actMod := fun T s => NatIso.ofComponents (fun w => z T s w)
        (fun g => act_lift_natural PB PC φ φq φπ faithful z hzq hzπ T s g)
      actMod_natural := act_lift_restrict PB PC φ φq φπ faithful z hzq hzπ
      respectUnit := act_lift_unit PB PC φ φq φπ faithful z hzq hzπ
      respectZero := act_lift_zero PB PC φ φq φπ hcompat faithful z hzq hzπ zeroMod hzero
      respectAssoc := act_lift_assoc PB PC φ φq φπ faithful z hzq hzπ }, rfl⟩

end HodgeAtoms.Cones
