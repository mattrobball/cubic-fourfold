module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonAction.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonAction.zero.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonAction.equivariant.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasComparisonPull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonScaleRestrict.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison

attribute [local instance] CategoryTheory.uliftCategory ConeQuotientSetup.Q_locallySmall

/-- Naturality of a dependent morphism family along `eqToHom`. -/
private lemma nat_eqToHom {C E : Type 1} [Category.{0} C] [Category.{0} E]
    (F G : C ⥤ E) (α : ∀ x : C, F.obj x ⟶ G.obj x) {a b : C} (h : a = b) :
    α a ≫ eqToHom (congrArg G.obj h) = eqToHom (congrArg F.obj h) ≫ α b := by
  subst h; simp

/-- Abstract categorical diagram chase for the restriction compatibility at a single fibre object. -/
private lemma restrict_chase_point
    {C'₀ C'₁ C₀ C₁ : Cat.{0, 1}}
    {Q'₀ Q'₁ Q₀ Q₁ : Cat.{1, 1}}
    (uM : C'₀ ⟶ C'₁) (vM : C₀ ⟶ C₁) (GM : C'₀ ⟶ C₀) (PM : C'₁ ⟶ C₁)
    (cM : uM ≫ PM ⟶ GM ≫ vM)
    (fib'₀ : Q'₀ ⥤ C'₀) (fib'₁ : Q'₁ ⥤ C'₁) (fib₀ : Q₀ ⥤ C₀) (fib₁ : Q₁ ⥤ C₁)
    (F₀M : Q'₀ ⟶ Q₀) (F₁M : Q'₁ ⟶ Q₁) (R'M : Q'₀ ⟶ Q'₁) (RM : Q₀ ⟶ Q₁)
    (FnatM : R'M ≫ F₁M ⟶ F₀M ≫ RM)
    (S'₀ : Q'₀ ⥤ Q'₀) (S'₁ : Q'₁ ⥤ Q'₁) (S₀ : Q₀ ⥤ Q₀) (S₁ : Q₁ ⥤ Q₁)
    (r' : R'M.toFunctor ⋙ S'₁ ≅ S'₀ ⋙ R'M.toFunctor)
    (rS : RM.toFunctor ⋙ S₁ ≅ S₀ ⋙ RM.toFunctor)
    (sc₀ : S'₀ ⋙ F₀M.toFunctor ≅ F₀M.toFunctor ⋙ S₀)
    (sc₁ : S'₁ ⋙ F₁M.toFunctor ≅ F₁M.toFunctor ⋙ S₁)
    (e₀ : ∀ z : Q'₀, GM.toFunctor.obj (fib'₀.obj z) = fib₀.obj (F₀M.toFunctor.obj z))
    (e₁ : ∀ z : Q'₁, PM.toFunctor.obj (fib'₁.obj z) = fib₁.obj (F₁M.toFunctor.obj z))
    (p' : ∀ z : Q'₀, uM.toFunctor.obj (fib'₀.obj z) = fib'₁.obj (R'M.toFunctor.obj z))
    (p : ∀ z : Q₀, vM.toFunctor.obj (fib₀.obj z) = fib₁.obj (RM.toFunctor.obj z))
    (pmap : ∀ {z₁ z₂ : Q₀} (φ : z₁ ⟶ z₂),
      vM.toFunctor.map (fib₀.map φ) =
        eqToHom (p z₁) ≫ fib₁.map (RM.toFunctor.map φ) ≫ eqToHom (p z₂).symm)
    (Pmap : ∀ {z₁ z₂ : Q'₁} (φ : z₁ ⟶ z₂),
      PM.toFunctor.map (fib'₁.map φ) =
        eqToHom (e₁ z₁) ≫ fib₁.map (F₁M.toFunctor.map φ) ≫ eqToHom (e₁ z₂).symm)
    (c_mk : ∀ z : Q'₀,
      cM.toNatTrans.app (fib'₀.obj z) =
        eqToHom (congrArg PM.toFunctor.obj (p' z)) ≫
        eqToHom (e₁ (R'M.toFunctor.obj z)) ≫
        fib₁.map (FnatM.toNatTrans.app z) ≫
        eqToHom (p (F₀M.toFunctor.obj z)).symm ≫
        eqToHom (congrArg vM.toFunctor.obj (e₀ z).symm))
    (A : C'₀ ⥤ C'₀) (A' : C'₁ ⥤ C'₁) (B : C₀ ⥤ C₀) (B' : C₁ ⥤ C₁)
    (α : ∀ z : C'₀, A'.obj (uM.toFunctor.obj z) ⟶ uM.toFunctor.obj (A.obj z))
    (β : ∀ y : C₀, B'.obj (vM.toFunctor.obj y) ⟶ vM.toFunctor.obj (B.obj y))
    (κ' : fib'₀ ⋙ A ≅ S'₀ ⋙ fib'₀) (κ'₁ : fib'₁ ⋙ A' ≅ S'₁ ⋙ fib'₁)
    (κ : fib₀ ⋙ B ≅ S₀ ⋙ fib₀) (κ₁ : fib₁ ⋙ B' ≅ S₁ ⋙ fib₁)
    (θ : A ⋙ GM.toFunctor ≅ GM.toFunctor ⋙ B)
    (θ₁ : A' ⋙ PM.toFunctor ≅ PM.toFunctor ⋙ B')
    (coh : ∀ z : Q'₀,
      θ.hom.app (fib'₀.obj z) ≫ eqToHom (congrArg B.obj (e₀ z)) ≫ κ.hom.app (F₀M.toFunctor.obj z) =
        GM.toFunctor.map (κ'.hom.app z) ≫ eqToHom (e₀ (S'₀.obj z)) ≫ fib₀.map (sc₀.hom.app z))
    (coh₁ : ∀ z : Q'₁,
      θ₁.hom.app (fib'₁.obj z) ≫ eqToHom (congrArg B'.obj (e₁ z)) ≫ κ₁.hom.app (F₁M.toFunctor.obj z) =
        PM.toFunctor.map (κ'₁.hom.app z) ≫ eqToHom (e₁ (S'₁.obj z)) ≫ fib₁.map (sc₁.hom.app z))
    (cmp' : ∀ z : Q'₀,
      α (fib'₀.obj z) ≫ uM.toFunctor.map (κ'.hom.app z) ≫ eqToHom (p' (S'₀.obj z)) =
        A'.map (eqToHom (p' z)) ≫ κ'₁.hom.app (R'M.toFunctor.obj z) ≫ fib'₁.map (r'.hom.app z))
    (cmp : ∀ y : Q₀,
      β (fib₀.obj y) ≫ vM.toFunctor.map (κ.hom.app y) ≫ eqToHom (p (S₀.obj y)) =
        B'.map (eqToHom (p y)) ≫ κ₁.hom.app (RM.toFunctor.obj y) ≫ fib₁.map (rS.hom.app y))
    (x : Q'₀)
    (hcube : sc₁.hom.app (R'M.toFunctor.obj x) ≫ S₁.map (FnatM.toNatTrans.app x) ≫
        rS.hom.app (F₀M.toFunctor.obj x) =
      F₁M.toFunctor.map (r'.hom.app x) ≫ FnatM.toNatTrans.app (S'₀.obj x) ≫
        RM.toFunctor.map (sc₀.hom.app x)) :
    θ₁.hom.app (uM.toFunctor.obj (fib'₀.obj x)) ≫
      B'.map (cM.toNatTrans.app (fib'₀.obj x)) ≫
      β (GM.toFunctor.obj (fib'₀.obj x)) =
    PM.toFunctor.map (α (fib'₀.obj x)) ≫
      cM.toNatTrans.app (A.obj (fib'₀.obj x)) ≫
      vM.toFunctor.map (θ.hom.app (fib'₀.obj x)) := by
  let F₀ := F₀M.toFunctor
  let F₁ := F₁M.toFunctor
  let R' := R'M.toFunctor
  let R := RM.toFunctor
  let Fnat := FnatM.toNatTrans
  let y := F₀.obj x
  let x' := R'.obj x
  let u := uM.toFunctor
  let v := vM.toFunctor
  let P := PM.toFunctor
  let c := cM.toNatTrans
  have cancel3 {C : Type 1} [Category.{0} C] {o₁ o₂ o₃ o₄ o₅ : C}
      {l₁ l₂ : o₁ ⟶ o₂} (i₁ : o₂ ⟶ o₃) (i₂ : o₃ ⟶ o₄) (i₃ : o₄ ⟶ o₅)
      [Mono i₁] [Mono i₂] [Mono i₃]
      (h : l₁ ≫ i₁ ≫ i₂ ≫ i₃ = l₂ ≫ i₁ ≫ i₂ ≫ i₃) : l₁ = l₂ := by
    apply (cancel_mono i₁).mp
    apply (cancel_mono i₂).mp
    apply (cancel_mono i₃).mp
    simpa only [Category.assoc] using h
  refine cancel3
    (eqToHom (congrArg (v.obj ∘ B.obj) (e₀ x)))
    (v.mapIso (κ.app y)).hom
    (eqToHom (p (S₀.obj y))) ?_
  have hL :
      (θ₁.hom.app (u.obj (fib'₀.obj x)) ≫ B'.map (c.app (fib'₀.obj x)) ≫
        β (GM.toFunctor.obj (fib'₀.obj x))) ≫
      eqToHom (congrArg (v.obj ∘ B.obj) (e₀ x)) ≫ v.map (κ.hom.app y) ≫ eqToHom (p (S₀.obj y)) =
      eqToHom (congrArg (fun z => P.obj (A'.obj z)) (p' x)) ≫
      P.map (κ'₁.hom.app x') ≫ eqToHom (e₁ (S'₁.obj x')) ≫
      fib₁.map (F₁.map (r'.hom.app x)) ≫ fib₁.map (Fnat.app (S'₀.obj x)) ≫
      fib₁.map (R.map (sc₀.hom.app x)) := by
    have paste_lhs {C : Type 1} [Category.{0} C]
        {O₁ O₂ O₃ O₄ O₅ O₆ O₇ O₈ O₉ O₁₀ O₁₁ O₁₂ O₁₃ O₁₄ O₁₅ O₁₆ O₁₇ O₁₈ : C}
        {d : O₁ ⟶ O₂} {e : O₂ ⟶ O₃} {b : O₃ ⟶ O₄} {eq_vBe : O₄ ⟶ O₁₅}
        {k : O₁₅ ⟶ O₅} {eq₁ : O₅ ⟶ O₆}
        {eq_B've : O₃ ⟶ O₁₆} {b_y : O₁₆ ⟶ O₁₅}
        {eq_Px : O₂ ⟶ O₇} {eq_B'e : O₇ ⟶ O₁₇} {m_Fnat : O₁₇ ⟶ O₈}
        {eq_My_symm : O₈ ⟶ O₁₆} {eq_B've_symm : O₁₆ ⟶ O₃}
        {eq_My : O₁₆ ⟶ O₈} {kVy : O₈ ⟶ O₉} {rVy : O₉ ⟶ O₆}
        {kVx' : O₁₇ ⟶ O₁₀} {fib_Fnat : O₁₀ ⟶ O₉}
        {eq_PAx : O₁ ⟶ O₁₁} {d' : O₁₁ ⟶ O₇}
        {P_k'x' : O₁₁ ⟶ O₁₂} {eq_esc : O₁₂ ⟶ O₁₈} {fib_Fsc : O₁₈ ⟶ O₁₀}
        {fib_r'x : O₁₈ ⟶ O₁₃} {fib_Fnat_sc : O₁₃ ⟶ O₁₄} {fib_QFsc : O₁₄ ⟶ O₆}
        (hs : e = eq_Px ≫ eq_B'e ≫ m_Fnat ≫ eq_My_symm ≫ eq_B've_symm)
        (hnat : b ≫ eq_vBe = eq_B've ≫ b_y)
        (hc0 : eq_B've_symm ≫ eq_B've = 𝟙 O₁₆)
        (h₁ : b_y ≫ k ≫ eq₁ = eq_My ≫ kVy ≫ rVy)
        (hc : eq_My_symm ≫ eq_My = 𝟙 O₈)
        (h₂ : m_Fnat ≫ kVy = kVx' ≫ fib_Fnat)
        (hd : eq_PAx ≫ d' = d ≫ eq_Px)
        (h₃ : d' ≫ eq_B'e ≫ kVx' = P_k'x' ≫ eq_esc ≫ fib_Fsc)
        (h₇ : fib_Fsc ≫ fib_Fnat ≫ rVy = fib_r'x ≫ fib_Fnat_sc ≫ fib_QFsc) :
        (d ≫ e ≫ b) ≫ eq_vBe ≫ k ≫ eq₁ =
          eq_PAx ≫ P_k'x' ≫ eq_esc ≫ fib_r'x ≫ fib_Fnat_sc ≫ fib_QFsc := by
      calc (d ≫ e ≫ b) ≫ eq_vBe ≫ k ≫ eq₁
          = d ≫ e ≫ (b ≫ eq_vBe) ≫ k ≫ eq₁ := by simp only [Category.assoc]
        _ = d ≫ (eq_Px ≫ eq_B'e ≫ m_Fnat ≫ eq_My_symm ≫ eq_B've_symm) ≫
              (eq_B've ≫ b_y) ≫ k ≫ eq₁ := by rw [hnat, hs]
        _ = d ≫ eq_Px ≫ eq_B'e ≫ m_Fnat ≫ eq_My_symm ≫
              (eq_B've_symm ≫ eq_B've) ≫ (b_y ≫ k ≫ eq₁) := by simp only [Category.assoc]
        _ = (d ≫ eq_Px) ≫ eq_B'e ≫ m_Fnat ≫ (eq_My_symm ≫ eq_My) ≫ kVy ≫ rVy := by
              rw [hc0, Category.id_comp, h₁]; simp only [Category.assoc]
        _ = (eq_PAx ≫ d') ≫ eq_B'e ≫ (m_Fnat ≫ kVy) ≫ rVy := by
              rw [hc, Category.id_comp, ← hd]; simp only [Category.assoc]
        _ = eq_PAx ≫ (d' ≫ eq_B'e ≫ kVx') ≫ fib_Fnat ≫ rVy := by
              rw [h₂]; simp only [Category.assoc]
        _ = eq_PAx ≫ P_k'x' ≫ eq_esc ≫ (fib_Fsc ≫ fib_Fnat ≫ rVy) := by
              rw [h₃]; simp only [Category.assoc]
        _ = eq_PAx ≫ P_k'x' ≫ eq_esc ≫ fib_r'x ≫ fib_Fnat_sc ≫ fib_QFsc := by
              rw [h₇]
    have hs := congrArg B'.map (c_mk x)
    rw [B'.map_comp, B'.map_comp, B'.map_comp, B'.map_comp,
      eqToHom_map, eqToHom_map, eqToHom_map, eqToHom_map] at hs
    have hnat := nat_eqToHom (v ⋙ B') (B ⋙ v) β (e₀ x)
    have hc0 : eqToHom (congrArg B'.obj (congrArg v.obj (e₀ x).symm)) ≫
        eqToHom (congrArg (v ⋙ B').obj (e₀ x)) = 𝟙 _ := by
      rw [eqToHom_trans, eqToHom_refl]
    have h₁ := cmp y
    rw [eqToHom_map] at h₁
    have hc : eqToHom (congrArg B'.obj (p y).symm) ≫
        eqToHom (congrArg B'.obj (p y)) = 𝟙 _ := by
      rw [eqToHom_trans, eqToHom_refl]
    have h₂ := κ₁.hom.naturality (Fnat.app x)
    have hd := θ₁.hom.naturality (eqToHom (p' x))
    simp only [Functor.comp_map] at hd
    rw [eqToHom_map, eqToHom_map, eqToHom_map, eqToHom_map] at hd
    have h₃ := coh₁ x'
    have h₇ := congrArg fib₁.map hcube
    simp only [Functor.map_comp, Functor.comp_map] at h₂ h₇
    exact paste_lhs hs hnat hc0 h₁ hc h₂ hd h₃ h₇
  have hR :
      (P.map (α (fib'₀.obj x)) ≫ c.app (A.obj (fib'₀.obj x)) ≫ v.map (θ.hom.app (fib'₀.obj x))) ≫
      eqToHom (congrArg (v.obj ∘ B.obj) (e₀ x)) ≫ v.map (κ.hom.app y) ≫ eqToHom (p (S₀.obj y)) =
      eqToHom (congrArg (fun z => P.obj (A'.obj z)) (p' x)) ≫
      P.map (κ'₁.hom.app x') ≫ eqToHom (e₁ (S'₁.obj x')) ≫
      fib₁.map (F₁.map (r'.hom.app x)) ≫ fib₁.map (Fnat.app (S'₀.obj x)) ≫
      fib₁.map (R.map (sc₀.hom.app x)) := by
    have paste_rhs {C : Type 1} [Category.{0} C]
        {O₁ O₂ O₃ O₄ O₅ O₆ O₇ O₈ O₉ O₁₀ O₁₁ O₁₂ O₁₃ O₁₄ O₁₅ O₁₆ : C}
        {P_α : O₁ ⟶ O₂} {c_A : O₂ ⟶ O₃} {v_θ : O₃ ⟶ O₄} {eq_vBe : O₄ ⟶ O₁₃}
        {v_κ : O₁₃ ⟶ O₅} {eq₁ : O₅ ⟶ O₆}
        {v_G_κ' : O₃ ⟶ O₇} {eq_ve_sc : O₇ ⟶ O₁₄} {eq_sc : O₁₄ ⟶ O₈}
        {fib_QFsc : O₈ ⟶ O₆} {eq₁_symm : O₆ ⟶ O₅}
        {P_u_κ' : O₂ ⟶ O₉} {eq_P_sc : O₉ ⟶ O₁₀} {eq_e_Q'sc : O₁₀ ⟶ O₁₅}
        {fib_Fnat_sc : O₁₅ ⟶ O₈} {eq_sc_symm : O₈ ⟶ O₁₄} {eq_ve_sc_symm : O₁₄ ⟶ O₇}
        {eq_PAx : O₁ ⟶ O₁₁} {P_κ' : O₁₁ ⟶ O₁₂} {eq_esc : O₁₂ ⟶ O₁₆}
        {fib_r'x : O₁₆ ⟶ O₁₅} {eq_e_Q'sc_symm : O₁₅ ⟶ O₁₀}
        (h₄ : v_θ ≫ eq_vBe ≫ v_κ = v_G_κ' ≫ eq_ve_sc ≫ eq_sc ≫ fib_QFsc ≫ eq₁_symm)
        (h₅ : P_u_κ' ≫ eq_P_sc ≫ eq_e_Q'sc ≫ fib_Fnat_sc ≫ eq_sc_symm ≫ eq_ve_sc_symm = c_A ≫ v_G_κ')
        (h₆ : P_α ≫ P_u_κ' ≫ eq_P_sc = eq_PAx ≫ P_κ' ≫ eq_esc ≫ fib_r'x ≫ eq_e_Q'sc_symm)
        (hc₁ : eq₁_symm ≫ eq₁ = 𝟙 O₆)
        (hc₂ : eq_ve_sc_symm ≫ eq_ve_sc = 𝟙 O₁₄)
        (hc₃ : eq_sc_symm ≫ eq_sc = 𝟙 O₈)
        (hc₄ : eq_e_Q'sc_symm ≫ eq_e_Q'sc = 𝟙 O₁₅) :
        (P_α ≫ c_A ≫ v_θ) ≫ eq_vBe ≫ v_κ ≫ eq₁ =
          eq_PAx ≫ P_κ' ≫ eq_esc ≫ fib_r'x ≫ fib_Fnat_sc ≫ fib_QFsc := by
      calc (P_α ≫ c_A ≫ v_θ) ≫ eq_vBe ≫ v_κ ≫ eq₁
          = P_α ≫ c_A ≫ (v_θ ≫ eq_vBe ≫ v_κ) ≫ eq₁ := by simp only [Category.assoc]
        _ = P_α ≫ c_A ≫ v_G_κ' ≫ eq_ve_sc ≫ eq_sc ≫ fib_QFsc ≫ (eq₁_symm ≫ eq₁) := by
              rw [h₄]; simp only [Category.assoc]
        _ = P_α ≫ (c_A ≫ v_G_κ') ≫ eq_ve_sc ≫ eq_sc ≫ fib_QFsc := by
              rw [hc₁, Category.comp_id]; simp only [Category.assoc]
        _ = P_α ≫ P_u_κ' ≫ eq_P_sc ≫ eq_e_Q'sc ≫ fib_Fnat_sc ≫ eq_sc_symm ≫
              (eq_ve_sc_symm ≫ eq_ve_sc) ≫ eq_sc ≫ fib_QFsc := by
              rw [← h₅]; simp only [Category.assoc]
        _ = P_α ≫ P_u_κ' ≫ eq_P_sc ≫ eq_e_Q'sc ≫ fib_Fnat_sc ≫
              (eq_sc_symm ≫ eq_sc) ≫ fib_QFsc := by
              rw [hc₂, Category.id_comp]; simp only [Category.assoc]
        _ = (P_α ≫ P_u_κ' ≫ eq_P_sc) ≫ eq_e_Q'sc ≫ fib_Fnat_sc ≫ fib_QFsc := by
              rw [hc₃, Category.id_comp]; simp only [Category.assoc]
        _ = eq_PAx ≫ P_κ' ≫ eq_esc ≫ fib_r'x ≫
              (eq_e_Q'sc_symm ≫ eq_e_Q'sc) ≫ fib_Fnat_sc ≫ fib_QFsc := by
              rw [h₆]; simp only [Category.assoc]
        _ = eq_PAx ≫ P_κ' ≫ eq_esc ≫ fib_r'x ≫ fib_Fnat_sc ≫ fib_QFsc := by
              rw [hc₄, Category.id_comp]
    have h₄ := congrArg v.map (coh x)
    rw [v.map_comp, v.map_comp, v.map_comp, v.map_comp, eqToHom_map, eqToHom_map,
      pmap (sc₀.hom.app x)] at h₄
    have h₅ := (congrArg (P.map (u.map (κ'.hom.app x)) ≫ ·) (c_mk (S'₀.obj x)).symm).trans
      (c.naturality (κ'.hom.app x))
    have h₆ := congrArg P.map (cmp' x)
    rw [P.map_comp, P.map_comp, P.map_comp, P.map_comp, eqToHom_map, eqToHom_map, eqToHom_map,
      Pmap (r'.hom.app x)] at h₆
    have hc₁ : eqToHom (p (S₀.obj y)).symm ≫ eqToHom (p (S₀.obj y)) = 𝟙 _ := by
      rw [eqToHom_trans, eqToHom_refl]
    have hc₂ : eqToHom (congrArg v.obj (e₀ (S'₀.obj x)).symm) ≫
        eqToHom (congrArg v.obj (e₀ (S'₀.obj x))) = 𝟙 _ := by
      rw [eqToHom_trans, eqToHom_refl]
    have hc₃ : eqToHom (p (F₀.obj (S'₀.obj x))).symm ≫
        eqToHom (p (F₀.obj (S'₀.obj x))) = 𝟙 _ := by
      rw [eqToHom_trans, eqToHom_refl]
    have hc₄ : eqToHom (e₁ (R'.obj (S'₀.obj x))).symm ≫
        eqToHom (e₁ (R'.obj (S'₀.obj x))) = 𝟙 _ := by
      rw [eqToHom_trans, eqToHom_refl]
    exact paste_rhs h₄ h₅ h₆ hc₁ hc₂ hc₃ hc₄
  exact hL.trans hR.symm

/-- Abstract construction of an equivariant morphism from its verified axioms and
fibrewise comparison identities, without unfolding the underlying stacks. -/
private def equivariantOfLaws {X : Scheme.{0}}
    (Z' Z : StackInGroupoids.{0})
    (q' : Z'.toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor)
    (q : Z.toSchPseudofunctor ⟶ (schemeStack X).toSchPseudofunctor)
    (Q' Q : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (Φ : Q' ⟶ Q)
    (F' : ∀ T : Over X, Q'.obj ⟨op T⟩ ⥤ Z'.toSchPseudofunctor.obj ⟨op T.left⟩)
    (F : ∀ T : Over X, Q.obj ⟨op T⟩ ⥤ Z.toSchPseudofunctor.obj ⟨op T.left⟩)
    (P' : ∀ (T : Over X), Γ(T.left, ⊤) → Q'.obj ⟨op T⟩ ⥤ Q'.obj ⟨op T⟩)
    (P : ∀ (T : Over X), Γ(T.left, ⊤) → Q.obj ⟨op T⟩ ⥤ Q.obj ⟨op T⟩)
    (ρ' : ∀ {U V : Over X} (j : V ⟶ U) (r : Γ(U.left, ⊤)),
      (Q'.map j.op.toLoc).toFunctor ⋙ P' V (j.left.appTop r) ≅
        P' U r ⋙ (Q'.map j.op.toLoc).toFunctor)
    (ρ : ∀ {U V : Over X} (j : V ⟶ U) (r : Γ(U.left, ⊤)),
      (Q.map j.op.toLoc).toFunctor ⋙ P V (j.left.appTop r) ≅
        P U r ⋙ (Q.map j.op.toLoc).toFunctor)
    (σ : ∀ (T : Over X) (r : Γ(T.left, ⊤)),
      P' T r ⋙ (Φ.app ⟨op T⟩).toFunctor ≅ (Φ.app ⟨op T⟩).toFunctor ⋙ P T r)
    (e' : ∀ {U V : Over X} (j : V ⟶ U) (x : Q'.obj ⟨op U⟩),
      (Z'.toSchPseudofunctor.map j.left.op.toLoc).toFunctor.obj ((F' U).obj x) =
        (F' V).obj ((Q'.map j.op.toLoc).toFunctor.obj x))
    (e : ∀ {U V : Over X} (j : V ⟶ U) (x : Q.obj ⟨op U⟩),
      (Z.toSchPseudofunctor.map j.left.op.toLoc).toFunctor.obj ((F U).obj x) =
        (F V).obj ((Q.map j.op.toLoc).toFunctor.obj x))
    (e'mk : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X) (x : Q'.obj ⟨op (Over.mk g)⟩),
      (Z'.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((F' (Over.mk g)).obj x) =
        (F' (Over.mk (f ≫ g))).obj
          ((Q'.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x))
    (emk : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X) (x : Q.obj ⟨op (Over.mk g)⟩),
      (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((F (Over.mk g)).obj x) =
        (F (Over.mk (f ≫ g))).obj
          ((Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x))
    (G : Z'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (B' : PointedContractingA1Action (schemeStack X) Z' q' (schemeStackMap (𝟙 X)))
    (B : PointedContractingA1Action (schemeStack X) Z q (schemeStackMap (𝟙 X)))
    (κ' : ∀ (T : Over X) (r : Γ(T.left, ⊤)), F' T ⋙ B'.m T.left r ≅ P' T r ⋙ F' T)
    (κ : ∀ (T : Over X) (r : Γ(T.left, ⊤)), F T ⋙ B.m T.left r ≅ P T r ⋙ F T)
    (θ : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)),
      B'.m T r ⋙ (G.app ⟨op T⟩).toFunctor ≅ (G.app ⟨op T⟩).toFunctor ⋙ B.m T r)
    (hfib : ∀ {T : Scheme.{0}} (a : Z'.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ (g : T ⟶ X) (x : Q'.obj ⟨op (Over.mk g)⟩), a = (F' (Over.mk g)).obj x)
    (e_obj : ∀ {T : Scheme.{0}} (g : T ⟶ X) (x : Q'.obj ⟨op (Over.mk g)⟩),
      (G.app ⟨op T⟩).toFunctor.obj ((F' (Over.mk g)).obj x) =
        (F (Over.mk g)).obj ((Φ.app ⟨op (Over.mk g)⟩).toFunctor.obj x))
    (pmap : ∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X)
      {z₁ z₂ : Q.obj ⟨op (Over.mk g)⟩} (u : z₁ ⟶ z₂),
      (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((F (Over.mk g)).map u) =
        eqToHom (emk f g z₁) ≫
        (F (Over.mk (f ≫ g))).map
          ((Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.map u) ≫
        eqToHom (emk f g z₂).symm)
    (Gmap : ∀ {T : Scheme.{0}} (g : T ⟶ X) {z₁ z₂ : Q'.obj ⟨op (Over.mk g)⟩} (u : z₁ ⟶ z₂),
      (G.app ⟨op T⟩).toFunctor.map ((F' (Over.mk g)).map u) =
        eqToHom (e_obj g z₁) ≫
        (F (Over.mk g)).map ((Φ.app ⟨op (Over.mk g)⟩).toFunctor.map u) ≫
        eqToHom (e_obj g z₂).symm)
    (Gnat : ∀ {T' T : Scheme.{0}} (f : T' ⟶ T) (g : T ⟶ X) (z : Q'.obj ⟨op (Over.mk g)⟩),
      let W := Over.mk g
      let V := Over.mk (f ≫ g)
      let j : V ⟶ W := Over.homMk f rfl
      (G.naturality f.op.toLoc).hom.toNatTrans.app ((F' W).obj z) =
        eqToHom (congrArg (G.app ⟨op T'⟩).toFunctor.obj (e'mk f g z)) ≫
        eqToHom (e_obj (f ≫ g) ((Q'.map j.op.toLoc).toFunctor.obj z)) ≫
        (F V).map ((Φ.naturality j.op.toLoc).hom.toNatTrans.app z) ≫
        eqToHom (emk f g ((Φ.app ⟨op W⟩).toFunctor.obj z)).symm ≫
        eqToHom (congrArg (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (e_obj g z).symm))
    (hcoh : ∀ {T : Scheme.{0}} (g : T ⟶ X) (r : Γ(T, ⊤)) (x : Q'.obj ⟨op (Over.mk g)⟩),
      (θ T r).hom.app ((F' (Over.mk g)).obj x) ≫
        eqToHom (congrArg (B.m T r).obj (e_obj g x)) ≫
        (κ (Over.mk g) r).hom.app ((Φ.app ⟨op (Over.mk g)⟩).toFunctor.obj x) =
      (G.app ⟨op T⟩).toFunctor.map ((κ' (Over.mk g) r).hom.app x) ≫
        eqToHom (e_obj g ((P' (Over.mk g) r).obj x)) ≫
        (F (Over.mk g)).map ((σ (Over.mk g) r).hom.app x))
    (hcube : ∀ {U V : Over X} (j : V ⟶ U) (r : Γ(U.left, ⊤)) (x : Q'.obj ⟨op U⟩),
      (σ V (j.left.appTop r)).hom.app ((Q'.map j.op.toLoc).toFunctor.obj x) ≫
        (P V (j.left.appTop r)).map ((Φ.naturality j.op.toLoc).hom.toNatTrans.app x) ≫
        (ρ j r).hom.app ((Φ.app ⟨op U⟩).toFunctor.obj x) =
      (Φ.app ⟨op V⟩).toFunctor.map ((ρ' j r).hom.app x) ≫
        (Φ.naturality j.op.toLoc).hom.toNatTrans.app ((P' U r).obj x) ≫
        (Q.map j.op.toLoc).toFunctor.map ((σ U r).hom.app x))
    (cmp' : ∀ {U V : Over X} (j : V ⟶ U) (r : Γ(U.left, ⊤)) (x : Q'.obj ⟨op U⟩),
      scalarActionPullbackAt q' (schemeStackMap (𝟙 X)) B'.action
          j.left r (B'.restrictSection j.left r) ((F' U).obj x) ≫
        (Z'.toSchPseudofunctor.map j.left.op.toLoc).toFunctor.map ((κ' U r).hom.app x) ≫
        eqToHom (e' j ((P' U r).obj x)) =
      (B'.m V.left (j.left.appTop r)).map (eqToHom (e' j x)) ≫
        (κ' V (j.left.appTop r)).hom.app ((Q'.map j.op.toLoc).toFunctor.obj x) ≫
        (F' V).map ((ρ' j r).hom.app x))
    (cmp : ∀ {U V : Over X} (j : V ⟶ U) (r : Γ(U.left, ⊤)) (x : Q.obj ⟨op U⟩),
      scalarActionPullbackAt q (schemeStackMap (𝟙 X)) B.action
          j.left r (B.restrictSection j.left r) ((F U).obj x) ≫
        (Z.toSchPseudofunctor.map j.left.op.toLoc).toFunctor.map ((κ U r).hom.app x) ≫
        eqToHom (e j ((P U r).obj x)) =
      (B.m V.left (j.left.appTop r)).map (eqToHom (e j x)) ≫
        (κ V (j.left.appTop r)).hom.app ((Q.map j.op.toLoc).toFunctor.obj x) ≫
        (F V).map ((ρ j r).hom.app x))
    (overX : G ≫ q ≅ q')
    (zeroMod : B'.zeroSection ≫ G ≅ B.zeroSection)
    (hUnit : ∀ (T : Scheme.{0}) (z : Z'.toSchPseudofunctor.obj ⟨op T⟩),
      (G.app ⟨op T⟩).toFunctor.map ((B'.unitIso T).hom.app z) ≫ (θ T 1).hom.app z =
        (B.unitIso T).hom.app ((G.app ⟨op T⟩).toFunctor.obj z))
    (hZero : ∀ (T : Scheme.{0}) (z : Z'.toSchPseudofunctor.obj ⟨op T⟩),
      (G.app ⟨op T⟩).toFunctor.map ((B'.zeroIso T).hom.app z) ≫
        (zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app ((q'.app ⟨op T⟩).toFunctor.obj z) =
      (θ T 0).hom.app z ≫ (B.zeroIso T).hom.app ((G.app ⟨op T⟩).toFunctor.obj z) ≫
        (B.zeroSection.app ⟨op T⟩).toFunctor.map ((overX.hom.as.app ⟨op T⟩).toNatTrans.app z))
    (hAssoc : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (z : Z'.toSchPseudofunctor.obj ⟨op T⟩),
      (θ T (s * t)).hom.app z ≫ (B.assocIso T s t).hom.app ((G.app ⟨op T⟩).toFunctor.obj z) =
      (G.app ⟨op T⟩).toFunctor.map ((B'.assocIso T s t).hom.app z) ≫
        (θ T s).hom.app ((B'.m T t).obj z) ≫ (B.m T s).map ((θ T t).hom.app z)) :
    { E : Cones.EquivariantMorphism B' B // E.φ = G } :=
  ⟨{ φ := G
     overX := overX
     zeroMod := zeroMod
     actMod := θ
     actMod_natural := fun {T T'} f r a => by
       obtain ⟨g, x, rfl⟩ := hfib a
       let W := Over.mk g
       let V := Over.mk (f ≫ g)
       let j : V ⟶ W := Over.homMk f rfl
       exact restrict_chase_point
         (Z'.toSchPseudofunctor.map f.op.toLoc)
         (Z.toSchPseudofunctor.map f.op.toLoc)
         (G.app ⟨op T⟩)
         (G.app ⟨op T'⟩)
         (G.naturality f.op.toLoc).hom
         (F' W) (F' V) (F W) (F V)
         (Φ.app ⟨op W⟩) (Φ.app ⟨op V⟩)
         (Q'.map j.op.toLoc) (Q.map j.op.toLoc)
         (Φ.naturality j.op.toLoc).hom
         (P' W r) (P' V (f.appTop r)) (P W r) (P V (f.appTop r))
         (ρ' j r) (ρ j r)
         (σ W r) (σ V (f.appTop r))
         (e_obj g) (e_obj (f ≫ g))
         (e'mk f g) (emk f g)
         (fun {_ _} φ => pmap f g φ)
         (fun {_ _} φ => Gmap (f ≫ g) φ)
         (fun z => Gnat f g z)
         (B'.m T r) (B'.m T' (f.appTop r)) (B.m T r) (B.m T' (f.appTop r))
         (scalarActionPullbackAt q' (schemeStackMap (𝟙 X)) B'.action f r (B'.restrictSection f r))
         (scalarActionPullbackAt q (schemeStackMap (𝟙 X)) B.action f r (B.restrictSection f r))
         (κ' W r) (κ' V (f.appTop r)) (κ W r) (κ V (f.appTop r))
         (θ T r) (θ T' (f.appTop r))
         (fun z => hcoh g r z) (fun z => hcoh (f ≫ g) (f.appTop r) z)
         (fun z => cmp' j r z) (fun z => cmp j r z)
         x (hcube j r x)
     respectUnit := hUnit
     respectZero := hZero
     respectAssoc := hAssoc }, rfl⟩

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

/-- Existence of the equivariant lift of `D.G_phi`. -/
private lemma G_eq_exists :
    ∃ E : Cones.EquivariantMorphism S'.quotientAction S.quotientAction, E.φ = D.G_phi := by
  let E := equivariantOfLaws S'.Z.X S.Z.X S'.Z.toBase S.Z.toBase S'.Q S.Q D.F
    S'.fibFunctor S.fibFunctor S'.scaleQ S.scaleQ
    (@ConeQuotientSetup.scaleQRestrictIso X S') (@ConeQuotientSetup.scaleQRestrictIso X S)
    D.F_scaleCommIso
    (@ConeQuotientSetup.pull_obj_fibOver X S') (@ConeQuotientSetup.pull_obj_fibOver X S)
    (@ConeQuotientSetup.pull_obj_fibFunctor X S') (@ConeQuotientSetup.pull_obj_fibFunctor X S)
    D.G_phi S'.quotientAction S.quotientAction S'.compareM S.compareM D.G_eqActMod
    (@ConeQuotientSetup.fiber_exists_eq X S')
    (@ConeQuotientComparison.G_phi_obj_fibFunctor X S' S D)
    (@ConeQuotientSetup.pull_map_fibFunctor X S)
    (@ConeQuotientComparison.G_phi_map_fibFunctor_eq X S' S D)
    (@ConeQuotientComparison.G_phi_naturality_mk_eq X S' S D)
    (@ConeQuotientComparison.G_eqActMod_compare_law_eq X S' S D)
    (@ConeQuotientComparison.F_scaleCommIso_restrict X S' S D)
    S'.atlas_pull_comparison S.atlas_pull_comparison
    D.G_phi_overX D.G_zeroMod D.G_eqActMod_unit D.G_eqActMod_zero D.G_eqActMod_assoc_law
  exact ⟨E.1, E.2⟩

/-- The comparison of quotient stacks is equivariant for the quotient scalar actions. -/
def G_eq : Cones.EquivariantMorphism S'.quotientAction S.quotientAction :=
  Classical.choose D.G_eq_exists

/-- The underlying map of `G_eq` is `D.G_phi`. -/
lemma G_eq_phi : D.G_eq.φ = D.G_phi :=
  Classical.choose_spec D.G_eq_exists

end HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison
