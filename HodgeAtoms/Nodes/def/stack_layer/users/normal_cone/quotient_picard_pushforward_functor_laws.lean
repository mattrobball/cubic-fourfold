module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.IsIsomorphic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.id

@[expose] public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- A chosen witness, named as a variable, has the property of the choice. -/
private theorem spec_of_choose_eq {α : Sort*} {P : α → Prop} {h : ∃ x, P x} {x : α}
    (e : Classical.choose h = x) : P x :=
  e ▸ Classical.choose_spec h

-- In the two lemmas below the symmetric structures `S` and the commutation proofs are
-- variables, so that at the use site they are taken as they stand in the hypotheses: writing
-- them out again would make Lean compare separately elaborated copies of large chosen terms.

private theorem quotientPicardPushforward_id_of_spec
    {d : Arrow (Sheaf J AddCommGrpCat.{w})}
    {S : (∀ U : C, letI : MonoidalCategory ((abelianQuotientStack J d.left d.right d.hom).obj ⟨Opposite.op U⟩) :=
        Classical.choose (abelianQuotientStack_picardStructure J d.left d.right d.hom) U
      SymmetricCategory ((abelianQuotientStack J d.left d.right d.hom).obj ⟨Opposite.op U⟩))}
    {F : QuotientObject.MonoidalStackMorphism J d.left d.right d.left d.right d.hom d.hom
      (Classical.choose (abelianQuotientStack_picardStructure J d.left d.right d.hom)) (Classical.choose (abelianQuotientStack_picardStructure J d.left d.right d.hom)) S S}
    {p : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J d)
      (quotientPicardRestriction J d) (quotientPicardRestriction J d)}
    {hw : d.hom ≫ Arrow.Hom.right (𝟙 d) = Arrow.Hom.left (𝟙 d) ≫ d.hom}
    (hT : p.toStrongTrans = F.trans (Arrow.Hom.left (𝟙 d)) (Arrow.Hom.right (𝟙 d)) hw)
    (hB : ∀ U, HEq (p.braided U) (F.fiber (Arrow.Hom.left (𝟙 d)) (Arrow.Hom.right (𝟙 d)) hw U.as.unop))
    {hw' : d.hom ≫ 𝟙 d.right = 𝟙 d.left ≫ d.hom}
    (Γ : Pseudofunctor.StrongTrans.Modification
      (F.trans (𝟙 d.left) (𝟙 d.right) hw')
      (Pseudofunctor.StrongTrans.id (abelianQuotientStack J d.left d.right d.hom)))
    (hIso : ∀ U : C, IsIso (Γ.app ⟨Opposite.op U⟩))
    (hMon : ∀ U : C,
      letI : MonoidalCategory ((abelianQuotientStack J d.left d.right d.hom).obj ⟨Opposite.op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J d.left d.right d.hom)) U
      letI : SymmetricCategory ((abelianQuotientStack J d.left d.right d.hom).obj ⟨Opposite.op U⟩) :=
        S U
      letI : ((F.trans (𝟙 d.left) (𝟙 d.right) hw').app ⟨Opposite.op U⟩).toFunctor.Braided :=
        F.fiber (𝟙 d.left) (𝟙 d.right) hw' U
      ∃ (l₂ : ((Pseudofunctor.StrongTrans.id
          (abelianQuotientStack J d.left d.right d.hom)).app ⟨Opposite.op U⟩).toFunctor.LaxMonoidal),
        (letI := l₂; NatTrans.IsMonoidal (Γ.app ⟨Opposite.op U⟩).toNatTrans) ∧
        (@Functor.LaxMonoidal.ε _ _ _ _ _ _ _ l₂ = 𝟙 _) ∧
        (∀ X Y, @Functor.LaxMonoidal.μ _ _ _ _ _ _ _ l₂ X Y = 𝟙 _))
    (hS : ∀ U, S U = quotientPicardSymmetric J d ⟨Opposite.op U⟩) :
    p.IsIsomorphic PicardStackMorphism.id := by
  obtain rfl : S = fun U => quotientPicardSymmetric J d ⟨Opposite.op U⟩ := funext hS
  have trans_eq :
      ∀ {φ₀ φ₀' : d.left ⟶ d.left} {φ₁ φ₁' : d.right ⟶ d.right}
        (e₀ : φ₀ = φ₀') (e₁ : φ₁ = φ₁')
        (h : d.hom ≫ φ₁ = φ₀ ≫ d.hom) (h' : d.hom ≫ φ₁' = φ₀' ≫ d.hom),
        F.trans φ₀ φ₁ h = F.trans φ₀' φ₁' h' := by
    intro _ _ _ _ e₀ e₁ _ _; cases e₀; cases e₁; rfl
  have fiber_heq :
      ∀ {φ₀ φ₀' : d.left ⟶ d.left} {φ₁ φ₁' : d.right ⟶ d.right}
        (e₀ : φ₀ = φ₀') (e₁ : φ₁ = φ₁')
        (h : d.hom ≫ φ₁ = φ₀ ≫ d.hom) (h' : d.hom ≫ φ₁' = φ₀' ≫ d.hom) (U : C),
        HEq (F.fiber φ₀ φ₁ h U) (F.fiber φ₀' φ₁' h' U) := by
    intro _ _ _ _ e₀ e₁ _ _ _; cases e₀; cases e₁; rfl
  cases p with
  | mk t br nat =>
    have hT' : t = F.trans (𝟙 d.left) (𝟙 d.right) hw' :=
      hT.trans (trans_eq (Arrow.id_left d) (Arrow.id_right d) _ _)
    cases hT'
    have hBeq : (fun X : LocallyDiscrete Cᵒᵖ =>
        F.fiber (𝟙 d.left) (𝟙 d.right) hw' X.as.unop) = br :=
      funext fun X =>
        (eq_of_heq ((hB X).trans (fiber_heq (Arrow.id_left d) (Arrow.id_right d) _ _ X.as.unop))).symm
    cases hBeq
    refine ⟨Γ, fun X => hIso X.as.unop, fun X => ?_⟩
    rcases hMon X.as.unop with ⟨l₂, hM, hε₂, hμ₂⟩
    let _mX : MonoidalCategory ((abelianQuotientStack J d.left d.right d.hom).obj X) :=
      quotientPicardMonoidal J d X
    let _sX : @SymmetricCategory _ _ _mX :=
      quotientPicardSymmetric J d X
    let _bX : @Functor.Braided _ _ _mX _sX.toBraidedCategory _ _ _mX _sX.toBraidedCategory
        ((F.trans (𝟙 d.left) (𝟙 d.right) hw').app X).toFunctor :=
      F.fiber (𝟙 d.left) (𝟙 d.right) hw' X.as.unop
    let _l₁ : @Functor.LaxMonoidal _ _ _mX _ _ _mX
        ((F.trans (𝟙 d.left) (𝟙 d.right) hw').app X).toFunctor :=
      @Functor.LaxBraided.toLaxMonoidal _ _ _mX _sX.toBraidedCategory
        _ _ _mX _sX.toBraidedCategory _
        (@Functor.Braided.toLaxBraided _ _ _mX _sX.toBraidedCategory
          _ _ _mX _sX.toBraidedCategory _ _bX)
    let _l₂ : @Functor.LaxMonoidal _ _ _mX _ _ _mX
        ((Pseudofunctor.StrongTrans.id (abelianQuotientStack J d.left d.right d.hom)).app X).toFunctor :=
      @Functor.LaxBraided.toLaxMonoidal _ _ _mX _sX.toBraidedCategory
        _ _ _mX _sX.toBraidedCategory _
        (@Functor.Braided.toLaxBraided _ _ _mX _sX.toBraidedCategory
          _ _ _mX _sX.toBraidedCategory _
          ((PicardStackMorphism.id (R := fun f => quotientPicardRestriction J d f)).braided X))
    exact @NatTrans.IsMonoidal.mk _ _ _mX _ _ _mX _ _ _ _l₁ _l₂
      (by
        have hu := @NatTrans.IsMonoidal.unit _ _ _mX _ _ _mX _ _ _ _l₁ l₂ hM
        rw [hε₂] at hu
        exact hu)
      (fun A B => by
        have ht := @NatTrans.IsMonoidal.tensor _ _ _mX _ _ _mX _ _ _ _l₁ l₂ hM A B
        rw [hμ₂ A B] at ht
        exact ht)

private theorem quotientPicardPushforward_comp_of_spec
    {d e k : Arrow (Sheaf J AddCommGrpCat.{w})} (f : d ⟶ e) (g : e ⟶ k)
    {Sd : (∀ U : C, letI : MonoidalCategory ((abelianQuotientStack J d.left d.right d.hom).obj ⟨Opposite.op U⟩) :=
        Classical.choose (abelianQuotientStack_picardStructure J d.left d.right d.hom) U
      SymmetricCategory ((abelianQuotientStack J d.left d.right d.hom).obj ⟨Opposite.op U⟩))}
    {Se : (∀ U : C, letI : MonoidalCategory ((abelianQuotientStack J e.left e.right e.hom).obj ⟨Opposite.op U⟩) :=
        Classical.choose (abelianQuotientStack_picardStructure J e.left e.right e.hom) U
      SymmetricCategory ((abelianQuotientStack J e.left e.right e.hom).obj ⟨Opposite.op U⟩))}
    {Sk : (∀ U : C, letI : MonoidalCategory ((abelianQuotientStack J k.left k.right k.hom).obj ⟨Opposite.op U⟩) :=
        Classical.choose (abelianQuotientStack_picardStructure J k.left k.right k.hom) U
      SymmetricCategory ((abelianQuotientStack J k.left k.right k.hom).obj ⟨Opposite.op U⟩))}
    {F₁ : QuotientObject.MonoidalStackMorphism J d.left d.right e.left e.right d.hom e.hom
      (Classical.choose (abelianQuotientStack_picardStructure J d.left d.right d.hom)) (Classical.choose (abelianQuotientStack_picardStructure J e.left e.right e.hom)) Sd Se}
    {F₂ : QuotientObject.MonoidalStackMorphism J e.left e.right k.left k.right e.hom k.hom
      (Classical.choose (abelianQuotientStack_picardStructure J e.left e.right e.hom)) (Classical.choose (abelianQuotientStack_picardStructure J k.left k.right k.hom)) Se Sk}
    {F₁₂ : QuotientObject.MonoidalStackMorphism J d.left d.right k.left k.right d.hom k.hom
      (Classical.choose (abelianQuotientStack_picardStructure J d.left d.right d.hom)) (Classical.choose (abelianQuotientStack_picardStructure J k.left k.right k.hom)) Sd Sk}
    {pf : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
      (quotientPicardRestriction J d) (quotientPicardRestriction J e)}
    {pg : (PicardStackDiagram.ofArrow J e).Hom (PicardStackDiagram.ofArrow J k)
      (quotientPicardRestriction J e) (quotientPicardRestriction J k)}
    {pfg : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J k)
      (quotientPicardRestriction J d) (quotientPicardRestriction J k)}
    {hwf : d.hom ≫ f.right = f.left ≫ e.hom}
    {hwg : e.hom ≫ g.right = g.left ≫ k.hom}
    {hwfg : d.hom ≫ Arrow.Hom.right (f ≫ g) = Arrow.Hom.left (f ≫ g) ≫ k.hom}
    (hTf : pf.toStrongTrans = F₁.trans f.left f.right hwf)
    (hBf : ∀ U, HEq (pf.braided U) (F₁.fiber f.left f.right hwf U.as.unop))
    (hTg : pg.toStrongTrans = F₂.trans g.left g.right hwg)
    (hBg : ∀ U, HEq (pg.braided U) (F₂.fiber g.left g.right hwg U.as.unop))
    (hTfg : pfg.toStrongTrans = F₁₂.trans (Arrow.Hom.left (f ≫ g)) (Arrow.Hom.right (f ≫ g)) hwfg)
    (hBfg : ∀ U, HEq (pfg.braided U) (F₁₂.fiber (Arrow.Hom.left (f ≫ g)) (Arrow.Hom.right (f ≫ g))
      hwfg U.as.unop))
    {w₁ : d.hom ≫ f.right = f.left ≫ e.hom}
    {w₂ : e.hom ≫ g.right = g.left ≫ k.hom}
    {wc : d.hom ≫ (f.right ≫ g.right) = (f.left ≫ g.left) ≫ k.hom}
    (Γ : Pseudofunctor.StrongTrans.Modification
      (F₁₂.trans (f.left ≫ g.left) (f.right ≫ g.right) wc)
      (Pseudofunctor.StrongTrans.vcomp (F₁.trans f.left f.right w₁) (F₂.trans g.left g.right w₂)))
    (hComp : QuotientObject.MonoidalStackMorphism.compositionMonoidal _ _ _ _ _ _
      F₁ F₂ F₁₂ f.left f.right w₁ g.left g.right w₂ Γ)
    (hSd : ∀ U, Sd U = quotientPicardSymmetric J d ⟨Opposite.op U⟩)
    (hSe : ∀ U, Se U = quotientPicardSymmetric J e ⟨Opposite.op U⟩)
    (hSk : ∀ U, Sk U = quotientPicardSymmetric J k ⟨Opposite.op U⟩) :
    pfg.IsIsomorphic (pf.comp pg) := by
  obtain rfl : Sd = fun U => quotientPicardSymmetric J d ⟨Opposite.op U⟩ := funext hSd
  obtain rfl : Se = fun U => quotientPicardSymmetric J e ⟨Opposite.op U⟩ := funext hSe
  obtain rfl : Sk = fun U => quotientPicardSymmetric J k ⟨Opposite.op U⟩ := funext hSk
  obtain rfl : hwf = w₁ := rfl
  obtain rfl : hwg = w₂ := rfl
  have trans_eq :
      ∀ {φ₀ φ₀' : d.left ⟶ k.left} {φ₁ φ₁' : d.right ⟶ k.right}
        (e₀ : φ₀ = φ₀') (e₁ : φ₁ = φ₁')
        (h : d.hom ≫ φ₁ = φ₀ ≫ k.hom) (h' : d.hom ≫ φ₁' = φ₀' ≫ k.hom),
        F₁₂.trans φ₀ φ₁ h = F₁₂.trans φ₀' φ₁' h' := by
    intro _ _ _ _ e₀ e₁ _ _; cases e₀; cases e₁; rfl
  have fiber_heq :
      ∀ {φ₀ φ₀' : d.left ⟶ k.left} {φ₁ φ₁' : d.right ⟶ k.right}
        (e₀ : φ₀ = φ₀') (e₁ : φ₁ = φ₁')
        (h : d.hom ≫ φ₁ = φ₀ ≫ k.hom) (h' : d.hom ≫ φ₁' = φ₀' ≫ k.hom) (U : C),
        HEq (F₁₂.fiber φ₀ φ₁ h U) (F₁₂.fiber φ₀' φ₁' h' U) := by
    intro _ _ _ _ e₀ e₁ _ _ _; cases e₀; cases e₁; rfl
  cases pf with
  | mk t₁ br₁ nat₁ =>
    cases pg with
    | mk t₂ br₂ nat₂ =>
      cases pfg with
      | mk t₁₂ br₁₂ nat₁₂ =>
        have hTfg' : t₁₂ = F₁₂.trans (f.left ≫ g.left) (f.right ≫ g.right) wc :=
          hTfg.trans (trans_eq (Arrow.comp_left f g) (Arrow.comp_right f g) _ wc)
        cases hTf; cases hTg; cases hTfg'
        have hB₁ : (fun X : LocallyDiscrete Cᵒᵖ => F₁.fiber f.left f.right hwf X.as.unop) = br₁ :=
          funext fun X => (eq_of_heq (hBf X)).symm
        have hB₂ : (fun X : LocallyDiscrete Cᵒᵖ => F₂.fiber g.left g.right hwg X.as.unop) = br₂ :=
          funext fun X => (eq_of_heq (hBg X)).symm
        have hB₁₂ : (fun X : LocallyDiscrete Cᵒᵖ =>
            F₁₂.fiber (f.left ≫ g.left) (f.right ≫ g.right) wc X.as.unop) = br₁₂ :=
          funext fun X =>
            (eq_of_heq ((hBfg X).trans
              (fiber_heq (Arrow.comp_left f g) (Arrow.comp_right f g) _ wc X.as.unop))).symm
        cases hB₁; cases hB₂; cases hB₁₂
        refine ⟨Γ, fun X => (hComp X.as.unop).1, fun X => ?_⟩
        let _mD : MonoidalCategory ((abelianQuotientStack J d.left d.right d.hom).obj X) :=
          quotientPicardMonoidal J d X
        let _mK : MonoidalCategory ((abelianQuotientStack J k.left k.right k.hom).obj X) :=
          quotientPicardMonoidal J k X
        let _sD : @SymmetricCategory _ _ _mD :=
          quotientPicardSymmetric J d X
        let _sK : @SymmetricCategory _ _ _mK :=
          quotientPicardSymmetric J k X
        let _b₁₂ : @Functor.Braided _ _ _mD _sD.toBraidedCategory _ _ _mK _sK.toBraidedCategory
            ((F₁₂.trans (f.left ≫ g.left) (f.right ≫ g.right) wc).app X).toFunctor :=
          F₁₂.fiber (f.left ≫ g.left) (f.right ≫ g.right) wc X.as.unop
        let _bComp : @Functor.Braided _ _ _mD _sD.toBraidedCategory _ _ _mK _sK.toBraidedCategory
            (((F₁.trans f.left f.right hwf).vcomp
              (F₂.trans g.left g.right hwg)).app X).toFunctor :=
          (PicardStackMorphism.comp
            (⟨F₁.trans f.left f.right hwf, _, nat₁⟩ :
              (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
                (quotientPicardRestriction J d) (quotientPicardRestriction J e))
            (⟨F₂.trans g.left g.right hwg, _, nat₂⟩ :
              (PicardStackDiagram.ofArrow J e).Hom (PicardStackDiagram.ofArrow J k)
                (quotientPicardRestriction J e) (quotientPicardRestriction J k))).braided X
        let _l₁ : @Functor.LaxMonoidal _ _ _mD _ _ _mK
            ((F₁₂.trans (f.left ≫ g.left) (f.right ≫ g.right) wc).app X).toFunctor :=
          @Functor.LaxBraided.toLaxMonoidal _ _ _mD _sD.toBraidedCategory
            _ _ _mK _sK.toBraidedCategory _
            (@Functor.Braided.toLaxBraided _ _ _mD _sD.toBraidedCategory
              _ _ _mK _sK.toBraidedCategory _ _b₁₂)
        let _l₂ : @Functor.LaxMonoidal _ _ _mD _ _ _mK
            (((F₁.trans f.left f.right hwf).vcomp
              (F₂.trans g.left g.right hwg)).app X).toFunctor :=
          @Functor.LaxBraided.toLaxMonoidal _ _ _mD _sD.toBraidedCategory
            _ _ _mK _sK.toBraidedCategory _
            (@Functor.Braided.toLaxBraided _ _ _mD _sD.toBraidedCategory
              _ _ _mK _sK.toBraidedCategory _ _bComp)
        exact @NatTrans.IsMonoidal.mk _ _ _mD _ _ _mK _ _ _ _l₁ _l₂
          (hComp X.as.unop).2.unit (hComp X.as.unop).2.tensor

/-- The identity and composition comparisons of the joint pushforward
are invertible monoidal modifications of the additive representatives. -/
@[blueprint "quotient_picard_pushforward_functor_laws"]
theorem quotientPicardPushforward_functorLaws
    (push : ∀ {d e : Arrow (Sheaf J AddCommGrpCat.{w})}, (d ⟶ e) →
      (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
        (quotientPicardRestriction J d) (quotientPicardRestriction J e))
    (hpush : ∀ {d e} (f : d ⟶ e), IsAdditiveQuotientPushforward J f (push f)) :
    (∀ d, (push (𝟙 d)).IsIsomorphic PicardStackMorphism.id) ∧
    (∀ {d e k} (f : d ⟶ e) (g : e ⟶ k),
      (push (f ≫ g)).IsIsomorphic ((push f).comp (push g))) := by
  -- Name the jointly chosen assignment, exactly as it stands in the unfolded hypotheses,
  -- as a variable `F` with its property `hF`.
  unfold IsAdditiveQuotientPushforward at hpush
  generalize hX : @Classical.choose (∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B)
    (d' : A' ⟶ B'), _) _ _ = F at hpush
  have hF := spec_of_choose_eq hX
  clear hX
  refine ⟨fun d => ?_, fun {d e k} f g => ?_⟩
  · obtain ⟨Γ, hΓ⟩ := hF.2.1 d.hom
    exact quotientPicardPushforward_id_of_spec J (hpush (𝟙 d)).1 (hpush (𝟙 d)).2 Γ hΓ.1
      (fun U => ⟨_, hΓ.2.1 U, rfl, fun _ _ => rfl⟩) (fun _ => rfl)
  · obtain ⟨Γ, hΓ⟩ := hF.2.2.1 f.left f.right f.w.symm g.left g.right g.w.symm
    exact quotientPicardPushforward_comp_of_spec J f g
      (hpush f).1 (hpush f).2 (hpush g).1 (hpush g).2 (hpush (f ≫ g)).1 (hpush (f ≫ g)).2
      Γ hΓ.1 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

private theorem quotientPicardPushforward_homotopy_of_spec
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (φ ψ : d ⟶ e)
    {Sd : (∀ U : C, letI : MonoidalCategory ((abelianQuotientStack J d.left d.right d.hom).obj ⟨Opposite.op U⟩) :=
        Classical.choose (abelianQuotientStack_picardStructure J d.left d.right d.hom) U
      SymmetricCategory ((abelianQuotientStack J d.left d.right d.hom).obj ⟨Opposite.op U⟩))}
    {Se : (∀ U : C, letI : MonoidalCategory ((abelianQuotientStack J e.left e.right e.hom).obj ⟨Opposite.op U⟩) :=
        Classical.choose (abelianQuotientStack_picardStructure J e.left e.right e.hom) U
      SymmetricCategory ((abelianQuotientStack J e.left e.right e.hom).obj ⟨Opposite.op U⟩))}
    {F : QuotientObject.MonoidalStackMorphism J d.left d.right e.left e.right d.hom e.hom
      (Classical.choose (abelianQuotientStack_picardStructure J d.left d.right d.hom))
      (Classical.choose (abelianQuotientStack_picardStructure J e.left e.right e.hom)) Sd Se}
    {p : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
      (quotientPicardRestriction J d) (quotientPicardRestriction J e)}
    {q : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
      (quotientPicardRestriction J d) (quotientPicardRestriction J e)}
    (hTp : p.toStrongTrans = F.trans φ.left φ.right φ.w.symm)
    (hBp : ∀ U, HEq (p.braided U) (F.fiber φ.left φ.right φ.w.symm U.as.unop))
    (hTq : q.toStrongTrans = F.trans ψ.left ψ.right ψ.w.symm)
    (hBq : ∀ U, HEq (q.braided U) (F.fiber ψ.left ψ.right ψ.w.symm U.as.unop))
    {Γ : Pseudofunctor.StrongTrans.Modification
      (F.trans φ.left φ.right φ.w.symm) (F.trans ψ.left ψ.right ψ.w.symm)}
    (hIso : ∀ U : C, IsIso (Γ.app ⟨Opposite.op U⟩))
    (hMon : ∀ U : C,
      letI : MonoidalCategory ((abelianQuotientStack J d.left d.right d.hom).obj ⟨Opposite.op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J d.left d.right d.hom)) U
      letI : MonoidalCategory ((abelianQuotientStack J e.left e.right e.hom).obj ⟨Opposite.op U⟩) :=
        (Classical.choose (abelianQuotientStack_picardStructure J e.left e.right e.hom)) U
      letI : SymmetricCategory ((abelianQuotientStack J d.left d.right d.hom).obj ⟨Opposite.op U⟩) :=
        Sd U
      letI : SymmetricCategory ((abelianQuotientStack J e.left e.right e.hom).obj ⟨Opposite.op U⟩) :=
        Se U
      letI : ((F.trans φ.left φ.right φ.w.symm).app ⟨Opposite.op U⟩).toFunctor.Braided :=
        F.fiber φ.left φ.right φ.w.symm U
      letI : ((F.trans ψ.left ψ.right ψ.w.symm).app ⟨Opposite.op U⟩).toFunctor.Braided :=
        F.fiber ψ.left ψ.right ψ.w.symm U
      NatTrans.IsMonoidal (Γ.app ⟨Opposite.op U⟩).toNatTrans)
    (hSd : ∀ U, Sd U = quotientPicardSymmetric J d ⟨Opposite.op U⟩)
    (hSe : ∀ U, Se U = quotientPicardSymmetric J e ⟨Opposite.op U⟩) :
    p.IsIsomorphic q := by
  obtain rfl : Sd = fun U => quotientPicardSymmetric J d ⟨Opposite.op U⟩ := funext hSd
  obtain rfl : Se = fun U => quotientPicardSymmetric J e ⟨Opposite.op U⟩ := funext hSe
  cases p with
  | mk t₁ br₁ nat₁ =>
    cases q with
    | mk t₂ br₂ nat₂ =>
      cases hTp; cases hTq
      have hB₁ : (fun X : LocallyDiscrete Cᵒᵖ => F.fiber φ.left φ.right φ.w.symm X.as.unop) = br₁ :=
        funext fun X => (eq_of_heq (hBp X)).symm
      have hB₂ : (fun X : LocallyDiscrete Cᵒᵖ => F.fiber ψ.left ψ.right ψ.w.symm X.as.unop) = br₂ :=
        funext fun X => (eq_of_heq (hBq X)).symm
      cases hB₁; cases hB₂
      exact ⟨Γ, fun X => hIso X.as.unop, fun X => hMon X.as.unop⟩

/-- The pushforwards along two squares related by a chain homotopy are isomorphic by an
invertible monoidal modification. -/
theorem quotientPicardPushforward_isIsomorphic_of_homotopy
    (push : ∀ {d e : Arrow (Sheaf J AddCommGrpCat.{w})}, (d ⟶ e) →
      (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
        (quotientPicardRestriction J d) (quotientPicardRestriction J e))
    (hpush : ∀ {d e} (f : d ⟶ e), IsAdditiveQuotientPushforward J f (push f))
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} {φ ψ : d ⟶ e} (k : d.right ⟶ e.left)
    (hk₀ : d.hom ≫ k = ψ.left - φ.left) (hk₁ : k ≫ e.hom = ψ.right - φ.right) :
    (push φ).IsIsomorphic (push ψ) := by
  unfold IsAdditiveQuotientPushforward at hpush
  generalize hX : @Classical.choose (∀ {A B A' B' : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B)
    (d' : A' ⟶ B'), _) _ _ = F at hpush
  have hF := spec_of_choose_eq hX
  clear hX
  obtain ⟨Γ, hIso, hMon, -⟩ := hF.2.2.2.2.1 φ.left ψ.left φ.right ψ.right
    φ.w.symm ψ.w.symm k hk₀ hk₁
  exact quotientPicardPushforward_homotopy_of_spec J φ ψ (hpush φ).1 (hpush φ).2
    (hpush ψ).1 (hpush ψ).2 hIso hMon (fun _ => rfl) (fun _ => rfl)

end HodgeAtoms.Stack
