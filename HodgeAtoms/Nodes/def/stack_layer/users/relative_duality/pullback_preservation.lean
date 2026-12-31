module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.underlying_presheaf_overlap_pullback

/-!
# The section-pair functor preserves pullbacks

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`sectionPairFunctor_preservesPullbacks` (stated there over `Spec ℂ` at universe 0; nothing in it
uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For Deligne--Mumford stacks `X`, `X'` and a morphism of stacks `g : X' ⟶ X`, the section-pair
functor `u_g : X_et ⥤ Sh(X'_et)` preserves pullbacks (limits of every cospan in `X_et`). -/
@[blueprint "def.stack_layer.users.relative_duality.pullback_preservation"]
theorem sectionPairFunctor_preservesPullbacks {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    PreservesLimitsOfShape WalkingCospan (sectionPairFunctor g hX hX') := by
  let _ : ∀ (C : Type u) [Category.{u} C], Category.{u} (ULift.{u + 1} C) :=
    fun C _ => CategoryTheory.uliftCategory C
  refine ⟨fun {K} => ?_⟩
  let U₁ := K.obj .left
  let U₂ := K.obj .right
  let V := K.obj .one
  let a : U₁ ⟶ V := K.map WalkingCospan.Hom.inl
  let b : U₂ ⟶ V := K.map WalkingCospan.Hom.inr
  have : PreservesLimit (cospan a b) (sectionPairFunctor g hX hX') := by
    obtain ⟨P, p₁, p₂, h, hlim, hpb⟩ :=
      underlyingPresheafOverlapPullback X.toSchPseudofunctor U₁ U₂ V a b
    refine preservesLimit_of_preserves_limit_cone hlim ?_
    refine isLimitOfReflects
      (sheafToPresheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1))) ?_
    refine evaluationJointlyReflectsLimits _ (fun W => ?_)
    let _ := Pseudofunctor.StrongTrans.homCategory
      (F := (ofAlgSpace W.unop.V).toSchPseudofunctor) (G := X.toSchPseudofunctor)
    have vcompNat :
        ∀ {F G H : Pseudofunctor (LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ) Cat.{u, u + 1}}
          (η : F.StrongTrans G) (θ : G.StrongTrans H)
          {a₀ b₀ : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ}
          (f : a₀ ⟶ b₀) (x : F.obj a₀),
        ((Pseudofunctor.StrongTrans.vcomp η θ).naturality f).hom.toNatTrans.app x =
          (θ.app b₀).toFunctor.map ((η.naturality f).hom.toNatTrans.app x) ≫
            (θ.naturality f).hom.toNatTrans.app ((η.app a₀).toFunctor.obj x) := by
      intro F G H η θ a₀ b₀ f x
      simp only [Pseudofunctor.StrongTrans.vcomp,
        Pseudofunctor.StrongTrans.mkOfOplax_naturality,
        Oplax.StrongTrans.vcomp_naturality_hom]
      erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
        Cat.Hom₂.comp_app,
        Cat.associator_inv_app, Cat.associator_hom_app, Cat.associator_inv_app,
        Cat.whiskerLeft_app, Cat.whiskerRight_app, Category.id_comp, Category.comp_id,
        eqToHom_refl, Category.id_comp]
      rfl
    have precompSquare :
        ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (M : C ⥤ D)
        {q p r t m n : D} {c c' c'' : C} (Ab : q ≅ p) (E' : p ⟶ r) (G₁ : r ⟶ t)
        (G₂ : t ⟶ M.obj c'') (N₁ : q ⟶ m) (N₂ : m ⟶ M.obj c) (H' : c' ⟶ c'')
        (Aa : c ≅ c')
        (N₁' : p ⟶ n) (N₂' : n ⟶ M.obj c')
        (hη' : E' ≫ G₁ ≫ G₂ = (N₁' ≫ N₂') ≫ M.map H')
        (hα : N₁ ≫ N₂ ≫ M.map Aa.hom = Ab.hom ≫ N₁' ≫ N₂'),
        (Ab.hom ≫ E') ≫ G₁ ≫ G₂ =
          (N₁ ≫ N₂) ≫ M.map (Aa.hom ≫ H') := by
      intro C D _ _ M q p r t m n c c' c'' Ab E' G₁ G₂ N₁ N₂ H' Aa N₁' N₂' hη' hα
      calc (Ab.hom ≫ E') ≫ G₁ ≫ G₂
          = Ab.hom ≫ E' ≫ G₁ ≫ G₂ := Category.assoc _ _ _
        _ = Ab.hom ≫ (N₁' ≫ N₂') ≫ M.map H' := by rw [hη']
        _ = (Ab.hom ≫ N₁' ≫ N₂') ≫ M.map H' := (Category.assoc _ _ _).symm
        _ = (N₁ ≫ N₂ ≫ M.map Aa.hom) ≫ M.map H' := by rw [← hα]
        _ = (N₁ ≫ N₂) ≫ M.map Aa.hom ≫ M.map H' := by simp only [Category.assoc]
        _ = (N₁ ≫ N₂) ≫ M.map (Aa.hom ≫ H') := by rw [M.map_comp]
    have liftIso :
        ∀ {V₁ V₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
          (q : V₁ ⟶ V₂) (ψ : W.unop.V ⟶ V₁.V)
          (η' : @Iso (Pseudofunctor.StrongTrans (ofAlgSpace W.unop.V).toSchPseudofunctor X.toSchPseudofunctor)
            (Pseudofunctor.StrongTrans.homCategory
              (F := (ofAlgSpace W.unop.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom (ψ ≫ q.φ).hom) V₂.v)
            (Pseudofunctor.StrongTrans.vcomp W.unop.v g)),
          { η : @Iso (Pseudofunctor.StrongTrans (ofAlgSpace W.unop.V).toSchPseudofunctor X.toSchPseudofunctor)
              (Pseudofunctor.StrongTrans.homCategory
                (F := (ofAlgSpace W.unop.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
              (Pseudofunctor.StrongTrans.vcomp
                (HodgeAtoms.Stack.ofPresheafHom ψ.hom) V₁.v)
              (Pseudofunctor.StrongTrans.vcomp W.unop.v g) //
            ∀ (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
              (x : (ofAlgSpace W.unop.V).toSchPseudofunctor.obj T),
              (η.hom.as.app T).toNatTrans.app x =
                (q.α T.as (ψ.hom.app T.as x.down.as)).hom ≫
                  (η'.hom.as.app T).toNatTrans.app x } := by
      intro V₁ V₂ q ψ η'
      refine ⟨Pseudofunctor.StrongTrans.isoMk
        (fun T => Cat.Hom.isoMk (NatIso.ofComponents
          (fun x : (ofAlgSpace W.unop.V).toSchPseudofunctor.obj T =>
            q.α T.as (ψ.hom.app T.as x.down.as) ≪≫ (Cat.Hom.toNatIso
              { hom := η'.hom.as.app ⟨T.as⟩
                inv := η'.inv.as.app ⟨T.as⟩
                hom_inv_id := congrArg (fun m => m.as.app ⟨T.as⟩) η'.hom_inv_id
                inv_hom_id := congrArg (fun m => m.as.app ⟨T.as⟩) η'.inv_hom_id }).app x)
          (by
            rintro ⟨⟨x₁⟩⟩ ⟨⟨x₂⟩⟩ ⟨k⟩
            dsimp at k
            subst k
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
            exact (Category.id_comp _).trans (Category.comp_id _).symm)))
        (by
          intro a₀ b₀ u
          ext x
          have hEta' : (η'.hom.as.app b₀).toNatTrans.app
                (((ofAlgSpace W.unop.V).toSchPseudofunctor.map u).toFunctor.obj x) ≫
              ((Pseudofunctor.StrongTrans.vcomp W.unop.v g).naturality u).hom.toNatTrans.app x =
              ((Pseudofunctor.StrongTrans.vcomp
                  (HodgeAtoms.Stack.ofPresheafHom (ψ ≫ q.φ).hom)
                  V₂.v).naturality u).hom.toNatTrans.app x ≫
                (X.toSchPseudofunctor.map u).toFunctor.map
                  ((η'.hom.as.app a₀).toNatTrans.app x) :=
            congrArg (fun m => m.toNatTrans.app x) (η'.hom.as.naturality u)
          have hα := q.α_naturality u.as (ψ.hom.app a₀.as x.down.as)
          change ((q.α b₀.as (ψ.hom.app b₀.as
                  (((ofAlgSpace W.unop.V).toSchPseudofunctor.map u).toFunctor.obj
                    x).down.as)).hom ≫
                (η'.hom.as.app b₀).toNatTrans.app
                  (((ofAlgSpace W.unop.V).toSchPseudofunctor.map u).toFunctor.obj x)) ≫
              ((Pseudofunctor.StrongTrans.vcomp W.unop.v g).naturality u).hom.toNatTrans.app x =
              ((Pseudofunctor.StrongTrans.vcomp
                  (HodgeAtoms.Stack.ofPresheafHom ψ.hom)
                  V₁.v).naturality u).hom.toNatTrans.app x ≫
                (X.toSchPseudofunctor.map u).toFunctor.map
                  ((q.α a₀.as (ψ.hom.app a₀.as x.down.as)).hom ≫
                    (η'.hom.as.app a₀).toNatTrans.app x)
          rw [vcompNat] at hEta'
          erw [vcompNat _ _ u x] at hEta'
          rw [vcompNat]
          erw [vcompNat _ _ u x]
          have hT : ∀ (y y' : (ofAlgSpace V₁.V).toSchPseudofunctor.obj b₀) (k : y ⟶ y'),
              (V₁.v.app b₀).toFunctor.map k ≫ (q.α b₀.as y'.down.as).hom =
                (q.α b₀.as y.down.as).hom ≫
                  (V₂.v.app b₀).toFunctor.map
                    (((HodgeAtoms.Stack.ofPresheafHom
                      q.φ.hom).app b₀).toFunctor.map k) := by
            rintro ⟨⟨y⟩⟩ ⟨⟨y'⟩⟩ ⟨k⟩
            change y = y' at k
            subst k
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
            exact (Category.id_comp _).trans (Category.comp_id _).symm
          have key3 :
              (V₁.v.app b₀).toFunctor.map
                  (((HodgeAtoms.Stack.ofPresheafHom
                    ψ.hom).naturality u).hom.toNatTrans.app x) ≫
                (V₁.v.naturality u).hom.toNatTrans.app
                    (((HodgeAtoms.Stack.ofPresheafHom
                      ψ.hom).app a₀).toFunctor.obj x) ≫
                  (X.toSchPseudofunctor.map u).toFunctor.map
                    (q.α a₀.as (ψ.hom.app a₀.as x.down.as)).hom =
              (q.α b₀.as (ψ.hom.app b₀.as (W.unop.V.obj.map u.as x.down.as))).hom ≫
                (V₂.v.app b₀).toFunctor.map
                    (((HodgeAtoms.Stack.ofPresheafHom
                      (ψ ≫ q.φ).hom).naturality u).hom.toNatTrans.app x) ≫
                  (V₂.v.naturality u).hom.toNatTrans.app
                    (((HodgeAtoms.Stack.ofPresheafHom
                      (ψ ≫ q.φ).hom).app a₀).toFunctor.obj x) := by
            erw [hα]
            have h1 := hT ⟨⟨ψ.hom.app b₀.as (W.unop.V.obj.map u.as x.down.as)⟩⟩
              ⟨⟨V₁.V.obj.map u.as (ψ.hom.app a₀.as x.down.as)⟩⟩
              (((HodgeAtoms.Stack.ofPresheafHom
                ψ.hom).naturality u).hom.toNatTrans.app x)
            dsimp only at h1
            refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
            refine (Functor.map_comp_assoc (V₂.v.app b₀).toFunctor _ _ _).symm.trans ?_
            congr 2
            exact Discrete.hom_eq
          exact precompSquare (X.toSchPseudofunctor.map u).toFunctor (q.α b₀.as _) _ _ _ _ _ _
            (q.α a₀.as _) _ _ hEta' key3),
        fun T x => rfl⟩
    have iso_cancel :
        ∀ {C : Type (u + 1)} [Category.{u} C] {A : Type u} (obj : A → C)
          {z₁ z₂ : A} (_ : z₁ = z₂) {p u₁ u₂ w : C}
          (e₁ : p ≅ u₁) (e₂ : p ≅ u₂) (f₁ : u₁ ≅ obj z₁) (f₂ : u₂ ≅ obj z₂)
          (η₁ : u₁ ⟶ w) (η₂ : u₂ ⟶ w),
          (e₁.hom ≫ f₁.hom) ≍ (e₂.hom ≫ f₂.hom) →
          (f₁.inv ≫ η₁) ≍ (f₂.inv ≫ η₂) →
          e₂.inv ≫ e₁.hom ≫ η₁ = η₂ := by
      rintro C _ A obj z₁ _ rfl p u₁ u₂ w e₁ e₂ f₁ f₂ η₁ η₂ h1 h2
      replace h1 := eq_of_heq h1
      replace h2 := eq_of_heq h2
      calc e₂.inv ≫ e₁.hom ≫ η₁
          = e₂.inv ≫ e₁.hom ≫ (f₁.hom ≫ f₁.inv) ≫ η₁ := by simp
        _ = e₂.inv ≫ (e₁.hom ≫ f₁.hom) ≫ (f₁.inv ≫ η₁) := by simp [Category.assoc]
        _ = e₂.inv ≫ (e₂.hom ≫ f₂.hom) ≫ (f₂.inv ≫ η₂) := by rw [h1, h2]
        _ = η₂ := by simp
    have comp_α_hom :
        ∀ {U₀ V₀ W₀ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
          (f : U₀ ⟶ V₀) (k : V₀ ⟶ W₀) (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (y : U₀.V.obj.obj T),
          ((f ≫ k).α T y).hom = (f.α T y).hom ≫ (k.α T (f.φ.hom.app T y)).hom := by
      intro U₀ V₀ W₀ f k T y
      change (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp (f ≫ k).iso ⟨T⟩)).hom.app (ULift.up (Discrete.mk y)) = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    have hlift : ∀ (s₁ : (sectionPairPresheaf g U₁ hX hX').obj W)
        (s₂ : (sectionPairPresheaf g U₂ hX hX').obj W),
        (sectionPairPostcomposition g a hX hX').hom.app W s₁ =
          (sectionPairPostcomposition g b hX hX').hom.app W s₂ →
        ∃! s : (sectionPairPresheaf g P hX hX').obj W,
          (sectionPairPostcomposition g p₁ hX hX').hom.app W s = s₁ ∧
          (sectionPairPostcomposition g p₂ hX hX').hom.app W s = s₂ := by
      rintro ⟨ψ₁, η₁⟩ ⟨ψ₂, η₂⟩ hcompat
      have hφ : ψ₁ ≫ a.φ = ψ₂ ≫ b.φ := congrArg Sigma.fst hcompat
      have hφ_hom : ψ₁.hom ≫ a.φ.hom = ψ₂.hom ≫ b.φ.hom :=
        congrArg (fun f => f.hom) hφ
      have hex_ψ : ∃ ψ : W.unop.V ⟶ P.V, ψ ≫ p₁.φ = ψ₁ ∧ ψ ≫ p₂.φ = ψ₂ :=
        ⟨ObjectProperty.homMk (hpb.lift ψ₁.hom ψ₂.hom hφ_hom),
          congrArg ObjectProperty.homMk (hpb.lift_fst ψ₁.hom ψ₂.hom hφ_hom),
          congrArg ObjectProperty.homMk (hpb.lift_snd ψ₁.hom ψ₂.hom hφ_hom)⟩
      rcases hex_ψ with ⟨ψ, hψ₁, hψ₂⟩
      clear hφ hφ_hom
      subst hψ₁
      subst hψ₂
      obtain ⟨η, hη_app⟩ := liftIso p₁ ψ η₁
      refine ⟨⟨ψ, η⟩, ⟨?_, ?_⟩, ?_⟩
      · refine Sigma.ext rfl (heq_of_eq ?_)
        apply Iso.ext
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro T
        apply Cat.Hom₂.ext
        ext x
        change (p₁.α T.as (ψ.hom.app T.as x.down.as)).inv ≫ (η.hom.as.app T).toNatTrans.app x = _
        rw [hη_app T x]
        exact Iso.inv_hom_id_assoc (p₁.α T.as (ψ.hom.app T.as x.down.as))
          ((η₁.hom.as.app T).toNatTrans.app x)
      · refine Sigma.ext rfl (heq_of_eq ?_)
        apply Iso.ext
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro T
        apply Cat.Hom₂.ext
        ext x
        change (p₂.α T.as (ψ.hom.app T.as x.down.as)).inv ≫ (η.hom.as.app T).toNatTrans.app x = _
        rw [hη_app T x]
        have hz : a.φ.hom.app T.as (p₁.φ.hom.app T.as (ψ.hom.app T.as x.down.as)) =
            b.φ.hom.app T.as (p₂.φ.hom.app T.as (ψ.hom.app T.as x.down.as)) := by
          have hφ_ab : p₁.φ ≫ a.φ = p₂.φ ≫ b.φ := congrArg EtaleSiteHom.φ h
          exact congrFun (congrArg (fun f => f.hom.app T.as) hφ_ab) (ψ.hom.app T.as x.down.as)
        have h1 : (p₁.α T.as (ψ.hom.app T.as x.down.as)).hom ≫
              (a.α T.as (p₁.φ.hom.app T.as (ψ.hom.app T.as x.down.as))).hom ≍
            (p₂.α T.as (ψ.hom.app T.as x.down.as)).hom ≫
              (b.α T.as (p₂.φ.hom.app T.as (ψ.hom.app T.as x.down.as))).hom := by
          rw [← comp_α_hom p₁ a T.as (ψ.hom.app T.as x.down.as),
              ← comp_α_hom p₂ b T.as (ψ.hom.app T.as x.down.as)]
          exact congr_arg_heq (fun (f : P ⟶ V) => (f.α T.as (ψ.hom.app T.as x.down.as)).hom) h
        have h2 : (a.α T.as (p₁.φ.hom.app T.as (ψ.hom.app T.as x.down.as))).inv ≫
              (η₁.hom.as.app T).toNatTrans.app x ≍
            (b.α T.as (p₂.φ.hom.app T.as (ψ.hom.app T.as x.down.as))).inv ≫
              (η₂.hom.as.app T).toNatTrans.app x :=
          congr_arg_heq (fun (s : (sectionPairPresheaf g V hX hX').obj W) =>
            (s.2.hom.as.app T).toNatTrans.app x) hcompat
        exact iso_cancel (fun z => (V.v.app T).toFunctor.obj (ULift.up (Discrete.mk z)))
          hz (p₁.α T.as _) (p₂.α T.as _) (a.α T.as _) (b.α T.as _)
          ((η₁.hom.as.app T).toNatTrans.app x) ((η₂.hom.as.app T).toNatTrans.app x) h1 h2
      · rintro ⟨ψ', η'⟩ ⟨h1, h2⟩
        have hψ'_eq : ψ' = ψ :=
          congrArg ObjectProperty.homMk <|
            hpb.hom_ext
              (congrArg (fun f => f.hom) (congrArg Sigma.fst h1))
              (congrArg (fun f => f.hom) (congrArg Sigma.fst h2))
        subst hψ'_eq
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Iso.ext
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro T
        apply Cat.Hom₂.ext
        ext x
        rw [hη_app T x]
        have h1_app : (p₁.α T.as (ψ'.hom.app T.as x.down.as)).inv ≫
              (η'.hom.as.app T).toNatTrans.app x = (η₁.hom.as.app T).toNatTrans.app x :=
          eq_of_heq (congr_arg_heq (fun (s : (sectionPairPresheaf g U₁ hX hX').obj W) =>
            (s.2.hom.as.app T).toNatTrans.app x) h1)
        rw [← h1_app]
        exact (Iso.hom_inv_id_assoc (p₁.α T.as (ψ'.hom.app T.as x.down.as))
          ((η'.hom.as.app T).toNatTrans.app x)).symm
    have hcompat :
        ∀ (c : Cone (((cospan a b ⋙ sectionPairFunctor g hX hX') ⋙
            sheafToPresheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1))) ⋙
            (evaluation (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ (Type (u + 1))).obj W))
          (x : c.pt),
          (sectionPairPostcomposition g a hX hX').hom.app W (c.π.app .left x) =
            (sectionPairPostcomposition g b hX hX').hom.app W (c.π.app .right x) := by
      intro c x
      have h1 := congrArg (fun f => f x) (c.w WalkingCospan.Hom.inl)
      have h2 := congrArg (fun f => f x) (c.w WalkingCospan.Hom.inr)
      exact h1.trans h2.symm
    refine IsLimit.mk
      (fun c => TypeCat.ofHom fun x =>
        (hlift (c.π.app .left x) (c.π.app .right x) (hcompat c x)).choose)
      (fun c j => ?_) (fun c m hm => ?_)
    · ext x
      have hspec := (hlift (c.π.app .left x) (c.π.app .right x) (hcompat c x)).choose_spec.1
      cases j with
      | none =>
        change (sectionPairPostcomposition g (p₁ ≫ a) hX hX').hom.app W
            ((hlift (c.π.app .left x) (c.π.app .right x) (hcompat c x)).choose) = c.π.app .one x
        rw [(sectionPairPostcomposition_laws g hX hX').2 p₁ a]
        change (sectionPairPostcomposition g a hX hX').hom.app W
            ((sectionPairPostcomposition g p₁ hX hX').hom.app W
              ((hlift (c.π.app .left x) (c.π.app .right x) (hcompat c x)).choose)) = c.π.app .one x
        rw [hspec.1]
        exact congrArg (fun f => f x) (c.w WalkingCospan.Hom.inl)
      | some j =>
        cases j with
        | left => exact hspec.1
        | right => exact hspec.2
    · ext x
      refine (hlift (c.π.app .left x) (c.π.app .right x) (hcompat c x)).choose_spec.2 (m x) ⟨?_, ?_⟩
      · exact congrArg (fun f => f x) (hm .left)
      · exact congrArg (fun f => f x) (hm .right)
  exact preservesLimit_of_iso_diagram (sectionPairFunctor g hX hX') (diagramIsoCospan K).symm

end HodgeAtoms.Stack
