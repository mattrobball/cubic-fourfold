module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

/-!
# The section-pair functor preserves binary products

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`sectionPairFunctor_preservesBinaryProducts` (stated there over `Spec ℂ` at universe 0; nothing
in it uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For Deligne--Mumford stacks `X`, `X'` and a morphism of stacks `g : X' ⟶ X`, the section-pair
functor `u_g : X_et ⥤ Sh(X'_et)` preserves binary products. -/
@[blueprint "def.stack_layer.users.relative_duality.binary_product_preservation"]
theorem sectionPairFunctor_preservesBinaryProducts {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    PreservesLimitsOfShape (Discrete WalkingPair) (sectionPairFunctor g hX hX') := by
  let _ : ∀ (C : Type u) [Category.{u} C], Category.{u} (ULift.{u + 1} C) :=
    fun C _ => CategoryTheory.uliftCategory C
  refine ⟨fun {K} => ?_⟩
  let V₁ := K.obj ⟨WalkingPair.left⟩
  let V₂ := K.obj ⟨WalkingPair.right⟩
  have hpair : PreservesLimit (pair V₁ V₂) (sectionPairFunctor g hX hX') := by
    have hW := chartFibrePresheaf_isAlgebraicSpace X hX V₁ V₂
    have hv := compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale V₁ V₂ hW)) V₁.isEtale
    let P := chartFibreObject hW hv
    let p₁ : P ⟶ V₁ := chartFibreProj₁ hW hv
    let p₂ : P ⟶ V₂ := chartFibreProj₂ hW hv
    have hlim : IsLimit (BinaryFan.mk p₁ p₂) := chartFibreIsLimit hW hv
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
        ∀ {U₁ U₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
          (q : U₁ ⟶ U₂) (ψ : W.unop.V ⟶ U₁.V)
          (η' : @Iso (Pseudofunctor.StrongTrans (ofAlgSpace W.unop.V).toSchPseudofunctor X.toSchPseudofunctor)
            (Pseudofunctor.StrongTrans.homCategory
              (F := (ofAlgSpace W.unop.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom (ψ ≫ q.φ).hom) U₂.v)
            (Pseudofunctor.StrongTrans.vcomp W.unop.v g)),
          { η : @Iso (Pseudofunctor.StrongTrans (ofAlgSpace W.unop.V).toSchPseudofunctor X.toSchPseudofunctor)
              (Pseudofunctor.StrongTrans.homCategory
                (F := (ofAlgSpace W.unop.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
              (Pseudofunctor.StrongTrans.vcomp
                (HodgeAtoms.Stack.ofPresheafHom ψ.hom) U₁.v)
              (Pseudofunctor.StrongTrans.vcomp W.unop.v g) //
            ∀ (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
              (x : (ofAlgSpace W.unop.V).toSchPseudofunctor.obj T),
              (η.hom.as.app T).toNatTrans.app x =
                (q.α T.as (ψ.hom.app T.as x.down.as)).hom ≫
                  (η'.hom.as.app T).toNatTrans.app x } := by
      intro U₁ U₂ q ψ η'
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
                  U₂.v).naturality u).hom.toNatTrans.app x ≫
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
                  U₁.v).naturality u).hom.toNatTrans.app x ≫
                (X.toSchPseudofunctor.map u).toFunctor.map
                  ((q.α a₀.as (ψ.hom.app a₀.as x.down.as)).hom ≫
                    (η'.hom.as.app a₀).toNatTrans.app x)
          rw [vcompNat] at hEta'
          erw [vcompNat _ _ u x] at hEta'
          rw [vcompNat]
          erw [vcompNat _ _ u x]
          have hT : ∀ (y y' : (ofAlgSpace U₁.V).toSchPseudofunctor.obj b₀) (k : y ⟶ y'),
              (U₁.v.app b₀).toFunctor.map k ≫ (q.α b₀.as y'.down.as).hom =
                (q.α b₀.as y.down.as).hom ≫
                  (U₂.v.app b₀).toFunctor.map
                    (((HodgeAtoms.Stack.ofPresheafHom
                      q.φ.hom).app b₀).toFunctor.map k) := by
            rintro ⟨⟨y⟩⟩ ⟨⟨y'⟩⟩ ⟨k⟩
            change y = y' at k
            subst k
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
            exact (Category.id_comp _).trans (Category.comp_id _).symm
          have key3 :
              (U₁.v.app b₀).toFunctor.map
                  (((HodgeAtoms.Stack.ofPresheafHom
                    ψ.hom).naturality u).hom.toNatTrans.app x) ≫
                (U₁.v.naturality u).hom.toNatTrans.app
                    (((HodgeAtoms.Stack.ofPresheafHom
                      ψ.hom).app a₀).toFunctor.obj x) ≫
                  (X.toSchPseudofunctor.map u).toFunctor.map
                    (q.α a₀.as (ψ.hom.app a₀.as x.down.as)).hom =
              (q.α b₀.as (ψ.hom.app b₀.as (W.unop.V.obj.map u.as x.down.as))).hom ≫
                (U₂.v.app b₀).toFunctor.map
                    (((HodgeAtoms.Stack.ofPresheafHom
                      (ψ ≫ q.φ).hom).naturality u).hom.toNatTrans.app x) ≫
                  (U₂.v.naturality u).hom.toNatTrans.app
                    (((HodgeAtoms.Stack.ofPresheafHom
                      (ψ ≫ q.φ).hom).app a₀).toFunctor.obj x) := by
            erw [hα]
            have h1 := hT ⟨⟨ψ.hom.app b₀.as (W.unop.V.obj.map u.as x.down.as)⟩⟩
              ⟨⟨U₁.V.obj.map u.as (ψ.hom.app a₀.as x.down.as)⟩⟩
              (((HodgeAtoms.Stack.ofPresheafHom
                ψ.hom).naturality u).hom.toNatTrans.app x)
            dsimp only at h1
            refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)))
            refine (Functor.map_comp_assoc (U₂.v.app b₀).toFunctor _ _ _).symm.trans ?_
            congr 2
            exact Discrete.hom_eq
          exact precompSquare (X.toSchPseudofunctor.map u).toFunctor (q.α b₀.as _) _ _ _ _ _ _
            (q.α a₀.as _) _ _ hEta' key3),
        fun T x => rfl⟩
    let isoApp :
        ∀ {U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
          {ψ : W.unop.V ⟶ U.V}
          (η : @Iso (Pseudofunctor.StrongTrans (ofAlgSpace W.unop.V).toSchPseudofunctor X.toSchPseudofunctor)
            (Pseudofunctor.StrongTrans.homCategory
              (F := (ofAlgSpace W.unop.V).toSchPseudofunctor) (G := X.toSchPseudofunctor))
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom ψ.hom) U.v)
            (Pseudofunctor.StrongTrans.vcomp W.unop.v g))
          (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : W.unop.V.obj.obj T),
          (U.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (ψ.hom.app T x))) ≅
            ((Pseudofunctor.StrongTrans.vcomp W.unop.v g).app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk x)) :=
      fun η T x =>
        { hom := (η.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))
          inv := (η.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))
          hom_inv_id := congrArg (fun m => (m.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
            η.hom_inv_id
          inv_hom_id := congrArg (fun m => (m.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
            η.inv_hom_id }
    have hlift : ∀ (s₁ : (sectionPairPresheaf g V₁ hX hX').obj W)
        (s₂ : (sectionPairPresheaf g V₂ hX hX').obj W),
        ∃! s : (sectionPairPresheaf g P hX hX').obj W,
          (sectionPairPostcomposition g p₁ hX hX').hom.app W s = s₁ ∧
          (sectionPairPostcomposition g p₂ hX hX').hom.app W s = s₂ := by
      rintro ⟨ψ₁, η₁⟩ ⟨ψ₂, η₂⟩
      let ψHom : W.unop.V.obj ⟶ chartFibrePresheaf V₁ V₂ :=
        { app := fun T => TypeCat.ofHom fun x =>
            (⟨Discrete.mk (ψ₁.hom.app T x),
              Discrete.mk (ψ₂.hom.app T x),
              isoApp η₁ T x ≪≫ (isoApp η₂ T x).symm⟩ :
              CategoricalPullback
                (CategoryTheory.ULift.upFunctor ⋙ (V₁.v.app ⟨T⟩).toFunctor)
                (CategoryTheory.ULift.upFunctor ⋙ (V₂.v.app ⟨T⟩).toFunctor))
          naturality := fun T T' w => by
            ext x
            have aux : ∀ {C : Type (u + 1)} [Category.{u} C] {A' XA B₁ C₁ XB₁ B₂ C₂ XB₂ : C}
                (e₁ : B₁ ≅ A') (e₂ : B₂ ≅ A') (N : A' ⟶ XA) (α₁ : XB₁ ≅ XA) (α₂ : XB₂ ≅ XA)
                (M₁ : B₁ ⟶ C₁) (n₁ : C₁ ⟶ XB₁) (M₂ : B₂ ⟶ C₂) (n₂ : C₂ ≅ XB₂)
                (_ : e₁.hom ≫ N = (M₁ ≫ n₁) ≫ α₁.hom)
                (_ : e₂.hom ≫ N = (M₂ ≫ n₂.hom) ≫ α₂.hom),
                M₁ ≫ n₁ ≫ α₁.hom ≫ α₂.inv ≫ n₂.inv = (e₁.hom ≫ e₂.inv) ≫ M₂ := by
              intro C _ A' XA B₁ C₁ XB₁ B₂ C₂ XB₂ e₁ e₂ N α₁ α₂ M₁ n₁ M₂ n₂ h₁ h₂
              have h₁' : M₁ ≫ n₁ ≫ α₁.hom = e₁.hom ≫ N := by simpa [Category.assoc] using h₁.symm
              have h₂' : N ≫ α₂.inv ≫ n₂.inv = e₂.inv ≫ M₂ := by
                have := congrArg (fun f => e₂.inv ≫ f ≫ α₂.inv ≫ n₂.inv) h₂
                simpa [Category.assoc] using this
              calc M₁ ≫ n₁ ≫ α₁.hom ≫ α₂.inv ≫ n₂.inv
                  = (M₁ ≫ n₁ ≫ α₁.hom) ≫ α₂.inv ≫ n₂.inv := by simp only [Category.assoc]
                _ = (e₁.hom ≫ N) ≫ α₂.inv ≫ n₂.inv := by rw [h₁']
                _ = e₁.hom ≫ (N ≫ α₂.inv ≫ n₂.inv) := by simp only [Category.assoc]
                _ = e₁.hom ≫ e₂.inv ≫ M₂ := by rw [h₂']
                _ = (e₁.hom ≫ e₂.inv) ≫ M₂ := by simp only [Category.assoc]
            let c : CategoricalPullback
                (CategoryTheory.ULift.upFunctor ⋙ (V₁.v.app ⟨T⟩).toFunctor)
                (CategoryTheory.ULift.upFunctor ⋙ (V₂.v.app ⟨T⟩).toFunctor) :=
              ⟨Discrete.mk (ψ₁.hom.app T x),
                Discrete.mk (ψ₂.hom.app T x),
                isoApp η₁ T x ≪≫ (isoApp η₂ T x).symm⟩
            have hiso := twoFibreProduct_map_obj_iso_hom.{u, u + 1} V₁.v V₂.v w
              (⟨ULift.up c.fst, ULift.up c.snd, c.iso⟩ :
                CategoricalPullback (V₁.v.app ⟨T⟩).toFunctor (V₂.v.app ⟨T⟩).toFunctor)
            have hNat₁ : (isoApp η₁ T' (W.unop.V.obj.map w x)).hom ≫
                ((Pseudofunctor.StrongTrans.vcomp W.unop.v g).naturality w.toLoc).hom.toNatTrans.app
                  (ULift.up (Discrete.mk x)) =
                ((V₁.v.app ⟨T'⟩).toFunctor.map
                  (⟨by exact NatTrans.naturality_apply ψ₁.hom w x⟩ :
                    (ULift.up (Discrete.mk (ψ₁.hom.app T' (W.unop.V.obj.map w x)))) ⟶
                      (ULift.up (Discrete.mk (V₁.V.obj.map w (ψ₁.hom.app T x))))) ≫
                  (V₁.v.naturality w.toLoc).hom.toNatTrans.app
                    (ULift.up (Discrete.mk (ψ₁.hom.app T x)))) ≫
                  ((X.toSchPseudofunctor.map w.toLoc).toFunctor.mapIso (isoApp η₁ T x)).hom := by
              have h : (isoApp η₁ T' (W.unop.V.obj.map w x)).hom ≫
                  ((Pseudofunctor.StrongTrans.vcomp W.unop.v g).naturality w.toLoc).hom.toNatTrans.app
                    (ULift.up (Discrete.mk x)) =
                  ((Pseudofunctor.StrongTrans.vcomp
                      (HodgeAtoms.Stack.ofPresheafHom ψ₁.hom) V₁.v).naturality
                        w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
                    ((X.toSchPseudofunctor.map w.toLoc).toFunctor.mapIso (isoApp η₁ T x)).hom :=
                congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
                  (η₁.hom.as.naturality w.toLoc)
              erw [mapNatTrans_comp_naturality_app (A := W.unop.V) (V := V₁.V) ψ₁.hom V₁.v w x] at h
              exact h
            have hNat₂ : (isoApp η₂ T' (W.unop.V.obj.map w x)).hom ≫
                ((Pseudofunctor.StrongTrans.vcomp W.unop.v g).naturality w.toLoc).hom.toNatTrans.app
                  (ULift.up (Discrete.mk x)) =
                ((V₂.v.app ⟨T'⟩).toFunctor.map
                  (⟨by exact NatTrans.naturality_apply ψ₂.hom w x⟩ :
                    (ULift.up (Discrete.mk (ψ₂.hom.app T' (W.unop.V.obj.map w x)))) ⟶
                      (ULift.up (Discrete.mk (V₂.V.obj.map w (ψ₂.hom.app T x))))) ≫
                  ((Cat.Hom.toNatIso (V₂.v.naturality w.toLoc)).app
                    (ULift.up (Discrete.mk (ψ₂.hom.app T x)))).hom) ≫
                  ((X.toSchPseudofunctor.map w.toLoc).toFunctor.mapIso (isoApp η₂ T x)).hom := by
              have h : (isoApp η₂ T' (W.unop.V.obj.map w x)).hom ≫
                  ((Pseudofunctor.StrongTrans.vcomp W.unop.v g).naturality w.toLoc).hom.toNatTrans.app
                    (ULift.up (Discrete.mk x)) =
                  ((Pseudofunctor.StrongTrans.vcomp
                      (HodgeAtoms.Stack.ofPresheafHom ψ₂.hom) V₂.v).naturality
                        w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
                    ((X.toSchPseudofunctor.map w.toLoc).toFunctor.mapIso (isoApp η₂ T x)).hom :=
                congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
                  (η₂.hom.as.naturality w.toLoc)
              erw [mapNatTrans_comp_naturality_app (A := W.unop.V) (V := V₂.V) ψ₂.hom V₂.v w x] at h
              exact h
            refine categoricalPullback_small_eq_of_hom
              (c := (⟨Discrete.mk (ψ₁.hom.app T' (W.unop.V.obj.map w x)),
                  Discrete.mk (ψ₂.hom.app T' (W.unop.V.obj.map w x)),
                  isoApp η₁ T' (W.unop.V.obj.map w x) ≪≫
                    (isoApp η₂ T' (W.unop.V.obj.map w x)).symm⟩ :
                  CategoricalPullback
                    (CategoryTheory.ULift.upFunctor ⋙ (V₁.v.app ⟨T'⟩).toFunctor)
                    (CategoryTheory.ULift.upFunctor ⋙ (V₂.v.app ⟨T'⟩).toFunctor)))
              (d := (fun q : CategoricalPullback (V₁.v.app ⟨T'⟩).toFunctor (V₂.v.app ⟨T'⟩).toFunctor =>
                  (⟨q.fst.down, q.snd.down, q.iso⟩ :
                    CategoricalPullback
                      (CategoryTheory.ULift.upFunctor ⋙ (V₁.v.app ⟨T'⟩).toFunctor)
                      (CategoryTheory.ULift.upFunctor ⋙ (V₂.v.app ⟨T'⟩).toFunctor)))
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} V₁.v V₂.v w).obj
                  (⟨ULift.up c.fst, ULift.up c.snd, c.iso⟩ :
                    CategoricalPullback (V₁.v.app ⟨T⟩).toFunctor (V₂.v.app ⟨T⟩).toFunctor)))
              ⟨⟨by exact NatTrans.naturality_apply ψ₁.hom w x⟩,
                ⟨by exact NatTrans.naturality_apply ψ₂.hom w x⟩, ?_⟩
            refine Eq.trans (congrArg (_ ≫ ·) hiso) ?_
            have key := aux (isoApp η₁ T' (W.unop.V.obj.map w x))
              (isoApp η₂ T' (W.unop.V.obj.map w x))
              (((Pseudofunctor.StrongTrans.vcomp W.unop.v g).naturality w.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk x)))
              ((X.toSchPseudofunctor.map w.toLoc).toFunctor.mapIso (isoApp η₁ T x))
              ((X.toSchPseudofunctor.map w.toLoc).toFunctor.mapIso (isoApp η₂ T x))
              _ _ _ ((Cat.Hom.toNatIso (V₂.v.naturality w.toLoc)).app _)
              hNat₁ hNat₂
            refine Eq.trans ?_ key
            simp only [c]
            erw [CategoryTheory.Functor.comp_map]
            simp only [CategoryTheory.ULift.upFunctor_map]
            erw [Iso.trans_hom, CategoryTheory.Functor.map_comp (X.toSchPseudofunctor.map w.toLoc).toFunctor,
              Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_inv]
            erw [CategoryTheory.Cat.Hom.toNatIso_inv]
            rw [Category.assoc]
            exact rfl }
      let ψ : W.unop.V ⟶ P.V := ObjectProperty.homMk ψHom
      have hψ₁ : ψ ≫ p₁.φ = ψ₁ := rfl
      have hψ₂ : ψ ≫ p₂.φ = ψ₂ := rfl
      obtain ⟨η, hη_app⟩ := liftIso p₁ ψ η₁
      refine ⟨⟨ψ, η⟩, ⟨?_, ?_⟩, ?_⟩
      · refine Sigma.ext hψ₁ (heq_of_eq ?_)
        apply Iso.ext
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro T
        apply Cat.Hom₂.ext
        ext x
        change (p₁.α T.as (ψ.hom.app T.as x.down.as)).inv ≫ (η.hom.as.app T).toNatTrans.app x = _
        rw [hη_app T x]
        exact Iso.inv_hom_id_assoc (p₁.α T.as (ψ.hom.app T.as x.down.as)) _
      · refine Sigma.ext hψ₂ (heq_of_eq ?_)
        apply Iso.ext
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro T
        apply Cat.Hom₂.ext
        ext x
        change (p₂.α T.as (ψ.hom.app T.as x.down.as)).inv ≫ (η.hom.as.app T).toNatTrans.app x = _
        rw [hη_app T x]
        have hp₁ : p₁.α T.as (ψ.hom.app T.as x.down.as) = Iso.refl _ :=
          etaleSiteHom_α_ofComponents _ _ _ T.as _
        have hp₂ : p₂.α T.as (ψ.hom.app T.as x.down.as) = (ψ.hom.app T.as x.down.as).iso :=
          etaleSiteHom_α_ofComponents _ _ _ T.as _
        rw [hp₁, hp₂]
        change ((isoApp η₁ T.as x.down.as ≪≫ (isoApp η₂ T.as x.down.as).symm).inv) ≫
            𝟙 _ ≫ (isoApp η₁ T.as x.down.as).hom = (isoApp η₂ T.as x.down.as).hom
        simp
      · rintro ⟨ψ', η'⟩ ⟨h₁, h₂⟩
        have hψ'_eq : ψ' = ψ := by
          apply ObjectProperty.hom_ext
          ext T x
          let q' : P.V.obj.obj T := ψ'.hom.app T x
          let q : P.V.obj.obj T := ψ.hom.app T x
          have E₁ : q'.fst.as = q.fst.as :=
            congrArg (fun f : W.unop.V ⟶ V₁.V => f.hom.app T x) (congrArg Sigma.fst h₁)
          have E₂ : q'.snd.as = q.snd.as :=
            congrArg (fun f : W.unop.V ⟶ V₂.V => f.hom.app T x) (congrArg Sigma.fst h₂)
          have h1_heq : (p₁.α T q').inv ≫ (η'.hom.as.app ⟨T⟩).toNatTrans.app
                (ULift.up (Discrete.mk x)) ≍
                (η₁.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) :=
            congr_arg_heq (fun s : (sectionPairPresheaf g V₁ hX hX').obj W =>
              (s.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) h₁
          have h2_heq : (p₂.α T q').inv ≫ (η'.hom.as.app ⟨T⟩).toNatTrans.app
                (ULift.up (Discrete.mk x)) ≍
                (η₂.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) :=
            congr_arg_heq (fun s : (sectionPairPresheaf g V₂ hX hX').obj W =>
              (s.2.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x))) h₂
          have hp₁ : p₁.α T q' = Iso.refl _ := etaleSiteHom_α_ofComponents _ _ _ T q'
          have hp₂ : p₂.α T q' = q'.iso := etaleSiteHom_α_ofComponents _ _ _ T q'
          have ofHEq : ∀ {C : Type (u + 1)} [Category.{u} C] {A : Type u}
              (M : Discrete A ⥤ C) {a a' : A} {Z : C} (e : a = a')
              (f : M.obj ⟨a⟩ ⟶ Z) (k : M.obj ⟨a'⟩ ⟶ Z),
              f ≍ k → M.map (⟨e⟩ : (⟨a⟩ : Discrete A) ⟶ ⟨a'⟩) ≫ k = f := by
            rintro C _ A M a _ Z rfl f k h
            obtain rfl := eq_of_heq h
            have hm : M.map (⟨rfl⟩ : (⟨a⟩ : Discrete A) ⟶ ⟨a⟩) = 𝟙 _ :=
              (congrArg _ Discrete.hom_eq).trans (M.map_id _)
            rw [hm, Category.id_comp]
          have c₁ : (CategoryTheory.ULift.upFunctor ⋙ (V₁.v.app ⟨T⟩).toFunctor).map
                (⟨E₁⟩ : q'.fst ⟶ q.fst) ≫ (isoApp η₁ T x).hom =
                (η'.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) := by
            have h1' : (η'.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) ≍
                (isoApp η₁ T x).hom := by
              rw [hp₁, Iso.refl_inv] at h1_heq
              erw [Category.id_comp] at h1_heq
              exact h1_heq
            exact ofHEq (CategoryTheory.ULift.upFunctor ⋙ (V₁.v.app ⟨T⟩).toFunctor) E₁ _ _ h1'
          have c₂ : (CategoryTheory.ULift.upFunctor ⋙ (V₂.v.app ⟨T⟩).toFunctor).map
                (⟨E₂⟩ : q'.snd ⟶ q.snd) ≫ (isoApp η₂ T x).hom =
                q'.iso.inv ≫ (η'.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) := by
            rw [hp₂] at h2_heq
            exact ofHEq (CategoryTheory.ULift.upFunctor ⋙ (V₂.v.app ⟨T⟩).toFunctor) E₂ _ _ h2_heq
          have hw : (CategoryTheory.ULift.upFunctor ⋙ (V₁.v.app ⟨T⟩).toFunctor).map
                (⟨E₁⟩ : q'.fst ⟶ q.fst) ≫ q.iso.hom =
                q'.iso.hom ≫ (CategoryTheory.ULift.upFunctor ⋙ (V₂.v.app ⟨T⟩).toFunctor).map
                  (⟨E₂⟩ : q'.snd ⟶ q.snd) := by
            have alg : ∀ {C : Type (u + 1)} [Category.{u} C] {a b c d z : C}
                (m₁ : a ⟶ b) (m₂ : c ⟶ d) (i : a ≅ c) (e₁ : b ≅ z) (e₂ : d ≅ z) (f : a ⟶ z),
                m₁ ≫ e₁.hom = f → m₂ ≫ e₂.hom = i.inv ≫ f →
                m₁ ≫ e₁.hom ≫ e₂.inv = i.hom ≫ m₂ := by
              intro C _ a b c d z m₁ m₂ i e₁ e₂ f h1 h2
              calc m₁ ≫ e₁.hom ≫ e₂.inv = (m₁ ≫ e₁.hom) ≫ e₂.inv := (Category.assoc _ _ _).symm
                _ = f ≫ e₂.inv := by rw [h1]
                _ = (i.hom ≫ i.inv ≫ f) ≫ e₂.inv := by simp
                _ = (i.hom ≫ m₂ ≫ e₂.hom) ≫ e₂.inv := by rw [← h2]
                _ = i.hom ≫ m₂ := by simp [Category.assoc]
            exact alg _ _ q'.iso (isoApp η₁ T x) (isoApp η₂ T x) _ c₁ c₂
          exact categoricalPullback_small_eq_of_hom (c := q') (d := q) ⟨⟨E₁⟩, ⟨E₂⟩, hw⟩
        subst hψ'_eq
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Iso.ext
        apply Pseudofunctor.StrongTrans.homCategory.ext
        intro T
        apply Cat.Hom₂.ext
        ext x
        rw [hη_app T x]
        have h1_app : (p₁.α T.as (ψ.hom.app T.as x.down.as)).inv ≫
              (η'.hom.as.app T).toNatTrans.app x = (η₁.hom.as.app T).toNatTrans.app x :=
          eq_of_heq (congr_arg_heq (fun s : (sectionPairPresheaf g V₁ hX hX').obj W =>
            (s.2.hom.as.app T).toNatTrans.app x) h₁)
        rw [← h1_app]
        exact (Iso.hom_inv_id_assoc (p₁.α T.as (ψ.hom.app T.as x.down.as))
          ((η'.hom.as.app T).toNatTrans.app x)).symm
    refine IsLimit.mk
      (fun c => TypeCat.ofHom fun x =>
        (hlift (c.π.app ⟨WalkingPair.left⟩ x) (c.π.app ⟨WalkingPair.right⟩ x)).choose)
      (fun c j => ?_) (fun c m hm => ?_)
    · ext x
      have hspec := (hlift (c.π.app ⟨WalkingPair.left⟩ x) (c.π.app ⟨WalkingPair.right⟩ x)).choose_spec.1
      cases j with
      | mk j =>
        cases j with
        | left => exact hspec.1
        | right => exact hspec.2
    · ext x
      refine (hlift (c.π.app ⟨WalkingPair.left⟩ x) (c.π.app ⟨WalkingPair.right⟩ x)).choose_spec.2
        (m x) ⟨?_, ?_⟩
      · exact congrArg (fun f => f x) (hm ⟨WalkingPair.left⟩)
      · exact congrArg (fun f => f x) (hm ⟨WalkingPair.right⟩)
  exact preservesLimit_of_iso_diagram (sectionPairFunctor g hX hX') (diagramIsoPair K).symm

end HodgeAtoms.Stack
