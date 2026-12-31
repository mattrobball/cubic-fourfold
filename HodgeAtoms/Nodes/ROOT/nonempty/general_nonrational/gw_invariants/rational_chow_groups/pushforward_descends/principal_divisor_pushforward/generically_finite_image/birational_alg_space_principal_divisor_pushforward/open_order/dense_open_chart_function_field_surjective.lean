module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_open_chart_generic_point_represents
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import Mathlib.AlgebraicGeometry.FunctionField
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.dense_open_chart_function_field_factorization
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The generic-point evaluation homomorphism of a representable open chart is surjective. -/
@[blueprint "dense_open_chart_function_field_surjective"]
theorem denseOpenChartFunctionFieldSurjective {X : StackInGroupoids.{u}}
    {U : Scheme.{u}} [IsIntegral U]
    (i : StackInGroupoids.Hom (schemeStack U) X)
    (hi : representableOpenImmersion _ _ i) :
    Function.Surjective
      (genericPointEvaluation X (StackPoints.ofScheme i (genericPoint U)) U i
        (denseOpenChartGenericPointRepresents i)) := by
  classical
  set ξ := StackPoints.ofScheme i (genericPoint U)
  set q := U.fromSpecStalk (genericPoint U)
  set K := U.functionField
  -- The 2-Yoneda of a point of `X`, as a strong transformation out of `schemeStack T`.
  let mkHom : ∀ (Y : StackInGroupoids.{u}) (T : Scheme.{u}),
      Y.toSchPseudofunctor.obj ⟨op T⟩ →
        (schemeStack T).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor := by
    intro Y T x₀
    let F := Y.toSchPseudofunctor
    let discEq : ∀ {S : Scheme.{u}} {x y : (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩}
        (_k : x ⟶ y), x = y := by
      intro S x y k
      have h := hom_eq (yoneda.obj T) k
      cases x with
      | up x =>
        cases y with
        | up y =>
          cases x; cases y
          exact congrArg (fun z => ULift.up (Discrete.mk z)) h
    let hmap2_eq : ∀ {d : LocallyDiscrete Scheme.{u}ᵒᵖ} {f₁ f₂ : ⟨op T⟩ ⟶ d}
        (α : f₁ ⟶ f₂),
        (F.map₂ α).toNatTrans.app x₀ = eqToHom (congrArg (fun k => (F.map k).toFunctor.obj x₀)
          (by cases f₁; cases f₂; exact congrArg _ (Discrete.eq_of_hom α))) := by
      intro d f₁ f₂ α
      have heq : f₁ = f₂ := by cases f₁; cases f₂; exact congrArg _ (Discrete.eq_of_hom α)
      subst heq
      have hα : α = 𝟙 f₁ := Subsingleton.elim _ _
      rw [hα, F.map₂_id]
      rfl
    let t : (schemeStack T).toSchPseudofunctor.StrongTrans F :=
        { app := fun b =>
          Cat.Hom.ofFunctor
            { obj := fun x => (F.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.obj x₀
              map := fun {x y} k => eqToHom (by
                have hxy : x = y := discEq k
                subst hxy; rfl)
              map_id := fun _ => by simp
              map_comp := fun {x y z} f g => by simp }
          naturality := fun {a b} v =>
            Cat.Hom.isoMk
              (NatIso.ofComponents
                (fun x =>
                  (Cat.Hom.toNatIso (F.mapComp (pt (yoneda.obj T) x).op.toLoc v)).app x₀)
                (fun {x y} k => by
                  have hxy : x = y := discEq k
                  subst hxy
                  have hk : k = 𝟙 x := by cases k; rfl
                  subst hk
                  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]))
          naturality_naturality := fun {a b} {v₁ v₂} η => by
            have hv : v₁ = v₂ := by
              cases v₁; cases v₂; exact congrArg _ (Discrete.eq_of_hom η)
            subst hv
            have hη : η = 𝟙 v₁ := Subsingleton.elim _ _
            rw [hη]
            simp
          naturality_id := fun a => by
            ext x
            change (F.mapComp (pt (yoneda.obj T) x).op.toLoc (𝟙 a)).hom.toNatTrans.app x₀ ≫
                (F.mapId a).hom.toNatTrans.app
                  ((F.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.obj x₀) = _
            have h := F.mapComp_id_right_hom_app (pt (yoneda.obj T) x).op.toLoc x₀
            rw [h, Category.assoc]
            have hcancel : (F.mapId a).inv.toNatTrans.app
                  ((F.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.obj x₀) ≫
                (F.mapId a).hom.toNatTrans.app
                  ((F.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.obj x₀) = 𝟙 _ := by
              simp
            rw [hcancel]
            trans (F.map₂ (Bicategory.rightUnitor (pt (yoneda.obj T) x).op.toLoc).hom).toNatTrans.app x₀
            · exact Category.comp_id _
            · rw [hmap2_eq]
              simp
              rfl
          naturality_comp := fun {a b c} v₁ v₂ => by
            ext x
            have h := F.mapComp_assoc_right_hom_app (pt (yoneda.obj T) x).op.toLoc v₁ v₂ x₀
            rw [hmap2_eq] at h
            simp
            exact h }
    exact t
  -- Unique-lift: isomorphic images in `X` come from equal scheme morphisms.
  have hUnique : ∀ {T : Scheme.{u}} (f₁ f₂ : T ⟶ U),
      Nonempty ((i.app (.mk (op T))).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f₁⟩⟩) ≅
        (i.app (.mk (op T))).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f₂⟩⟩)) →
      f₁ = f₂ := by
    intro T f₁ f₂ ⟨h⟩
    let y₁ := (i.app (.mk (op T))).toFunctor.obj
      (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f₁⟩⟩)
    let t := mkHom X T y₁
    obtain ⟨R, ⟨W, eW, hOpenW⟩⟩ := hi.2.2 T t
    have hEquiv := R.isEquivalence (op T)
    let E := (R.equiv (op T)).asEquivalence
    let iso₁ := (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op T⟩)).app y₁
    let ptU₁ : (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) :=
      show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨f₁⟩⟩
    let ptU₂ : (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) :=
      show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨f₂⟩⟩
    let cT : (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) :=
      show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩
    let c₁ : Limits.CategoricalPullback (i.app ⟨op T⟩).toFunctor
        (t.app ⟨op T⟩).toFunctor :=
      ⟨ptU₁, cT, iso₁.symm⟩
    let c₂ : Limits.CategoricalPullback (i.app ⟨op T⟩).toFunctor
        (t.app ⟨op T⟩).toFunctor :=
      ⟨ptU₂, cT, h.symm ≪≫ iso₁.symm⟩
    let x₁ : R.space.obj (op T) := pt R.space (E.inverse.obj c₁)
    let x₂ : R.space.obj (op T) := pt R.space (E.inverse.obj c₂)
    have htoBase : ∀ c : Limits.CategoricalPullback (i.app ⟨op T⟩).toFunctor
          (t.app ⟨op T⟩).toFunctor,
        c.snd = cT →
        R.toBase.app (op T) (pt R.space (E.inverse.obj c)) = 𝟙 T := by
      intro c hc
      have h1 : R.toBase.app (op T) (pt R.space (E.inverse.obj c)) =
          pt (yoneda.obj T) ((E.inverse ⋙ E.functor).obj c).snd := rfl
      have h2 := hom_eq (yoneda.obj T) (E.counitIso.app c).hom.snd
      have h3 : pt (yoneda.obj T) c.snd = 𝟙 T := by
        rw [hc]
        rfl
      exact h1.trans (h2.trans h3)
    have hx₁ : R.toBase.app (op T) x₁ = 𝟙 T := htoBase c₁ rfl
    have hx₂ : R.toBase.app (op T) x₂ = 𝟙 T := htoBase c₂ rfl
    let qOpen : W ⟶ T := yoneda.preimage (eW.inv ≫ R.toBase)
    let σ₁ : T ⟶ W := eW.hom.app (op T) x₁
    let σ₂ : T ⟶ W := eW.hom.app (op T) x₂
    have hσ₁ : σ₁ ≫ qOpen = 𝟙 T := by
      have h := ConcreteCategory.congr_hom
        (congr_app (yoneda.map_preimage (eW.inv ≫ R.toBase)) (op T)) σ₁
      have heW : eW.inv.app (op T) σ₁ = x₁ :=
        ConcreteCategory.congr_hom (congr_app eW.hom_inv_id (op T)) x₁
      change (yoneda.map qOpen).app (op T) σ₁ = 𝟙 T
      rw [h]
      change R.toBase.app (op T) (eW.inv.app (op T) σ₁) = 𝟙 T
      rw [heW, hx₁]
    have hσ₂ : σ₂ ≫ qOpen = 𝟙 T := by
      have h := ConcreteCategory.congr_hom
        (congr_app (yoneda.map_preimage (eW.inv ≫ R.toBase)) (op T)) σ₂
      have heW : eW.inv.app (op T) σ₂ = x₂ :=
        ConcreteCategory.congr_hom (congr_app eW.hom_inv_id (op T)) x₂
      change (yoneda.map qOpen).app (op T) σ₂ = 𝟙 T
      rw [h]
      change R.toBase.app (op T) (eW.inv.app (op T) σ₂) = 𝟙 T
      rw [heW, hx₂]
    have hσ_eq : σ₁ = σ₂ := (cancel_mono qOpen).1 (hσ₁.trans hσ₂.symm)
    have hx_eq : x₁ = x₂ := by
      have h1 : eW.inv.app (op T) σ₁ = x₁ :=
        ConcreteCategory.congr_hom (congr_app eW.hom_inv_id (op T)) x₁
      have h2 : eW.inv.app (op T) σ₂ = x₂ :=
        ConcreteCategory.congr_hom (congr_app eW.hom_inv_id (op T)) x₂
      rw [← h1, hσ_eq, h2]
    let m : (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f₁⟩⟩) ⟶
        (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f₂⟩⟩) :=
      (E.counitIso.app c₁).inv.fst ≫
        ((R.equiv (op T)).map (homOfEq R.space hx_eq)).fst ≫
        (E.counitIso.app c₂).hom.fst
    exact hom_eq (yoneda.obj U) m
  -- `q` is a monomorphism, so equal composites into `U` force equal maps into `Spec K`.
  have hAppTop_eq : ∀ {S : Scheme.{u}} (g₁ g₂ : S ⟶ Spec K),
      g₁ ≫ q = g₂ ≫ q → ∀ t : Γ(Spec K, ⊤), g₁.appTop t = g₂.appTop t := by
    intro S g₁ g₂ hgh t
    rw [(cancel_mono q).mp hgh]
  -- Choose the factorization data for every index of the function field.
  choose f g hfac using fun (a : {a : (T : Scheme.{u}) ×
      X.toSchPseudofunctor.obj (.mk (op T)) // IsReduced a.1 ∧
      ∀ t : a.1, StackPoints.ofObj a.2 t = ξ}) =>
    denseOpenChartFunctionFieldFactorization i hi a.1.1 a.1.2 a.2.1 a.2.2
  intro c
  -- The distinguished index of the stack function field at the generic point.
  let a₀ : {a : (T : Scheme.{u}) × X.toSchPseudofunctor.obj (.mk (op T)) //
      IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ} :=
    ⟨⟨Spec K, (i.app (.mk (op (Spec K)))).toFunctor.obj
        (show (schemeStack U).toSchPseudofunctor.obj (.mk (op (Spec K))) from ⟨⟨q⟩⟩)⟩,
      inferInstance, denseOpenChartGenericPointRepresents i⟩
  -- The family of the chart representative of a rational number.
  have hMem : (fun a => (g a).appTop ((Scheme.ΓSpecIso K).inv c)) ∈ functionField X ξ := by
    intro a b g' h
    obtain ⟨hb⟩ := (hfac b).1
    obtain ⟨ha⟩ := (hfac a).1
    obtain ⟨e⟩ := h
    have hNat := (Cat.Hom.toNatIso (i.naturality g'.op.toLoc)).app
      (show (schemeStack U).toSchPseudofunctor.obj (.mk (op a.1.1)) from ⟨⟨f a⟩⟩)
    have hij : Nonempty ((i.app (.mk (op b.1.1))).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op b.1.1)) from ⟨⟨f b⟩⟩) ≅
        (i.app (.mk (op b.1.1))).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op b.1.1)) from ⟨⟨g' ≫ f a⟩⟩)) :=
      ⟨hb ≪≫ e ≪≫ (X.toSchPseudofunctor.map g'.op.toLoc).toFunctor.mapIso ha.symm ≪≫
        hNat.symm⟩
    have hf : f b = g' ≫ f a := hUnique (f b) (g' ≫ f a) hij
    have hqab : g b ≫ q = (g' ≫ g a) ≫ q := by
      calc g b ≫ q = f b := (hfac b).2.symm
        _ = g' ≫ f a := hf
        _ = g' ≫ (g a ≫ q) := by rw [(hfac a).2]
        _ = (g' ≫ g a) ≫ q := by rw [Category.assoc]
    have h := hAppTop_eq (g b) (g' ≫ g a) hqab ((Scheme.ΓSpecIso K).inv c)
    rw [Scheme.Hom.comp_appTop] at h
    simpa using h
  let s : ↥(functionField X ξ) :=
    ⟨fun a => (g a).appTop ((Scheme.ΓSpecIso K).inv c), hMem⟩
  refine ⟨s, ?_⟩
  have hEval' : (genericPointEvaluation X ξ U i (denseOpenChartGenericPointRepresents i)) s =
      (Scheme.ΓSpecIso K).hom.hom ((g a₀).appTop ((Scheme.ΓSpecIso K).inv c)) := by
    rw [genericPointEvaluation_apply ξ U i (denseOpenChartGenericPointRepresents i) s]
  rw [hEval']
  have ha₀ : f a₀ = q := hUnique (f a₀) q (hfac a₀).1
  have h1 : g a₀ ≫ q = (𝟙 (Spec K)) ≫ q := by
    calc g a₀ ≫ q = f a₀ := (hfac a₀).2.symm
      _ = q := ha₀
      _ = (𝟙 (Spec K)) ≫ q := (Category.id_comp q).symm
  have h3 := hAppTop_eq (g a₀) (𝟙 (Spec K)) h1 ((Scheme.ΓSpecIso K).inv c)
  rw [Scheme.Hom.id_appTop] at h3
  rw [show (g a₀).appTop ((Scheme.ΓSpecIso K).inv c) = (Scheme.ΓSpecIso K).inv c from h3]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso K).inv_hom_id c

end HodgeAtoms.Stack
