module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.categoricalPullback_small_eq_of_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product_public.chartFibreFst

/-!
# The fibre product of two charts is their product in the small étale site
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}}


variable (U₁ U₂ : AlgebraicSpaceEtaleObject X)

/-- The second projection of the fibre product presheaf. -/
def chartFibreSnd : chartFibrePresheaf U₁ U₂ ⟶ U₂.V.obj where
  app T := TypeCat.ofHom fun p => p.snd.as
  naturality T T' u := by
    ext p
    rfl

variable {U₁ U₂}

/-- The fibre product as an object of the small étale site. -/
def chartFibreObject (hW : IsAlgebraicSpace (chartFibrePresheaf U₁ U₂))
    (hv : IsRepresentableWith (HoldsViaSome @Etale)
      (show (ofAlgSpace ⟨chartFibrePresheaf U₁ U₂, hW⟩).toSchPseudofunctor ⟶ X from
        HodgeAtoms.Stack.ofPresheafHom (chartFibreFst U₁ U₂) ≫
          (U₁.v : (ofAlgSpace U₁.V).toSchPseudofunctor ⟶ X))) :
    AlgebraicSpaceEtaleObject X where
  V := ⟨chartFibrePresheaf U₁ U₂, hW⟩
  v := HodgeAtoms.Stack.ofPresheafHom (chartFibreFst U₁ U₂) ≫
    (U₁.v : (ofAlgSpace U₁.V).toSchPseudofunctor ⟶ X)
  isEtale := hv

/-- The naturality isomorphism of `h_φ ≫ v` at a point `x`: the image under `v` of the equality
`φ(u^* x) = u^* φ(x)`, followed by the naturality isomorphism of `v` at `φ(x)`. -/
theorem mapNatTrans_comp_naturality_app {A V : AlgSpace.{u}} (φ : A.obj ⟶ V.obj)
    (v : (ofAlgSpace V).toSchPseudofunctor ⟶ X) {T T' : Scheme.{u}ᵒᵖ} (w : T ⟶ T')
    (x : A.obj.obj T) :
    ((show (ofAlgSpace A).toSchPseudofunctor ⟶ X from
        HodgeAtoms.Stack.ofPresheafHom φ ≫ v).naturality
          w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
      (v.app ⟨T'⟩).toFunctor.map
        (⟨by exact NatTrans.naturality_apply φ w x⟩ :
          (ULift.up (Discrete.mk (φ.app T' (A.obj.map w x)))) ⟶
            (ULift.up (Discrete.mk (V.obj.map w (φ.app T x))))) ≫
        (v.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (φ.app T x))) := by
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
  erw [Category.id_comp, Category.id_comp, Category.comp_id]
  rfl

/-- The first projection as a morphism of the small étale site. -/
def chartFibreProj₁ (hW : IsAlgebraicSpace (chartFibrePresheaf U₁ U₂))
    (hv : IsRepresentableWith (HoldsViaSome @Etale)
      (show (ofAlgSpace ⟨chartFibrePresheaf U₁ U₂, hW⟩).toSchPseudofunctor ⟶ X from
        HodgeAtoms.Stack.ofPresheafHom (chartFibreFst U₁ U₂) ≫
          (U₁.v : (ofAlgSpace U₁.V).toSchPseudofunctor ⟶ X))) :
    chartFibreObject hW hv ⟶ U₁ :=
  EtaleSiteHom.ofComponents (U := chartFibreObject hW hv) (V := U₁)
    (ObjectProperty.homMk (chartFibreFst U₁ U₂)) (fun _ _ => Iso.refl _) (fun {T T'} u x => by
      erw [mapNatTrans_comp_naturality_app (A := ⟨chartFibrePresheaf U₁ U₂, hW⟩) (V := U₁.V)
        (chartFibreFst U₁ U₂) U₁.v u x]
      simp only [Iso.refl_hom]
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      erw [Category.comp_id]
      repeat erw [Category.id_comp])

/-- The second projection as a morphism of the small étale site. -/
def chartFibreProj₂ (hW : IsAlgebraicSpace (chartFibrePresheaf U₁ U₂))
    (hv : IsRepresentableWith (HoldsViaSome @Etale)
      (show (ofAlgSpace ⟨chartFibrePresheaf U₁ U₂, hW⟩).toSchPseudofunctor ⟶ X from
        HodgeAtoms.Stack.ofPresheafHom (chartFibreFst U₁ U₂) ≫
          (U₁.v : (ofAlgSpace U₁.V).toSchPseudofunctor ⟶ X))) :
    chartFibreObject hW hv ⟶ U₂ :=
  EtaleSiteHom.ofComponents (U := chartFibreObject hW hv) (V := U₂)
    (ObjectProperty.homMk (chartFibreSnd U₁ U₂)) (fun _ x => x.iso) (fun {T T'} u x => by
      have e₁ : ∀ (a : U₁.V.obj.obj T')
          (p : (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk a))),
          (U₁.v.app ⟨T'⟩).toFunctor.map p = 𝟙 _ :=
        fun _ _ => (congrArg _ Discrete.hom_eq).trans (CategoryTheory.Functor.map_id _ _)
      have e₂ : ∀ (a : U₂.V.obj.obj T')
          (p : (ULift.up (Discrete.mk a)) ⟶ (ULift.up (Discrete.mk a))),
          (U₂.v.app ⟨T'⟩).toFunctor.map p = 𝟙 _ :=
        fun _ _ => (congrArg _ Discrete.hom_eq).trans (CategoryTheory.Functor.map_id _ _)
      have hiso := twoFibreProduct_map_obj_iso_hom.{u, u + 1} U₁.v U₂.v u
        (⟨ULift.up x.fst, ULift.up x.snd, x.iso⟩ :
          CategoricalPullback (U₁.v.app ⟨T⟩).toFunctor (U₂.v.app ⟨T⟩).toFunctor)
      erw [mapNatTrans_comp_naturality_app (A := ⟨chartFibrePresheaf U₁ U₂, hW⟩) (V := U₁.V)
        (chartFibreFst U₁ U₂) U₁.v u x, e₁]
      refine Eq.trans ?_ (congrArg (· ≫ _) hiso.symm)
      erw [e₂]
      erw [Category.id_comp, Category.id_comp]
      have aux : ∀ {C : Type (u + 1)} [Category.{u} C] {a b c d : C} (n : a ⟶ b) (i : b ⟶ c)
          (e : d ≅ c), n ≫ i = (n ≫ i ≫ e.inv) ≫ e.hom := by
        intros
        simp
      exact aux _ _ ((Cat.Hom.toNatIso (U₂.v.naturality u.toLoc)).app _))

/-- The components of a chart arrow built from components are those components. -/
theorem etaleSiteHom_α_ofComponents {U V : AlgebraicSpaceEtaleObject X} (φ : U.V ⟶ V.V)
    (α : ∀ (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T),
      (U.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (φ.hom.app T x))))
    (naturality : _) (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    (EtaleSiteHom.ofComponents φ α naturality).α T x = α T x := by
  apply Iso.ext
  change (Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp (EtaleSiteHom.ofComponents φ α naturality).iso ⟨T⟩)).hom.app
      (ULift.up (Discrete.mk x)) = (α T x).hom
  rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  rfl

/-- The components of a composite chart arrow. -/
theorem etaleSiteHom_α_comp {U V W : AlgebraicSpaceEtaleObject X} (f : U ⟶ V) (g : V ⟶ W)
    (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    EtaleSiteHom.α (f ≫ g) T x =
      EtaleSiteHom.α f T x ≪≫ EtaleSiteHom.α g T ((EtaleSiteHom.φ f).hom.app T x) :=
  etaleSiteHom_α_ofComponents _ _ _ T x

/-- The map of presheaves into the fibre product induced by two chart arrows. -/
def chartFibreLiftHom {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    {W₁ W₂ : AlgebraicSpaceEtaleObject X P} {A : AlgebraicSpaceEtaleObject X P}
    (a₁ : A ⟶ W₁) (a₂ : A ⟶ W₂) :
    A.V.obj ⟶ chartFibrePresheaf W₁ W₂ where
  app T := TypeCat.ofHom fun x =>
    (⟨Discrete.mk ((EtaleSiteHom.φ a₁).hom.app T x),
      Discrete.mk ((EtaleSiteHom.φ a₂).hom.app T x),
      (EtaleSiteHom.α a₁ T x).symm ≪≫ EtaleSiteHom.α a₂ T x⟩ :
      CategoricalPullback
        (CategoryTheory.ULift.upFunctor ⋙ (W₁.v.app ⟨T⟩).toFunctor)
        (CategoryTheory.ULift.upFunctor ⋙ (W₂.v.app ⟨T⟩).toFunctor))
  naturality T T' w := by
    ext x
    have aux : ∀ {C : Type (u + 1)} [Category.{u} C] {A' XA B₁ C₁ XB₁ B₂ C₂ XB₂ : C}
        (a₁ : A' ≅ B₁) (a₂ : A' ≅ B₂) (N : A' ⟶ XA) (α₁ : XA ≅ XB₁) (α₂ : XA ≅ XB₂)
        (M₁ : B₁ ⟶ C₁) (n₁ : C₁ ⟶ XB₁) (M₂ : B₂ ⟶ C₂) (n₂ : C₂ ≅ XB₂)
        (_ : N ≫ α₁.hom = a₁.hom ≫ M₁ ≫ n₁) (_ : N ≫ α₂.hom = a₂.hom ≫ M₂ ≫ n₂.hom),
        M₁ ≫ n₁ ≫ α₁.inv ≫ α₂.hom ≫ n₂.inv = (a₁.inv ≫ a₂.hom) ≫ M₂ := by
      intro C _ A' XA B₁ C₁ XB₁ B₂ C₂ XB₂ a₁ a₂ N α₁ α₂ M₁ n₁ M₂ n₂ h₁ h₂
      have h₃ : M₁ ≫ n₁ = a₁.inv ≫ N ≫ α₁.hom := by rw [h₁]; simp
      rw [reassoc_of% h₃]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [reassoc_of% h₂]
      simp
    let c : CategoricalPullback
        (CategoryTheory.ULift.upFunctor ⋙ (W₁.v.app ⟨T⟩).toFunctor)
        (CategoryTheory.ULift.upFunctor ⋙ (W₂.v.app ⟨T⟩).toFunctor) :=
      ⟨Discrete.mk ((EtaleSiteHom.φ a₁).hom.app T x),
        Discrete.mk ((EtaleSiteHom.φ a₂).hom.app T x),
        (EtaleSiteHom.α a₁ T x).symm ≪≫ EtaleSiteHom.α a₂ T x⟩
    have hiso := twoFibreProduct_map_obj_iso_hom.{u, u + 1} W₁.v W₂.v w
      (⟨ULift.up c.fst, ULift.up c.snd, c.iso⟩ :
        CategoricalPullback (W₁.v.app ⟨T⟩).toFunctor (W₂.v.app ⟨T⟩).toFunctor)
    refine categoricalPullback_small_eq_of_hom
      (c := (⟨Discrete.mk ((EtaleSiteHom.φ a₁).hom.app T' (A.V.obj.map w x)),
          Discrete.mk ((EtaleSiteHom.φ a₂).hom.app T' (A.V.obj.map w x)),
          (EtaleSiteHom.α a₁ T' (A.V.obj.map w x)).symm ≪≫
            EtaleSiteHom.α a₂ T' (A.V.obj.map w x)⟩ :
          CategoricalPullback
            (CategoryTheory.ULift.upFunctor ⋙ (W₁.v.app ⟨T'⟩).toFunctor)
            (CategoryTheory.ULift.upFunctor ⋙ (W₂.v.app ⟨T'⟩).toFunctor)))
      (d := (fun q : CategoricalPullback (W₁.v.app ⟨T'⟩).toFunctor (W₂.v.app ⟨T'⟩).toFunctor =>
          (⟨q.fst.down, q.snd.down, q.iso⟩ :
            CategoricalPullback
              (CategoryTheory.ULift.upFunctor ⋙ (W₁.v.app ⟨T'⟩).toFunctor)
              (CategoryTheory.ULift.upFunctor ⋙ (W₂.v.app ⟨T'⟩).toFunctor)))
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} W₁.v W₂.v w).obj
          (⟨ULift.up c.fst, ULift.up c.snd, c.iso⟩ :
            CategoricalPullback (W₁.v.app ⟨T⟩).toFunctor (W₂.v.app ⟨T⟩).toFunctor)))
      ⟨⟨by exact NatTrans.naturality_apply (EtaleSiteHom.φ a₁).hom w x⟩,
        ⟨by exact NatTrans.naturality_apply (EtaleSiteHom.φ a₂).hom w x⟩, ?_⟩
    refine Eq.trans (congrArg (_ ≫ ·) hiso) ?_
    have := aux (EtaleSiteHom.α a₁ T' (A.V.obj.map w x)) (EtaleSiteHom.α a₂ T' (A.V.obj.map w x))
      ((A.v.naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)))
      ((X.map w.toLoc).toFunctor.mapIso (EtaleSiteHom.α a₁ T x))
      ((X.map w.toLoc).toFunctor.mapIso (EtaleSiteHom.α a₂ T x))
      _ _ _ ((Cat.Hom.toNatIso (W₂.v.naturality w.toLoc)).app _)
      (EtaleSiteHom.α_naturality a₁ w x) (EtaleSiteHom.α_naturality a₂ w x)
    refine Eq.trans ?_ this
    simp only [c]
    erw [CategoryTheory.Functor.comp_map]
    simp only [CategoryTheory.ULift.upFunctor_map]
    erw [Iso.trans_hom, CategoryTheory.Functor.map_comp (X.map w.toLoc).toFunctor,
      Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv]
    erw [CategoryTheory.Cat.Hom.toNatIso_inv]
    rw [Category.assoc]
    exact rfl

/-- The morphism of the small étale site into the fibre product induced by two chart arrows. -/
def chartFibreLift (hW : IsAlgebraicSpace (chartFibrePresheaf U₁ U₂))
    (hv : IsRepresentableWith (HoldsViaSome @Etale)
      (show (ofAlgSpace ⟨chartFibrePresheaf U₁ U₂, hW⟩).toSchPseudofunctor ⟶ X from
        HodgeAtoms.Stack.ofPresheafHom (chartFibreFst U₁ U₂) ≫
          (U₁.v : (ofAlgSpace U₁.V).toSchPseudofunctor ⟶ X))) {A : AlgebraicSpaceEtaleObject X} (a₁ : A ⟶ U₁) (a₂ : A ⟶ U₂) :
    A ⟶ chartFibreObject hW hv :=
  EtaleSiteHom.ofComponents (U := A) (V := chartFibreObject hW hv)
    (ObjectProperty.homMk (chartFibreLiftHom a₁ a₂)) (fun T x => EtaleSiteHom.α a₁ T x)
    (fun {T T'} w x => by
      have e : ∀ {a b c : ↑((ofAlgSpace U₁.V).toSchPseudofunctor.obj ⟨T'⟩)} (p : a ⟶ b) (q : b ⟶ c)
          (r : a ⟶ c), (U₁.v.app ⟨T'⟩).toFunctor.map r =
            (U₁.v.app ⟨T'⟩).toFunctor.map p ≫ (U₁.v.app ⟨T'⟩).toFunctor.map q := by
        intro a b c p q r
        rw [← CategoryTheory.Functor.map_comp]
        exact congrArg _ Discrete.hom_eq
      erw [mapNatTrans_comp_naturality_app (A := ⟨chartFibrePresheaf U₁ U₂, hW⟩) (V := U₁.V)
        (chartFibreFst U₁ U₂) U₁.v w ((chartFibreLiftHom a₁ a₂).app T x)]
      refine (EtaleSiteHom.α_naturality a₁ w x).trans ?_
      congr 1
      refine Eq.trans ?_ (Category.assoc _ _ _)
      exact congrArg (· ≫ _) (e _ _ _))

theorem chartFibreLift_fst (hW : IsAlgebraicSpace (chartFibrePresheaf U₁ U₂))
    (hv : IsRepresentableWith (HoldsViaSome @Etale)
      (show (ofAlgSpace ⟨chartFibrePresheaf U₁ U₂, hW⟩).toSchPseudofunctor ⟶ X from
        HodgeAtoms.Stack.ofPresheafHom (chartFibreFst U₁ U₂) ≫
          (U₁.v : (ofAlgSpace U₁.V).toSchPseudofunctor ⟶ X))) {A : AlgebraicSpaceEtaleObject X} (a₁ : A ⟶ U₁) (a₂ : A ⟶ U₂) :
    chartFibreLift hW hv a₁ a₂ ≫ chartFibreProj₁ hW hv = a₁ := by
  refine EtaleSiteHom.ext_α rfl fun T x => heq_of_eq ?_
  erw [etaleSiteHom_α_comp, Iso.trans_hom, etaleSiteHom_α_ofComponents,
    etaleSiteHom_α_ofComponents]
  exact Category.comp_id _

theorem chartFibreLift_snd (hW : IsAlgebraicSpace (chartFibrePresheaf U₁ U₂))
    (hv : IsRepresentableWith (HoldsViaSome @Etale)
      (show (ofAlgSpace ⟨chartFibrePresheaf U₁ U₂, hW⟩).toSchPseudofunctor ⟶ X from
        HodgeAtoms.Stack.ofPresheafHom (chartFibreFst U₁ U₂) ≫
          (U₁.v : (ofAlgSpace U₁.V).toSchPseudofunctor ⟶ X))) {A : AlgebraicSpaceEtaleObject X} (a₁ : A ⟶ U₁) (a₂ : A ⟶ U₂) :
    chartFibreLift hW hv a₁ a₂ ≫ chartFibreProj₂ hW hv = a₂ := by
  refine EtaleSiteHom.ext_α rfl fun T x => heq_of_eq ?_
  erw [etaleSiteHom_α_comp, Iso.trans_hom, etaleSiteHom_α_ofComponents,
    etaleSiteHom_α_ofComponents]
  exact (EtaleSiteHom.α a₁ T x).hom_inv_id_assoc _

/-- Equal chart arrows have components that differ by the image of the equality of points. -/
theorem etaleSiteHom_α_congr {U V : AlgebraicSpaceEtaleObject X} {f g : U ⟶ V} (h : f = g)
    (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    (EtaleSiteHom.α f T x).hom ≫ (V.v.app ⟨T⟩).toFunctor.map
      (⟨by rw [h]⟩ : (ULift.up (Discrete.mk ((EtaleSiteHom.φ f).hom.app T x))) ⟶
        (ULift.up (Discrete.mk ((EtaleSiteHom.φ g).hom.app T x)))) =
      (EtaleSiteHom.α g T x).hom := by
  subst h
  refine Eq.trans (congrArg (_ ≫ ·)
    ((congrArg _ Discrete.hom_eq).trans (CategoryTheory.Functor.map_id _ _))) (Category.comp_id _)

theorem chartFibre_hom_ext (hW : IsAlgebraicSpace (chartFibrePresheaf U₁ U₂))
    (hv : IsRepresentableWith (HoldsViaSome @Etale)
      (show (ofAlgSpace ⟨chartFibrePresheaf U₁ U₂, hW⟩).toSchPseudofunctor ⟶ X from
        HodgeAtoms.Stack.ofPresheafHom (chartFibreFst U₁ U₂) ≫
          (U₁.v : (ofAlgSpace U₁.V).toSchPseudofunctor ⟶ X))) {A : AlgebraicSpaceEtaleObject X}
    {m m' : A ⟶ chartFibreObject hW hv}
    (h₁ : m ≫ chartFibreProj₁ hW hv = m' ≫ chartFibreProj₁ hW hv)
    (h₂ : m ≫ chartFibreProj₂ hW hv = m' ≫ chartFibreProj₂ hW hv) : m = m' := by
  have key : ∀ (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
      (EtaleSiteHom.φ m).hom.app T x = (EtaleSiteHom.φ m').hom.app T x ∧
        HEq (EtaleSiteHom.α m T x).hom (EtaleSiteHom.α m' T x).hom := by
    intro T x
    let p : CategoricalPullback
        (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨T⟩).toFunctor)
        (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨T⟩).toFunctor) :=
      (EtaleSiteHom.φ m).hom.app T x
    let p' : CategoricalPullback
        (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨T⟩).toFunctor)
        (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨T⟩).toFunctor) :=
      (EtaleSiteHom.φ m').hom.app T x
    have E₁ : p.fst.as = p'.fst.as := congrArg (fun f => (EtaleSiteHom.φ f).hom.app T x) h₁
    have E₂ : p.snd.as = p'.snd.as := congrArg (fun f => (EtaleSiteHom.φ f).hom.app T x) h₂
    have a₁ : ∀ n : A ⟶ chartFibreObject hW hv,
        (EtaleSiteHom.α (n ≫ chartFibreProj₁ hW hv) T x).hom = (EtaleSiteHom.α n T x).hom := by
      intro n
      erw [etaleSiteHom_α_comp, Iso.trans_hom, etaleSiteHom_α_ofComponents]
      exact Category.comp_id _
    have a₂ : ∀ n : A ⟶ chartFibreObject hW hv,
        (EtaleSiteHom.α (n ≫ chartFibreProj₂ hW hv) T x).hom =
          (EtaleSiteHom.α n T x).hom ≫
            ((EtaleSiteHom.φ n).hom.app T x).iso.hom := by
      intro n
      erw [etaleSiteHom_α_comp, Iso.trans_hom, etaleSiteHom_α_ofComponents]
      rfl
    have c₁ : (EtaleSiteHom.α m T x).hom ≫ (U₁.v.app ⟨T⟩).toFunctor.map
        (⟨E₁⟩ : (ULift.up p.fst) ⟶ (ULift.up p'.fst)) =
        (EtaleSiteHom.α m' T x).hom :=
      (congrArg (· ≫ _) (a₁ m).symm).trans ((etaleSiteHom_α_congr h₁ T x).trans (a₁ m'))
    have c₂ : ((EtaleSiteHom.α m T x).hom ≫ p.iso.hom) ≫ (U₂.v.app ⟨T⟩).toFunctor.map
        (⟨E₂⟩ : (ULift.up p.snd) ⟶ (ULift.up p'.snd)) =
        (EtaleSiteHom.α m' T x).hom ≫ p'.iso.hom :=
      (congrArg (· ≫ _) (a₂ m).symm).trans ((etaleSiteHom_α_congr h₂ T x).trans (a₂ m'))
    have hw : (U₁.v.app ⟨T⟩).toFunctor.map
        (⟨E₁⟩ : (ULift.up p.fst) ⟶ (ULift.up p'.fst)) ≫ p'.iso.hom =
        p.iso.hom ≫ (U₂.v.app ⟨T⟩).toFunctor.map
          (⟨E₂⟩ : (ULift.up p.snd) ⟶ (ULift.up p'.snd)) := by
      have canc : ∀ {C : Type (u + 1)} [Category.{u} C] {a b b' c d : C} (α : a ≅ b)
          (α' : a ⟶ b') (M : b ⟶ b') (i : b ⟶ d) (N : d ⟶ c) (i' : b' ⟶ c),
          α.hom ≫ M = α' → (α.hom ≫ i) ≫ N = α' ≫ i' → M ≫ i' = i ≫ N := by
        intro C _ a b b' c d α α' M i N i' h₁ h₂
        subst h₁
        rw [← cancel_epi α.hom]
        simpa [Category.assoc] using h₂.symm
      exact canc (EtaleSiteHom.α m T x) _ _ _ _ _ c₁ c₂
    have hp : p = p' := categoricalPullback_small_eq_of_hom
      (c := p) (d := p') ⟨⟨E₁⟩, ⟨E₂⟩, hw⟩
    refine ⟨hp, ?_⟩
    have aux : ∀ {q q' : CategoricalPullback
          (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨T⟩).toFunctor)
          (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨T⟩).toFunctor)}
        (_ : q = q') (E : q.fst.as = q'.fst.as)
        {B : (X.obj ⟨T⟩ : Type (u + 1))}
        (f : B ⟶ (U₁.v.app ⟨T⟩).toFunctor.obj (ULift.up q.fst))
        (g : B ⟶ (U₁.v.app ⟨T⟩).toFunctor.obj (ULift.up q'.fst)),
        f ≫ (U₁.v.app ⟨T⟩).toFunctor.map
          (⟨E⟩ : (ULift.up q.fst) ⟶ (ULift.up q'.fst)) = g →
        HEq f g := by
      rintro q _ rfl E B f g rfl
      refine heq_of_eq ?_
      exact ((congrArg (f ≫ ·) ((congrArg _ Discrete.hom_eq).trans
        (CategoryTheory.Functor.map_id _ _))).trans (Category.comp_id f)).symm
    exact aux hp E₁ _ _ c₁
  refine EtaleSiteHom.ext_α ?_ (fun T x => (key T x).2)
  apply ObjectProperty.hom_ext
  ext T x
  exact (key T x).1

/-- The fibre product of two charts is their binary product in the small étale site. -/
@[no_expose] def chartFibreIsLimit (hW : IsAlgebraicSpace (chartFibrePresheaf U₁ U₂))
    (hv : IsRepresentableWith (HoldsViaSome @Etale)
      (show (ofAlgSpace ⟨chartFibrePresheaf U₁ U₂, hW⟩).toSchPseudofunctor ⟶ X from
        HodgeAtoms.Stack.ofPresheafHom (chartFibreFst U₁ U₂) ≫
          (U₁.v : (ofAlgSpace U₁.V).toSchPseudofunctor ⟶ X))) :
    IsLimit (BinaryFan.mk (chartFibreProj₁ hW hv) (chartFibreProj₂ hW hv)) :=
  BinaryFan.isLimitMk (fun s => chartFibreLift hW hv s.fst s.snd)
    (fun s => chartFibreLift_fst hW hv s.fst s.snd)
    (fun s => chartFibreLift_snd hW hv s.fst s.snd)
    (fun s _ h₁ h₂ => chartFibre_hom_ext hW hv
      (h₁.trans (chartFibreLift_fst hW hv s.fst s.snd).symm)
      (h₂.trans (chartFibreLift_snd hW hv s.fst s.snd).symm))

end HodgeAtoms.Stack
