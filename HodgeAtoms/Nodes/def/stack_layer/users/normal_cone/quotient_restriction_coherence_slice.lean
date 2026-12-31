module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_id_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_comp_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_restriction_strong_monoidal

public noncomputable section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- Generalised coherence: for any fibre monoidal structures `M` with contracted-product
section `μ` and monoidal restriction structures `Fmon` carrying `μ` to `μ`, the identity and
composition comparisons of the quotient stack are monoidal. -/
@[blueprint "HodgeAtoms.Stack.quotientRestriction_coherence_monoidal_gen"]
theorem quotientRestriction_coherence_monoidal_gen {A B : Sheaf J AddCommGrpCat.{w}} (d : A ⟶ B) :
    ∀ (M : ∀ c : C, MonoidalCategory (sliceQuotientObjects J A B d c))
      (μ : ∀ c : C, letI := M c; ∀ (x y : sliceQuotientObjects J A B d c) (W : Over c),
        x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
          (x ⊗ y).torsor.sheaf.obj.obj (op W))
      (Fmon : ∀ {c e : C} (f : e ⟶ c),
        letI := M c; letI := M e;
        (QuotientObject.pullbackFunctor J A B d f).Monoidal),
      (∀ {c e : C} (f : e ⟶ c),
        letI := M c; letI := M e; letI := Fmon f;
        ∀ (x y : sliceQuotientObjects J A B d c) (W : Over e)
          (p : x.torsor.sheaf.obj.obj (op ((Over.map f).obj W)))
          (q : y.torsor.sheaf.obj.obj (op ((Over.map f).obj W))),
          (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B d f) x y).toIso.hom.hom.hom.app
              (op W) (μ e _ _ W p q) =
            μ c x y ((Over.map f).obj W) p q) →
    letI : ∀ c : C, MonoidalCategory ((abelianQuotientStack J A B d).obj ⟨op c⟩) :=
      fun c => M c
    letI : ∀ {c e : LocallyDiscrete Cᵒᵖ} (f : c ⟶ e),
        ((abelianQuotientStack J A B d).map f).toFunctor.Monoidal := fun f =>
      Fmon f.as.unop
    (∀ c : C, NatTrans.IsMonoidal
      (show ((abelianQuotientStack J A B d).map (𝟙 (LocallyDiscrete.mk (op c)))).toFunctor ⟶
          𝟭 ((abelianQuotientStack J A B d).obj ⟨op c⟩)
        from ((abelianQuotientStack J A B d).mapId ⟨op c⟩).hom.toNatTrans)) ∧
    (∀ {c e k : C} (f : e ⟶ c) (g : k ⟶ e), NatTrans.IsMonoidal
      (show ((abelianQuotientStack J A B d).map (f.op.toLoc ≫ g.op.toLoc)).toFunctor ⟶
          ((abelianQuotientStack J A B d).map f.op.toLoc).toFunctor ⋙
            ((abelianQuotientStack J A B d).map g.op.toLoc).toFunctor
        from ((abelianQuotientStack J A B d).mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans)) := by
  intro M μ Fmon hFmon
  -- Helper 1: For a natural isomorphism between strong monoidal functors, unit compatibility
  -- follows from tensor compatibility.
  have isMonoidal_of_tensor : ∀ {c e : C}
      {F₁ F₂ : sliceQuotientObjects J A B d c ⥤ sliceQuotientObjects J A B d e}
      [letI := M c; letI := M e; F₁.Monoidal] [letI := M c; letI := M e; F₂.Monoidal]
      (τ : F₁ ≅ F₂),
      (letI := M c; letI := M e;
        ∀ X Y : sliceQuotientObjects J A B d c,
          Functor.LaxMonoidal.μ F₁ X Y ≫ τ.hom.app (X ⊗ Y) =
            (τ.hom.app X ⊗ₘ τ.hom.app Y) ≫ Functor.LaxMonoidal.μ F₂ X Y) →
      (letI := M c; letI := M e; NatTrans.IsMonoidal τ.hom) := by
    intro c e F₁ F₂ hF₁ hF₂ τ htensor
    let _ := M c
    let _ := M e
    refine ⟨?_, htensor⟩
    let e₁ : 𝟙_ (sliceQuotientObjects J A B d e) ⟶ F₂.obj (𝟙_ (sliceQuotientObjects J A B d c)) :=
      Functor.LaxMonoidal.ε F₁ ≫ τ.hom.app (𝟙_ _)
    let e₂ : 𝟙_ (sliceQuotientObjects J A B d e) ⟶ F₂.obj (𝟙_ (sliceQuotientObjects J A B d c)) :=
      Functor.LaxMonoidal.ε F₂
    have h1 : (𝟙 (𝟙_ _) ⊗ₘ τ.hom.app (𝟙_ _)) ≫ (e₁ ⊗ₘ 𝟙 (F₂.obj (𝟙_ _))) ≫
        Functor.LaxMonoidal.μ F₂ (𝟙_ _) (𝟙_ _) ≫ F₂.map (λ_ (𝟙_ _)).hom =
        (𝟙 (𝟙_ _) ⊗ₘ τ.hom.app (𝟙_ _)) ≫ (e₂ ⊗ₘ 𝟙 (F₂.obj (𝟙_ _))) ≫
        Functor.LaxMonoidal.μ F₂ (𝟙_ _) (𝟙_ _) ≫ F₂.map (λ_ (𝟙_ _)).hom := by
      have hL : (𝟙 (𝟙_ _) ⊗ₘ τ.hom.app (𝟙_ _)) ≫ (e₁ ⊗ₘ 𝟙 (F₂.obj (𝟙_ _))) =
          (Functor.LaxMonoidal.ε F₁ ⊗ₘ 𝟙 (F₁.obj (𝟙_ _))) ≫
            (τ.hom.app (𝟙_ _) ⊗ₘ τ.hom.app (𝟙_ _)) := by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
          Category.id_comp, Category.comp_id, Category.id_comp]
      have hlu₁ : (Functor.LaxMonoidal.ε F₁ ⊗ₘ 𝟙 (F₁.obj (𝟙_ _))) ≫
          Functor.LaxMonoidal.μ F₁ (𝟙_ _) (𝟙_ _) ≫ F₁.map (λ_ (𝟙_ _)).hom =
          (λ_ (F₁.obj (𝟙_ _))).hom := by
        rw [MonoidalCategory.tensorHom_id]
        exact (Functor.LaxMonoidal.left_unitality F₁ (𝟙_ _)).symm
      have hlu₂ : (e₂ ⊗ₘ 𝟙 (F₂.obj (𝟙_ _))) ≫
          Functor.LaxMonoidal.μ F₂ (𝟙_ _) (𝟙_ _) ≫ F₂.map (λ_ (𝟙_ _)).hom =
          (λ_ (F₂.obj (𝟙_ _))).hom := by
        rw [MonoidalCategory.tensorHom_id]
        exact (Functor.LaxMonoidal.left_unitality F₂ (𝟙_ _)).symm
      calc
        (𝟙 (𝟙_ _) ⊗ₘ τ.hom.app (𝟙_ _)) ≫ (e₁ ⊗ₘ 𝟙 (F₂.obj (𝟙_ _))) ≫
            Functor.LaxMonoidal.μ F₂ (𝟙_ _) (𝟙_ _) ≫ F₂.map (λ_ (𝟙_ _)).hom
          = ((𝟙 (𝟙_ _) ⊗ₘ τ.hom.app (𝟙_ _)) ≫ (e₁ ⊗ₘ 𝟙 (F₂.obj (𝟙_ _)))) ≫
              Functor.LaxMonoidal.μ F₂ (𝟙_ _) (𝟙_ _) ≫ F₂.map (λ_ (𝟙_ _)).hom := by
            simp only [Category.assoc]
        _ = (Functor.LaxMonoidal.ε F₁ ⊗ₘ 𝟙 (F₁.obj (𝟙_ _))) ≫
              ((τ.hom.app (𝟙_ _) ⊗ₘ τ.hom.app (𝟙_ _)) ≫ Functor.LaxMonoidal.μ F₂ (𝟙_ _) (𝟙_ _)) ≫
              F₂.map (λ_ (𝟙_ _)).hom := by
            rw [hL]; simp only [Category.assoc]
        _ = (Functor.LaxMonoidal.ε F₁ ⊗ₘ 𝟙 (F₁.obj (𝟙_ _))) ≫
              (Functor.LaxMonoidal.μ F₁ (𝟙_ _) (𝟙_ _) ≫ τ.hom.app (𝟙_ _ ⊗ 𝟙_ _)) ≫
              F₂.map (λ_ (𝟙_ _)).hom := by
            rw [← htensor (𝟙_ _) (𝟙_ _)]
        _ = (Functor.LaxMonoidal.ε F₁ ⊗ₘ 𝟙 (F₁.obj (𝟙_ _))) ≫
              Functor.LaxMonoidal.μ F₁ (𝟙_ _) (𝟙_ _) ≫ F₁.map (λ_ (𝟙_ _)).hom ≫
              τ.hom.app (𝟙_ _) := by
            simp only [Category.assoc, τ.hom.naturality]
        _ = ((Functor.LaxMonoidal.ε F₁ ⊗ₘ 𝟙 (F₁.obj (𝟙_ _))) ≫
              Functor.LaxMonoidal.μ F₁ (𝟙_ _) (𝟙_ _) ≫ F₁.map (λ_ (𝟙_ _)).hom) ≫
              τ.hom.app (𝟙_ _) := by
            simp only [Category.assoc]
        _ = (λ_ (F₁.obj (𝟙_ _))).hom ≫ τ.hom.app (𝟙_ _) := by
            rw [hlu₁]
        _ = (𝟙 (𝟙_ _) ⊗ₘ τ.hom.app (𝟙_ _)) ≫ (λ_ (F₂.obj (𝟙_ _))).hom := by
            rw [MonoidalCategory.id_tensorHom, MonoidalCategory.leftUnitor_naturality]
        _ = (𝟙 (𝟙_ _) ⊗ₘ τ.hom.app (𝟙_ _)) ≫ (e₂ ⊗ₘ 𝟙 (F₂.obj (𝟙_ _))) ≫
              Functor.LaxMonoidal.μ F₂ (𝟙_ _) (𝟙_ _) ≫ F₂.map (λ_ (𝟙_ _)).hom := by
            rw [hlu₂]
    have h2 : (e₁ ⊗ₘ 𝟙 (F₂.obj (𝟙_ _))) = (e₂ ⊗ₘ 𝟙 (F₂.obj (𝟙_ _))) := by
      have h1' := (cancel_epi (𝟙 (𝟙_ _) ⊗ₘ τ.hom.app (𝟙_ _))).1 h1
      have h1'' : ((e₁ ⊗ₘ 𝟙 (F₂.obj (𝟙_ _))) ≫ Functor.LaxMonoidal.μ F₂ (𝟙_ _) (𝟙_ _)) ≫
            F₂.map (λ_ (𝟙_ _)).hom =
          ((e₂ ⊗ₘ 𝟙 (F₂.obj (𝟙_ _))) ≫ Functor.LaxMonoidal.μ F₂ (𝟙_ _) (𝟙_ _)) ≫
            F₂.map (λ_ (𝟙_ _)).hom := by
        simpa only [Category.assoc] using h1'
      have h1''' := (cancel_mono (F₂.map (λ_ (𝟙_ _)).hom)).1 h1''
      exact (cancel_mono (Functor.LaxMonoidal.μ F₂ (𝟙_ _) (𝟙_ _))).1 h1'''
    have h3 : (e₁ ⊗ₘ 𝟙 (𝟙_ _)) ≫ (𝟙 (F₂.obj (𝟙_ _)) ⊗ₘ e₂) =
        (e₂ ⊗ₘ 𝟙 (𝟙_ _)) ≫ (𝟙 (F₂.obj (𝟙_ _)) ⊗ₘ e₂) := by
      calc
        (e₁ ⊗ₘ 𝟙 (𝟙_ _)) ≫ (𝟙 (F₂.obj (𝟙_ _)) ⊗ₘ e₂)
          = (𝟙 (𝟙_ _) ⊗ₘ e₂) ≫ (e₁ ⊗ₘ 𝟙 (F₂.obj (𝟙_ _))) := by
            rw [MonoidalCategory.tensorHom_comp_tensorHom,
              MonoidalCategory.tensorHom_comp_tensorHom,
              Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
        _ = (𝟙 (𝟙_ _) ⊗ₘ e₂) ≫ (e₂ ⊗ₘ 𝟙 (F₂.obj (𝟙_ _))) := by rw [h2]
        _ = (e₂ ⊗ₘ 𝟙 (𝟙_ _)) ≫ (𝟙 (F₂.obj (𝟙_ _)) ⊗ₘ e₂) := by
            rw [MonoidalCategory.tensorHom_comp_tensorHom,
              MonoidalCategory.tensorHom_comp_tensorHom]
            simp only [Category.id_comp, Category.comp_id]
    have h4 : e₁ ⊗ₘ 𝟙 (𝟙_ _) = e₂ ⊗ₘ 𝟙 (𝟙_ _) :=
      (cancel_mono (𝟙 (F₂.obj (𝟙_ _)) ⊗ₘ e₂)).1 h3
    have h5 : (ρ_ (𝟙_ (sliceQuotientObjects J A B d e))).hom ≫ e₁ =
        (ρ_ (𝟙_ (sliceQuotientObjects J A B d e))).hom ≫ e₂ := by
      have h4' := congrArg (· ≫ (ρ_ (F₂.obj (𝟙_ _))).hom) h4
      rw [MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id,
        MonoidalCategory.rightUnitor_naturality, MonoidalCategory.rightUnitor_naturality] at h4'
      exact h4'
    exact (cancel_epi (ρ_ (𝟙_ (sliceQuotientObjects J A B d e))).hom).1 h5
  -- Helper 2: Local extensionality on contracted product morphisms.
  have tensor_hom_ext : ∀ (c : C) (x y z : sliceQuotientObjects J A B d c),
      letI := M c;
      ∀ {φ ψ : x ⊗ y ⟶ z},
        (∀ (W : Over c) (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
          φ.toIso.hom.hom.hom.app (op W) (μ c x y W p q) =
            ψ.toIso.hom.hom.hom.app (op W) (μ c x y W p q)) →
        φ = ψ := by
    intro c x y z φ ψ htest
    let _ := M c
    apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
    ext X r
    have hS := (J.over c).intersection_covering (x.torsor.coversTop X.unop) (y.torsor.coversTop X.unop)
    apply (z.torsor.sheaf.property.isSheafFor _ hS).isSeparatedFor.ext
    rintro Z k ⟨⟨⟨X', ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y', ⟨q⟩⟩, ⟨j⟩⟩⟩
    change z.torsor.sheaf.obj.map k.op (φ.toIso.hom.hom.hom.app X r) =
      z.torsor.sheaf.obj.map k.op (ψ.toIso.hom.hom.hom.app X r)
    rw [← φ.toIso.hom.hom.hom.naturality_apply, ← ψ.toIso.hom.hom.hom.naturality_apply]
    let p' := x.torsor.sheaf.obj.map i.op p
    let q' := y.torsor.sheaf.obj.map j.op q
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over c)).obj (A.over c)).obj.obj (op Z))
      (μ c x y Z p' q') ((x ⊗ y).torsor.sheaf.obj.map k.op r)
    rw [← hg, φ.toIso.hom.map_smul, ψ.toIso.hom.map_smul]
    exact congrArg (g • ·) (htest Z p' q')
  -- Helper 3: Over.map equalities and QuotientObject equalities for id and comp.
  have over_eq : ∀ {c : C} {W₁ W₂ : Over c},
      W₁.left = W₂.left → HEq W₁.hom W₂.hom → W₁ = W₂ := by
    intro c ⟨l₁, ⟨r₁⟩, h₁⟩ ⟨l₂, ⟨r₂⟩, h₂⟩ hl hh
    cases r₁; cases r₂; subst hl; cases eq_of_heq hh; rfl
  have over_hom_heq : ∀ {c : C} {A₁ A₂ B₁ B₂ : Over c}
      (_ : A₁ = A₂) (_ : B₁ = B₂) (u : A₁ ⟶ B₁) (v : A₂ ⟶ B₂),
      HEq u.left v.left → HEq u v := by
    rintro c A₁ _ B₁ _ rfl rfl u v huv
    exact heq_of_eq (Over.OverMorphism.ext (eq_of_heq huv))
  have hOverId : ∀ c : C, Over.map (𝟙 c) = 𝟭 (Over c) := by
    intro c
    have hobj : ∀ W : Over c, (Over.map (𝟙 c)).obj W = W := fun W =>
      over_eq rfl (heq_of_eq (Category.comp_id W.hom))
    exact Functor.hext hobj (fun W₁ W₂ f => over_hom_heq (hobj W₁) (hobj W₂) _ _ HEq.rfl)
  have hOverComp : ∀ {c e k : C} (f : e ⟶ c) (g : k ⟶ e),
      Over.map (g ≫ f) = Over.map g ⋙ Over.map f := by
    intro c e k f g
    have hobj : ∀ W : Over k, (Over.map (g ≫ f)).obj W = (Over.map g ⋙ Over.map f).obj W := fun W =>
      over_eq rfl (heq_of_eq (Category.assoc W.hom g f).symm)
    exact Functor.hext hobj (fun W₁ W₂ φ => over_hom_heq (hobj W₁) (hobj W₂) _ _ HEq.rfl)
  have mulAction_eq : ∀ {G : Type w} [Monoid G] {α : Type w} (m₁ m₂ : MulAction G α),
      (∀ g a, @HSMul.hSMul G α α (@instHSMul G α m₁.toSMul) g a =
        @HSMul.hSMul G α α (@instHSMul G α m₂.toSMul) g a) → m₁ = m₂ := by
    intro G _ α m₁ m₂ h
    cases m₁ with
    | @mk sa₁ _ =>
      cases sa₁ with
      | @mk sm₁ _ =>
        cases sm₁ with
        | @mk s₁ =>
          cases m₂ with
          | @mk sa₂ _ =>
            cases sa₂ with
            | @mk sm₂ _ =>
              cases sm₂ with
              | @mk s₂ =>
                have hs : s₁ = s₂ := by funext g a; exact h g a
                subst hs
                rfl
  have sheaf_eq : ∀ {S : C} {P Q : Sheaf (J.over S) (Type w)}, P.obj = Q.obj → P = Q := by
    intro S P Q h
    cases P; cases Q
    simp only at h
    subst h
    rfl
  have torsor_eq : ∀ {c : C}
      {P Q : Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over c)).obj (A.over c))},
      P.sheaf = Q.sheaf →
      (∀ (W : (Over c)ᵒᵖ) (a : (A.over c).obj.obj W)
          (p : P.sheaf.obj.obj W) (q : Q.sheaf.obj.obj W),
        HEq p q →
        HEq (@HSMul.hSMul _ (P.sheaf.obj.obj W) _ (@instHSMul _ _ (P.mulAction W).toSMul)
              (abelianSheafToGrpSheafObjEquiv (A.over c) W (Multiplicative.ofAdd a)) p)
            (@HSMul.hSMul _ (Q.sheaf.obj.obj W) _ (@instHSMul _ _ (Q.mulAction W).toSMul)
              (abelianSheafToGrpSheafObjEquiv (A.over c) W (Multiplicative.ofAdd a)) q)) →
      P = Q := by
    intro c P Q hs hsmul
    cases P with
    | @mk sP mP _ _ _ =>
      cases Q with
      | @mk sQ mQ _ _ _ =>
        simp only at hs
        subst hs
        have hm : mP = mQ := by
          funext W
          apply mulAction_eq
          intro g p
          obtain ⟨a, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (A.over c) W).surjective g
          exact eq_of_heq (hsmul W a.toAdd p p HEq.rfl)
        subst hm
        rfl
  have qobj_eq : ∀ {c : C} {x y : sliceQuotientObjects J A B d c},
      x.torsor = y.torsor →
      (∀ (W : Over c) (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
        HEq p q → x.toB W p = y.toB W q) →
      x = y := by
    intro c x y ht hb
    cases x with
    | mk t₁ b₁ _ _ =>
      cases y with
      | mk t₂ b₂ _ _ =>
        simp only at ht
        subst ht
        have hB : b₁ = b₂ := by
          funext W p
          exact hb W p p HEq.rfl
        subst hB
        rfl
  have smul_heq : ∀ {S : C} (x : sliceQuotientObjects J A B d S)
      {W₁ W₂ : Over S} (_ : W₁ = W₂)
      (a₁ : (A.over S).obj.obj (op W₁)) (a₂ : (A.over S).obj.obj (op W₂))
      (p₁ : x.torsor.sheaf.obj.obj (op W₁)) (p₂ : x.torsor.sheaf.obj.obj (op W₂)),
      HEq a₁ a₂ → HEq p₁ p₂ →
      HEq (abelianSheafToGrpSheafObjEquiv (A.over S) (op W₁) (Multiplicative.ofAdd a₁) • p₁)
          (abelianSheafToGrpSheafObjEquiv (A.over S) (op W₂) (Multiplicative.ofAdd a₂) • p₂) := by
    rintro S x W₁ _ rfl a₁ a₂ p₁ p₂ ha hp
    cases eq_of_heq ha
    cases eq_of_heq hp
    rfl
  have toB_heq : ∀ {S : C} (x : sliceQuotientObjects J A B d S)
      {W₁ W₂ : Over S} (_ : W₁ = W₂)
      (p₁ : x.torsor.sheaf.obj.obj (op W₁)) (p₂ : x.torsor.sheaf.obj.obj (op W₂)),
      HEq p₁ p₂ → HEq (x.toB W₁ p₁) (x.toB W₂ p₂) := by
    rintro S x W₁ _ rfl p₁ p₂ hp
    cases eq_of_heq hp
    rfl
  have mu_heq : ∀ {S : C} (x y : sliceQuotientObjects J A B d S)
      {W₁ W₂ : Over S} (_ : W₁ = W₂)
      (p₁ : x.torsor.sheaf.obj.obj (op W₁)) (p₂ : x.torsor.sheaf.obj.obj (op W₂))
      (q₁ : y.torsor.sheaf.obj.obj (op W₁)) (q₂ : y.torsor.sheaf.obj.obj (op W₂)),
      HEq p₁ p₂ → HEq q₁ q₂ →
      (letI := M S; HEq (μ S x y W₁ p₁ q₁) (μ S x y W₂ p₂ q₂)) := by
    rintro S x y W₁ _ rfl p₁ p₂ q₁ q₂ hp hq
    cases eq_of_heq hp
    cases eq_of_heq hq
    rfl
  have over_eqToHom_left : ∀ {S : C} {W₁ W₂ : Over S} (h : W₁ = W₂),
      (eqToHom h).left = eqToHom (congrArg Comma.left h) := by
    rintro S W₁ _ rfl
    rfl
  have hObjId : ∀ (c : C) (x : sliceQuotientObjects J A B d c),
      (QuotientObject.pullbackFunctor J A B d (𝟙 c)).obj x = x := by
    intro c x
    have hSheaf : ((QuotientObject.pullbackFunctor J A B d (𝟙 c)).obj x).torsor.sheaf =
        x.torsor.sheaf := by
      apply sheaf_eq
      change (Over.map (𝟙 c)).op ⋙ x.torsor.sheaf.obj = x.torsor.sheaf.obj
      rw [hOverId c]
      exact Functor.id_comp x.torsor.sheaf.obj
    have hW : ∀ W : Over c, (Over.map (𝟙 c)).obj W = W := fun W =>
      congrArg (fun F : Over c ⥤ Over c => F.obj W) (hOverId c)
    refine qobj_eq (torsor_eq hSheaf ?_) ?_
    · intro W a p q hpq
      refine (heq_of_eq (Torsor.pullback_smul J A (𝟙 c) x.torsor W.unop a p)).trans ?_
      exact smul_heq x (hW W.unop) a a p q HEq.rfl hpq
    · intro W p q hpq
      exact eq_of_heq (toB_heq x (hW W) p q hpq)
  have hObjComp : ∀ {c e k : C} (f : e ⟶ c) (g : k ⟶ e) (x : sliceQuotientObjects J A B d c),
      (QuotientObject.pullbackFunctor J A B d (g ≫ f)).obj x =
        (QuotientObject.pullbackFunctor J A B d g).obj
          ((QuotientObject.pullbackFunctor J A B d f).obj x) := by
    intro c e k f g x
    have hSheaf : ((QuotientObject.pullbackFunctor J A B d (g ≫ f)).obj x).torsor.sheaf =
        ((QuotientObject.pullbackFunctor J A B d g).obj
          ((QuotientObject.pullbackFunctor J A B d f).obj x)).torsor.sheaf := by
      apply sheaf_eq
      change (Over.map (g ≫ f)).op ⋙ x.torsor.sheaf.obj =
        (Over.map g).op ⋙ (Over.map f).op ⋙ x.torsor.sheaf.obj
      rw [hOverComp f g]
      rfl
    have hW : ∀ W : Over k,
        (Over.map (g ≫ f)).obj W = (Over.map f).obj ((Over.map g).obj W) := fun W =>
      congrArg (fun F : Over k ⥤ Over c => F.obj W) (hOverComp f g)
    refine qobj_eq (torsor_eq hSheaf ?_) ?_
    · intro W a p q hpq
      refine (heq_of_eq (Torsor.pullback_smul J A (g ≫ f) x.torsor W.unop a p)).trans ?_
      refine HEq.trans ?_
        (heq_of_eq (Torsor.pullback_smul J A g (Torsor.pullback J A f x.torsor) W.unop a q)).symm
      refine HEq.trans ?_
        (heq_of_eq (Torsor.pullback_smul J A f x.torsor ((Over.map g).obj W.unop) a q)).symm
      exact smul_heq x (hW W.unop) a a p q HEq.rfl hpq
    · intro W p q hpq
      exact eq_of_heq (toB_heq x (hW W) p q hpq)
  have eqToHom_app : ∀ {S : C} {x y : sliceQuotientObjects J A B d S} (h : x = y)
      (W : (Over S)ᵒᵖ) (p : x.torsor.sheaf.obj.obj W),
      HEq ((eqToHom h).toIso.hom.hom.hom.app W p) p := by
    intro S x y h W p
    subst h
    rfl
  have map_over_eqToHom : ∀ {S : C} (P : Sheaf (J.over S) (Type w))
      {W₁ W₂ : Over S} (h : W₁ = W₂) (p : P.obj.obj (op W₂)),
      HEq (P.obj.map (eqToHom h).op p) p := by
    intro S P W₁ W₂ h p
    subst h
    simp
  have hIsoId : ∀ (c : C) (x : sliceQuotientObjects J A B d c),
      (QuotientObject.pullbackIdIso J A B d c).hom.app x = eqToHom (hObjId c x) := by
    intro c x
    apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
    rw [QuotientObject.pullbackIdIso_hom_app_sheaf]
    ext W p
    change (((J.overMapPullbackId (Type w) c).hom.app x.torsor.sheaf).hom.app W) p =
      ((eqToHom (hObjId c x)).toIso.hom.hom.hom.app W) p
    rw [GrothendieckTopology.overMapPullbackId_hom_app_hom_app]
    have hW : W.unop = (Over.map (𝟙 c)).obj W.unop :=
      (congrArg (fun F : Over c ⥤ Over c => F.obj W.unop) (hOverId c)).symm
    have hmap : (Over.mapId c).inv.app W.unop = eqToHom hW := by
      apply Over.OverMorphism.ext
      rw [over_eqToHom_left hW]
      rfl
    rw [hmap]
    exact eq_of_heq ((map_over_eqToHom x.torsor.sheaf hW p).trans
      (eqToHom_app (hObjId c x) W p).symm)
  have hIsoComp : ∀ {c e k : C} (f : e ⟶ c) (g : k ⟶ e) (x : sliceQuotientObjects J A B d c),
      (QuotientObject.pullbackCompIso J A B d g f).hom.app x = eqToHom (hObjComp f g x) := by
    intro c e k f g x
    apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
    rw [QuotientObject.pullbackCompIso_hom_app_sheaf]
    ext W p
    change (((J.overMapPullbackComp (Type w) g f).inv.app x.torsor.sheaf).hom.app W) p =
      ((eqToHom (hObjComp f g x)).toIso.hom.hom.hom.app W) p
    rw [GrothendieckTopology.overMapPullbackComp_inv_app_hom_app]
    have hW : (Over.map f).obj ((Over.map g).obj W.unop) = (Over.map (g ≫ f)).obj W.unop :=
      (congrArg (fun F : Over k ⥤ Over c => F.obj W.unop) (hOverComp f g)).symm
    have hmap : (Over.mapComp g f).inv.app W.unop = eqToHom hW := by
      apply Over.OverMorphism.ext
      rw [over_eqToHom_left hW]
      rfl
    rw [hmap]
    exact eq_of_heq ((map_over_eqToHom x.torsor.sheaf hW p).trans
      (eqToHom_app (hObjComp f g x) W p).symm)
  have eqToHom_tensor_mu : ∀ {S : C} {x x' y y' : sliceQuotientObjects J A B d S}
      (hx : x = x') (hy : y = y') (W : Over S)
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W))
      (p' : x'.torsor.sheaf.obj.obj (op W)) (q' : y'.torsor.sheaf.obj.obj (op W)),
      HEq p p' → HEq q q' →
      (letI := M S;
        (eqToHom hx ⊗ₘ eqToHom hy).toIso.hom.hom.hom.app (op W) (μ S x y W p q)) =
        μ S x' y' W p' q' := by
    intro S x x' y y' hx hy W p q p' q' hp hq
    subst hx; subst hy
    cases eq_of_heq hp; cases eq_of_heq hq
    let _ := M S
    simp only [eqToHom_refl, MonoidalCategory.id_tensorHom_id]
    rfl
  constructor
  · intro c
    let _ := M c
    let _ := Fmon (𝟙 c)
    change NatTrans.IsMonoidal (QuotientObject.pullbackIdIso J A B d c).hom
    refine isMonoidal_of_tensor (QuotientObject.pullbackIdIso J A B d c) ?_
    intro x y
    apply tensor_hom_ext c
    intro W p q
    have hLHS :
        (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B d (𝟙 c)) x y ≫
          (QuotientObject.pullbackIdIso J A B d c).hom.app (x ⊗ y)).toIso.hom.hom.hom.app (op W)
            (μ c _ _ W p q) =
        ((eqToHom (hObjId c (x ⊗ y))).toIso.hom.hom.hom.app (op W))
          (μ c x y ((Over.map (𝟙 c)).obj W) p q) := by
      rw [hIsoId c (x ⊗ y)]
      exact congrArg ((eqToHom (hObjId c (x ⊗ y))).toIso.hom.hom.hom.app (op W))
        (hFmon (𝟙 c) x y W p q)
    let p' : x.torsor.sheaf.obj.obj (op W) :=
      (eqToHom (hObjId c x)).toIso.hom.hom.hom.app (op W) p
    let q' : y.torsor.sheaf.obj.obj (op W) :=
      (eqToHom (hObjId c y)).toIso.hom.hom.hom.app (op W) q
    have hp : HEq p p' := (eqToHom_app (hObjId c x) (op W) p).symm
    have hq : HEq q q' := (eqToHom_app (hObjId c y) (op W) q).symm
    have hRHS :
        (((QuotientObject.pullbackIdIso J A B d c).hom.app x ⊗ₘ
          (QuotientObject.pullbackIdIso J A B d c).hom.app y) ≫
          Functor.LaxMonoidal.μ (𝟭 _) x y).toIso.hom.hom.hom.app (op W) (μ c _ _ W p q) =
        μ c x y W p' q' := by
      rw [hIsoId c x, hIsoId c y, Functor.LaxMonoidal.id_μ, Category.comp_id]
      exact eqToHom_tensor_mu (hObjId c x) (hObjId c y) W p q p' q' hp hq
    rw [hLHS, hRHS]
    apply eq_of_heq
    refine (eqToHom_app (hObjId c (x ⊗ y)) (op W) _).trans ?_
    exact mu_heq x y (congrArg (fun F : Over c ⥤ Over c => F.obj W) (hOverId c)) p p' q q' hp hq
  · intro c e k f g
    let _ := M c
    let _ := M e
    let _ := M k
    let _ := Fmon f
    let _ := Fmon g
    let _ := Fmon (g ≫ f)
    change NatTrans.IsMonoidal (QuotientObject.pullbackCompIso J A B d g f).hom
    refine isMonoidal_of_tensor (QuotientObject.pullbackCompIso J A B d g f) ?_
    intro x y
    apply tensor_hom_ext k
    intro W p q
    have hLHS :
        (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B d (g ≫ f)) x y ≫
          (QuotientObject.pullbackCompIso J A B d g f).hom.app (x ⊗ y)).toIso.hom.hom.hom.app
            (op W) (μ k _ _ W p q) =
        ((eqToHom (hObjComp f g (x ⊗ y))).toIso.hom.hom.hom.app (op W))
          (μ c x y ((Over.map (g ≫ f)).obj W) p q) := by
      rw [hIsoComp f g (x ⊗ y)]
      exact congrArg ((eqToHom (hObjComp f g (x ⊗ y))).toIso.hom.hom.hom.app (op W))
        (hFmon (g ≫ f) x y W p q)
    let p' : ((QuotientObject.pullbackFunctor J A B d f).obj x).torsor.sheaf.obj.obj
        (op ((Over.map g).obj W)) :=
      (eqToHom (hObjComp f g x)).toIso.hom.hom.hom.app (op W) p
    let q' : ((QuotientObject.pullbackFunctor J A B d f).obj y).torsor.sheaf.obj.obj
        (op ((Over.map g).obj W)) :=
      (eqToHom (hObjComp f g y)).toIso.hom.hom.hom.app (op W) q
    have hp : HEq p p' := (eqToHom_app (hObjComp f g x) (op W) p).symm
    have hq : HEq q q' := (eqToHom_app (hObjComp f g y) (op W) q).symm
    have hRHS :
        (((QuotientObject.pullbackCompIso J A B d g f).hom.app x ⊗ₘ
          (QuotientObject.pullbackCompIso J A B d g f).hom.app y) ≫
          Functor.LaxMonoidal.μ
            (QuotientObject.pullbackFunctor J A B d f ⋙
              QuotientObject.pullbackFunctor J A B d g) x y).toIso.hom.hom.hom.app (op W)
            (μ k _ _ W p q) =
        μ c x y ((Over.map f).obj ((Over.map g).obj W)) p' q' := by
      rw [hIsoComp f g x, hIsoComp f g y, Functor.LaxMonoidal.comp_μ]
      change ((QuotientObject.pullbackFunctor J A B d g).map
          (Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B d f) x y)).toIso.hom.hom.hom.app
            (op W)
          ((Functor.LaxMonoidal.μ (QuotientObject.pullbackFunctor J A B d g)
            ((QuotientObject.pullbackFunctor J A B d f).obj x)
            ((QuotientObject.pullbackFunctor J A B d f).obj y)).toIso.hom.hom.hom.app (op W)
            (((eqToHom (hObjComp f g x) ⊗ₘ eqToHom (hObjComp f g y))).toIso.hom.hom.hom.app
              (op W) (μ k _ _ W p q))) = _
      rw [eqToHom_tensor_mu (hObjComp f g x) (hObjComp f g y) W p q p' q' hp hq,
        hFmon g ((QuotientObject.pullbackFunctor J A B d f).obj x)
          ((QuotientObject.pullbackFunctor J A B d f).obj y) W p' q']
      exact hFmon f x y ((Over.map g).obj W) p' q'
    rw [hLHS, hRHS]
    apply eq_of_heq
    refine (eqToHom_app (hObjComp f g (x ⊗ y)) (op W) _).trans ?_
    exact mu_heq x y (congrArg (fun F : Over k ⥤ Over c => F.obj W) (hOverComp f g)) p p' q q' hp hq

end HodgeAtoms.Stack
