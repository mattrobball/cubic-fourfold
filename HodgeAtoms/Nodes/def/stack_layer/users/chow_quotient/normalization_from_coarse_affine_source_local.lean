module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.closed_substack_over
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import TauCeti.RingTheory.Etale.Normal
import TauCeti.RingTheory.Flat.IntegrallyClosed
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The local properties of a descended normalization source `ν : S ⟶ W` of an integral closed
substack `W` over `Spec K`, given that the base change of `ν` to an étale atlas `p : h_U ⟶ W` is
represented by a normal scheme `U'` over `U` which becomes an isomorphism over a dense open `U₀`:
every étale chart of `S` is normal, and `ν` is an isomorphism after base change to `U₀`. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_local"]
theorem normalization_from_coarse_affine_source_local (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (S : StackOver (Spec (CommRingCat.of K))) (sourceWhole : IntegralClosedSubstack S)
    (_htop : sourceWhole.W.objects.prop = ⊤)
    (ν : StackOver.Hom S (W.W.toStackOver X))
    (_hfin : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q' : Z ⟶ yoneda.obj T) =>
        ∃ (Ux : Scheme.{u}) (e : yoneda.obj Ux ≅ Z),
          IsFinite (yoneda.preimage (e.hom ≫ q'))) ν.left)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (U' : Scheme.{u}) (q : U' ⟶ U)
    (hqNorm : IsNormalScheme U')
    (R : SpaceRep ν.left p)
    (hRiso : ∃ e : yoneda.obj U' ≅ R.space, yoneda.map q = e.hom ≫ R.toBase)
    (U₀ : Scheme.{u}) (ι : U₀ ⟶ U)
    (hιOpen : IsOpenImmersion ι) (hιDense : DenseRange ι)
    (hqIso : IsIso (Limits.pullback.fst (f := ι) (g := q))) :
    (∀ (Ux : Scheme.{u})
      (pp : (schemeStack Ux).toSchPseudofunctor.StrongTrans S.X.toSchPseudofunctor),
        IsRepresentableWith (HoldsViaSome @Etale) pp → IsNormalScheme Ux) ∧
      ∃ (Ub : Scheme.{u})
        (pb : (schemeStack Ub).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor),
        IsRepresentableWith (HoldsViaSome @Etale) pb ∧
        IsRepresentableWith (HoldsViaSome @Surjective) pb ∧
        ∃ (Ub₀ : Scheme.{u}) (ib : Ub₀ ⟶ Ub),
          IsOpenImmersion ib ∧ DenseRange ib ∧
          ∃ Rb : SpaceRep ν.left
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ib)).vcomp pb),
            IsIso Rb.toBase := by
  obtain ⟨e, he⟩ := hRiso
  -- Part 1: Build an étale surjective morphism `ph : h_{U'} ⟶ S` by base-changing `p` along `ν`.
  have hAtlas :
      ∃ (ph : (schemeStack U').toSchPseudofunctor.StrongTrans S.X.toSchPseudofunctor),
        IsRepresentableWith (HoldsViaSome @Etale) ph ∧
          IsRepresentableWith (HoldsViaSome @Surjective) ph := by
    let φ := R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left p)
    have hφEt : IsRepresentableWith (HoldsViaSome @Etale) φ :=
      R.firstProjection_isRepresentableWith _hfin.1 hpEt
    have hφSurj : IsRepresentableWith (HoldsViaSome @Surjective) φ :=
      R.firstProjection_isRepresentableWith _hfin.1 hpSurj
    let eBicat : Bicategory.Equivalence
        (schemeStack U').toSchPseudofunctor (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) := by
      let mapHom : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U') ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
        HodgeAtoms.Stack.ofPresheafHom e.hom
      let mapInv : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U') :=
        HodgeAtoms.Stack.ofPresheafHom e.inv
      let unit : 𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U')) ≅ mapHom ≫ mapInv :=
        Pseudofunctor.StrongTrans.isoMk
          (fun b => Cat.Hom.isoMk <| NatIso.ofComponents
            (fun s => eqToIso (congrArg (fun r => ULift.up (Discrete.mk r)) (by
              have h : e.inv.app b.as (e.hom.app b.as s.down.as) = s.down.as := by simp
              exact h.symm)))
            (fun _ => Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _))
          (fun _ => by ext s; exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _)
      let counit : mapInv ≫ mapHom ≅ 𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
        Pseudofunctor.StrongTrans.isoMk
          (fun b => Cat.Hom.isoMk <| NatIso.ofComponents
            (fun s => eqToIso (congrArg (fun r => ULift.up (Discrete.mk r)) (by
              have h : e.hom.app b.as (e.inv.app b.as s.down.as) = s.down.as := by simp
              exact h)))
            (fun _ => Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _))
          (fun _ => by ext s; exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _)
      exact Bicategory.Equivalence.mkOfAdjointifyCounit unit counit
    refine ⟨eBicat.hom.vcomp φ,
      IsRepresentableWith.comp_equivalence eBicat hφEt,
      IsRepresentableWith.comp_equivalence eBicat hφSurj⟩
  -- Part 2: Étale ascent and descent of normality for schemes.
  have hNormEtale : ∀ {A B : Scheme.{u}} (f : A ⟶ B) [Etale f],
      IsNormalScheme B → IsNormalScheme A := by
    intro A B f _ hB
    rw [isNormalScheme_iff_forall_exists_affineOpens]
    intro x
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      B.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      A.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.is_open'.preimage f.continuous)
    refine ⟨⟨V, hV⟩, hxV, ?_⟩
    have hfEt : (f.appLE U V hVU).hom.Etale :=
      HasRingHomProperty.appLE @Etale f ‹Etale f› ⟨U, hU⟩ ⟨V, hV⟩ hVU
    algebraize [(f.appLE U V hVU).hom]
    have : _root_.Algebra.Etale Γ(B, U) Γ(A, V) := RingHom.etale_algebraMap.mp hfEt
    have hBU : IsNormalScheme (Spec Γ(B, U)) :=
      isNormalScheme_iff_forall_affineOpens.mp hB ⟨U, hU⟩
    rw [isNormalScheme_Spec_iff_forall_localization] at hBU ⊢
    exact TauCeti.Algebra.Etale.forall_isDomain_and_isIntegrallyClosed hBU
  have hNormDescent : ∀ {A B : Scheme.{u}} (f : A ⟶ B) [Etale f] [Surjective f],
      IsNormalScheme A → IsNormalScheme B := by
    intro A B f _ _ hA
    rw [isNormalScheme_iff_forall_stalk]
    intro y
    obtain ⟨x, rfl⟩ := f.surjective y
    let := (f.stalkMap x).hom.toAlgebra
    have := Scheme.Hom.isLocalHom_stalkMap_toAlgebra f x
    have : Module.Flat (B.presheaf.stalk (f x)) (A.presheaf.stalk x) := Flat.stalkMap f x
    have : Module.FaithfullyFlat (B.presheaf.stalk (f x)) (A.presheaf.stalk x) :=
      Module.FaithfullyFlat.of_flat_of_isLocalHom
    exact ⟨IsDomain.of_faithfulSMul (B.presheaf.stalk (f x)) (A.presheaf.stalk x),
      TauCeti.IsIntegrallyClosed.of_faithfullyFlat (B.presheaf.stalk (f x)) (A.presheaf.stalk x)⟩
  -- Helper: morphisms in fibres of `CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}` are subsingletons (discrete categories).
  have hSub : ∀ {H : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} H).obj ⟨b⟩} (f g : x ⟶ y), f = g := by
    intro H b x y f g
    cases f; cases g; rfl
  -- Helper: formula for `.iso.hom` of `TauCeti.Stack.twoFiberProduct.map`.
  have twoFibre_iso_hom : ∀ {F₁ G₁ H₁ : SchPseudofunctor.{u}} (f₁ : F₁ ⟶ G₁) (g₁ : H₁ ⟶ G₁)
      {b₀ b₁ : Scheme.{u}ᵒᵖ} (v : b₀ ⟶ b₁)
      (z : Limits.CategoricalPullback (f₁.app ⟨b₀⟩).toFunctor (g₁.app ⟨b₀⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f₁ g₁ v).obj z).iso.hom =
        (f₁.naturality v.toLoc).hom.toNatTrans.app z.fst ≫
          (G₁.map v.toLoc).toFunctor.map z.iso.hom ≫
            (g₁.naturality v.toLoc).inv.toNatTrans.app z.snd := by
    intro F₁ G₁ H₁ f₁ g₁ b₀ b₁ v z
    rfl
  -- Part 3: Assemble the two conclusions.
  refine ⟨?_, ?_⟩
  · obtain ⟨ph, hphEt, hphSurj⟩ := hAtlas
    intro Ux pp hppEt
    -- Helper: two `SpaceRep`s of the same 2-fibre product have isomorphic spaces over the base.
    have hSpaceRepIso : ∀ {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
        {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R₁ R₂ : SpaceRep f t),
        ∃ e₁₂ : R₁.space ≅ R₂.space, e₁₂.hom ≫ R₂.toBase = R₁.toBase := by
      intro F G f T t R₁ R₂
      have hobjEq : ∀ {H : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ} {x y : H.obj b},
          Nonempty ((show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} H).obj ⟨b⟩ from ⟨⟨x⟩⟩) ≅
            (show (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} H).obj ⟨b⟩ from ⟨⟨y⟩⟩)) → x = y := by
        intro H b x y ⟨α⟩
        exact Discrete.eq_of_hom α.hom
      have hFunIso : ∀ (S₁ S₂ : SpaceRep f t),
          ∃ φ : S₁.space ⟶ S₂.space,
            (∀ (b : Scheme.{u}ᵒᵖ) (x : S₁.space.obj b),
              Nonempty ((S₂.equiv b).obj ⟨⟨φ.app b x⟩⟩ ≅ (S₁.equiv b).obj ⟨⟨x⟩⟩)) := by
        intro S₁ S₂
        have := S₁.isEquivalence
        have := S₂.isEquivalence
        let φapp (b : Scheme.{u}ᵒᵖ) (x : S₁.space.obj b) : S₂.space.obj b :=
          ((S₂.equiv b).inv.obj ((S₁.equiv b).obj ⟨⟨x⟩⟩)).down.as
        have hφiso : ∀ (b : Scheme.{u}ᵒᵖ) (x : S₁.space.obj b),
            Nonempty ((S₂.equiv b).obj ⟨⟨φapp b x⟩⟩ ≅ (S₁.equiv b).obj ⟨⟨x⟩⟩) := by
          intro b x
          have h1 : (⟨⟨φapp b x⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S₂.space).obj ⟨b⟩) =
              (S₂.equiv b).inv.obj ((S₁.equiv b).obj ⟨⟨x⟩⟩) := by
            dsimp only [φapp]
            cases ((S₂.equiv b).inv.obj ((S₁.equiv b).obj ⟨⟨x⟩⟩)) with
            | up d => cases d with | mk v => rfl
          exact ⟨(S₂.equiv b).mapIso (eqToIso h1) ≪≫
            (S₂.equiv b).asEquivalence.counitIso.app ((S₁.equiv b).obj ⟨⟨x⟩⟩)⟩
        refine ⟨{ app := fun b => TypeCat.ofHom (φapp b), naturality := fun b b' u => ?_ }, hφiso⟩
        ext x
        obtain ⟨α₁⟩ := hφiso b x
        obtain ⟨α₂⟩ := hφiso b' (S₁.space.map u x)
        have hEq : Nonempty ((S₂.equiv b').obj ⟨⟨φapp b' (S₁.space.map u x)⟩⟩ ≅
            (S₂.equiv b').obj ⟨⟨S₂.space.map u (φapp b x)⟩⟩) :=
          ⟨α₂ ≪≫ (S₁.naturality u).app ⟨⟨x⟩⟩ ≪≫
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t u).mapIso α₁.symm ≪≫
            ((S₂.naturality u).app ⟨⟨φapp b x⟩⟩).symm⟩
        obtain ⟨β⟩ := hEq
        exact hobjEq ⟨(S₂.equiv b').asEquivalence.unitIso.app _ ≪≫
          (S₂.equiv b').inv.mapIso β ≪≫ ((S₂.equiv b').asEquivalence.unitIso.app _).symm⟩
      obtain ⟨φ, hφ⟩ := hFunIso R₁ R₂
      obtain ⟨ψ, hψ⟩ := hFunIso R₂ R₁
      have := R₁.isEquivalence
      have := R₂.isEquivalence
      have hφψ : φ ≫ ψ = 𝟙 R₁.space := by
        ext b x
        obtain ⟨α₁⟩ := hφ b x
        obtain ⟨α₂⟩ := hψ b (φ.app b x)
        have β : (R₁.equiv b).obj ⟨⟨ψ.app b (φ.app b x)⟩⟩ ≅ (R₁.equiv b).obj ⟨⟨x⟩⟩ := α₂ ≪≫ α₁
        exact hobjEq ⟨(R₁.equiv b).asEquivalence.unitIso.app _ ≪≫
          (R₁.equiv b).inv.mapIso β ≪≫ ((R₁.equiv b).asEquivalence.unitIso.app _).symm⟩
      have hψφ : ψ ≫ φ = 𝟙 R₂.space := by
        ext b y
        obtain ⟨α₁⟩ := hψ b y
        obtain ⟨α₂⟩ := hφ b (ψ.app b y)
        have β : (R₂.equiv b).obj ⟨⟨φ.app b (ψ.app b y)⟩⟩ ≅ (R₂.equiv b).obj ⟨⟨y⟩⟩ := α₂ ≪≫ α₁
        exact hobjEq ⟨(R₂.equiv b).asEquivalence.unitIso.app _ ≪≫
          (R₂.equiv b).inv.mapIso β ≪≫ ((R₂.equiv b).asEquivalence.unitIso.app _).symm⟩
      refine ⟨Iso.mk φ ψ hφψ hψφ, ?_⟩
      ext b x
      obtain ⟨α⟩ := hφ b x
      change pt (yoneda.obj T) ((R₂.equiv b).obj ⟨⟨φ.app b x⟩⟩).snd =
        pt (yoneda.obj T) ((R₁.equiv b).obj ⟨⟨x⟩⟩).snd
      exact hom_eq (yoneda.obj T) α.hom.snd
    -- Helper: swapping the two factors of a 2-fibre product gives an iso of representing spaces.
    have hSpaceRepSwap : ∀ {G : SchPseudofunctor.{u}} {T₁ T₂ : Scheme.{u}}
        {t₁ : (schemeStack T₁).toSchPseudofunctor.StrongTrans G}
        {t₂ : (schemeStack T₂).toSchPseudofunctor.StrongTrans G}
        (R₁ : SpaceRep t₁ t₂) (R₂ : SpaceRep t₂ t₁),
        Nonempty (R₁.space ≅ R₂.space) := by
      intro G T₁ T₂ t₁ t₂ R₁ R₂
      let swapFun (b : Scheme.{u}ᵒᵖ) :
          Limits.CategoricalPullback (t₁.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor ⥤
            Limits.CategoricalPullback (t₂.app ⟨b⟩).toFunctor (t₁.app ⟨b⟩).toFunctor :=
        { obj := fun c => ⟨c.snd, c.fst, c.iso.symm⟩
          map := fun φ => ⟨φ.snd, φ.fst, by
            dsimp only [Iso.symm_hom]
            rw [Iso.comp_inv_eq, Category.assoc, φ.w, Iso.inv_hom_id_assoc]⟩
          map_id := fun _ => by apply Limits.CategoricalPullback.hom_ext <;> rfl
          map_comp := fun _ _ => by apply Limits.CategoricalPullback.hom_ext <;> rfl }
      have hswapNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
          TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t₁ t₂ u ⋙ swapFun b' ≅ swapFun b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t₂ t₁ u := by
        intro b b' u
        refine NatIso.ofComponents (fun c => Limits.CategoricalPullback.mkIso
          (Iso.refl _) (Iso.refl _) ?_) (fun φ => by
            apply Limits.CategoricalPullback.hom_ext <;>
              exact (Category.comp_id _).trans (Category.id_comp _).symm)
        dsimp only [Functor.comp_obj, swapFun, Iso.refl_hom, Iso.symm_hom]
        erw [(t₂.app ⟨b'⟩).toFunctor.map_id, (t₁.app ⟨b'⟩).toFunctor.map_id,
          Category.id_comp, Category.comp_id]
        have e1 : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t₁ t₂ u).obj c).iso.inv =
            (t₂.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
              (G.map u.toLoc).toFunctor.map c.iso.inv ≫
                (t₁.naturality u.toLoc).inv.toNatTrans.app c.fst := by
          have h2 : (t₂.naturality u.toLoc).inv.toNatTrans.app c.snd ≫
              (t₂.naturality u.toLoc).hom.toNatTrans.app c.snd = 𝟙 _ :=
            Cat.Hom.inv_hom_id_toNatTrans_app (t₂.naturality u.toLoc) c.snd
          have h3 : (t₁.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
              (t₁.naturality u.toLoc).inv.toNatTrans.app c.fst = 𝟙 _ :=
            Cat.Hom.hom_inv_id_toNatTrans_app (t₁.naturality u.toLoc) c.fst
          have hprod : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t₁ t₂ u).obj c).iso.hom ≫
              ((t₂.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
                (G.map u.toLoc).toFunctor.map c.iso.inv ≫
                  (t₁.naturality u.toLoc).inv.toNatTrans.app c.fst) = 𝟙 _ := by
            refine (congrArg (· ≫ _) (twoFibre_iso_hom t₁ t₂ u c)).trans ?_
            change ((t₁.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
                (G.map u.toLoc).toFunctor.map c.iso.hom ≫
                  (t₂.naturality u.toLoc).inv.toNatTrans.app c.snd) ≫
              (t₂.naturality u.toLoc).hom.toNatTrans.app c.snd ≫
                (G.map u.toLoc).toFunctor.map c.iso.inv ≫
                  (t₁.naturality u.toLoc).inv.toNatTrans.app c.fst =
              𝟙 (((schemeStack T₁).toSchPseudofunctor.map u.toLoc ≫ t₁.app ⟨b'⟩).toFunctor.obj c.fst)
            simp only [Category.assoc]
            rw [← Category.assoc ((t₂.naturality u.toLoc).inv.toNatTrans.app c.snd), h2,
              Category.id_comp, ← Category.assoc ((G.map u.toLoc).toFunctor.map c.iso.hom),
              ← Functor.map_comp, Iso.hom_inv_id, (G.map u.toLoc).toFunctor.map_id,
              Category.id_comp, h3]
          exact (cancel_epi ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} t₁ t₂ u).obj c).iso.hom).1
            ((Iso.hom_inv_id _).trans hprod.symm)
        have e2 := twoFibre_iso_hom t₂ t₁ u ⟨c.snd, c.fst, c.iso.symm⟩
        exact e2.trans e1.symm
      let R₁' : SpaceRep t₂ t₁ :=
        { space := R₁.space
          isAlgebraicSpace := R₁.isAlgebraicSpace
          equiv := fun b => R₁.equiv b ⋙ swapFun b
          isEquivalence := fun b => by
            have := R₁.isEquivalence b
            let swapInv : Limits.CategoricalPullback (t₂.app ⟨b⟩).toFunctor (t₁.app ⟨b⟩).toFunctor ⥤
                Limits.CategoricalPullback (t₁.app ⟨b⟩).toFunctor (t₂.app ⟨b⟩).toFunctor :=
              { obj := fun c => ⟨c.snd, c.fst, c.iso.symm⟩
                map := fun φ => ⟨φ.snd, φ.fst, by
                  dsimp only [Iso.symm_hom]
                  rw [Iso.comp_inv_eq, Category.assoc, φ.w, Iso.inv_hom_id_assoc]⟩
                map_id := fun _ => by apply Limits.CategoricalPullback.hom_ext <;> rfl
                map_comp := fun _ _ => by apply Limits.CategoricalPullback.hom_ext <;> rfl }
            have : (swapFun b).IsEquivalence :=
              Functor.IsEquivalence.mk' swapInv
                (NatIso.ofComponents (fun c => Limits.CategoricalPullback.mkIso
                  (Iso.refl _) (Iso.refl _) (by simp [swapFun, swapInv]))
                  (fun _ => by apply Limits.CategoricalPullback.hom_ext <;> simp [swapFun, swapInv]))
                (NatIso.ofComponents (fun c => Limits.CategoricalPullback.mkIso
                  (Iso.refl _) (Iso.refl _) (by simp [swapFun, swapInv]))
                  (fun _ => by apply Limits.CategoricalPullback.hom_ext <;> simp [swapFun, swapInv]))
            infer_instance
          naturality := fun u =>
            (Functor.associator _ _ _).symm ≪≫
              Functor.isoWhiskerRight (R₁.naturality u) (swapFun _) ≪≫
              Functor.associator _ _ _ ≪≫
              Functor.isoWhiskerLeft (R₁.equiv _) (hswapNat u) ≪≫
              (Functor.associator _ _ _).symm }
      obtain ⟨e, _⟩ := hSpaceRepIso R₁' R₂
      exact ⟨e⟩
    -- Obtain representations and étale presentations for `ph ×_S pp`.
    obtain ⟨R₁, ⟨π₁, hπ₁Surj⟩⟩ := hphSurj.2.2 Ux pp
    obtain ⟨R₂, ⟨π₂, hπ₂Et⟩⟩ := hphEt.2.2 Ux pp
    obtain ⟨R₃, ⟨π₃, hπ₃Et⟩⟩ := hppEt.2.2 U' ph
    obtain ⟨e₁₂, he₁₂⟩ := hSpaceRepIso R₁ R₂
    obtain ⟨e₂₃⟩ := hSpaceRepSwap R₂ R₃
    -- Step 1: `π₃.U ⟶ U'` is étale, so `π₃.U` is normal.
    have : Etale (yoneda.preimage (π₃.a ≫ R₃.toBase)) := hπ₃Et
    have hN3 : IsNormalScheme π₃.U := hNormEtale (yoneda.preimage (π₃.a ≫ R₃.toBase)) hqNorm
    -- Step 2: Pull back `π₂` and `π₃` over `R₃.space` to transfer normality from `π₃.U` to `π₂.U`.
    let a₂₃ : yoneda.obj π₂.U ⟶ R₃.space := π₂.a ≫ e₂₃.hom
    have ha₂₃ : Spaces.EtaleAtlas a₂₃ := π₂.isEtaleAtlas.comp_iso e₂₃
    have : Etale (ha₂₃.relativelyRepresentable.snd π₃.a) := ha₂₃.etale_snd π₃.a
    have hN23 := hNormEtale (ha₂₃.relativelyRepresentable.snd π₃.a) hN3
    have : Etale (ha₂₃.relativelyRepresentable.fst' π₃.a) :=
      π₃.isEtaleAtlas.etale.2 a₂₃ (yoneda.map (ha₂₃.relativelyRepresentable.snd π₃.a))
        (ha₂₃.relativelyRepresentable.fst' π₃.a)
        (ha₂₃.relativelyRepresentable.isPullback' π₃.a).flip
    have : Surjective (ha₂₃.relativelyRepresentable.fst' π₃.a) :=
      π₃.isEtaleAtlas.surjective.2 a₂₃ (yoneda.map (ha₂₃.relativelyRepresentable.snd π₃.a))
        (ha₂₃.relativelyRepresentable.fst' π₃.a)
        (ha₂₃.relativelyRepresentable.isPullback' π₃.a).flip
    have hN2 : IsNormalScheme π₂.U := hNormDescent (ha₂₃.relativelyRepresentable.fst' π₃.a) hN23
    -- Step 3: Pull back `π₁` and `π₂` over `R₂.space` to get an étale surjection to `Ux`.
    let a₁₂ : yoneda.obj π₁.U ⟶ R₂.space := π₁.a ≫ e₁₂.hom
    have ha₁₂ : Spaces.EtaleAtlas a₁₂ := π₁.isEtaleAtlas.comp_iso e₁₂
    have : Etale (ha₁₂.relativelyRepresentable.snd π₂.a) := ha₁₂.etale_snd π₂.a
    have hN12 := hNormEtale (ha₁₂.relativelyRepresentable.snd π₂.a) hN2
    have : Surjective (ha₁₂.relativelyRepresentable.fst' π₂.a) :=
      π₂.isEtaleAtlas.surjective.2 a₁₂ (yoneda.map (ha₁₂.relativelyRepresentable.snd π₂.a))
        (ha₁₂.relativelyRepresentable.fst' π₂.a)
        (ha₁₂.relativelyRepresentable.isPullback' π₂.a).flip
    let f₁ : π₁.U ⟶ Ux := yoneda.preimage (π₁.a ≫ R₁.toBase)
    let f₂ : π₂.U ⟶ Ux := yoneda.preimage (π₂.a ≫ R₂.toBase)
    have : Surjective f₁ := hπ₁Surj
    have : Etale f₂ := hπ₂Et
    let f := ha₁₂.relativelyRepresentable.snd π₂.a ≫ f₂
    have hf_eq : f = ha₁₂.relativelyRepresentable.fst' π₂.a ≫ f₁ := by
      apply yoneda.map_injective
      calc yoneda.map f
          = yoneda.map (ha₁₂.relativelyRepresentable.snd π₂.a) ≫ yoneda.map f₂ :=
            Functor.map_comp _ _ _
        _ = (yoneda.map (ha₁₂.relativelyRepresentable.snd π₂.a) ≫ π₂.a) ≫ R₂.toBase := by
            simp [f₂, Category.assoc]
        _ = (yoneda.map (ha₁₂.relativelyRepresentable.fst' π₂.a) ≫ a₁₂) ≫ R₂.toBase := by
            rw [(ha₁₂.relativelyRepresentable.isPullback' π₂.a).w]
        _ = yoneda.map (ha₁₂.relativelyRepresentable.fst' π₂.a) ≫ π₁.a ≫ (e₁₂.hom ≫ R₂.toBase) := by
            simp [a₁₂, Category.assoc]
        _ = yoneda.map (ha₁₂.relativelyRepresentable.fst' π₂.a) ≫ yoneda.map f₁ := by
            rw [he₁₂]; simp [f₁]
        _ = yoneda.map (ha₁₂.relativelyRepresentable.fst' π₂.a ≫ f₁) :=
            (Functor.map_comp _ _ _).symm
    have : Surjective f := by
      rw [hf_eq]
      infer_instance
    exact hNormDescent f hN12
  · refine ⟨U, p, hpEt, hpSurj, U₀, ι, hιOpen, hιDense, ?_⟩
    have hDenseRep : ∀ {F G : SchPseudofunctor.{u}} (fν : F.StrongTrans G)
        {U U' U₀ : Scheme.{u}}
        (p : (schemeStack U).toSchPseudofunctor.StrongTrans G)
        (q : U' ⟶ U) (R : SpaceRep fν p)
        (e : yoneda.obj U' ≅ R.space) (he : yoneda.map q = e.hom ≫ R.toBase)
        (ι : U₀ ⟶ U) (hqIso : IsIso (Limits.pullback.fst (f := ι) (g := q))),
        ∃ Rb : SpaceRep fν
          ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).vcomp p),
          IsIso Rb.toBase := by
      intro F G fν U U' U₀ p q R e he ι hqIso
      let p₀ : (schemeStack U₀).toSchPseudofunctor.StrongTrans G :=
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).vcomp p
      let k : U₀ ⟶ U' :=
        inv (Limits.pullback.fst (f := ι) (g := q)) ≫ Limits.pullback.snd ι q
      have hkq : k ≫ q = ι := by
        dsimp only [k]
        rw [Category.assoc, ← Limits.pullback.condition, IsIso.inv_hom_id_assoc]
      have hk_uniq : ∀ {T : Scheme.{u}} (u₀ : T ⟶ U₀) (u' : T ⟶ U'),
          u' ≫ q = u₀ ≫ ι → u' = u₀ ≫ k := by
        intro T u₀ u' h
        have hw : Limits.pullback.lift u₀ u' h.symm ≫ Limits.pullback.fst ι q = u₀ :=
          Limits.pullback.lift_fst _ _ _
        have hw' : Limits.pullback.lift u₀ u' h.symm =
            u₀ ≫ inv (Limits.pullback.fst (f := ι) (g := q)) :=
          (IsIso.eq_comp_inv (Limits.pullback.fst (f := ι) (g := q))).mpr hw
        calc u' = Limits.pullback.lift u₀ u' h.symm ≫ Limits.pullback.snd ι q :=
              (Limits.pullback.lift_snd _ _ _).symm
          _ = u₀ ≫ k := by rw [hw', Category.assoc]
      have hRtoBase : ∀ (b : Scheme.{u}ᵒᵖ) (u' : b.unop ⟶ U'),
          R.toBase.app b (e.hom.app b u') = u' ≫ q := by
        intro b u'
        exact congrArg (fun (η : yoneda.obj U' ⟶ yoneda.obj U) => η.app b u') he.symm
      have hcsnd : ∀ (b : Scheme.{u}ᵒᵖ)
          (u₀ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U₀)).obj ⟨b⟩),
          ((R.equiv b).obj ⟨⟨e.hom.app b (pt (yoneda.obj U₀) u₀ ≫ k)⟩⟩).snd =
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).app ⟨b⟩).toFunctor.obj
              u₀ := by
        intro b u₀
        have hpt : pt (yoneda.obj U) ((R.equiv b).obj ⟨⟨e.hom.app b (pt (yoneda.obj U₀) u₀ ≫ k)⟩⟩).snd =
            pt (yoneda.obj U₀) u₀ ≫ ι := by
          change R.toBase.app b (e.hom.app b (pt (yoneda.obj U₀) u₀ ≫ k)) =
            pt (yoneda.obj U₀) u₀ ≫ ι
          rw [hRtoBase, Category.assoc, hkq]
        cases h : ((R.equiv b).obj ⟨⟨e.hom.app b (pt (yoneda.obj U₀) u₀ ≫ k)⟩⟩).snd with
        | up d =>
          cases d with
          | mk f =>
            rw [h] at hpt
            exact congrArg (fun r => ULift.up (Discrete.mk r)) hpt
      let eqObj (b : Scheme.{u}ᵒᵖ)
          (u₀ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U₀)).obj ⟨b⟩) :
          Limits.CategoricalPullback (fν.app ⟨b⟩).toFunctor (p₀.app ⟨b⟩).toFunctor :=
        ⟨((R.equiv b).obj ⟨⟨e.hom.app b (pt (yoneda.obj U₀) u₀ ≫ k)⟩⟩).fst, u₀,
          ((R.equiv b).obj ⟨⟨e.hom.app b (pt (yoneda.obj U₀) u₀ ≫ k)⟩⟩).iso ≪≫
            (p.app ⟨b⟩).toFunctor.mapIso (eqToIso (hcsnd b u₀))⟩
      let eqFun (b : Scheme.{u}ᵒᵖ) :
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U₀)).obj ⟨b⟩ ⥤
            Limits.CategoricalPullback (fν.app ⟨b⟩).toFunctor (p₀.app ⟨b⟩).toFunctor :=
        { obj := eqObj b
          map := fun {x y} f => by
            have hxy : x = y := by
              cases x with | up dx => cases dx with | mk fx =>
              cases y with | up dy => cases dy with | mk fy =>
              have := Discrete.eq_of_hom f
              subst this; rfl
            subst hxy
            exact 𝟙 (eqObj b x)
          map_id := fun x => rfl
          map_comp := fun {x y z} f g => by
            have hxy : x = y := by
              cases x with | up dx => cases dx with | mk fx =>
              cases y with | up dy => cases dy with | mk fy =>
              have := Discrete.eq_of_hom f
              subst this; rfl
            have hyz : y = z := by
              cases y with | up dy => cases dy with | mk fy =>
              cases z with | up dz => cases dz with | mk fz =>
              have := Discrete.eq_of_hom g
              subst this; rfl
            subst hxy; subst hyz
            simp }
      have heqEquiv : ∀ b : Scheme.{u}ᵒᵖ, (eqFun b).IsEquivalence := by
        intro b
        have : (eqFun b).Faithful := ⟨fun {x y} {f g} _ => hSub f g⟩
        have : (eqFun b).Full := ⟨fun {x y} ψ => by
          have hxy : x = y := by
            cases x with | up dx => cases dx with | mk fx =>
            cases y with | up dy => cases dy with | mk fy =>
            have := Discrete.eq_of_hom ψ.snd
            subst this; rfl
          subst hxy
          refine ⟨𝟙 x, ?_⟩
          let c := (R.equiv b).obj ⟨⟨e.hom.app b (pt (yoneda.obj U₀) x ≫ k)⟩⟩
          have hψw : (fν.app ⟨b⟩).toFunctor.map ψ.fst ≫ c.iso.hom =
              c.iso.hom ≫ (p.app ⟨b⟩).toFunctor.map (𝟙 c.snd) := by
            have hw := ψ.w
            have hψsnd : ψ.snd = 𝟙 x := hSub _ _
            rw [hψsnd] at hw
            erw [(p₀.app ⟨b⟩).toFunctor.map_id, Category.comp_id] at hw
            let iso_s := (p.app ⟨b⟩).toFunctor.mapIso (eqToIso (hcsnd b x))
            have hw' : ((fν.app ⟨b⟩).toFunctor.map ψ.fst ≫ c.iso.hom) ≫ iso_s.hom =
                c.iso.hom ≫ iso_s.hom := by
              change (fν.app ⟨b⟩).toFunctor.map ψ.fst ≫ (c.iso.hom ≫ iso_s.hom) =
                c.iso.hom ≫ iso_s.hom at hw
              rwa [← Category.assoc] at hw
            have hcancel : (fν.app ⟨b⟩).toFunctor.map ψ.fst ≫ c.iso.hom = c.iso.hom := by
              have h2 := congrArg (· ≫ iso_s.inv) hw'
              simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h2
            rw [(p.app ⟨b⟩).toFunctor.map_id, Category.comp_id]
            exact hcancel
          have hψ : (⟨ψ.fst, 𝟙 c.snd, hψw⟩ : c ⟶ c) = 𝟙 c := by
            have := R.isEquivalence b
            let m : c ⟶ c := ⟨ψ.fst, 𝟙 c.snd, hψw⟩
            have hfR : (R.equiv b).preimage m = 𝟙 _ := hSub _ _
            have hmp : (R.equiv b).map ((R.equiv b).preimage m) = m := (R.equiv b).map_preimage m
            exact hmp.symm.trans (by rw [hfR]; exact (R.equiv b).map_id _)
          apply Limits.CategoricalPullback.hom_ext
          · exact (congrArg Limits.CategoricalPullback.Hom.fst hψ).symm
          · exact hSub _ _⟩
        have : (eqFun b).EssSurj := ⟨fun d => by
          have := R.isEquivalence b
          let d' : Limits.CategoricalPullback (fν.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor :=
            ⟨d.fst,
              ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).app ⟨b⟩).toFunctor.obj d.snd,
              d.iso⟩
          let x := (R.equiv b).objPreimage d'
          let α : (R.equiv b).obj x ≅ d' := (R.equiv b).objObjPreimageIso d'
          have hxsnd : ((R.equiv b).obj x).snd = d'.snd := by
            cases h1 : ((R.equiv b).obj x).snd with | up d1 => cases d1 with | mk f1 =>
            cases h2 : d'.snd with | up d2 => cases d2 with | mk f2 =>
            have hhom := α.hom.snd
            rw [h1, h2] at hhom
            have := Discrete.eq_of_hom hhom
            subst this; rfl
          have hxBase : R.toBase.app b (pt R.space x) = pt (yoneda.obj U₀) d.snd ≫ ι := by
            change pt (yoneda.obj U) ((R.equiv b).obj ⟨⟨pt R.space x⟩⟩).snd =
              pt (yoneda.obj U₀) d.snd ≫ ι
            have hx' : (⟨⟨pt R.space x⟩⟩ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩) = x := by
              cases x with | up dx => cases dx with | mk fx => rfl
            rw [hx', hxsnd]; rfl
          let u' : b.unop ⟶ U' := e.inv.app b (pt R.space x)
          have hu'q : u' ≫ q = pt (yoneda.obj U₀) d.snd ≫ ι := by
            rw [← hRtoBase b u']
            have hcancel : e.hom.app b (e.inv.app b (pt R.space x)) = pt R.space x := by simp
            simpa [u', hcancel] using hxBase
          have hu'eq : u' = pt (yoneda.obj U₀) d.snd ≫ k := hk_uniq (pt (yoneda.obj U₀) d.snd) u' hu'q
          have hxeq : x = ⟨⟨e.hom.app b (pt (yoneda.obj U₀) d.snd ≫ k)⟩⟩ := by
            have h1 : pt R.space x = e.hom.app b (pt (yoneda.obj U₀) d.snd ≫ k) := by
              rw [← hu'eq]
              have hcancel : e.hom.app b (e.inv.app b (pt R.space x)) = pt R.space x := by simp
              exact hcancel.symm
            cases h : x with
            | up dx =>
              cases dx with
              | mk fx =>
                rw [h] at h1
                exact congrArg (fun r => ULift.up (Discrete.mk r)) h1
          let α' : (R.equiv b).obj ⟨⟨e.hom.app b (pt (yoneda.obj U₀) d.snd ≫ k)⟩⟩ ≅ d' :=
            (R.equiv b).mapIso (eqToIso hxeq.symm) ≪≫ α
          refine ⟨d.snd, ⟨Limits.CategoricalPullback.mkIso
            (Iso.mk α'.hom.fst α'.inv.fst
              (congrArg Limits.CategoricalPullback.Hom.fst α'.hom_inv_id)
              (congrArg Limits.CategoricalPullback.Hom.fst α'.inv_hom_id))
            (Iso.refl d.snd) ?_⟩⟩
          have hw := α'.hom.w
          dsimp only [eqFun, eqObj, d', Iso.refl_hom] at hw ⊢
          erw [(p₀.app ⟨b⟩).toFunctor.map_id, Category.comp_id]
          change (fν.app ⟨b⟩).toFunctor.map α'.hom.fst ≫ d.iso.hom =
            ((R.equiv b).obj ⟨⟨e.hom.app b (pt (yoneda.obj U₀) d.snd ≫ k)⟩⟩).iso.hom ≫
              (p.app ⟨b⟩).toFunctor.map (eqToIso (hcsnd b d.snd)).hom
          have heq_snd : α'.hom.snd = (eqToIso (hcsnd b d.snd)).hom := hSub _ _
          rw [← heq_snd]
          exact hw⟩
        exact Functor.IsEquivalence.mk
      have hnat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U₀)).map u.toLoc).toFunctor ⋙ eqFun b' ≅
            eqFun b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fν p₀ u := by
        intro b b' u
        refine NatIso.ofComponents (fun u₀ => ?_) (fun {x y} f => by
          have hxy : x = y := by
            cases x with | up dx => cases dx with | mk fx =>
            cases y with | up dy => cases dy with | mk fy =>
            have := Discrete.eq_of_hom f
            subst this; rfl
          subst hxy
          have hf : f = 𝟙 x := hSub _ _
          subst hf
          rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
            Category.id_comp, Category.comp_id])
        have he_nat : e.hom.app b' ((u.unop ≫ pt (yoneda.obj U₀) u₀) ≫ k) =
            R.space.map u (e.hom.app b (pt (yoneda.obj U₀) u₀ ≫ k)) := by
          have := congrFun (congrArg (fun (f : _ ⟶ _) => (f : _ → _)) (e.hom.naturality u))
            (pt (yoneda.obj U₀) u₀ ≫ k)
          simpa [Category.assoc] using this
        let xR : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ :=
          ⟨⟨e.hom.app b (pt (yoneda.obj U₀) u₀ ≫ k)⟩⟩
        let xR' : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b'⟩ :=
          ⟨⟨e.hom.app b' ((u.unop ≫ pt (yoneda.obj U₀) u₀) ≫ k)⟩⟩
        have hxR_eq : xR' = ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map u.toLoc).toFunctor.obj xR := by
          dsimp only [xR', xR]
          exact congrArg (fun r => ULift.up (Discrete.mk r)) he_nat
        let αR := (R.equiv b').mapIso (eqToIso hxR_eq) ≪≫ (R.naturality u).app xR
        refine Limits.CategoricalPullback.mkIso
          (Iso.mk αR.hom.fst αR.inv.fst
            (congrArg Limits.CategoricalPullback.Hom.fst αR.hom_inv_id)
            (congrArg Limits.CategoricalPullback.Hom.fst αR.inv_hom_id))
          (Iso.refl _) ?_
        have hw := αR.hom.w
        let mι : (schemeStack U₀).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
          HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)
        let u₀s : (schemeStack U₀).toSchPseudofunctor.obj ⟨b⟩ := u₀
        have hp₀_nat_hom : (p₀.naturality u.toLoc).hom.toNatTrans.app u₀s =
            (p.app ⟨b'⟩).toFunctor.map ((mι.naturality u.toLoc).hom.toNatTrans.app u₀s) ≫
              (p.naturality u.toLoc).hom.toNatTrans.app ((mι.app ⟨b⟩).toFunctor.obj u₀s) := by
          let T := (schemeStack U₀).toSchPseudofunctor.map u.toLoc
          let V₁ := (schemeStack U).toSchPseudofunctor.map u.toLoc
          let V₂ := G.map u.toLoc
          let ηa := mι.app ⟨b⟩
          let ηb := mι.app ⟨b'⟩
          let θa := p.app ⟨b⟩
          let θb := p.app ⟨b'⟩
          let m := (mι.naturality u.toLoc).hom
          let n := (p.naturality u.toLoc).hom
          have h : ((α_ T ηb θb).inv ≫ m ▷ θb ≫ (α_ ηa V₁ θb).hom ≫
                ηa ◁ n ≫ (α_ ηa θa V₂).inv).toNatTrans.app u₀s =
              θb.toFunctor.map (m.toNatTrans.app u₀s) ≫ n.toNatTrans.app (ηa.toFunctor.obj u₀s) := by
            dsimp
            erw [Category.comp_id, Category.id_comp, Category.id_comp]
          exact (congrArg (fun k => k.toNatTrans.app u₀s)
            (Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom mι p u.toLoc)).trans h
        have hp₀_nat_inv : (p₀.naturality u.toLoc).inv.toNatTrans.app u₀s =
            (p.naturality u.toLoc).inv.toNatTrans.app ((mι.app ⟨b⟩).toFunctor.obj u₀s) ≫
              (p.app ⟨b'⟩).toFunctor.map ((mι.naturality u.toLoc).inv.toNatTrans.app u₀s) := by
          have hi : IsIso ((p₀.naturality u.toLoc).hom.toNatTrans.app u₀s) :=
            ⟨(p₀.naturality u.toLoc).inv.toNatTrans.app u₀s,
              Cat.Hom.hom_inv_id_toNatTrans_app _ _, Cat.Hom.inv_hom_id_toNatTrans_app _ _⟩
          apply (cancel_epi ((p₀.naturality u.toLoc).hom.toNatTrans.app u₀s)).1
          have hp0id : (p₀.naturality u.toLoc).hom.toNatTrans.app u₀s ≫
              (p₀.naturality u.toLoc).inv.toNatTrans.app u₀s = 𝟙 _ :=
            Cat.Hom.hom_inv_id_toNatTrans_app (p₀.naturality u.toLoc) u₀s
          have hpid : (p.naturality u.toLoc).hom.toNatTrans.app ((mι.app ⟨b⟩).toFunctor.obj u₀s) ≫
              (p.naturality u.toLoc).inv.toNatTrans.app ((mι.app ⟨b⟩).toFunctor.obj u₀s) = 𝟙 _ :=
            Cat.Hom.hom_inv_id_toNatTrans_app (p.naturality u.toLoc) ((mι.app ⟨b⟩).toFunctor.obj u₀s)
          have hmid : (mι.naturality u.toLoc).hom.toNatTrans.app u₀s ≫
              (mι.naturality u.toLoc).inv.toNatTrans.app u₀s = 𝟙 _ :=
            Cat.Hom.hom_inv_id_toNatTrans_app (mι.naturality u.toLoc) u₀s
          rw [hp0id, hp₀_nat_hom]
          calc
            𝟙 _ = (p.app ⟨b'⟩).toFunctor.map (𝟙 _) := ((p.app ⟨b'⟩).toFunctor.map_id _).symm
            _ = (p.app ⟨b'⟩).toFunctor.map
                  ((mι.naturality u.toLoc).hom.toNatTrans.app u₀s ≫
                    (mι.naturality u.toLoc).inv.toNatTrans.app u₀s) := by rw [hmid]
            _ = (p.app ⟨b'⟩).toFunctor.map ((mι.naturality u.toLoc).hom.toNatTrans.app u₀s) ≫
                  (p.app ⟨b'⟩).toFunctor.map ((mι.naturality u.toLoc).inv.toNatTrans.app u₀s) :=
                (p.app ⟨b'⟩).toFunctor.map_comp _ _
            _ = (p.app ⟨b'⟩).toFunctor.map ((mι.naturality u.toLoc).hom.toNatTrans.app u₀s) ≫
                  (𝟙 _ ≫ (p.app ⟨b'⟩).toFunctor.map ((mι.naturality u.toLoc).inv.toNatTrans.app u₀s)) := by
                rw [Category.id_comp]
            _ = ((p.app ⟨b'⟩).toFunctor.map ((mι.naturality u.toLoc).hom.toNatTrans.app u₀s) ≫
                  (p.naturality u.toLoc).hom.toNatTrans.app ((mι.app ⟨b⟩).toFunctor.obj u₀s)) ≫
                (p.naturality u.toLoc).inv.toNatTrans.app ((mι.app ⟨b⟩).toFunctor.obj u₀s) ≫
                  (p.app ⟨b'⟩).toFunctor.map ((mι.naturality u.toLoc).inv.toNatTrans.app u₀s) := by
                symm
                rw [Category.assoc, ← Category.assoc ((p.naturality u.toLoc).hom.toNatTrans.app _),
                  hpid]
                rfl
        have htf_p₀ := twoFibre_iso_hom fν p₀ u (eqObj b u₀)
        have htf_p := twoFibre_iso_hom fν p u ((R.equiv b).obj xR)
        have hp_nat_comm := (p.naturality u.toLoc).inv.toNatTrans.naturality (eqToIso (hcsnd b u₀)).hom
        dsimp only [Functor.comp_obj, Functor.comp_map, eqFun, Iso.refl_hom] at hw ⊢
        erw [(p₀.app ⟨b'⟩).toFunctor.map_id, Category.comp_id]
        rw [htf_p₀]
        change (fν.app ⟨b'⟩).toFunctor.map αR.hom.fst ≫
            (fν.naturality u.toLoc).hom.toNatTrans.app ((R.equiv b).obj xR).fst ≫
              (G.map u.toLoc).toFunctor.map
                  (((R.equiv b).obj xR).iso.hom ≫
                    (p.app ⟨b⟩).toFunctor.map (eqToIso (hcsnd b u₀)).hom) ≫
                (p₀.naturality u.toLoc).inv.toNatTrans.app u₀s =
          ((R.equiv b').obj xR').iso.hom ≫
            (p.app ⟨b'⟩).toFunctor.map
              (eqToIso (hcsnd b' (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U₀)).map u.toLoc).toFunctor.obj u₀))).hom
        rw [hp₀_nat_inv, Functor.map_comp]
        have hp_nat_comm' :
            (G.map u.toLoc).toFunctor.map
                ((p.app ⟨b⟩).toFunctor.map (eqToIso (hcsnd b u₀)).hom) ≫
              (p.naturality u.toLoc).inv.toNatTrans.app ((mι.app ⟨b⟩).toFunctor.obj u₀s) =
            (p.naturality u.toLoc).inv.toNatTrans.app ((R.equiv b).obj xR).snd ≫
              (p.app ⟨b'⟩).toFunctor.map
                (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map
                  (eqToIso (hcsnd b u₀)).hom) := hp_nat_comm
        let sα : ((R.equiv b').obj xR').snd ⟶
            ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj ((R.equiv b).obj xR).snd :=
          αR.hom.snd
        let d2 : ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj ((R.equiv b).obj xR).snd ⟶
            ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj ((mι.app ⟨b⟩).toFunctor.obj u₀s) :=
          ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToIso (hcsnd b u₀)).hom
        let d3 : ((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj ((mι.app ⟨b⟩).toFunctor.obj u₀s) ⟶
            (mι.app ⟨b'⟩).toFunctor.obj
              (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U₀)).map u.toLoc).toFunctor.obj u₀) :=
          (mι.naturality u.toLoc).inv.toNatTrans.app u₀s
        let m1 := (fν.app ⟨b'⟩).toFunctor.map αR.hom.fst
        let m2 : (fν.app ⟨b'⟩).toFunctor.obj ((R.equiv b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fν p u).obj xR).fst ⟶
            (G.map u.toLoc).toFunctor.obj ((fν.app ⟨b⟩).toFunctor.obj ((R.equiv b).obj xR).fst) :=
          (fν.naturality u.toLoc).hom.toNatTrans.app ((R.equiv b).obj xR).fst
        let m3 := (G.map u.toLoc).toFunctor.map ((R.equiv b).obj xR).iso.hom
        let m4 := (G.map u.toLoc).toFunctor.map ((p.app ⟨b⟩).toFunctor.map (eqToIso (hcsnd b u₀)).hom)
        let m5 : (G.map u.toLoc).toFunctor.obj ((p.app ⟨b⟩).toFunctor.obj ((mι.app ⟨b⟩).toFunctor.obj u₀s)) ⟶
            (p.app ⟨b'⟩).toFunctor.obj (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj
              ((mι.app ⟨b⟩).toFunctor.obj u₀s)) :=
          (p.naturality u.toLoc).inv.toNatTrans.app ((mι.app ⟨b⟩).toFunctor.obj u₀s)
        let m6 := (p.app ⟨b'⟩).toFunctor.map d3
        let m5' : (G.map u.toLoc).toFunctor.obj ((p.app ⟨b⟩).toFunctor.obj ((R.equiv b).obj xR).snd) ⟶
            (p.app ⟨b'⟩).toFunctor.obj (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj
              ((R.equiv b).obj xR).snd) :=
          (p.naturality u.toLoc).inv.toNatTrans.app ((R.equiv b).obj xR).snd
        let m4' := (p.app ⟨b'⟩).toFunctor.map d2
        have hm45 : m4 ≫ m5 = m5' ≫ m4' := hp_nat_comm'
        have hsub : m1 ≫ m2 ≫ m3 ≫ m5' =
            ((R.equiv b').obj xR').iso.hom ≫ (p.app ⟨b'⟩).toFunctor.map sα := by
          rw [htf_p] at hw
          exact hw
        change m1 ≫ m2 ≫ (m3 ≫ m4) ≫ m5 ≫ m6 = _
        calc
          m1 ≫ m2 ≫ (m3 ≫ m4) ≫ m5 ≫ m6
              = m1 ≫ m2 ≫ m3 ≫ (m4 ≫ m5) ≫ m6 := by simp only [Category.assoc]
          _ = m1 ≫ m2 ≫ m3 ≫ (m5' ≫ m4') ≫ m6 := by rw [hm45]
          _ = (m1 ≫ m2 ≫ m3 ≫ m5') ≫ (m4' ≫ m6) := by simp only [Category.assoc]
          _ = (((R.equiv b').obj xR').iso.hom ≫ (p.app ⟨b'⟩).toFunctor.map sα) ≫
              (m4' ≫ m6) := by rw [hsub]
          _ = ((R.equiv b').obj xR').iso.hom ≫
              (p.app ⟨b'⟩).toFunctor.map (sα ≫ d2 ≫ d3) := by
            dsimp only [m4', m6]
            rw [Category.assoc, (p.app ⟨b'⟩).toFunctor.map_comp,
              (p.app ⟨b'⟩).toFunctor.map_comp]
          _ = ((R.equiv b').obj xR').iso.hom ≫
              (p.app ⟨b'⟩).toFunctor.map
                (eqToIso (hcsnd b' (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U₀)).map u.toLoc).toFunctor.obj u₀))).hom := by
            congr 2
            exact hSub _ _
      let Rb : SpaceRep fν p₀ :=
        { space := yoneda.obj U₀
          isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj U₀
          equiv := eqFun
          isEquivalence := heqEquiv
          naturality := hnat }
      refine ⟨Rb, ?_⟩
      have hRb_id : Rb.toBase = 𝟙 (yoneda.obj U₀) := by
        ext b u₀
        rfl
      rw [hRb_id]
      infer_instance
    exact hDenseRep ν.left p q R e he ι hqIso

end HodgeAtoms.Stack.IntegralSubstack
