module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v₁ u₁

/-- Packaging over an arbitrary Grothendieck site: isomorphisms from the free module on `Fin ρ`
over a cover give locally free local generators of rank `ρ`. -/
private theorem etaleModuleHasRank_of_isos {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}}
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (F : SheafOfModules.{u} R) (ρ : ℕ) {I : Type u₁}
    (X : I → C) (hX : J.CoversTop X)
    (e : ∀ i, Nonempty (SheafOfModules.free (R := R.over (X i)) (ULift.{u} (Fin ρ)) ≅ F.over (X i))) :
    ∃ q : F.LocalGeneratorsData.{u₁}, q.IsLocallyFreeData ∧
      ∀ i, Nonempty ((q.generators i).I ≃ Fin ρ) := by
  let q : F.LocalGeneratorsData.{u₁} :=
    { I := I
      X := X
      coversTop := hX
      generators := fun i =>
        { I := ULift.{u} (Fin ρ)
          s := (F.over (X i)).freeHomEquiv (e i).some.hom
          epi := by
            simp only [Equiv.symm_apply_apply]
            infer_instance } }
  refine ⟨q, ?_, fun i => ⟨Equiv.ulift⟩⟩
  constructor
  intro i
  show IsIso ((F.over (X i)).freeHomEquiv.symm ((F.over (X i)).freeHomEquiv (e i).some.hom))
  simp only [Equiv.symm_apply_apply]
  infer_instance

section SheafificationHelpers

universe v v₂ u₂ w

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{v}} {R : Sheaf J RingCat.{v}}

/-- A locally injective morphism of presheaves stays locally injective after restriction to the
slice site over any object. -/
private theorem isLocallyInjective_whiskerLeft_overForget {A : Type u₂} [Category.{v₂} A] {FA : A → A → Type*} {CA : A → Type w}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA] {F₁ F₂ : Cᵒᵖ ⥤ A}
    (α : F₁ ⟶ F₂) [Presheaf.IsLocallyInjective J α] (X : C) :
    Presheaf.IsLocallyInjective (J.over X) (Functor.whiskerLeft (Over.forget X).op α) where
  equalizerSieve_mem {U} x y h := by
    rw [GrothendieckTopology.mem_over_iff]
    refine J.superset_covering ?_ (Presheaf.equalizerSieve_mem J α x y h)
    intro Z g hg
    rw [Sieve.overEquiv_iff]
    exact hg

/-- A locally surjective morphism of presheaves stays locally surjective after restriction to the
slice site over any object. -/
private theorem isLocallySurjective_whiskerLeft_overForget {A : Type u₂} [Category.{v₂} A] {FA : A → A → Type*} {CA : A → Type w}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA] {F₁ F₂ : Cᵒᵖ ⥤ A}
    (α : F₁ ⟶ F₂) [Presheaf.IsLocallySurjective J α] (X : C) :
    Presheaf.IsLocallySurjective (J.over X) (Functor.whiskerLeft (Over.forget X).op α) where
  imageSieve_mem {U} t := by
    rw [GrothendieckTopology.mem_over_iff]
    refine J.superset_covering ?_ (Presheaf.imageSieve_mem J α t)
    intro Z g hg
    rw [Sieve.overEquiv_iff]
    exact hg

/-- Restricting the sheafification of a presheaf of modules to the slice over `X` is the
sheafification of the restricted presheaf, along the restricted ring map. -/
private theorem sheafification_over_iso (α : R₀ ⟶ R.obj) [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
    [J.WEqualsLocallyBijective AddCommGrpCat.{v}] [HasWeakSheafify J AddCommGrpCat.{v}]
    (X : C) [(J.over X).WEqualsLocallyBijective AddCommGrpCat.{v}]
    [HasWeakSheafify (J.over X) AddCommGrpCat.{v}]
    (hinj : Presheaf.IsLocallyInjective (J.over X) (Functor.whiskerLeft (Over.forget X).op α))
    (hsurj : Presheaf.IsLocallySurjective (J.over X) (Functor.whiskerLeft (Over.forget X).op α))
    (P : PresheafOfModules.{v} R₀) :
    Nonempty (((PresheafOfModules.sheafification α).obj P).over X ≅
      (@PresheafOfModules.sheafification.{v} _ _ (J.over X) _ (R.over X)
        (Functor.whiskerLeft (Over.forget X).op α) hinj hsurj _ _).obj
        ((PresheafOfModules.pushforward (F := Over.forget X) (𝟙 _)).obj P)) := by
  let αX : (Over.forget X).op ⋙ R₀ ⟶ (R.over X).obj := Functor.whiskerLeft (Over.forget X).op α
  have hinj' : Presheaf.IsLocallyInjective (J.over X) αX := hinj
  have hsurj' : Presheaf.IsLocallySurjective (J.over X) αX := hsurj
  let M := (PresheafOfModules.sheafification α).obj P
  let adjX := PresheafOfModules.sheafificationAdjunction.{v} αX
  let r : (PresheafOfModules.pushforward (F := Over.forget X) (𝟙 _)).obj P ⟶
      (SheafOfModules.forget _ ⋙ PresheafOfModules.restrictScalars αX).obj (M.over X) :=
    (PresheafOfModules.pushforward (F := Over.forget X) (𝟙 _)).map
      ((PresheafOfModules.sheafificationAdjunction α).unit.app P)
  have hW : (J.over X).W ((PresheafOfModules.toPresheaf _).map r) := by
    refine (GrothendieckTopology.W_iff_isLocallyBijective _ _).2 ⟨?_, ?_⟩
    · exact isLocallyInjective_whiskerLeft_overForget (J := J) (toSheafify J P.presheaf) X
    · exact isLocallySurjective_whiskerLeft_overForget (J := J) (toSheafify J P.presheaf) X
  have hr : IsIso ((PresheafOfModules.sheafification.{v} αX).map r) := by
    have key : (J.over X).W.inverseImage (PresheafOfModules.toPresheaf _) r := hW
    rw [PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms αX] at key
    exact key
  have : IsIso ((adjX.homEquiv _ _).symm r) := by
    rw [Adjunction.homEquiv_counit]
    infer_instance
  exact ⟨(asIso ((adjX.homEquiv _ _).symm r)).symm⟩

/-- Restriction maps of a presheaf of modules send a combination of global sections to the
combination with restricted coefficients. -/
private theorem map_sum_smul_sections (M : PresheafOfModules.{v} R₀) {I : Type v} [Fintype I]
    (u : I → M.sections) {V W : Cᵒᵖ} (g : V ⟶ W) (a : I → R₀.obj V) :
    M.map g (∑ k, a k • (u k).eval V) = ∑ k, R₀.map g (a k) • (u k).eval W := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [M.map_smul]
  simp only [PresheafOfModules.sections_property]
  rfl

/-- If a presheaf of modules `P` is free on the global sections `s` (objectwise), then morphisms
out of `P` correspond to families of global sections of the target. -/
private noncomputable def basisHomEquiv (P : PresheafOfModules.{v} R₀) {I : Type v} [Fintype I]
    (s : I → P.sections)
    (hs : ∀ V : Cᵒᵖ, Function.Bijective
      (Fintype.linearCombination (R₀.obj V) (fun k => (s k).eval V)))
    (Q : PresheafOfModules.{v} R₀) : (P ⟶ Q) ≃ (I → Q.sections) where
  toFun y k := PresheafOfModules.sectionsMap y (s k)
  invFun t :=
    { app := fun V => ModuleCat.ofHom
        ((Fintype.linearCombination (R₀.obj V) (fun k => (t k).eval V)) ∘ₗ
          (LinearEquiv.ofBijective _ (hs V)).symm.toLinearMap)
      naturality := by
        intro V W g
        ext m
        obtain ⟨a, rfl⟩ := (hs V).2 m
        have hV : (LinearEquiv.ofBijective _ (hs V)).symm
            (Fintype.linearCombination (R₀.obj V) (fun k => (s k).eval V) a) = a :=
          (LinearEquiv.ofBijective _ (hs V)).symm_apply_apply a
        have hW : (LinearEquiv.ofBijective _ (hs W)).symm
            (P.map g (Fintype.linearCombination (R₀.obj V) (fun k => (s k).eval V) a)) =
              fun k => R₀.map g (a k) :=
          (LinearEquiv.ofBijective _ (hs W)).symm_apply_eq.2 (map_sum_smul_sections P s g a)
        change Fintype.linearCombination (R₀.obj W) (fun k => (t k).eval W)
            ((LinearEquiv.ofBijective _ (hs W)).symm
              (P.map g (Fintype.linearCombination (R₀.obj V) (fun k => (s k).eval V) a))) =
          Q.map g (Fintype.linearCombination (R₀.obj V) (fun k => (t k).eval V)
            ((LinearEquiv.ofBijective _ (hs V)).symm
              (Fintype.linearCombination (R₀.obj V) (fun k => (s k).eval V) a)))
        rw [hV, hW, Fintype.linearCombination_apply, Fintype.linearCombination_apply]
        exact (map_sum_smul_sections Q t g a).symm }
  left_inv y := by
    ext V m
    obtain ⟨a, rfl⟩ := (hs V).2 m
    change Fintype.linearCombination (R₀.obj V) (fun k => y.app V ((s k).eval V))
        ((LinearEquiv.ofBijective _ (hs V)).symm
          (Fintype.linearCombination (R₀.obj V) (fun k => (s k).eval V) a)) =
      y.app V (Fintype.linearCombination (R₀.obj V) (fun k => (s k).eval V) a)
    have hV : (LinearEquiv.ofBijective _ (hs V)).symm
        (Fintype.linearCombination (R₀.obj V) (fun k => (s k).eval V) a) = a :=
      (LinearEquiv.ofBijective _ (hs V)).symm_apply_apply a
    rw [hV, Fintype.linearCombination_apply,
      Fintype.linearCombination_apply, map_sum]
    simp only [map_smul]
  right_inv t := by
    classical
    funext k
    refine PresheafOfModules.sections_ext _ _ fun V => ?_
    have hk : (s k).eval V =
        Fintype.linearCombination (R₀.obj V) (fun k => (s k).eval V) (Pi.single k 1) := by
      rw [Fintype.linearCombination_apply_single, one_smul]
    change Fintype.linearCombination (R₀.obj V) (fun k => (t k).eval V)
        ((LinearEquiv.ofBijective _ (hs V)).symm ((s k).eval V)) = (t k).eval V
    have hV : (LinearEquiv.ofBijective _ (hs V)).symm
        (Fintype.linearCombination (R₀.obj V) (fun k => (s k).eval V) (Pi.single k 1)) =
          Pi.single k 1 :=
      (LinearEquiv.ofBijective _ (hs V)).symm_apply_apply _
    rw [hk, hV, Fintype.linearCombination_apply_single, one_smul]

/-- A presheaf of modules that is free on finitely many global sections sheafifies to the free
sheaf of modules on the same index type. -/
private theorem sheafification_iso_free_of_basis (α : R₀ ⟶ R.obj) [hinj : Presheaf.IsLocallyInjective J α]
    [hsurj : Presheaf.IsLocallySurjective J α]
    [J.WEqualsLocallyBijective AddCommGrpCat.{v}] [HasWeakSheafify J AddCommGrpCat.{v}]
    (P : PresheafOfModules.{v} R₀) {I : Type v} [Fintype I] (s : I → P.sections)
    (hs : ∀ V : Cᵒᵖ, Function.Bijective (fun a : I → R₀.obj V => ∑ k, a k • (s k).eval V)) :
    Nonempty ((PresheafOfModules.sheafification α).obj P ≅ SheafOfModules.free I) := by
  have hb : ∀ V : Cᵒᵖ, Function.Bijective
      (Fintype.linearCombination (R₀.obj V) (fun k => (s k).eval V)) := hs
  let adj := PresheafOfModules.sheafificationAdjunction.{v} α
  let E : ∀ N : SheafOfModules.{v} R,
      ((PresheafOfModules.sheafification α).obj P ⟶ N) ≃ (SheafOfModules.free I ⟶ N) :=
    fun N => (adj.homEquiv P N).trans ((basisHomEquiv P s hb _).trans N.freeHomEquiv.symm)
  have hE : ∀ {N N' : SheafOfModules.{v} R} (x : (PresheafOfModules.sheafification α).obj P ⟶ N)
      (g : N ⟶ N'), E N' (x ≫ g) = E N x ≫ g := by
    intro N N' x g
    simp only [E, Equiv.trans_apply, adj.homEquiv_naturality_right]
    erw [Equiv.trans_apply, Equiv.trans_apply, SheafOfModules.freeHomEquiv_symm_comp]
    rfl
  refine ⟨Coyoneda.ext _ _ (fun f => E _ f) (fun f => (E _).symm f)
    (fun f => (E _).symm_apply_apply f) (fun f => (E _).apply_symm_apply f) ?_⟩
  intro N N' f g
  apply (E N').injective
  rw [hE, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Sheafifying along a locally bijective ring map `α` agrees with extending scalars along `α`
and then sheafifying along the identity. -/
private theorem sheafification_iso_sheafification_pullback (α : R₀ ⟶ R.obj) [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
    [J.WEqualsLocallyBijective AddCommGrpCat.{v}] [HasWeakSheafify J AddCommGrpCat.{v}]
    (hinj : Presheaf.IsLocallyInjective J (𝟙 R.obj))
    (hsurj : Presheaf.IsLocallySurjective J (𝟙 R.obj))
    [(PresheafOfModules.pushforward.{v} (F := 𝟭 C) α).IsRightAdjoint]
    (P : PresheafOfModules.{v} R₀) :
    Nonempty ((PresheafOfModules.sheafification α).obj P ≅
      (@PresheafOfModules.sheafification.{v} _ _ J _ R (𝟙 R.obj) hinj hsurj _ _).obj
        ((PresheafOfModules.pullback.{v} (F := 𝟭 C) α).obj P)) := by
  let adj₁ := PresheafOfModules.sheafificationAdjunction.{v} α
  let adj₂ := (PresheafOfModules.pullbackPushforwardAdjunction.{v} (F := 𝟭 C) α).comp
    (@PresheafOfModules.sheafificationAdjunction.{v} _ _ J _ R (𝟙 R.obj) hinj hsurj _ _)
  exact ⟨(adj₁.leftAdjointUniq (adj₂.ofNatIsoRight (Iso.refl _))).app P⟩

end SheafificationHelpers

/-- Let `P` be a presheaf of modules over the presheaf of global functions on the small étale
site of `Y`. Suppose there is a family of objects `X i` covering the terminal object such that,
over each `X i`, `P` is free of rank `ρ` on sections `s : Fin ρ → P(X i)`: for every morphism
`f : V ⟶ X i`, every element of `P(V)` is uniquely an `𝒪(V)`-linear combination of the
restrictions of the `s k`. Then the sheaf of modules over the étale structure sheaf obtained
from `P` by extending scalars to the sheafified ring and sheafifying has constant rank `ρ` in the
sense of `EtaleModuleHasRank`. -/
@[blueprint "def.locally_free_section_zero_substack.etale_presheaf_sheafification_has_rank"]
theorem etalePresheafSheafification_hasRank {Y : SchPseudofunctor.{u}}
    (P : PresheafOfModules.{u + 1} (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat)) (ρ : ℕ)
    (hP : ∃ (I : Type (u + 1)) (X : I → AlgebraicSpaceEtaleObject Y),
      (etaleTopology Y).CoversTop X ∧ ∀ i, ∃ s : Fin ρ → P.obj (op (X i)),
        ∀ (V : AlgebraicSpaceEtaleObject Y) (f : V ⟶ X i),
          Function.Bijective
            (fun a : Fin ρ → (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat).obj (op V) =>
              ∑ k, a k • (show P.obj (op V) from (P.map f.op).hom (s k)))) :
    EtaleModuleHasRank
      ((PresheafOfModules.pullback.{u + 1} (F := 𝟭 _)
          (toSheafify (etaleTopology Y) (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat)) ⋙
        @PresheafOfModules.sheafification.{u + 1} _ _ (etaleTopology Y)
          (structureSheaf Y).obj (structureSheaf Y) (𝟙 (structureSheaf Y).obj)
          ⟨fun x y h => by
            have hxy : x = y := h
            subst hxy
            have htop : Presheaf.equalizerSieve (F := (structureSheaf Y).obj) x x = ⊤ := by
              ext W g; simp [Presheaf.equalizerSieve]
            rw [htop]; exact GrothendieckTopology.top_mem _ _⟩
          ⟨fun s => by
            have htop : Presheaf.imageSieve (𝟙 (structureSheaf Y).obj) s = ⊤ := by
              ext W g; simp [Presheaf.imageSieve]
            rw [htop]; exact GrothendieckTopology.top_mem _ _⟩ _ _).obj P) ρ := by
  obtain ⟨I, X, hX, hs⟩ := hP
  refine (fun ⟨q, hq, hrank⟩ => EtaleModuleHasRank.intro q hq hrank)
    (etaleModuleHasRank_of_isos (C := AlgebraicSpaceEtaleObject Y) (J := etaleTopology Y)
      (R := structureSheaf Y) _ ρ X hX fun i => ?_)
  let R₀ := structurePresheaf Y ⋙ forget₂ CommRingCat RingCat
  let φ : R₀ ⟶ (structureSheaf Y).obj := toSheafify (etaleTopology Y) R₀
  have h1 : (etaleTopology Y).HasSheafCompose (forget RingCat.{u + 1}) := inferInstance
  have h2 : (etaleTopology Y).PreservesSheafification (forget RingCat.{u + 1}) := inferInstance
  have hφi : Presheaf.IsLocallyInjective (etaleTopology Y) φ :=
    Presheaf.isLocallyInjective_toSheafify' (J := etaleTopology Y) (D := RingCat.{u + 1}) R₀
  have hφs : Presheaf.IsLocallySurjective (etaleTopology Y) φ :=
    Presheaf.isLocallySurjective_toSheafify' (J := etaleTopology Y) (D := RingCat.{u + 1}) R₀
  obtain ⟨s, hsi⟩ := hs i
  refine ⟨?_ ≪≫ (SheafOfModules.overFunctor _ (X i)).mapIso (sheafification_iso_sheafification_pullback φ _ _ P).some⟩
  let P' := (PresheafOfModules.pushforward (F := Over.forget (X i)) (𝟙 _)).obj P
  let s' : ULift.{u + 1} (Fin ρ) → P'.sections := fun k =>
    P'.sectionsMk (fun V => (P.map V.unop.hom.op).hom (s k.down)) (by
      intro V W g
      change P.map ((Over.forget (X i)).map g.unop).op (P.map V.unop.hom.op (s k.down)) =
        P.map W.unop.hom.op (s k.down)
      rw [← PresheafOfModules.map_comp_apply]
      exact P.congr_map_apply (by rw [← op_comp]; exact congrArg Quiver.Hom.op (Over.w g.unop))
        _)
  have hs' : ∀ V, Function.Bijective
      (fun a : ULift.{u + 1} (Fin ρ) → ((Over.forget (X i)).op ⋙ R₀).obj V =>
        ∑ k, a k • (s' k).eval V) := by
    intro V
    have h := hsi V.unop.left V.unop.hom
    have heq : (fun a : ULift.{u + 1} (Fin ρ) → ((Over.forget (X i)).op ⋙ R₀).obj V =>
          ∑ k, a k • (s' k).eval V) =
        (fun b : Fin ρ → R₀.obj (op V.unop.left) =>
          ∑ k, b k • (show P.obj (op V.unop.left) from (P.map V.unop.hom.op).hom (s k))) ∘
          (Equiv.arrowCongr Equiv.ulift (Equiv.refl _)) := by
      funext a
      exact (Fintype.sum_equiv Equiv.ulift _ _ (fun k => rfl))
    rw [heq]
    exact h.comp (Equiv.bijective _)
  exact (sheafification_iso_free_of_basis (R := (structureSheaf Y).over (X i)) _ (hinj := isLocallyInjective_whiskerLeft_overForget φ (X i))
      (hsurj := isLocallySurjective_whiskerLeft_overForget φ (X i)) P' s' hs').some.symm ≪≫
    (sheafification_over_iso φ (X i) (isLocallyInjective_whiskerLeft_overForget φ (X i))
      (isLocallySurjective_whiskerLeft_overForget φ (X i)) P).some.symm

end HodgeAtoms.Stack
