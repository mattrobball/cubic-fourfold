module

public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.pushforward_functor
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.two_term_quasi_iso_slice_fp
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.pushforward_toB.api
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Slice sheafification, abelian cokernel exactness, and BF Prop 2.1 slice equivalence

Private helper module providing:
1. Universe-polymorphic `Presheaf.IsSheaf K P ↔ Presieve.IsSheaf K (P ⋙ forget AddCommGrpCat.{w})`.
2. Global `Type w` and `AddCommGrpCat.{w}` sheafification from slice-level
   `HasWeakSheafify (J.over U) (Type w)` and `(J.over U).WEqualsLocallyBijective (Type w)`.
3. Explicit local exactness characterizations of `Limits.kernel.map` and `Limits.cokernel.map`
   for morphisms of sheaves of abelian groups.
4. Proofs of faithfulness, fullness, and the fiber-product torsor properties for
   `QuotientObject.pushforward` along a quasi-isomorphism of two-term complexes.
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack.TwoTermSliceExact

/-! ## Section 1: Concrete functor/sheaf helpers (arbitrary universes `u, v, w`) -/

private lemma typeMap_comp_app {D : Type*} [Category D] (F : Dᵒᵖ ⥤ Type w)
    {X Y Z : Dᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) :
    F.map (f ≫ g) x = F.map g (F.map f x) := by
  rw [F.map_comp]; rfl

private lemma typeMap_id_app {D : Type*} [Category D] (F : Dᵒᵖ ⥤ Type w)
    (X : Dᵒᵖ) (x : F.obj X) : F.map (𝟙 X) x = x := by
  rw [F.map_id]; rfl

private lemma typeNat_app {D : Type*} [Category D] {F G : Dᵒᵖ ⥤ Type w}
    (η : F ⟶ G) {X Y : Dᵒᵖ} (f : X ⟶ Y) (x : F.obj X) :
    η.app Y (F.map f x) = G.map f (η.app X x) :=
  ConcreteCategory.congr_hom (η.naturality f) x

private lemma addMap_comp_app {D : Type*} [Category D] (F : Dᵒᵖ ⥤ AddCommGrpCat.{w})
    {X Y Z : Dᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) :
    F.map (f ≫ g) x = F.map g (F.map f x) := by
  rw [F.map_comp]; rfl

private lemma addMap_id_app {D : Type*} [Category D] (F : Dᵒᵖ ⥤ AddCommGrpCat.{w})
    (X : Dᵒᵖ) (x : F.obj X) : F.map (𝟙 X) x = x := by
  rw [F.map_id]; rfl

private lemma addNat_app {D : Type*} [Category D] {F G : Dᵒᵖ ⥤ AddCommGrpCat.{w}}
    (η : F ⟶ G) {X Y : Dᵒᵖ} (f : X ⟶ Y) (x : F.obj X) :
    η.app Y (F.map f x) = G.map f (η.app X x) :=
  ConcreteCategory.congr_hom (η.naturality f) x

private lemma addHom_add {M N : AddCommGrpCat.{w}} (f : M ⟶ N) (x y : M) :
    f (x + y) = f x + f y := f.hom.map_add x y

private lemma addHom_sub {M N : AddCommGrpCat.{w}} (f : M ⟶ N) (x y : M) :
    f (x - y) = f x - f y := f.hom.map_sub x y

private lemma addHom_neg {M N : AddCommGrpCat.{w}} (f : M ⟶ N) (x : M) :
    f (-x) = -f x := f.hom.map_neg x

private lemma addHom_zero {M N : AddCommGrpCat.{w}} (f : M ⟶ N) :
    f 0 = 0 := f.hom.map_zero

private def torsorIsoOfHom {D : Type*} [Category D] {K : GrothendieckTopology D}
    {G : Sheaf K GrpCat.{w}} {P Q : Sheaf.Torsor G} (f : P ⟶ Q) : P ≅ Q := by
  haveI : IsIso f.hom := Sheaf.Torsor.isIso_hom f
  refine ⟨f, ⟨inv f.hom, ?_⟩, Sheaf.Torsor.hom_ext (IsIso.hom_inv_id f.hom),
    Sheaf.Torsor.hom_ext (IsIso.inv_hom_id f.hom)⟩
  intro X g p
  have h (q : Q.sheaf.obj.obj X) : f.hom.hom.app X ((inv f.hom).hom.app X q) = q :=
    congrArg (fun k : Q.sheaf ⟶ Q.sheaf => k.hom.app X q) (IsIso.inv_hom_id f.hom)
  apply Sheaf.Torsor.injective_app f X
  change f.hom.hom.app X ((inv f.hom).hom.app X (g • p)) =
    f.hom.hom.app X (g • (inv f.hom).hom.app X p)
  rw [h, f.map_smul]
  exact congrArg (g • ·) (h p).symm

private lemma sheaf_eq_of_locally_eq {D : Type*} [Category D] {K : GrothendieckTopology D}
    {S : Sheaf K (Type w)} {W : D} {x y : S.obj.obj (op W)}
    {R : Sieve W} (hR : R ∈ K W)
    (heq : ∀ ⦃V : D⦄ (g : V ⟶ W), R g → S.obj.map g.op x = S.obj.map g.op y) :
    x = y := by
  have hsh : Presieve.IsSheafFor S.obj (R : Presieve W) :=
    ((isSheaf_iff_isSheaf_of_type K S.obj).1 S.property) R hR
  refine hsh.isSeparatedFor (fun V g _ => S.obj.map g.op x) x y ?_ ?_
  · intro V g _; rfl
  · intro V g hg; exact (heq g hg).symm

private lemma sheaf_existsUnique_of_sieve {D : Type*} [Category D] {K : GrothendieckTopology D}
    (S : Sheaf K (Type w)) {W : D} {R : Sieve W} (hR : R ∈ K W)
    (fam : Presieve.FamilyOfElements S.obj (R : Presieve W)) (hcomp : fam.Compatible) :
    ∃! s : S.obj.obj (op W), ∀ ⦃V : D⦄ (g : V ⟶ W) (hg : R g), S.obj.map g.op s = fam g hg := by
  have hsh : Presieve.IsSheafFor S.obj (R : Presieve W) :=
    ((isSheaf_iff_isSheaf_of_type K S.obj).1 S.property) R hR
  obtain ⟨s, hs, huniq⟩ := hsh fam hcomp
  exact ⟨s, fun V g hg => hs g hg, fun s' hs' => huniq s' (fun V g hg => hs' g hg)⟩

/-- Universe-polymorphic equivalence between `Hom_{AddCommGrpCat}(ULift ℤ, M)` and `M`. -/
private def uliftIntHomIso (M : AddCommGrpCat.{w}) :
    (AddCommGrpCat.of (ULift.{w} ℤ) ⟶ M) ≃ M where
  toFun φ := φ (ULift.up (1 : ℤ))
  invFun x := AddCommGrpCat.ofHom
    { toFun := fun n => n.down • x
      map_zero' := zero_zsmul x
      map_add' := fun a b => add_zsmul x a.down b.down }
  left_inv φ := by
    ext ⟨n⟩
    change n • φ (ULift.up 1) = φ (ULift.up n)
    rw [← map_zsmul φ.hom n (ULift.up (1 : ℤ))]
    congr 1
    exact ULift.ext (by simp)
  right_inv x := one_zsmul x

private def coyonedaUliftIntIsoForget {D : Type*} [Category D] (P : Dᵒᵖ ⥤ AddCommGrpCat.{w}) :
    P ⋙ coyoneda.obj (op (AddCommGrpCat.of (ULift.{w} ℤ))) ≅ P ⋙ forget AddCommGrpCat.{w} :=
  NatIso.ofComponents
    (fun X => (uliftIntHomIso (P.obj X)).toIso)
    (fun f => by ext φ; rfl)

private def addSheafToTypeSheaf {D : Type*} [Category D] {K : GrothendieckTopology D}
    (A : Sheaf K AddCommGrpCat.{w}) : Sheaf K (Type w) :=
  ⟨A.obj ⋙ forget AddCommGrpCat.{w}, by
    rw [isSheaf_iff_isSheaf_of_type]
    exact Presieve.isSheaf_iso K (coyonedaUliftIntIsoForget A.obj)
      (A.property (AddCommGrpCat.of (ULift.{w} ℤ)))⟩

private lemma isSheaf_addCommGrp_of_forget {D : Type*} [Category D] {K : GrothendieckTopology D}
    (P : Dᵒᵖ ⥤ AddCommGrpCat.{w}) (hP : Presieve.IsSheaf K (P ⋙ forget AddCommGrpCat.{w})) :
    Presheaf.IsSheaf K P := by
  intro E W R hR fam hcomp
  have hsh : Presieve.IsSheafFor (P ⋙ forget AddCommGrpCat.{w}) (R : Presieve W) := hP R hR
  let famHom : ∀ ⦃V : D⦄ (g : V ⟶ W), R g → (E ⟶ P.obj (op V)) := fun V g hg => fam g hg
  have hex : ∀ e : E, ∃! s : P.obj (op W),
      ∀ ⦃V : D⦄ (g : V ⟶ W) (hg : R g), P.map g.op s = famHom g hg e := by
    intro e
    let fam_e : Presieve.FamilyOfElements (P ⋙ forget AddCommGrpCat.{w}) (R : Presieve W) :=
      fun V g hg => famHom g hg e
    have hcomp_e : fam_e.Compatible := by
      intro V₁ V₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hsq
      have hc : famHom f₁ hf₁ ≫ P.map g₁.op = famHom f₂ hf₂ ≫ P.map g₂.op :=
        hcomp g₁ g₂ hf₁ hf₂ hsq
      exact ConcreteCategory.congr_hom hc e
    obtain ⟨s, hs, hu⟩ := hsh fam_e hcomp_e
    exact ⟨s, fun V g hg => hs g hg, fun s' hs' => hu s' (fun V g hg => hs' g hg)⟩
  let ψ : E ⟶ P.obj (op W) := AddCommGrpCat.ofHom
    { toFun := fun e => (hex e).choose
      map_zero' := by
        refine ((hex 0).choose_spec.2 0 ?_).symm
        intro V g hg
        rw [addHom_zero, addHom_zero]
      map_add' := fun e₁ e₂ => by
        refine ((hex (e₁ + e₂)).choose_spec.2 ((hex e₁).choose + (hex e₂).choose) ?_).symm
        intro V g hg
        rw [addHom_add, addHom_add, (hex e₁).choose_spec.1 g hg, (hex e₂).choose_spec.1 g hg] }
  refine ⟨ψ, ?_, ?_⟩
  · intro V g hg
    change ψ ≫ P.map g.op = famHom g hg
    ext e
    exact (hex e).choose_spec.1 g hg
  · intro ψ' hψ'
    let ψ'' : E ⟶ P.obj (op W) := ψ'
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun e => ?_)
    exact (hex e).choose_spec.2 (ψ'' e)
      (fun V g hg => ConcreteCategory.congr_hom (hψ' g hg) e)

private lemma addSheaf_eq_of_locally_eq {D : Type*} [Category D] {K : GrothendieckTopology D}
    {A : Sheaf K AddCommGrpCat.{w}} {W : D} {x y : A.obj.obj (op W)}
    {R : Sieve W} (hR : R ∈ K W)
    (heq : ∀ ⦃V : D⦄ (g : V ⟶ W), R g → A.obj.map g.op x = A.obj.map g.op y) :
    x = y :=
  sheaf_eq_of_locally_eq (S := addSheafToTypeSheaf A) hR heq

private lemma addSheaf_existsUnique_of_sieve {D : Type*} [Category D] {K : GrothendieckTopology D}
    (A : Sheaf K AddCommGrpCat.{w}) {W : D} {R : Sieve W} (hR : R ∈ K W)
    (fam : Presieve.FamilyOfElements (A.obj ⋙ forget AddCommGrpCat.{w}) (R : Presieve W))
    (hcomp : fam.Compatible) :
    ∃! s : A.obj.obj (op W), ∀ ⦃V : D⦄ (g : V ⟶ W) (hg : R g), A.obj.map g.op s = fam g hg :=
  sheaf_existsUnique_of_sieve (addSheafToTypeSheaf A) hR fam hcomp

/-! ## Section 2: Slice-to-global `Type w` and `AddCommGrpCat.{w}` sheafification -/

section SliceSheafify

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
variable [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

private lemma overMap_isLocallyInjective {V U : C} (f : V ⟶ U)
    {F₁ F₂ : (Over U)ᵒᵖ ⥤ Type w} (φ : F₁ ⟶ F₂) [Presheaf.IsLocallyInjective (J.over U) φ] :
    Presheaf.IsLocallyInjective (J.over V) (Functor.whiskerLeft (Over.map f).op φ) where
  equalizerSieve_mem {W} x y h := by
    have hmem : Presheaf.equalizerSieve (F := F₁) (X := op ((Over.map f).obj W.unop)) x y ∈
        (J.over U) ((Over.map f).obj W.unop) :=
      Presheaf.equalizerSieve_mem (J.over U) φ x y h
    rw [GrothendieckTopology.mem_over_iff] at hmem ⊢
    refine J.superset_covering ?_ hmem
    intro Z g hg
    change (Sieve.overEquiv W.unop (Presheaf.equalizerSieve x y)).arrows g
    rw [Sieve.overEquiv_iff]
    change (Sieve.overEquiv ((Over.map f).obj W.unop)
      (Presheaf.equalizerSieve (F := F₁) x y)).arrows g at hg
    rw [Sieve.overEquiv_iff] at hg
    change F₁.map ((Over.map f).map (Over.homMk g rfl : Over.mk (g ≫ W.unop.hom) ⟶ W.unop)).op x =
      F₁.map ((Over.map f).map (Over.homMk g rfl : Over.mk (g ≫ W.unop.hom) ⟶ W.unop)).op y
    let hIso : (Over.map f).obj (Over.mk (g ≫ W.unop.hom)) ≅
        Over.mk (g ≫ ((Over.map f).obj W.unop).hom) :=
      Over.isoMk (Iso.refl Z) (by simp [Category.assoc])
    have hcomm : hIso.hom ≫ (Over.homMk g rfl : Over.mk (g ≫ ((Over.map f).obj W.unop).hom) ⟶
        (Over.map f).obj W.unop) =
        (Over.map f).map (Over.homMk g rfl : Over.mk (g ≫ W.unop.hom) ⟶ W.unop) := by
      ext; simp [hIso]
    rw [← hcomm, op_comp, typeMap_comp_app, typeMap_comp_app]
    exact congrArg (F₁.map hIso.hom.op) hg

private lemma overMap_isLocallySurjective {V U : C} (f : V ⟶ U)
    {F₁ F₂ : (Over U)ᵒᵖ ⥤ Type w} (φ : F₁ ⟶ F₂) [Presheaf.IsLocallySurjective (J.over U) φ] :
    Presheaf.IsLocallySurjective (J.over V) (Functor.whiskerLeft (Over.map f).op φ) where
  imageSieve_mem {W} s := by
    have hmem : Presheaf.imageSieve φ (U := (Over.map f).obj W) s ∈
        (J.over U) ((Over.map f).obj W) :=
      Presheaf.imageSieve_mem (J.over U) φ s
    rw [GrothendieckTopology.mem_over_iff] at hmem ⊢
    refine J.superset_covering ?_ hmem
    intro Z g hg
    change (Sieve.overEquiv W
      (Presheaf.imageSieve (Functor.whiskerLeft (Over.map f).op φ) s)).arrows g
    rw [Sieve.overEquiv_iff]
    change (Sieve.overEquiv ((Over.map f).obj W) (Presheaf.imageSieve φ s)).arrows g at hg
    rw [Sieve.overEquiv_iff] at hg
    obtain ⟨p, hp⟩ := hg
    let hIso : (Over.map f).obj (Over.mk (g ≫ W.hom)) ≅
        Over.mk (g ≫ ((Over.map f).obj W).hom) :=
      Over.isoMk (Iso.refl Z) (by simp [Category.assoc])
    have hcomm : hIso.hom ≫ (Over.homMk g rfl : Over.mk (g ≫ ((Over.map f).obj W).hom) ⟶
        (Over.map f).obj W) =
        (Over.map f).map (Over.homMk g rfl : Over.mk (g ≫ W.hom) ⟶ W) := by
      ext; simp [hIso]
    refine ⟨F₁.map hIso.hom.op p, ?_⟩
    change φ.app (op ((Over.map f).obj (Over.mk (g ≫ W.hom)))) (F₁.map hIso.hom.op p) =
      F₂.map ((Over.map f).map (Over.homMk g rfl : Over.mk (g ≫ W.hom) ⟶ W)).op s
    rw [typeNat_app, hp, ← hcomm, op_comp, typeMap_comp_app]

private def overMapSheafifyMap (P : Cᵒᵖ ⥤ Type w) {V U : C} (f : V ⟶ U) :
    (presheafToSheaf (J.over V) (Type w)).obj ((Over.forget V).op ⋙ P) ⟶
      ((Over.map f).sheafPushforwardContinuous (Type w) (J.over V) (J.over U)).obj
        ((presheafToSheaf (J.over U) (Type w)).obj ((Over.forget U).op ⋙ P)) :=
  ObjectProperty.homMk
    (sheafifyLift (J.over V)
      (Functor.whiskerLeft (Over.map f).op (toSheafify (J.over U) ((Over.forget U).op ⋙ P)))
      (((Over.map f).sheafPushforwardContinuous (Type w) (J.over V) (J.over U)).obj
        ((presheafToSheaf (J.over U) (Type w)).obj ((Over.forget U).op ⋙ P))).property)

private lemma toSheafify_comp_overMapSheafifyMap (P : Cᵒᵖ ⥤ Type w) {V U : C} (f : V ⟶ U) :
    toSheafify (J.over V) ((Over.forget V).op ⋙ P) ≫ (overMapSheafifyMap J P f).hom =
      Functor.whiskerLeft (Over.map f).op (toSheafify (J.over U) ((Over.forget U).op ⋙ P)) :=
  toSheafify_sheafifyLift (J.over V) _ _

private lemma isIso_overMapSheafifyMap (P : Cᵒᵖ ⥤ Type w) {V U : C} (f : V ⟶ U) :
    IsIso (overMapSheafifyMap J P f) := by
  let S_V := (presheafToSheaf (J.over V) (Type w)).obj ((Over.forget V).op ⋙ P)
  let S_U := (presheafToSheaf (J.over U) (Type w)).obj ((Over.forget U).op ⋙ P)
  let T := ((Over.map f).sheafPushforwardContinuous (Type w) (J.over V) (J.over U)).obj S_U
  have h1 : Presheaf.IsLocallyInjective (J.over V)
      (Functor.whiskerLeft (Over.map f).op (toSheafify (J.over U) ((Over.forget U).op ⋙ P))) :=
    overMap_isLocallyInjective J f _
  have h2 : Presheaf.IsLocallySurjective (J.over V)
      (Functor.whiskerLeft (Over.map f).op (toSheafify (J.over U) ((Over.forget U).op ⋙ P))) :=
    overMap_isLocallySurjective J f _
  have hfac : toSheafify (J.over V) ((Over.forget V).op ⋙ P) ≫ (overMapSheafifyMap J P f).hom =
      Functor.whiskerLeft (Over.map f).op (toSheafify (J.over U) ((Over.forget U).op ⋙ P)) :=
    toSheafify_comp_overMapSheafifyMap J P f
  have hInj : Presheaf.IsLocallyInjective (J.over V) (overMapSheafifyMap J P f).hom :=
    @Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective_fac
      _ _ (J.over V) _ _ _ _ _ _ _ _ _ _ _ _ hfac h1 inferInstance
  have hSurj : Presheaf.IsLocallySurjective (J.over V) (overMapSheafifyMap J P f).hom :=
    @Presheaf.isLocallySurjective_of_isLocallySurjective_fac
      _ _ (J.over V) _ _ _ _ _ _ _ _ _ _ _ _ hfac h2
  have hW : (J.over V).W (overMapSheafifyMap J P f).hom :=
    @GrothendieckTopology.W_of_isLocallyBijective _ _ (J.over V) _ _ _ _ _ _ _ _ _ _ hInj hSurj
  have hIsoPresheaf : IsIso ((presheafToSheaf (J.over V) (Type w)).map
      (overMapSheafifyMap J P f).hom) :=
    Localization.inverts (presheafToSheaf (J.over V) (Type w)) ((J.over V).W) _ hW
  have hnat := (sheafificationAdjunction (J.over V) (Type w)).counit.naturality
    (overMapSheafifyMap J P f)
  dsimp only [Functor.id_map] at hnat
  have hcompIso : IsIso ((sheafificationAdjunction (J.over V) (Type w)).counit.app S_V ≫
      overMapSheafifyMap J P f) := by
    rw [← hnat]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hIsoPresheaf inferInstance
  exact @IsIso.of_isIso_comp_left _ _ _ _ _
    ((sheafificationAdjunction (J.over V) (Type w)).counit.app S_V)
    (overMapSheafifyMap J P f) _ hcompIso

private def overMapSheafifyIso (P : Cᵒᵖ ⥤ Type w) {V U : C} (f : V ⟶ U) :
    (presheafToSheaf (J.over V) (Type w)).obj ((Over.forget V).op ⋙ P) ≅
      ((Over.map f).sheafPushforwardContinuous (Type w) (J.over V) (J.over U)).obj
        ((presheafToSheaf (J.over U) (Type w)).obj ((Over.forget U).op ⋙ P)) :=
  haveI := isIso_overMapSheafifyMap J P f
  asIso (overMapSheafifyMap J P f)

private lemma overMapSheafifyIso_inv_hom_app (P : Cᵒᵖ ⥤ Type w) {V U : C} (f : V ⟶ U)
    (X : (Over V)ᵒᵖ) :
    (overMapSheafifyIso J P f).inv.hom.app X ≫ (overMapSheafifyMap J P f).hom.app X = 𝟙 _ :=
  congrArg (fun t : ((Over.map f).sheafPushforwardContinuous (Type w) (J.over V) (J.over U)).obj
      ((presheafToSheaf (J.over U) (Type w)).obj ((Over.forget U).op ⋙ P)) ⟶ _ => t.hom.app X)
    (overMapSheafifyIso J P f).inv_hom_id

private lemma overMapSheafifyIso_inv_hom_apply (P : Cᵒᵖ ⥤ Type w) {V U : C} (f : V ⟶ U)
    (X : (Over V)ᵒᵖ)
    (s : ((presheafToSheaf (J.over U) (Type w)).obj ((Over.forget U).op ⋙ P)).obj.obj
      (op ((Over.map f).obj X.unop))) :
    (overMapSheafifyMap J P f).hom.app X ((overMapSheafifyIso J P f).inv.hom.app X s) = s :=
  ConcreteCategory.congr_hom (overMapSheafifyIso_inv_hom_app J P f X) s

private lemma isIso_overMapSheafifyMap_app (P : Cᵒᵖ ⥤ Type w) {V U : C} (f : V ⟶ U)
    (X : (Over V)ᵒᵖ) : IsIso ((overMapSheafifyMap J P f).hom.app X) := by
  haveI := isIso_overMapSheafifyMap J P f
  exact ((evaluation (Over V)ᵒᵖ (Type w)).obj X).map_isIso
    ((sheafToPresheaf (J.over V) (Type w)).map (overMapSheafifyMap J P f))

private lemma overMapSheafifyMap_id_app (P : Cᵒᵖ ⥤ Type w) (U : C) (W : (Over U)ᵒᵖ) :
    (overMapSheafifyMap J P (𝟙 U)).hom.app W =
      ((presheafToSheaf (J.over U) (Type w)).obj ((Over.forget U).op ⋙ P)).obj.map
        (Over.homMk (𝟙 W.unop.left) (by simp) : (Over.map (𝟙 U)).obj W.unop ⟶ W.unop).op := by
  let S_U := (presheafToSheaf (J.over U) (Type w)).obj ((Over.forget U).op ⋙ P)
  let T := ((Over.map (𝟙 U)).sheafPushforwardContinuous (Type w) (J.over U) (J.over U)).obj S_U
  let ψ : S_U ⟶ T :=
    ObjectProperty.homMk
      { app := fun X => S_U.obj.map
          (Over.homMk (𝟙 X.unop.left) (by simp) : (Over.map (𝟙 U)).obj X.unop ⟶ X.unop).op
        naturality := fun X Y g => by
          change S_U.obj.map g ≫ S_U.obj.map _ = S_U.obj.map _ ≫ S_U.obj.map ((Over.map (𝟙 U)).map g.unop).op
          rw [← S_U.obj.map_comp, ← S_U.obj.map_comp]
          congr 1; apply Quiver.Hom.unop_inj; ext; simp }
  have hψ : overMapSheafifyMap J P (𝟙 U) = ψ := by
    apply Sheaf.hom_ext
    symm
    apply sheafifyLift_unique (J.over U)
    ext X x
    have hnat := typeNat_app (toSheafify (J.over U) ((Over.forget U).op ⋙ P))
      (Over.homMk (𝟙 X.unop.left) (by simp) : (Over.map (𝟙 U)).obj X.unop ⟶ X.unop).op x
    change S_U.obj.map (Over.homMk (𝟙 X.unop.left) (by simp) : (Over.map (𝟙 U)).obj X.unop ⟶ X.unop).op
      ((toSheafify (J.over U) ((Over.forget U).op ⋙ P)).app X x) =
      (toSheafify (J.over U) ((Over.forget U).op ⋙ P)).app (op ((Over.map (𝟙 U)).obj X.unop)) x
    rw [← hnat]
    congr 1
    exact typeMap_id_app P (op X.unop.left) x
  exact congrArg (fun k => k.hom.app W) hψ

private lemma overMapSheafifyMap_comp_app (P : Cᵒᵖ ⥤ Type w) {W V U : C}
    (g : W ⟶ V) (f : V ⟶ U) (X : (Over W)ᵒᵖ) :
    (overMapSheafifyMap J P (g ≫ f)).hom.app X =
      (overMapSheafifyMap J P g).hom.app X ≫
        (overMapSheafifyMap J P f).hom.app (op ((Over.map g).obj X.unop)) ≫
        ((presheafToSheaf (J.over U) (Type w)).obj ((Over.forget U).op ⋙ P)).obj.map
          (Over.homMk (𝟙 X.unop.left) (by simp) :
            (Over.map (g ≫ f)).obj X.unop ⟶ (Over.map f).obj ((Over.map g).obj X.unop)).op := by
  let S_W := (presheafToSheaf (J.over W) (Type w)).obj ((Over.forget W).op ⋙ P)
  let S_V := (presheafToSheaf (J.over V) (Type w)).obj ((Over.forget V).op ⋙ P)
  let S_U := (presheafToSheaf (J.over U) (Type w)).obj ((Over.forget U).op ⋙ P)
  let T := ((Over.map (g ≫ f)).sheafPushforwardContinuous (Type w) (J.over W) (J.over U)).obj S_U
  let ψ : S_W ⟶ T :=
    ObjectProperty.homMk
      { app := fun Y =>
          (overMapSheafifyMap J P g).hom.app Y ≫
            (overMapSheafifyMap J P f).hom.app (op ((Over.map g).obj Y.unop)) ≫
            S_U.obj.map (Over.homMk (𝟙 Y.unop.left) (by simp) :
              (Over.map (g ≫ f)).obj Y.unop ⟶ (Over.map f).obj ((Over.map g).obj Y.unop)).op
        naturality := fun Y Z k => by
          ext s
          have h1 := ConcreteCategory.congr_hom ((overMapSheafifyMap J P g).hom.naturality k) s
          have h2 := ConcreteCategory.congr_hom
            ((overMapSheafifyMap J P f).hom.naturality ((Over.map g).map k.unop).op)
            ((overMapSheafifyMap J P g).hom.app Y s)
          change S_U.obj.map _ ((overMapSheafifyMap J P f).hom.app (op ((Over.map g).obj Z.unop))
              ((overMapSheafifyMap J P g).hom.app Z (S_W.obj.map k s))) =
            S_U.obj.map ((Over.map (g ≫ f)).map k.unop).op
              (S_U.obj.map _ ((overMapSheafifyMap J P f).hom.app (op ((Over.map g).obj Y.unop))
                ((overMapSheafifyMap J P g).hom.app Y s)))
          erw [h1, h2, ← typeMap_comp_app S_U.obj, ← typeMap_comp_app S_U.obj]
          have hmor : ((Over.map f).map ((Over.map g).map k.unop)).op ≫
                (Over.homMk (𝟙 Z.unop.left) (by simp) :
                  (Over.map (g ≫ f)).obj Z.unop ⟶ (Over.map f).obj ((Over.map g).obj Z.unop)).op =
              (Over.homMk (𝟙 Y.unop.left) (by simp) :
                (Over.map (g ≫ f)).obj Y.unop ⟶ (Over.map f).obj ((Over.map g).obj Y.unop)).op ≫
                ((Over.map (g ≫ f)).map k.unop).op := by
            apply Quiver.Hom.unop_inj; ext; simp
          erw [hmor]
          rfl }
  have hψ : overMapSheafifyMap J P (g ≫ f) = ψ := by
    apply Sheaf.hom_ext
    symm
    apply sheafifyLift_unique (J.over W)
    ext Y x
    have h1 := ConcreteCategory.congr_hom
      (congrArg (fun t : (Over.forget W).op ⋙ P ⟶ _ => t.app Y)
        (toSheafify_comp_overMapSheafifyMap J P g)) x
    have h2 := ConcreteCategory.congr_hom
      (congrArg (fun t : (Over.forget V).op ⋙ P ⟶ _ => t.app (op ((Over.map g).obj Y.unop)))
        (toSheafify_comp_overMapSheafifyMap J P f)) x
    have hnat := typeNat_app (toSheafify (J.over U) ((Over.forget U).op ⋙ P))
      (Over.homMk (𝟙 Y.unop.left) (by simp) :
        (Over.map (g ≫ f)).obj Y.unop ⟶ (Over.map f).obj ((Over.map g).obj Y.unop)).op x
    change S_U.obj.map _ ((overMapSheafifyMap J P f).hom.app _
      ((overMapSheafifyMap J P g).hom.app Y
        ((toSheafify (J.over W) ((Over.forget W).op ⋙ P)).app Y x))) =
      (toSheafify (J.over U) ((Over.forget U).op ⋙ P)).app (op ((Over.map (g ≫ f)).obj Y.unop)) x
    erw [h1, h2, ← hnat]
    congr 1
    exact typeMap_id_app P (op Y.unop.left) x
  exact congrArg (fun k => k.hom.app X) hψ

private def sliceTypeSheafifyPresheaf (P : Cᵒᵖ ⥤ Type w) : Cᵒᵖ ⥤ Type w where
  obj U := ((presheafToSheaf (J.over U.unop) (Type w)).obj
    ((Over.forget U.unop).op ⋙ P)).obj.obj (op (Over.mk (𝟙 U.unop)))
  map {U V} f :=
    ((presheafToSheaf (J.over U.unop) (Type w)).obj
      ((Over.forget U.unop).op ⋙ P)).obj.map
        (Over.homMk f.unop (by simp) :
          (Over.map f.unop).obj (Over.mk (𝟙 V.unop)) ⟶ Over.mk (𝟙 U.unop)).op ≫
    (overMapSheafifyIso J P f.unop).inv.hom.app (op (Over.mk (𝟙 V.unop)))
  map_id U := by
    let S_U := (presheafToSheaf (J.over U.unop) (Type w)).obj ((Over.forget U.unop).op ⋙ P)
    have := isIso_overMapSheafifyMap_app J P (𝟙 U.unop) (op (Over.mk (𝟙 U.unop)))
    apply (cancel_mono ((overMapSheafifyMap J P (𝟙 U.unop)).hom.app (op (Over.mk (𝟙 U.unop))))).mp
    ext s
    change (overMapSheafifyMap J P (𝟙 U.unop)).hom.app (op (Over.mk (𝟙 U.unop)))
        ((overMapSheafifyIso J P (𝟙 U.unop)).inv.hom.app (op (Over.mk (𝟙 U.unop)))
          (S_U.obj.map (Over.homMk (𝟙 U.unop) (by simp) :
            (Over.map (𝟙 U.unop)).obj (Over.mk (𝟙 U.unop)) ⟶ Over.mk (𝟙 U.unop)).op s)) =
      (overMapSheafifyMap J P (𝟙 U.unop)).hom.app (op (Over.mk (𝟙 U.unop))) s
    erw [overMapSheafifyIso_inv_hom_apply, overMapSheafifyMap_id_app]
    rfl
  map_comp {U V W} f g := by
    let S_U := (presheafToSheaf (J.over U.unop) (Type w)).obj ((Over.forget U.unop).op ⋙ P)
    let S_V := (presheafToSheaf (J.over V.unop) (Type w)).obj ((Over.forget V.unop).op ⋙ P)
    have := isIso_overMapSheafifyMap_app J P (g.unop ≫ f.unop) (op (Over.mk (𝟙 W.unop)))
    apply (cancel_mono ((overMapSheafifyMap J P (g.unop ≫ f.unop)).hom.app
      (op (Over.mk (𝟙 W.unop))))).mp
    ext s
    let x0 := (overMapSheafifyIso J P f.unop).inv.hom.app (op (Over.mk (𝟙 V.unop)))
      (S_U.obj.map (Over.homMk f.unop (by simp) :
        (Over.map f.unop).obj (Over.mk (𝟙 V.unop)) ⟶ Over.mk (𝟙 U.unop)).op s)
    let x1 := (overMapSheafifyIso J P g.unop).inv.hom.app (op (Over.mk (𝟙 W.unop)))
      (S_V.obj.map (Over.homMk g.unop (by simp) :
        (Over.map g.unop).obj (Over.mk (𝟙 W.unop)) ⟶ Over.mk (𝟙 V.unop)).op x0)
    have hcomp_s : (overMapSheafifyMap J P (g.unop ≫ f.unop)).hom.app (op (Over.mk (𝟙 W.unop))) x1 =
        S_U.obj.map (Over.homMk (𝟙 W.unop) (by simp) :
            (Over.map (g.unop ≫ f.unop)).obj (Over.mk (𝟙 W.unop)) ⟶
              (Over.map f.unop).obj ((Over.map g.unop).obj (Over.mk (𝟙 W.unop)))).op
          ((overMapSheafifyMap J P f.unop).hom.app (op ((Over.map g.unop).obj (Over.mk (𝟙 W.unop))))
            ((overMapSheafifyMap J P g.unop).hom.app (op (Over.mk (𝟙 W.unop))) x1)) :=
      ConcreteCategory.congr_hom
        (overMapSheafifyMap_comp_app J P g.unop f.unop (op (Over.mk (𝟙 W.unop)))) x1
    have hnat_f : (overMapSheafifyMap J P f.unop).hom.app (op ((Over.map g.unop).obj (Over.mk (𝟙 W.unop))))
          (S_V.obj.map (Over.homMk g.unop (by simp) :
            (Over.map g.unop).obj (Over.mk (𝟙 W.unop)) ⟶ Over.mk (𝟙 V.unop)).op x0) =
        S_U.obj.map ((Over.map f.unop).map (Over.homMk g.unop (by simp) :
            (Over.map g.unop).obj (Over.mk (𝟙 W.unop)) ⟶ Over.mk (𝟙 V.unop))).op
          ((overMapSheafifyMap J P f.unop).hom.app (op (Over.mk (𝟙 V.unop))) x0) :=
      ConcreteCategory.congr_hom
        ((overMapSheafifyMap J P f.unop).hom.naturality
          (Over.homMk g.unop (by simp) :
            (Over.map g.unop).obj (Over.mk (𝟙 W.unop)) ⟶ Over.mk (𝟙 V.unop)).op) x0
    change (overMapSheafifyMap J P (g.unop ≫ f.unop)).hom.app (op (Over.mk (𝟙 W.unop)))
        ((overMapSheafifyIso J P (g.unop ≫ f.unop)).inv.hom.app (op (Over.mk (𝟙 W.unop)))
          (S_U.obj.map (Over.homMk (g.unop ≫ f.unop) (by simp) :
            (Over.map (g.unop ≫ f.unop)).obj (Over.mk (𝟙 W.unop)) ⟶ Over.mk (𝟙 U.unop)).op s)) =
      (overMapSheafifyMap J P (g.unop ≫ f.unop)).hom.app (op (Over.mk (𝟙 W.unop))) x1
    erw [overMapSheafifyIso_inv_hom_apply, hcomp_s]
    dsimp only [x1]
    erw [overMapSheafifyIso_inv_hom_apply, hnat_f]
    dsimp only [x0]
    erw [overMapSheafifyIso_inv_hom_apply, ← typeMap_comp_app S_U.obj, ← typeMap_comp_app S_U.obj]
    have hmor : (Over.homMk (g.unop ≫ f.unop) (by simp) :
          (Over.map (g.unop ≫ f.unop)).obj (Over.mk (𝟙 W.unop)) ⟶ Over.mk (𝟙 U.unop)).op =
        (Over.homMk f.unop (by simp) :
          (Over.map f.unop).obj (Over.mk (𝟙 V.unop)) ⟶ Over.mk (𝟙 U.unop)).op ≫
        ((Over.map f.unop).map (Over.homMk g.unop (by simp) :
          (Over.map g.unop).obj (Over.mk (𝟙 W.unop)) ⟶ Over.mk (𝟙 V.unop))).op ≫
        (Over.homMk (𝟙 W.unop) (by simp) :
          (Over.map (g.unop ≫ f.unop)).obj (Over.mk (𝟙 W.unop)) ⟶
            (Over.map f.unop).obj ((Over.map g.unop).obj (Over.mk (𝟙 W.unop)))).op := by
      apply Quiver.Hom.unop_inj; ext; simp
    erw [hmor]

private def sliceTypeSheafifyUnit (P : Cᵒᵖ ⥤ Type w) :
    P ⟶ sliceTypeSheafifyPresheaf J P where
  app U := (toSheafify (J.over U.unop) ((Over.forget U.unop).op ⋙ P)).app
    (op (Over.mk (𝟙 U.unop)))
  naturality {U V} f := by
    let S_U := (presheafToSheaf (J.over U.unop) (Type w)).obj ((Over.forget U.unop).op ⋙ P)
    have := isIso_overMapSheafifyMap_app J P f.unop (op (Over.mk (𝟙 V.unop)))
    apply (cancel_mono ((overMapSheafifyMap J P f.unop).hom.app (op (Over.mk (𝟙 V.unop))))).mp
    ext p
    have hto := ConcreteCategory.congr_hom
      (congrArg (fun t : (Over.forget V.unop).op ⋙ P ⟶ _ => t.app (op (Over.mk (𝟙 V.unop))))
        (toSheafify_comp_overMapSheafifyMap J P f.unop)) (P.map f p)
    have hnat := typeNat_app (toSheafify (J.over U.unop) ((Over.forget U.unop).op ⋙ P))
      (Over.homMk f.unop (by simp) :
        (Over.map f.unop).obj (Over.mk (𝟙 V.unop)) ⟶ Over.mk (𝟙 U.unop)).op p
    change (overMapSheafifyMap J P f.unop).hom.app (op (Over.mk (𝟙 V.unop)))
        ((toSheafify (J.over V.unop) ((Over.forget V.unop).op ⋙ P)).app
          (op (Over.mk (𝟙 V.unop))) (P.map f p)) =
      (overMapSheafifyMap J P f.unop).hom.app (op (Over.mk (𝟙 V.unop)))
        ((overMapSheafifyIso J P f.unop).inv.hom.app (op (Over.mk (𝟙 V.unop)))
          (S_U.obj.map (Over.homMk f.unop (by simp) :
            (Over.map f.unop).obj (Over.mk (𝟙 V.unop)) ⟶ Over.mk (𝟙 U.unop)).op
            ((toSheafify (J.over U.unop) ((Over.forget U.unop).op ⋙ P)).app
              (op (Over.mk (𝟙 U.unop))) p)))
    erw [overMapSheafifyIso_inv_hom_apply]
    exact hto.trans hnat

private lemma overMapSheafifyMap_eq_of_eq (P : Cᵒᵖ ⥤ Type w) {V U : C} {f₁ f₂ : V ⟶ U}
    (hf : f₁ = f₂) :
    (overMapSheafifyMap J P f₁).hom.app (op (Over.mk (𝟙 V))) ≫
      ((presheafToSheaf (J.over U) (Type w)).obj ((Over.forget U).op ⋙ P)).obj.map
        (Over.homMk (𝟙 V) (by simp) :
          Over.mk f₁ ⟶ (Over.map f₁).obj (Over.mk (𝟙 V))).op =
    (overMapSheafifyMap J P f₂).hom.app (op (Over.mk (𝟙 V))) ≫
      ((presheafToSheaf (J.over U) (Type w)).obj ((Over.forget U).op ⋙ P)).obj.map
        (Over.homMk (𝟙 V) (by simp [hf]) :
          Over.mk f₁ ⟶ (Over.map f₂).obj (Over.mk (𝟙 V))).op := by
  subst hf; rfl

private def sliceTypeSheafifyOverIso (P : Cᵒᵖ ⥤ Type w) (U : C) :
    (Over.forget U).op ⋙ sliceTypeSheafifyPresheaf J P ≅
      ((presheafToSheaf (J.over U) (Type w)).obj ((Over.forget U).op ⋙ P)).obj :=
  let S_U := (presheafToSheaf (J.over U) (Type w)).obj ((Over.forget U).op ⋙ P)
  NatIso.ofComponents
    (fun X =>
      ((sheafToPresheaf (J.over X.unop.left) (Type w)).mapIso
        (overMapSheafifyIso J P X.unop.hom)).app (op (Over.mk (𝟙 X.unop.left))) ≪≫
      S_U.obj.mapIso (Over.isoMk (Iso.refl X.unop.left) (by simp) :
        X.unop ≅ (Over.map X.unop.hom).obj (Over.mk (𝟙 X.unop.left))).op)
    (fun {X Y} g => by
      let S_X := (presheafToSheaf (J.over X.unop.left) (Type w)).obj ((Over.forget X.unop.left).op ⋙ P)
      have hw : Y.unop.hom = g.unop.left ≫ X.unop.hom := (Over.w g.unop).symm
      ext s
      let t := (overMapSheafifyIso J P g.unop.left).inv.hom.app (op (Over.mk (𝟙 Y.unop.left)))
        (S_X.obj.map (Over.homMk g.unop.left (by simp) :
          (Over.map g.unop.left).obj (Over.mk (𝟙 Y.unop.left)) ⟶ Over.mk (𝟙 X.unop.left)).op s)
      have heq_t := ConcreteCategory.congr_hom (overMapSheafifyMap_eq_of_eq J P hw) t
      have hcomp_t : (overMapSheafifyMap J P (g.unop.left ≫ X.unop.hom)).hom.app (op (Over.mk (𝟙 Y.unop.left))) t =
          S_U.obj.map (Over.homMk (𝟙 Y.unop.left) (by simp) :
              (Over.map (g.unop.left ≫ X.unop.hom)).obj (Over.mk (𝟙 Y.unop.left)) ⟶
                (Over.map X.unop.hom).obj ((Over.map g.unop.left).obj (Over.mk (𝟙 Y.unop.left)))).op
            ((overMapSheafifyMap J P X.unop.hom).hom.app
                (op ((Over.map g.unop.left).obj (Over.mk (𝟙 Y.unop.left))))
              ((overMapSheafifyMap J P g.unop.left).hom.app (op (Over.mk (𝟙 Y.unop.left))) t)) :=
        ConcreteCategory.congr_hom
          (overMapSheafifyMap_comp_app J P g.unop.left X.unop.hom (op (Over.mk (𝟙 Y.unop.left)))) t
      have hnat_X : (overMapSheafifyMap J P X.unop.hom).hom.app
            (op ((Over.map g.unop.left).obj (Over.mk (𝟙 Y.unop.left))))
            (S_X.obj.map (Over.homMk g.unop.left (by simp) :
              (Over.map g.unop.left).obj (Over.mk (𝟙 Y.unop.left)) ⟶ Over.mk (𝟙 X.unop.left)).op s) =
          S_U.obj.map ((Over.map X.unop.hom).map (Over.homMk g.unop.left (by simp) :
              (Over.map g.unop.left).obj (Over.mk (𝟙 Y.unop.left)) ⟶ Over.mk (𝟙 X.unop.left))).op
            ((overMapSheafifyMap J P X.unop.hom).hom.app (op (Over.mk (𝟙 X.unop.left))) s) :=
        ConcreteCategory.congr_hom
          ((overMapSheafifyMap J P X.unop.hom).hom.naturality
            (Over.homMk g.unop.left (by simp) :
              (Over.map g.unop.left).obj (Over.mk (𝟙 Y.unop.left)) ⟶ Over.mk (𝟙 X.unop.left)).op) s
      change S_U.obj.map (Over.homMk (𝟙 Y.unop.left) (by simp) :
            Y.unop ⟶ (Over.map Y.unop.hom).obj (Over.mk (𝟙 Y.unop.left))).op
          ((overMapSheafifyMap J P Y.unop.hom).hom.app (op (Over.mk (𝟙 Y.unop.left))) t) =
        S_U.obj.map g (S_U.obj.map (Over.homMk (𝟙 X.unop.left) (by simp) :
            X.unop ⟶ (Over.map X.unop.hom).obj (Over.mk (𝟙 X.unop.left))).op
          ((overMapSheafifyMap J P X.unop.hom).hom.app (op (Over.mk (𝟙 X.unop.left))) s))
      erw [heq_t]
      have hcomm_y : 𝟙 Y.unop.left ≫ (𝟙 Y.unop.left ≫ (g.unop.left ≫ X.unop.hom)) = Y.unop.hom := by
        rw [Category.id_comp, Category.id_comp, hw]
      change S_U.obj.map (Over.homMk (𝟙 Y.unop.left) hcomm_y :
            Y.unop ⟶ (Over.map (g.unop.left ≫ X.unop.hom)).obj (Over.mk (𝟙 Y.unop.left))).op
          ((overMapSheafifyMap J P (g.unop.left ≫ X.unop.hom)).hom.app (op (Over.mk (𝟙 Y.unop.left))) t) = _
      rw [hcomp_t]
      dsimp only [t]
      erw [overMapSheafifyIso_inv_hom_apply, hnat_X,
        ← typeMap_comp_app S_U.obj, ← typeMap_comp_app S_U.obj, ← typeMap_comp_app S_U.obj]
      have hmor : ((Over.map X.unop.hom).map (Over.homMk g.unop.left (by simp) :
            (Over.map g.unop.left).obj (Over.mk (𝟙 Y.unop.left)) ⟶ Over.mk (𝟙 X.unop.left))).op ≫
          (Over.homMk (𝟙 Y.unop.left) (by simp) :
            (Over.map (g.unop.left ≫ X.unop.hom)).obj (Over.mk (𝟙 Y.unop.left)) ⟶
              (Over.map X.unop.hom).obj ((Over.map g.unop.left).obj (Over.mk (𝟙 Y.unop.left)))).op ≫
          (Over.homMk (𝟙 Y.unop.left) hcomm_y :
            Y.unop ⟶ (Over.map (g.unop.left ≫ X.unop.hom)).obj (Over.mk (𝟙 Y.unop.left))).op =
        (Over.homMk (𝟙 X.unop.left) (by simp) :
          X.unop ⟶ (Over.map X.unop.hom).obj (Over.mk (𝟙 X.unop.left))).op ≫ g := by
        apply Quiver.Hom.unop_inj; ext; simp
      erw [hmor])

private lemma sliceTypeSheafifyUnit_comp_overIso (P : Cᵒᵖ ⥤ Type w) (U : C) :
    Functor.whiskerLeft (Over.forget U).op (sliceTypeSheafifyUnit J P) ≫
      (sliceTypeSheafifyOverIso J P U).hom =
      toSheafify (J.over U) ((Over.forget U).op ⋙ P) := by
  ext X x
  have hto : (overMapSheafifyMap J P X.unop.hom).hom.app (op (Over.mk (𝟙 X.unop.left)))
      ((toSheafify (J.over X.unop.left) ((Over.forget X.unop.left).op ⋙ P)).app
        (op (Over.mk (𝟙 X.unop.left))) x) =
      (toSheafify (J.over U) ((Over.forget U).op ⋙ P)).app
        (op ((Over.map X.unop.hom).obj (Over.mk (𝟙 X.unop.left)))) x :=
    ConcreteCategory.congr_hom
      (congrArg (fun t : (Over.forget X.unop.left).op ⋙ P ⟶ _ => t.app (op (Over.mk (𝟙 X.unop.left))))
        (toSheafify_comp_overMapSheafifyMap J P X.unop.hom)) x
  have hnat := typeNat_app (toSheafify (J.over U) ((Over.forget U).op ⋙ P))
    (Over.homMk (𝟙 X.unop.left) (by simp) :
      X.unop ⟶ (Over.map X.unop.hom).obj (Over.mk (𝟙 X.unop.left))).op x
  change ((presheafToSheaf (J.over U) (Type w)).obj ((Over.forget U).op ⋙ P)).obj.map _
      ((overMapSheafifyMap J P X.unop.hom).hom.app (op (Over.mk (𝟙 X.unop.left)))
        ((toSheafify (J.over X.unop.left) ((Over.forget X.unop.left).op ⋙ P)).app
          (op (Over.mk (𝟙 X.unop.left))) x)) =
    (toSheafify (J.over U) ((Over.forget U).op ⋙ P)).app X x
  erw [hto, ← hnat]
  congr 1
  exact typeMap_id_app P (op X.unop.left) x

private def sliceTypeSheafify (P : Cᵒᵖ ⥤ Type w) : Sheaf J (Type w) :=
  ⟨sliceTypeSheafifyPresheaf J P, by
    rw [isSheaf_iff_isSheaf_of_type]
    intro U R hR fam hcomp
    have hshU : Presieve.IsSheaf (J.over U) ((Over.forget U).op ⋙ sliceTypeSheafifyPresheaf J P) :=
      Presieve.isSheaf_iso (J.over U) (sliceTypeSheafifyOverIso J P U).symm
        ((isSheaf_iff_isSheaf_of_type (J.over U) _).1
          ((presheafToSheaf (J.over U) (Type w)).obj ((Over.forget U).op ⋙ P)).property)
    let R' : Sieve (Over.mk (𝟙 U)) := (Sieve.overEquiv (Over.mk (𝟙 U))).symm R
    have hR' : R' ∈ (J.over U) (Over.mk (𝟙 U)) :=
      GrothendieckTopology.overEquiv_symm_mem_over J (Over.mk (𝟙 U)) R hR
    have hshFor := hshU R' hR'
    let fam' : Presieve.FamilyOfElements ((Over.forget U).op ⋙ sliceTypeSheafifyPresheaf J P)
        (R' : Presieve (Over.mk (𝟙 U))) :=
      fun V g hg => fam g.left ((Sieve.overEquiv_symm_iff R g).1 hg)
    have hcomp' : fam'.Compatible := by
      intro V₁ V₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hsq
      exact hcomp g₁.left g₂.left ((Sieve.overEquiv_symm_iff R f₁).1 hf₁)
        ((Sieve.overEquiv_symm_iff R f₂).1 hf₂) (congrArg CommaMorphism.left hsq)
    obtain ⟨s, hs, huniq⟩ := hshFor fam' hcomp'
    refine ⟨s, ?_, ?_⟩
    · intro V g hg
      let g' : Over.mk g ⟶ Over.mk (𝟙 U) := Over.homMk g (Category.comp_id g)
      exact hs g' ((Sieve.overEquiv_symm_iff R g').2 hg)
    · intro s' hs'
      refine huniq s' fun V g hg => hs' g.left ((Sieve.overEquiv_symm_iff R g).1 hg)⟩

private lemma isLocallyInjective_sliceTypeSheafifyUnit (P : Cᵒᵖ ⥤ Type w) :
    Presheaf.IsLocallyInjective J (sliceTypeSheafifyUnit J P) where
  equalizerSieve_mem {U} x y h := by
    let x' : ((Over.forget U.unop).op ⋙ P).obj (op (Over.mk (𝟙 U.unop))) := x
    let y' : ((Over.forget U.unop).op ⋙ P).obj (op (Over.mk (𝟙 U.unop))) := y
    have hto := sliceTypeSheafifyUnit_comp_overIso J P U.unop
    have h' : (toSheafify (J.over U.unop) ((Over.forget U.unop).op ⋙ P)).app
        (op (Over.mk (𝟙 U.unop))) x' =
        (toSheafify (J.over U.unop) ((Over.forget U.unop).op ⋙ P)).app
        (op (Over.mk (𝟙 U.unop))) y' := by
      have hx := ConcreteCategory.congr_hom
        (congrArg (fun t : (Over.forget U.unop).op ⋙ P ⟶ _ => t.app (op (Over.mk (𝟙 U.unop)))) hto) x'
      have hy := ConcreteCategory.congr_hom
        (congrArg (fun t : (Over.forget U.unop).op ⋙ P ⟶ _ => t.app (op (Over.mk (𝟙 U.unop)))) hto) y'
      exact hx.symm.trans ((congrArg ((sliceTypeSheafifyOverIso J P U.unop).hom.app
        (op (Over.mk (𝟙 U.unop)))) h).trans hy)
    have hmem := Presheaf.equalizerSieve_mem (J.over U.unop)
      (toSheafify (J.over U.unop) ((Over.forget U.unop).op ⋙ P)) x' y' h'
    rw [GrothendieckTopology.mem_over_iff] at hmem
    refine J.superset_covering ?_ hmem
    intro V g hg
    change (Sieve.overEquiv (Over.mk (𝟙 U.unop)) _).arrows g at hg
    rw [Sieve.overEquiv_iff] at hg
    exact hg

private lemma isLocallySurjective_sliceTypeSheafifyUnit (P : Cᵒᵖ ⥤ Type w) :
    Presheaf.IsLocallySurjective J (sliceTypeSheafifyUnit J P) where
  imageSieve_mem {U} s := by
    let e := sliceTypeSheafifyOverIso J P U
    have hto := sliceTypeSheafifyUnit_comp_overIso J P U
    let s' : (sheafify (J.over U) ((Over.forget U).op ⋙ P)).obj (op (Over.mk (𝟙 U))) :=
      e.hom.app (op (Over.mk (𝟙 U))) s
    have hmem : Presheaf.imageSieve (toSheafify (J.over U) ((Over.forget U).op ⋙ P))
        (U := Over.mk (𝟙 U)) s' ∈ (J.over U) (Over.mk (𝟙 U)) :=
      Presheaf.imageSieve_mem (J.over U)
        (toSheafify (J.over U) ((Over.forget U).op ⋙ P)) s'
    rw [GrothendieckTopology.mem_over_iff] at hmem
    refine J.superset_covering ?_ hmem
    intro V g hg
    change (Sieve.overEquiv (Over.mk (𝟙 U)) _).arrows g at hg
    rw [Sieve.overEquiv_iff] at hg
    obtain ⟨p, hp⟩ := hg
    refine ⟨p, ?_⟩
    let g' : Over.mk (g ≫ 𝟙 U) ⟶ Over.mk (𝟙 U) := Over.homMk g rfl
    have hnat := typeNat_app e.hom g'.op s
    have hto_p := ConcreteCategory.congr_hom
      (congrArg (fun t : (Over.forget U).op ⋙ P ⟶ _ => t.app (op (Over.mk (g ≫ 𝟙 U)))) hto) p
    have heq : e.hom.app (op (Over.mk (g ≫ 𝟙 U))) ((sliceTypeSheafifyUnit J P).app (op V) p) =
        e.hom.app (op (Over.mk (g ≫ 𝟙 U))) ((sliceTypeSheafifyPresheaf J P).map g.op s) :=
      hto_p.trans (hp.trans hnat.symm)
    have hinj : Function.Injective (e.hom.app (op (Over.mk (g ≫ 𝟙 U)))) := by
      intro a b hab
      have hinv := congrArg (e.inv.app (op (Over.mk (g ≫ 𝟙 U)))) hab
      have h1 := ConcreteCategory.congr_hom
        (congrArg (fun t : _ ⟶ (Over.forget U).op ⋙ sliceTypeSheafifyPresheaf J P =>
          t.app (op (Over.mk (g ≫ 𝟙 U)))) e.hom_inv_id) a
      have h2 := ConcreteCategory.congr_hom
        (congrArg (fun t : _ ⟶ (Over.forget U).op ⋙ sliceTypeSheafifyPresheaf J P =>
          t.app (op (Over.mk (g ≫ 𝟙 U)))) e.hom_inv_id) b
      exact h1.symm.trans (hinv.trans h2)
    exact hinj heq

/-- Existence and uniqueness of lifted addition on `sliceTypeSheafify J (P ⋙ forget _)`. -/
private lemma sliceAbAddEx (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (U : C)
    (x y : (sliceTypeSheafify J (P ⋙ forget AddCommGrpCat.{w})).obj.obj (op U)) :
    ∃! z : (sliceTypeSheafify J (P ⋙ forget AddCommGrpCat.{w})).obj.obj (op U),
      ∀ ⦃V : C⦄ (g : V ⟶ U) (p q : P.obj (op V)),
        (sliceTypeSheafifyUnit J (P ⋙ forget AddCommGrpCat.{w})).app (op V) p =
          (sliceTypeSheafify J (P ⋙ forget AddCommGrpCat.{w})).obj.map g.op x →
        (sliceTypeSheafifyUnit J (P ⋙ forget AddCommGrpCat.{w})).app (op V) q =
          (sliceTypeSheafify J (P ⋙ forget AddCommGrpCat.{w})).obj.map g.op y →
        (sliceTypeSheafify J (P ⋙ forget AddCommGrpCat.{w})).obj.map g.op z =
          (sliceTypeSheafifyUnit J (P ⋙ forget AddCommGrpCat.{w})).app (op V) (p + q) := by
  let P0 := P ⋙ forget AddCommGrpCat.{w}
  let Q := sliceTypeSheafify J P0
  let η : P0 ⟶ Q.obj := sliceTypeSheafifyUnit J P0
  have : Presheaf.IsLocallyInjective J η := isLocallyInjective_sliceTypeSheafifyUnit J P0
  have : Presheaf.IsLocallySurjective J η := isLocallySurjective_sliceTypeSheafifyUnit J P0
  let R := Presheaf.imageSieve η (U := U) x ⊓ Presheaf.imageSieve η (U := U) y
  have hR : R ∈ J U :=
    J.intersection_covering (Presheaf.imageSieve_mem J η x) (Presheaf.imageSieve_mem J η y)
  let fam : Presieve.FamilyOfElements Q.obj (R : Presieve U) :=
    fun V g hg => η.app (op V) (hg.1.choose + hg.2.choose)
  have hcomp : fam.Compatible := by
    intro V₁ V₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hsq
    have heq₁ : η.app (op Z) (P.map g₁.op hf₁.1.choose) =
        η.app (op Z) (P.map g₂.op hf₂.1.choose) := by
      change η.app (op Z) (P0.map g₁.op hf₁.1.choose) = η.app (op Z) (P0.map g₂.op hf₂.1.choose)
      rw [typeNat_app η, typeNat_app η, hf₁.1.choose_spec, hf₂.1.choose_spec,
        ← typeMap_comp_app Q.obj, ← typeMap_comp_app Q.obj, ← op_comp, ← op_comp, hsq]
    have heq₂ : η.app (op Z) (P.map g₁.op hf₁.2.choose) =
        η.app (op Z) (P.map g₂.op hf₂.2.choose) := by
      change η.app (op Z) (P0.map g₁.op hf₁.2.choose) = η.app (op Z) (P0.map g₂.op hf₂.2.choose)
      rw [typeNat_app η, typeNat_app η, hf₁.2.choose_spec, hf₂.2.choose_spec,
        ← typeMap_comp_app Q.obj, ← typeMap_comp_app Q.obj, ← op_comp, ← op_comp, hsq]
    have hloc := J.intersection_covering
      (Presheaf.equalizerSieve_mem J η _ _ heq₁) (Presheaf.equalizerSieve_mem J η _ _ heq₂)
    refine sheaf_eq_of_locally_eq hloc fun W k hk => ?_
    dsimp only [fam]
    rw [← typeMap_comp_app Q.obj, ← typeMap_comp_app Q.obj, ← op_comp, ← op_comp,
      ← typeNat_app η, ← typeNat_app η]
    congr 1
    change (P.map (k ≫ g₁).op).hom (hf₁.1.choose + hf₁.2.choose) =
      (P.map (k ≫ g₂).op).hom (hf₂.1.choose + hf₂.2.choose)
    rw [map_add, map_add, op_comp, op_comp]
    change P.map (g₁.op ≫ k.op) hf₁.1.choose + P.map (g₁.op ≫ k.op) hf₁.2.choose =
      P.map (g₂.op ≫ k.op) hf₂.1.choose + P.map (g₂.op ≫ k.op) hf₂.2.choose
    rw [addMap_comp_app, addMap_comp_app, addMap_comp_app, addMap_comp_app]
    exact congrArg₂ (· + ·) hk.1 hk.2
  obtain ⟨z, hz, huniq⟩ := sheaf_existsUnique_of_sieve Q hR fam hcomp
  refine ⟨z, ?_, ?_⟩
  · intro V g p q hp hq
    have hg : R g := ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    rw [hz g hg]
    have hloc := J.intersection_covering
      (Presheaf.equalizerSieve_mem J η hg.1.choose p (hg.1.choose_spec.trans hp.symm))
      (Presheaf.equalizerSieve_mem J η hg.2.choose q (hg.2.choose_spec.trans hq.symm))
    refine sheaf_eq_of_locally_eq hloc fun W k hk => ?_
    dsimp only [fam]
    change Q.obj.map k.op (η.app (op V) (hg.1.choose + hg.2.choose)) =
      Q.obj.map k.op (η.app (op V) (p + q))
    rw [← typeNat_app η, ← typeNat_app η]
    congr 1
    change (P.map k.op).hom (hg.1.choose + hg.2.choose) = (P.map k.op).hom (p + q)
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) hk.1 hk.2
  · intro z' hz'
    exact huniq z' (fun V g hg => hz' g hg.1.choose hg.2.choose hg.1.choose_spec hg.2.choose_spec)

/-- Existence and uniqueness of lifted negation on `sliceTypeSheafify J (P ⋙ forget _)`. -/
private lemma sliceAbNegEx (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (U : C)
    (x : (sliceTypeSheafify J (P ⋙ forget AddCommGrpCat.{w})).obj.obj (op U)) :
    ∃! z : (sliceTypeSheafify J (P ⋙ forget AddCommGrpCat.{w})).obj.obj (op U),
      ∀ ⦃V : C⦄ (g : V ⟶ U) (p : P.obj (op V)),
        (sliceTypeSheafifyUnit J (P ⋙ forget AddCommGrpCat.{w})).app (op V) p =
          (sliceTypeSheafify J (P ⋙ forget AddCommGrpCat.{w})).obj.map g.op x →
        (sliceTypeSheafify J (P ⋙ forget AddCommGrpCat.{w})).obj.map g.op z =
          (sliceTypeSheafifyUnit J (P ⋙ forget AddCommGrpCat.{w})).app (op V) (-p) := by
  let P0 := P ⋙ forget AddCommGrpCat.{w}
  let Q := sliceTypeSheafify J P0
  let η : P0 ⟶ Q.obj := sliceTypeSheafifyUnit J P0
  have : Presheaf.IsLocallyInjective J η := isLocallyInjective_sliceTypeSheafifyUnit J P0
  have : Presheaf.IsLocallySurjective J η := isLocallySurjective_sliceTypeSheafifyUnit J P0
  let R := Presheaf.imageSieve η (U := U) x
  have hR : R ∈ J U := Presheaf.imageSieve_mem J η x
  let fam : Presieve.FamilyOfElements Q.obj (R : Presieve U) :=
    fun V g hg => η.app (op V) (-hg.choose)
  have hcomp : fam.Compatible := by
    intro V₁ V₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hsq
    have heq : η.app (op Z) (P.map g₁.op hf₁.choose) = η.app (op Z) (P.map g₂.op hf₂.choose) := by
      change η.app (op Z) (P0.map g₁.op hf₁.choose) = η.app (op Z) (P0.map g₂.op hf₂.choose)
      rw [typeNat_app η, typeNat_app η, hf₁.choose_spec, hf₂.choose_spec,
        ← typeMap_comp_app Q.obj, ← typeMap_comp_app Q.obj, ← op_comp, ← op_comp, hsq]
    refine sheaf_eq_of_locally_eq (Presheaf.equalizerSieve_mem J η _ _ heq) fun W k hk => ?_
    dsimp only [fam]
    rw [← typeMap_comp_app Q.obj, ← typeMap_comp_app Q.obj, ← op_comp, ← op_comp,
      ← typeNat_app η, ← typeNat_app η]
    congr 1
    let x₁ : P.obj (op V₁) := hf₁.choose
    let x₂ : P.obj (op V₂) := hf₂.choose
    change (P.map (k ≫ g₁).op).hom (-x₁) = (P.map (k ≫ g₂).op).hom (-x₂)
    rw [map_neg, map_neg, op_comp, op_comp]
    change -P.map (g₁.op ≫ k.op) x₁ = -P.map (g₂.op ≫ k.op) x₂
    rw [addMap_comp_app, addMap_comp_app]
    exact congrArg Neg.neg hk
  obtain ⟨z, hz, huniq⟩ := sheaf_existsUnique_of_sieve Q hR fam hcomp
  refine ⟨z, ?_, ?_⟩
  · intro V g p hp
    have hg : R g := ⟨p, hp⟩
    rw [hz g hg]
    refine sheaf_eq_of_locally_eq
      (Presheaf.equalizerSieve_mem J η hg.choose p (hg.choose_spec.trans hp.symm)) fun W k hk => ?_
    dsimp only [fam]
    change Q.obj.map k.op (η.app (op V) (-hg.choose)) = Q.obj.map k.op (η.app (op V) (-p))
    rw [← typeNat_app η, ← typeNat_app η]
    congr 1
    let x₁ : P.obj (op V) := hg.choose
    change (P.map k.op).hom (-x₁) = (P.map k.op).hom (-p)
    rw [map_neg, map_neg]
    exact congrArg Neg.neg hk
  · intro z' hz'
    exact huniq z' (fun V g hg => hz' g hg.choose hg.choose_spec)

private def sliceAbInstGrp (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (U : C) :
    AddCommGroup ((sliceTypeSheafify J (P ⋙ forget AddCommGrpCat.{w})).obj.obj (op U)) :=
  let P0 := P ⋙ forget AddCommGrpCat.{w}
  let Q := sliceTypeSheafify J P0
  let η : P0 ⟶ Q.obj := sliceTypeSheafifyUnit J P0
  have : Presheaf.IsLocallySurjective J η := isLocallySurjective_sliceTypeSheafifyUnit J P0
  let qAdd : ∀ (V : C), Q.obj.obj (op V) → Q.obj.obj (op V) → Q.obj.obj (op V) :=
    fun V x y => (sliceAbAddEx J P V x y).choose
  let qZero : ∀ (V : C), Q.obj.obj (op V) := fun V => η.app (op V) 0
  let qNeg : ∀ (V : C), Q.obj.obj (op V) → Q.obj.obj (op V) := fun V x => (sliceAbNegEx J P V x).choose
  have hadd_eta : ∀ (V : C) (p q : P.obj (op V)), qAdd V (η.app (op V) p) (η.app (op V) q) =
      η.app (op V) (p + q) := fun V p q => by
    have h := (sliceAbAddEx J P V (η.app (op V) p) (η.app (op V) q)).choose_spec.1 (𝟙 V) p q
      (typeMap_id_app Q.obj (op V) _).symm (typeMap_id_app Q.obj (op V) _).symm
    exact (typeMap_id_app Q.obj (op V) _).symm.trans h
  have hneg_eta : ∀ (V : C) (p : P.obj (op V)), qNeg V (η.app (op V) p) = η.app (op V) (-p) :=
    fun V p => by
      have h := (sliceAbNegEx J P V (η.app (op V) p)).choose_spec.1 (𝟙 V) p
        (typeMap_id_app Q.obj (op V) _).symm
      exact (typeMap_id_app Q.obj (op V) _).symm.trans h
  have hmap_add : ∀ {V₁ V₂ : C} (f : V₂ ⟶ V₁) (x y : Q.obj.obj (op V₁)),
      Q.obj.map f.op (qAdd V₁ x y) = qAdd V₂ (Q.obj.map f.op x) (Q.obj.map f.op y) := by
    intro V₁ V₂ f x y
    refine (sliceAbAddEx J P V₂ (Q.obj.map f.op x) (Q.obj.map f.op y)).choose_spec.2 _ ?_
    intro W g p q hp hq
    change Q.obj.map g.op (Q.obj.map f.op (qAdd V₁ x y)) = η.app (op W) (p + q)
    rw [← typeMap_comp_app Q.obj, ← op_comp]
    exact (sliceAbAddEx J P V₁ x y).choose_spec.1 (g ≫ f) p q
      (by rw [op_comp, typeMap_comp_app Q.obj]; exact hp)
      (by rw [op_comp, typeMap_comp_app Q.obj]; exact hq)
  have hmap_neg : ∀ {V₁ V₂ : C} (f : V₂ ⟶ V₁) (x : Q.obj.obj (op V₁)),
      Q.obj.map f.op (qNeg V₁ x) = qNeg V₂ (Q.obj.map f.op x) := by
    intro V₁ V₂ f x
    refine (sliceAbNegEx J P V₂ (Q.obj.map f.op x)).choose_spec.2 _ ?_
    intro W g p hp
    change Q.obj.map g.op (Q.obj.map f.op (qNeg V₁ x)) = η.app (op W) (-p)
    rw [← typeMap_comp_app Q.obj, ← op_comp]
    exact (sliceAbNegEx J P V₁ x).choose_spec.1 (g ≫ f) p
      (by rw [op_comp, typeMap_comp_app Q.obj]; exact hp)
  have hmap_zero : ∀ {V₁ V₂ : C} (f : V₂ ⟶ V₁), Q.obj.map f.op (qZero V₁) = qZero V₂ := by
    intro V₁ V₂ f
    dsimp only [qZero]
    rw [← typeNat_app η]
    congr 1
    exact addHom_zero (P.map f.op)
  letI : Zero (Q.obj.obj (op U)) := ⟨qZero U⟩
  letI : Add (Q.obj.obj (op U)) := ⟨qAdd U⟩
  letI : Neg (Q.obj.obj (op U)) := ⟨qNeg U⟩
  { add := qAdd U
    zero := qZero U
    neg := qNeg U
    nsmul := nsmulRec
    zsmul := zsmulRec
    sub := fun x y => qAdd U x (qNeg U y)
    add_assoc := fun a b c => by
      have hR := J.intersection_covering
        (J.intersection_covering (Presheaf.imageSieve_mem J η a) (Presheaf.imageSieve_mem J η b))
        (Presheaf.imageSieve_mem J η c)
      refine sheaf_eq_of_locally_eq hR fun V g ⟨⟨⟨pa, hpa⟩, ⟨pb, hpb⟩⟩, ⟨pc, hpc⟩⟩ => ?_
      change Q.obj.map g.op (qAdd U (qAdd U a b) c) = Q.obj.map g.op (qAdd U a (qAdd U b c))
      rw [hmap_add, hmap_add, hmap_add, hmap_add, ← hpa, ← hpb, ← hpc,
        hadd_eta, hadd_eta, hadd_eta, hadd_eta, add_assoc]
    zero_add := fun a => by
      refine sheaf_eq_of_locally_eq (Presheaf.imageSieve_mem J η a) fun V g ⟨pa, hpa⟩ => ?_
      change Q.obj.map g.op (qAdd U (qZero U) a) = Q.obj.map g.op a
      rw [hmap_add, hmap_zero, ← hpa, hadd_eta]
      let pa' : P.obj (op V) := pa
      exact congrArg (η.app (op V)) (zero_add pa')
    add_zero := fun a => by
      refine sheaf_eq_of_locally_eq (Presheaf.imageSieve_mem J η a) fun V g ⟨pa, hpa⟩ => ?_
      change Q.obj.map g.op (qAdd U a (qZero U)) = Q.obj.map g.op a
      rw [hmap_add, hmap_zero, ← hpa, hadd_eta]
      let pa' : P.obj (op V) := pa
      exact congrArg (η.app (op V)) (add_zero pa')
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    sub_eq_add_neg := fun _ _ => rfl
    neg_add_cancel := fun a => by
      refine sheaf_eq_of_locally_eq (Presheaf.imageSieve_mem J η a) fun V g ⟨pa, hpa⟩ => ?_
      change Q.obj.map g.op (qAdd U (qNeg U a) a) = Q.obj.map g.op (qZero U)
      rw [hmap_add, hmap_neg, hmap_zero, ← hpa, hneg_eta, hadd_eta]
      let pa' : P.obj (op V) := pa
      exact congrArg (η.app (op V)) (neg_add_cancel pa')
    add_comm := fun a b => by
      have hR := J.intersection_covering
        (Presheaf.imageSieve_mem J η a) (Presheaf.imageSieve_mem J η b)
      refine sheaf_eq_of_locally_eq hR fun V g ⟨⟨pa, hpa⟩, ⟨pb, hpb⟩⟩ => ?_
      change Q.obj.map g.op (qAdd U a b) = Q.obj.map g.op (qAdd U b a)
      rw [hmap_add, hmap_add, ← hpa, ← hpb, hadd_eta, hadd_eta]
      let pa' : P.obj (op V) := pa
      let pb' : P.obj (op V) := pb
      exact congrArg (η.app (op V)) (add_comm pa' pb') }

private def sliceAbSheafify (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) : Sheaf J AddCommGrpCat.{w} :=
  let P0 := P ⋙ forget AddCommGrpCat.{w}
  let Q := sliceTypeSheafify J P0
  let η : P0 ⟶ Q.obj := sliceTypeSheafifyUnit J P0
  let P_ab : Cᵒᵖ ⥤ AddCommGrpCat.{w} :=
    { obj := fun U => @AddCommGrpCat.of (Q.obj.obj U) (sliceAbInstGrp J P U.unop)
      map := fun {U V} f =>
        letI : AddCommGroup (Q.obj.obj U) := sliceAbInstGrp J P U.unop
        letI : AddCommGroup (Q.obj.obj V) := sliceAbInstGrp J P V.unop
        AddCommGrpCat.ofHom
          { toFun := Q.obj.map f
            map_zero' := by
              change Q.obj.map f (η.app U 0) = η.app V 0
              rw [← typeNat_app η]
              congr 1
              exact addHom_zero (P.map f)
            map_add' := fun x y => by
              change Q.obj.map f (sliceAbAddEx J P U.unop x y).choose =
                (sliceAbAddEx J P V.unop (Q.obj.map f x) (Q.obj.map f y)).choose
              refine (sliceAbAddEx J P V.unop (Q.obj.map f x) (Q.obj.map f y)).choose_spec.2 _ ?_
              intro W g p q hp hq
              change Q.obj.map g.op (Q.obj.map f (sliceAbAddEx J P U.unop x y).choose) =
                η.app (op W) (p + q)
              have hfg : f ≫ g.op = (g ≫ f.unop).op := rfl
              rw [← typeMap_comp_app Q.obj, hfg]
              exact (sliceAbAddEx J P U.unop x y).choose_spec.1 (g ≫ f.unop) p q
                (by rw [← hfg, typeMap_comp_app Q.obj]; exact hp)
                (by rw [← hfg, typeMap_comp_app Q.obj]; exact hq) }
      map_id := fun U => by
        letI : AddCommGroup (Q.obj.obj U) := sliceAbInstGrp J P U.unop
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
        exact typeMap_id_app Q.obj U x
      map_comp := fun {U V W} f g => by
        letI : AddCommGroup (Q.obj.obj U) := sliceAbInstGrp J P U.unop
        letI : AddCommGroup (Q.obj.obj W) := sliceAbInstGrp J P W.unop
        refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
        exact typeMap_comp_app Q.obj f g x }
  ⟨P_ab, isSheaf_addCommGrp_of_forget P_ab
    (Presieve.isSheaf_iso J (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl))
      ((isSheaf_iff_isSheaf_of_type J Q.obj).1 Q.property))⟩

private def sliceAbSheafifyUnit (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) :
    P ⟶ (sliceAbSheafify J P).obj where
  app U :=
    let P0 := P ⋙ forget AddCommGrpCat.{w}
    let Q := sliceTypeSheafify J P0
    let η : P0 ⟶ Q.obj := sliceTypeSheafifyUnit J P0
    letI : AddCommGroup (Q.obj.obj U) := sliceAbInstGrp J P U.unop
    AddCommGrpCat.ofHom
      { toFun := η.app U
        map_zero' := rfl
        map_add' := fun p q => by
          symm
          have h := (sliceAbAddEx J P U.unop (η.app U p) (η.app U q)).choose_spec.1
            (𝟙 U.unop) p q (typeMap_id_app Q.obj U _).symm (typeMap_id_app Q.obj U _).symm
          exact (typeMap_id_app Q.obj U _).symm.trans h }
  naturality {U V} f := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun p => ?_)
    exact typeNat_app (sliceTypeSheafifyUnit J (P ⋙ forget AddCommGrpCat.{w})) f p

private def presheafQuotient {A B : Sheaf J AddCommGrpCat.{w}} (f : A ⟶ B) :
    Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj U := AddCommGrpCat.of (B.obj.obj U ⧸ (f.hom.app U).hom.range)
  map {U V} g := AddCommGrpCat.ofHom
    (QuotientAddGroup.map (f.hom.app U).hom.range (f.hom.app V).hom.range (B.obj.map g).hom (by
      rintro _ ⟨a, rfl⟩
      exact ⟨A.obj.map g a, addNat_app f.hom g a⟩))
  map_id U := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun q => ?_)
    induction q using QuotientAddGroup.induction_on with
    | H b =>
      change QuotientAddGroup.mk (B.obj.map (𝟙 U) b) = QuotientAddGroup.mk b
      rw [addMap_id_app]
  map_comp {U V W} g h := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun q => ?_)
    induction q using QuotientAddGroup.induction_on with
    | H b =>
      change QuotientAddGroup.mk (B.obj.map (g ≫ h) b) =
        QuotientAddGroup.mk (B.obj.map h (B.obj.map g b))
      rw [addMap_comp_app]

private def presheafQuotientProj {A B : Sheaf J AddCommGrpCat.{w}} (f : A ⟶ B) :
    B.obj ⟶ presheafQuotient J f where
  app U := AddCommGrpCat.ofHom (QuotientAddGroup.mk' (f.hom.app U).hom.range)
  naturality {U V} g := by ext b; rfl

private lemma comp_presheafQuotientProj {A B : Sheaf J AddCommGrpCat.{w}} (f : A ⟶ B) :
    f.hom ≫ presheafQuotientProj J f = 0 := by
  ext U a
  change QuotientAddGroup.mk (f.hom.app U a) = (0 : B.obj.obj U ⧸ (f.hom.app U).hom.range)
  exact (QuotientAddGroup.eq_zero_iff _).2 ⟨a, rfl⟩

/-! ## Section 3: Kernel and cokernel exactness lemmas -/

private lemma kernel_map_injective {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'} [HasKernel d] [HasKernel d']
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm))
    {W : C} {a : A.obj.obj (op W)}
    (hd : d.hom.app (op W) a = 0) (hφ : φ₀.hom.app (op W) a = 0) : a = 0 := by
  let evW := sheafToPresheaf J AddCommGrpCat.{w} ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op W)
  have hcond_d : (kernel.ι d).hom.app (op W) ≫ d.hom.app (op W) = (kernel.ι d).hom.app (op W) ≫ 0 := by
    rw [comp_zero]
    exact congrArg (fun t => t.hom.app (op W)) (kernel.condition d)
  have hLW : IsLimit (Fork.ofι ((kernel.ι d).hom.app (op W)) hcond_d) :=
    isLimitForkMapOfIsLimit evW _ (kernelIsKernel d)
  let Z0 : AddCommGrpCat.{w} := AddCommGrpCat.of (ULift.{w} ℤ)
  let fa : Z0 ⟶ A.obj.obj (op W) := (uliftIntHomIso (A.obj.obj (op W))).symm a
  have hfa : fa ≫ d.hom.app (op W) = 0 := by
    ext ⟨n⟩
    change (d.hom.app (op W)).hom (n • a) = 0
    rw [map_zsmul, show (d.hom.app (op W)).hom a = 0 from hd, smul_zero]
  let c : Fork (d.hom.app (op W)) 0 := Fork.ofι fa (by simpa using hfa)
  let k : Z0 ⟶ (kernel d).obj.obj (op W) := hLW.lift c
  have hk_fac : k ≫ (kernel.ι d).hom.app (op W) = fa := hLW.fac c WalkingParallelPair.zero
  have hk_φ : k ≫ (kernel.map d d' φ₀ φ₁ comm).hom.app (op W) ≫ (kernel.ι d').hom.app (op W) = 0 := by
    have hsq := congrArg (fun t => t.hom.app (op W)) (kernel.lift_ι d' (kernel.ι d ≫ φ₀)
      (by rw [Category.assoc, ← comm, kernel.condition_assoc, zero_comp]))
    change (kernel.map d d' φ₀ φ₁ comm).hom.app (op W) ≫ (kernel.ι d').hom.app (op W) =
      (kernel.ι d).hom.app (op W) ≫ φ₀.hom.app (op W) at hsq
    rw [hsq, reassoc_of% hk_fac]
    ext ⟨n⟩
    change (φ₀.hom.app (op W)).hom (n • a) = 0
    rw [map_zsmul, show (φ₀.hom.app (op W)).hom a = 0 from hφ, smul_zero]
  have hcond_d' : (kernel.ι d').hom.app (op W) ≫ d'.hom.app (op W) = (kernel.ι d').hom.app (op W) ≫ 0 := by
    rw [comp_zero]
    exact congrArg (fun t => t.hom.app (op W)) (kernel.condition d')
  have hL' : IsLimit (Fork.ofι ((kernel.ι d').hom.app (op W)) hcond_d') :=
    isLimitForkMapOfIsLimit evW _ (kernelIsKernel d')
  have : Mono ((kernel.ι d').hom.app (op W)) := Fork.IsLimit.mono hL'
  have hk_map0 : k ≫ (kernel.map d d' φ₀ φ₁ comm).hom.app (op W) = 0 :=
    (cancel_mono ((kernel.ι d').hom.app (op W))).1 (by simpa using hk_φ)
  haveI : IsIso (kernel.map d d' φ₀ φ₁ comm) := hker
  have : IsIso ((kernel.map d d' φ₀ φ₁ comm).hom.app (op W)) :=
    evW.map_isIso (kernel.map d d' φ₀ φ₁ comm)
  have hk0 : k = 0 := (cancel_mono ((kernel.map d d' φ₀ φ₁ comm).hom.app (op W))).1
    (by simpa using hk_map0)
  have hfa0 : fa = 0 := by rw [← hk_fac, hk0, zero_comp]
  have h1 := ConcreteCategory.congr_hom hfa0 (ULift.up (1 : ℤ))
  simpa [fa, uliftIntHomIso] using h1

private lemma kernel_map_surjective {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'} [HasKernel d] [HasKernel d']
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm))
    {W : C} {a' : A'.obj.obj (op W)} (hd' : d'.hom.app (op W) a' = 0) :
    ∃ a : A.obj.obj (op W), d.hom.app (op W) a = 0 ∧ φ₀.hom.app (op W) a = a' := by
  let evW := sheafToPresheaf J AddCommGrpCat.{w} ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op W)
  have hcond_d' : (kernel.ι d').hom.app (op W) ≫ d'.hom.app (op W) = (kernel.ι d').hom.app (op W) ≫ 0 := by
    rw [comp_zero]
    exact congrArg (fun t => t.hom.app (op W)) (kernel.condition d')
  have hLW' : IsLimit (Fork.ofι ((kernel.ι d').hom.app (op W)) hcond_d') :=
    isLimitForkMapOfIsLimit evW _ (kernelIsKernel d')
  let Z0 : AddCommGrpCat.{w} := AddCommGrpCat.of (ULift.{w} ℤ)
  let fa' : Z0 ⟶ A'.obj.obj (op W) := (uliftIntHomIso (A'.obj.obj (op W))).symm a'
  have hfa' : fa' ≫ d'.hom.app (op W) = 0 := by
    ext ⟨n⟩
    change (d'.hom.app (op W)).hom (n • a') = 0
    rw [map_zsmul, show (d'.hom.app (op W)).hom a' = 0 from hd', smul_zero]
  let c' : Fork (d'.hom.app (op W)) 0 := Fork.ofι fa' (by simpa using hfa')
  let k' : Z0 ⟶ (kernel d').obj.obj (op W) := hLW'.lift c'
  have hk'_fac : k' ≫ (kernel.ι d').hom.app (op W) = fa' := hLW'.fac c' WalkingParallelPair.zero
  haveI : IsIso (kernel.map d d' φ₀ φ₁ comm) := hker
  let k : Z0 ⟶ (kernel d).obj.obj (op W) := k' ≫ (inv (kernel.map d d' φ₀ φ₁ comm)).hom.app (op W)
  let a : A.obj.obj (op W) := (kernel.ι d).hom.app (op W) (k (ULift.up (1 : ℤ)))
  refine ⟨a, ?_, ?_⟩
  · have hcond := congrArg (fun t => t.hom.app (op W)) (kernel.condition d)
    exact ConcreteCategory.congr_hom hcond (k (ULift.up (1 : ℤ)))
  · have hsq := congrArg (fun t => t.hom.app (op W)) (kernel.lift_ι d' (kernel.ι d ≫ φ₀)
      (by rw [Category.assoc, ← comm, kernel.condition_assoc, zero_comp]))
    change (kernel.map d d' φ₀ φ₁ comm).hom.app (op W) ≫ (kernel.ι d').hom.app (op W) =
      (kernel.ι d).hom.app (op W) ≫ φ₀.hom.app (op W) at hsq
    have hcomp : k ≫ (kernel.ι d).hom.app (op W) ≫ φ₀.hom.app (op W) = fa' := by
      rw [← hsq]
      dsimp only [k]
      rw [Category.assoc]
      have hinv : (inv (kernel.map d d' φ₀ φ₁ comm)).hom.app (op W) ≫
          (kernel.map d d' φ₀ φ₁ comm).hom.app (op W) = 𝟙 _ :=
        congrArg (fun t => t.hom.app (op W)) (IsIso.inv_hom_id (kernel.map d d' φ₀ φ₁ comm))
      rw [reassoc_of% hinv, hk'_fac]
    have h1 := ConcreteCategory.congr_hom hcomp (ULift.up (1 : ℤ))
    simpa [a, fa', uliftIntHomIso] using h1

private lemma locally_mem_range_of_cokernel_π_eq_zero {A B : Sheaf J AddCommGrpCat.{w}}
    (d : A ⟶ B) [HasCokernel d] {W : C} (b : B.obj.obj (op W))
    (hb : (cokernel.π d).hom.app (op W) b = 0) :
    (Sieve.mk (fun V (g : V ⟶ W) => ∃ a : A.obj.obj (op V), d.hom.app (op V) a = B.obj.map g.op b)
      (by
        rintro V₁ V₂ g ⟨a, ha⟩ h
        refine ⟨A.obj.map h.op a, ?_⟩
        rw [addNat_app d.hom h.op a, ha, ← addMap_comp_app B.obj, ← op_comp])) ∈ J W := by
  let Q := sliceAbSheafify J (presheafQuotient J d)
  let q : B ⟶ Q := ObjectProperty.homMk (presheafQuotientProj J d ≫ sliceAbSheafifyUnit J (presheafQuotient J d))
  have hcomp : d ≫ q = 0 := by
    apply Sheaf.hom_ext
    change d.hom ≫ presheafQuotientProj J d ≫ sliceAbSheafifyUnit J (presheafQuotient J d) = 0
    rw [← Category.assoc, comp_presheafQuotientProj, zero_comp]
  let desc : cokernel d ⟶ Q := cokernel.desc d q hcomp
  have hq_zero : q.hom.app (op W) b = 0 := by
    have hfac := congrArg (fun t => t.hom.app (op W)) (cokernel.π_desc d q hcomp)
    have h := ConcreteCategory.congr_hom hfac b
    change desc.hom.app (op W) ((cokernel.π d).hom.app (op W) b) = q.hom.app (op W) b at h
    rw [← h, hb, addHom_zero]
  have : Presheaf.IsLocallyInjective J (sliceTypeSheafifyUnit J (presheafQuotient J d ⋙ forget AddCommGrpCat.{w})) :=
    isLocallyInjective_sliceTypeSheafifyUnit J _
  have hloc := Presheaf.equalizerSieve_mem J
    (sliceTypeSheafifyUnit J (presheafQuotient J d ⋙ forget AddCommGrpCat.{w}))
    (X := op W) ((presheafQuotientProj J d).app (op W) b) 0 (by
      change q.hom.app (op W) b = (0 : Q.obj.obj (op W))
      exact hq_zero)
  refine J.superset_covering ?_ hloc
  intro V g hg
  have hg' : (presheafQuotient J d).map g.op ((presheafQuotientProj J d).app (op W) b) = 0 := by
    change (presheafQuotient J d).map g.op ((presheafQuotientProj J d).app (op W) b) =
      (presheafQuotient J d).map g.op 0 at hg
    rw [addHom_zero] at hg
    exact hg
  change QuotientAddGroup.mk (B.obj.map g.op b) = (0 : B.obj.obj (op V) ⧸ (d.hom.app (op V)).hom.range) at hg'
  exact (QuotientAddGroup.eq_zero_iff _).1 hg'

private lemma locally_surjective_cokernel_π {A B : Sheaf J AddCommGrpCat.{w}}
    (d : A ⟶ B) [HasCokernel d] {W : C} (c : (cokernel d).obj.obj (op W)) :
    (Sieve.mk (fun V (g : V ⟶ W) => ∃ b : B.obj.obj (op V),
        (cokernel.π d).hom.app (op V) b = (cokernel d).obj.map g.op c)
      (by
        rintro V₁ V₂ g ⟨b, hb⟩ h
        refine ⟨B.obj.map h.op b, ?_⟩
        rw [addNat_app (cokernel.π d).hom h.op b, hb, ← addMap_comp_app (cokernel d).obj, ← op_comp])) ∈ J W := by
  let Q := sliceAbSheafify J (presheafQuotient J (cokernel.π d))
  let q : cokernel d ⟶ Q :=
    ObjectProperty.homMk (presheafQuotientProj J (cokernel.π d) ≫
      sliceAbSheafifyUnit J (presheafQuotient J (cokernel.π d)))
  have hcomp : cokernel.π d ≫ q = 0 := by
    apply Sheaf.hom_ext
    change (cokernel.π d).hom ≫ presheafQuotientProj J (cokernel.π d) ≫
      sliceAbSheafifyUnit J (presheafQuotient J (cokernel.π d)) = 0
    rw [← Category.assoc, comp_presheafQuotientProj, zero_comp]
  have hq0 : q = 0 := (cancel_epi (cokernel.π d)).1 (by simpa using hcomp)
  have hqc : q.hom.app (op W) c = 0 :=
    congrArg (fun t : cokernel d ⟶ Q => t.hom.app (op W) c) hq0
  have : Presheaf.IsLocallyInjective J
      (sliceTypeSheafifyUnit J (presheafQuotient J (cokernel.π d) ⋙ forget AddCommGrpCat.{w})) :=
    isLocallyInjective_sliceTypeSheafifyUnit J _
  have hloc := Presheaf.equalizerSieve_mem J
    (sliceTypeSheafifyUnit J (presheafQuotient J (cokernel.π d) ⋙ forget AddCommGrpCat.{w}))
    (X := op W) ((presheafQuotientProj J (cokernel.π d)).app (op W) c) 0 (by
      change q.hom.app (op W) c = (0 : Q.obj.obj (op W))
      exact hqc)
  refine J.superset_covering ?_ hloc
  intro V g hg
  have hg' : (presheafQuotient J (cokernel.π d)).map g.op
      ((presheafQuotientProj J (cokernel.π d)).app (op W) c) = 0 := by
    have hg0 : (presheafQuotient J (cokernel.π d)).map g.op
        ((presheafQuotientProj J (cokernel.π d)).app (op W) c) =
        (presheafQuotient J (cokernel.π d)).map g.op 0 := hg
    rw [addHom_zero] at hg0
    exact hg0
  change QuotientAddGroup.mk ((cokernel d).obj.map g.op c) =
    (0 : (cokernel d).obj.obj (op V) ⧸ ((cokernel.π d).hom.app (op V)).hom.range) at hg'
  exact (QuotientAddGroup.eq_zero_iff _).1 hg'

private lemma locally_mem_range_of_map_mem_range {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'} [HasCokernel d] [HasCokernel d']
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hcoker : Mono (Limits.cokernel.map d d' φ₀ φ₁ comm.symm))
    {W : C} (b : B.obj.obj (op W)) (a' : A'.obj.obj (op W))
    (h : φ₁.hom.app (op W) b = d'.hom.app (op W) a') :
    (Sieve.mk (fun V (g : V ⟶ W) => ∃ a : A.obj.obj (op V), d.hom.app (op V) a = B.obj.map g.op b)
      (by
        rintro V₁ V₂ g ⟨a, ha⟩ k
        refine ⟨A.obj.map k.op a, ?_⟩
        rw [addNat_app d.hom k.op a, ha, ← addMap_comp_app B.obj, ← op_comp])) ∈ J W := by
  have hπ' : (cokernel.π d').hom.app (op W) (φ₁.hom.app (op W) b) = 0 := by
    rw [h]
    exact ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app (op W)) (cokernel.condition d')) a'
  have hsq := congrArg (fun t => t.hom.app (op W)) (cokernel.π_desc d (φ₁ ≫ cokernel.π d')
    (by rw [← Category.assoc, comm, Category.assoc, cokernel.condition, comp_zero]))
  change (cokernel.π d).hom.app (op W) ≫ (cokernel.map d d' φ₀ φ₁ comm.symm).hom.app (op W) =
    φ₁.hom.app (op W) ≫ (cokernel.π d').hom.app (op W) at hsq
  have hmc : (cokernel.map d d' φ₀ φ₁ comm.symm).hom.app (op W) ((cokernel.π d).hom.app (op W) b) = 0 := by
    have h1 := ConcreteCategory.congr_hom hsq b
    change (cokernel.map d d' φ₀ φ₁ comm.symm).hom.app (op W) ((cokernel.π d).hom.app (op W) b) =
      (cokernel.π d').hom.app (op W) (φ₁.hom.app (op W) b) at h1
    exact h1.trans hπ'
  haveI := hcoker
  haveI : Mono (cokernel.map d d' φ₀ φ₁ comm.symm).hom :=
    (sheafToPresheaf J AddCommGrpCat.{w}).map_mono (cokernel.map d d' φ₀ φ₁ comm.symm)
  have hinj : Function.Injective ((cokernel.map d d' φ₀ φ₁ comm.symm).hom.app (op W)) :=
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  have hπ0 : (cokernel.π d).hom.app (op W) b = 0 :=
    hinj (hmc.trans (addHom_zero _).symm)
  exact locally_mem_range_of_cokernel_π_eq_zero J d b hπ0

private lemma locally_exists_preimage_mod_range {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'} [HasCokernel d] [HasCokernel d']
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hcoker : IsIso (Limits.cokernel.map d d' φ₀ φ₁ comm.symm))
    {W : C} (b' : B'.obj.obj (op W)) :
    (Sieve.mk (fun V (g : V ⟶ W) => ∃ (b : B.obj.obj (op V)) (a' : A'.obj.obj (op V)),
        B'.obj.map g.op b' = φ₁.hom.app (op V) b + d'.hom.app (op V) a')
      (by
        rintro V₁ V₂ g ⟨b, a', h⟩ k
        refine ⟨B.obj.map k.op b, A'.obj.map k.op a', ?_⟩
        rw [addNat_app φ₁.hom k.op b, addNat_app d'.hom k.op a', ← addHom_add, ← h,
          ← addMap_comp_app B'.obj, ← op_comp])) ∈ J W := by
  letI := hcoker
  let c : (cokernel d).obj.obj (op W) :=
    (inv (cokernel.map d d' φ₀ φ₁ comm.symm)).hom.app (op W) ((cokernel.π d').hom.app (op W) b')
  have hS₁ := locally_surjective_cokernel_π J d c
  refine J.transitive hS₁ _ ?_
  intro V g ⟨b, hb⟩
  have hπ'_eq : (cokernel.π d').hom.app (op V) (B'.obj.map g.op b' - φ₁.hom.app (op V) b) = 0 := by
    rw [addHom_sub, sub_eq_zero, addNat_app (cokernel.π d').hom g.op b']
    have hsq := congrArg (fun t => t.hom.app (op V)) (cokernel.π_desc d (φ₁ ≫ cokernel.π d')
      (by rw [← Category.assoc, comm, Category.assoc, cokernel.condition, comp_zero]))
    change (cokernel.π d).hom.app (op V) ≫ (cokernel.map d d' φ₀ φ₁ comm.symm).hom.app (op V) =
      φ₁.hom.app (op V) ≫ (cokernel.π d').hom.app (op V) at hsq
    have h1 := ConcreteCategory.congr_hom hsq b
    change (cokernel.map d d' φ₀ φ₁ comm.symm).hom.app (op V) ((cokernel.π d).hom.app (op V) b) =
      (cokernel.π d').hom.app (op V) (φ₁.hom.app (op V) b) at h1
    rw [← h1, hb, addNat_app (cokernel.map d d' φ₀ φ₁ comm.symm).hom g.op c]
    congr 1
    have hinv := ConcreteCategory.congr_hom
      (congrArg (fun t => t.hom.app (op W)) (IsIso.inv_hom_id (cokernel.map d d' φ₀ φ₁ comm.symm)))
      ((cokernel.π d').hom.app (op W) b')
    exact hinv.symm
  have hS₂ := locally_mem_range_of_cokernel_π_eq_zero J d' (B'.obj.map g.op b' - φ₁.hom.app (op V) b) hπ'_eq
  refine J.superset_covering ?_ hS₂
  intro Z k ⟨a', ha'⟩
  refine ⟨B.obj.map k.op b, a', ?_⟩
  rw [addHom_sub] at ha'
  rw [addNat_app φ₁.hom k.op b, ha', op_comp, addMap_comp_app B'.obj]
  abel

private lemma existsUnique_lift_of_map_eq {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'} [HasKernel d] [HasKernel d'] [HasCokernel d] [HasCokernel d']
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm))
    (hcoker : Mono (Limits.cokernel.map d d' φ₀ φ₁ comm.symm))
    {W : C} (b : B.obj.obj (op W)) (a' : A'.obj.obj (op W))
    (h : φ₁.hom.app (op W) b = d'.hom.app (op W) a') :
    ∃! a : A.obj.obj (op W), d.hom.app (op W) a = b ∧ φ₀.hom.app (op W) a = a' := by
  have huniq_local : ∀ {V : C} (a₁ a₂ : A.obj.obj (op V)),
      d.hom.app (op V) a₁ = d.hom.app (op V) a₂ →
      φ₀.hom.app (op V) a₁ = φ₀.hom.app (op V) a₂ → a₁ = a₂ := by
    intro V a₁ a₂ hd hφ
    have h0 := kernel_map_injective J φ₀ φ₁ comm hker (a := a₁ - a₂)
      (by rw [addHom_sub, hd, sub_self]) (by rw [addHom_sub, hφ, sub_self])
    exact sub_eq_zero.1 h0
  let R := Sieve.mk (fun V (g : V ⟶ W) => ∃ a : A.obj.obj (op V), d.hom.app (op V) a = B.obj.map g.op b)
    (by
      rintro V₁ V₂ g ⟨a, ha⟩ k
      refine ⟨A.obj.map k.op a, ?_⟩
      rw [addNat_app d.hom k.op a, ha, ← addMap_comp_app B.obj, ← op_comp])
  have hR : R ∈ J W := locally_mem_range_of_map_mem_range J φ₀ φ₁ comm hcoker b a' h
  have hloc : ∀ ⦃V : C⦄ (g : V ⟶ W), R g →
      ∃ a : A.obj.obj (op V), d.hom.app (op V) a = B.obj.map g.op b ∧
        φ₀.hom.app (op V) a = A'.obj.map g.op a' := by
    intro V g ⟨a₁, ha₁⟩
    have hd'_diff : d'.hom.app (op V) (A'.obj.map g.op a' - φ₀.hom.app (op V) a₁) = 0 := by
      rw [addHom_sub, sub_eq_zero, addNat_app d'.hom g.op a', ← h, ← addNat_app φ₁.hom g.op b, ← ha₁]
      exact ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app (op V)) comm) a₁
    obtain ⟨a₂, ha₂_d, ha₂_φ⟩ := kernel_map_surjective J φ₀ φ₁ comm hker hd'_diff
    refine ⟨a₁ + a₂, ?_, ?_⟩
    · rw [addHom_add, ha₁, ha₂_d, add_zero]
    · rw [addHom_add, ha₂_φ, add_sub_cancel]
  let fam : Presieve.FamilyOfElements (A.obj ⋙ forget AddCommGrpCat.{w}) (R : Presieve W) :=
    fun V g hg => (hloc g hg).choose
  have hcomp : fam.Compatible := by
    intro V₁ V₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hsq
    change A.obj.map g₁.op (hloc f₁ hf₁).choose = A.obj.map g₂.op (hloc f₂ hf₂).choose
    refine huniq_local _ _ ?_ ?_
    · rw [addNat_app d.hom g₁.op, addNat_app d.hom g₂.op,
        (hloc f₁ hf₁).choose_spec.1, (hloc f₂ hf₂).choose_spec.1,
        ← addMap_comp_app B.obj, ← addMap_comp_app B.obj, ← op_comp, ← op_comp, hsq]
    · rw [addNat_app φ₀.hom g₁.op, addNat_app φ₀.hom g₂.op,
        (hloc f₁ hf₁).choose_spec.2, (hloc f₂ hf₂).choose_spec.2,
        ← addMap_comp_app A'.obj, ← addMap_comp_app A'.obj, ← op_comp, ← op_comp, hsq]
  obtain ⟨a, ha, _⟩ := addSheaf_existsUnique_of_sieve A hR fam hcomp
  have had : d.hom.app (op W) a = b := by
    refine addSheaf_eq_of_locally_eq hR fun V g hg => ?_
    rw [← addNat_app d.hom g.op a, ha g hg]
    exact (hloc g hg).choose_spec.1
  have haφ : φ₀.hom.app (op W) a = a' := by
    refine addSheaf_eq_of_locally_eq hR fun V g hg => ?_
    rw [← addNat_app φ₀.hom g.op a, ha g hg]
    exact (hloc g hg).choose_spec.2
  exact ⟨a, ⟨had, haφ⟩, fun a'' ⟨h1, h2⟩ => huniq_local a'' a (h1.trans had.symm) (h2.trans haφ.symm)⟩

/-! ## Section 4: Public proofs for BF Prop 2.1 slice equivalence -/

/-- Cancellation for one pair of quotient-object morphisms over a fixed slice: if the
pushforwards of `u` and `v` agree, then `u = v`. The local difference of `u` and `v` lies in
`ker d` and maps to zero under `φ₀`, so injectivity of the induced kernel map forces it to
vanish. Only the kernel isomorphism is needed. This is the pointwise step used to prove
`twoTermQuasiIsomorphism_invariance_slice_pushforward_faithful`. -/
public theorem twoTermSlicePushforward_faithful_aux
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'}
    [HasKernel d] [HasKernel d']
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm)) (U : C)
    {x y : QuotientObject (J.over U) (A.over U) (B.over U)
      ((J.overPullback AddCommGrpCat U).map d)}
    (u v : x ⟶ y) :
    let restrict := J.overPullback AddCommGrpCat U
    let F := QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁)
      (restrict.map_commSq (CommSq.mk comm)).w
    F.map u = F.map v → u = v := by
  intro restrict F huv
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.hom_ext
  ext W p
  obtain ⟨⟨g, q⟩, hgq⟩ := (y.torsor.bijective W).2 (u.toIso.hom.hom.hom.app W p, v.toIso.hom.hom.hom.app W p)
  have hq : q = v.toIso.hom.hom.hom.app W p := congrArg Prod.snd hgq
  have hgp : g • v.toIso.hom.hom.hom.app W p = u.toIso.hom.hom.hom.app W p := by
    rw [← hq]; exact congrArg Prod.fst hgq
  let a : A.obj.obj (op W.unop.left) := ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm g).toAdd
  have hg_eq : g = abelianSheafToGrpSheafObjEquiv (A.over U) W (Multiplicative.ofAdd a) := by
    dsimp only [a]; rw [ofAdd_toAdd, MulEquiv.apply_symm_apply]
  have hda : d.hom.app (op W.unop.left) a = 0 := by
    have h1 := u.compatible W.unop p
    have h2 := v.compatible W.unop p
    have heq := y.equivariant W.unop a (v.toIso.hom.hom.hom.app W p)
    rw [← hg_eq, hgp, h1, ← h2] at heq
    exact add_eq_right.1 heq.symm
  have hφa : φ₀.hom.app (op W.unop.left) a = 0 := by
    let φG := (abelianSheafToGrpSheaf (J.over U)).map (restrict.map φ₀)
    have hkey : ∀ (w : x ⟶ y), (F.map w).toIso.hom.hom.hom.app W ((x.torsor.toMap φG).hom.app W p) =
        (y.torsor.toMap φG).hom.app W (w.toIso.hom.hom.hom.app W p) := fun w =>
      congrArg (fun k => k.hom.app W p)
        (Sheaf.Torsor.toMap_mapLift _ _ : x.torsor.toMap φG ≫ (w.pushforwardCarrierMap (restrict.map φ₀)).hom = _)
    have hto : (y.torsor.toMap φG).hom.app W (u.toIso.hom.hom.hom.app W p) =
        (y.torsor.toMap φG).hom.app W (v.toIso.hom.hom.hom.app W p) := by
      rw [← hkey u, ← hkey v, huv]
    rw [← hgp, Sheaf.Torsor.toMap_smul] at hto
    have hpair : (φG.hom.app W g, (y.torsor.toMap φG).hom.app W (v.toIso.hom.hom.hom.app W p)) =
        (1, (y.torsor.toMap φG).hom.app W (v.toIso.hom.hom.hom.app W p)) := by
      apply ((y.torsor.map φG).bijective W).1
      change (φG.hom.app W g • (y.torsor.toMap φG).hom.app W (v.toIso.hom.hom.hom.app W p), _) =
        (1 • (y.torsor.toMap φG).hom.app W (v.toIso.hom.hom.hom.app W p), _)
      rw [one_smul, hto]
    have hφg1 : φG.hom.app W g = 1 := congrArg Prod.fst hpair
    rw [hg_eq] at hφg1
    have hφ_eq : φG.hom.app W (abelianSheafToGrpSheafObjEquiv (A.over U) W (Multiplicative.ofAdd a)) =
        abelianSheafToGrpSheafObjEquiv (A'.over U) W (Multiplicative.ofAdd (φ₀.hom.app (op W.unop.left) a)) :=
      rfl
    rw [hφ_eq] at hφg1
    have h1' : abelianSheafToGrpSheafObjEquiv (A'.over U) W
        (Multiplicative.ofAdd (0 : A'.obj.obj (op W.unop.left))) = 1 := map_one _
    exact Multiplicative.ofAdd.injective
      ((abelianSheafToGrpSheafObjEquiv (A'.over U) W).injective (hφg1.trans h1'.symm))
  have ha0 : a = 0 := kernel_map_injective J φ₀ φ₁ comm hker hda hφa
  have hg1 : g = 1 := by rw [hg_eq, ha0]; exact map_one _
  change u.toIso.hom.hom.hom.app W p = v.toIso.hom.hom.hom.app W p
  rw [← hgp, hg1, one_smul]

/-- Unique lifting of one morphism between pushforward quotient objects over a fixed slice,
for a chain map inducing an isomorphism of kernels and a monomorphism of cokernels: every
`w : F.obj x ⟶ F.obj y` is `F.map u` for a unique `u : x ⟶ y`. Existence is the local
construction (cokernel injectivity gives local lifts, kernel surjectivity corrects their
discrepancy, kernel injectivity gives uniqueness and hence descent); uniqueness is cancellation
for one pair, `twoTermSlicePushforward_faithful_aux`. -/
public theorem twoTermSlicePushforward_full_of_mono
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'}
    [HasKernel d] [HasKernel d'] [HasCokernel d] [HasCokernel d']
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm))
    (hcoker : Mono (Limits.cokernel.map d d' φ₀ φ₁ comm.symm)) (U : C)
    {x y : QuotientObject (J.over U) (A.over U) (B.over U)
      ((J.overPullback AddCommGrpCat U).map d)} :
    let restrict := J.overPullback AddCommGrpCat U
    let F := QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁)
      (restrict.map_commSq (CommSq.mk comm)).w
    ∀ w : F.obj x ⟶ F.obj y, ∃! u : x ⟶ y, F.map u = w := by
  intro restrict F w
  let φG := (abelianSheafToGrpSheaf (J.over U)).map (restrict.map φ₀)
  -- Expose `w.toIso.hom` explicitly as a morphism `x.torsor.map φG ⟶ y.torsor.map φG`
  let wT : x.torsor.map φG ⟶ y.torsor.map φG := w.toIso.hom
  have hex : ∀ (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      ∃! q : y.torsor.sheaf.obj.obj (op W),
        y.toB W q = x.toB W p ∧
        (y.torsor.toMap φG).hom.app (op W) q =
          wT.hom.hom.app (op W) ((x.torsor.toMap φG).hom.app (op W) p) := by
    intro W p
    have huniq_q : ∀ {V : Over U} (q₁ q₂ : y.torsor.sheaf.obj.obj (op V)),
        y.toB V q₁ = y.toB V q₂ →
        (y.torsor.toMap φG).hom.app (op V) q₁ = (y.torsor.toMap φG).hom.app (op V) q₂ →
        q₁ = q₂ := by
      intro V q₁ q₂ htoB htoM
      obtain ⟨⟨g, r⟩, hgr⟩ := (y.torsor.bijective (op V)).2 (q₁, q₂)
      have hr : r = q₂ := congrArg Prod.snd hgr
      have hgq : g • q₂ = q₁ := by rw [← hr]; exact congrArg Prod.fst hgr
      let a : A.obj.obj (op V.left) := ((abelianSheafToGrpSheafObjEquiv (A.over U) (op V)).symm g).toAdd
      have hg_eq : g = abelianSheafToGrpSheafObjEquiv (A.over U) (op V) (Multiplicative.ofAdd a) := by
        dsimp only [a]; rw [ofAdd_toAdd, MulEquiv.apply_symm_apply]
      have hda : d.hom.app (op V.left) a = 0 := by
        have heq := y.equivariant V a q₂
        rw [← hg_eq, hgq, htoB] at heq
        exact add_eq_right.1 heq.symm
      have hφa : φ₀.hom.app (op V.left) a = 0 := by
        rw [← hgq, Sheaf.Torsor.toMap_smul] at htoM
        have hpair : (φG.hom.app (op V) g, (y.torsor.toMap φG).hom.app (op V) q₂) =
            (1, (y.torsor.toMap φG).hom.app (op V) q₂) := by
          apply ((y.torsor.map φG).bijective (op V)).1
          change (φG.hom.app (op V) g • _, _) = (1 • _, _)
          rw [one_smul, htoM]
        have hφg1 : φG.hom.app (op V) g = 1 := congrArg Prod.fst hpair
        rw [hg_eq] at hφg1
        have h1' : abelianSheafToGrpSheafObjEquiv (A'.over U) (op V)
            (Multiplicative.ofAdd (0 : A'.obj.obj (op V.left))) = 1 := map_one _
        exact Multiplicative.ofAdd.injective
          ((abelianSheafToGrpSheafObjEquiv (A'.over U) (op V)).injective (hφg1.trans h1'.symm))
      have ha0 : a = 0 := kernel_map_injective J φ₀ φ₁ comm hker hda hφa
      have hg1 : g = 1 := by rw [hg_eq, ha0]; exact map_one _
      rw [← hgq, hg1, one_smul]
    let R : Sieve W :=
      { arrows := fun V (_ : V ⟶ W) => Nonempty (y.torsor.sheaf.obj.obj (op V))
        downward_closed := fun {V₁ V₂} _ ⟨q₀⟩ k => ⟨y.torsor.sheaf.obj.map k.op q₀⟩ }
    have hR : R ∈ (J.over U) W := by
      refine (J.over U).superset_covering ?_ (y.torsor.coversTop W)
      rintro V g ⟨Z, ⟨h₁⟩⟩
      rcases Z.2 with ⟨q₀⟩
      exact ⟨y.torsor.sheaf.obj.map h₁.op q₀⟩
    have hloc : ∀ ⦃V : Over U⦄ (g : V ⟶ W), R g →
        ∃ q : y.torsor.sheaf.obj.obj (op V),
          y.toB V q = x.toB V (x.torsor.sheaf.obj.map g.op p) ∧
          (y.torsor.toMap φG).hom.app (op V) q =
            wT.hom.hom.app (op V) ((x.torsor.toMap φG).hom.app (op V)
              (x.torsor.sheaf.obj.map g.op p)) := by
      intro V g ⟨q₀⟩
      let pV := x.torsor.sheaf.obj.map g.op p
      obtain ⟨⟨g', r⟩, hgr⟩ := ((y.torsor.map φG).bijective (op V)).2
        (wT.hom.hom.app (op V) ((x.torsor.toMap φG).hom.app (op V) pV),
          (y.torsor.toMap φG).hom.app (op V) q₀)
      have hr : r = (y.torsor.toMap φG).hom.app (op V) q₀ := congrArg Prod.snd hgr
      have hg'q : g' • (y.torsor.toMap φG).hom.app (op V) q₀ =
          wT.hom.hom.app (op V) ((x.torsor.toMap φG).hom.app (op V) pV) := by
        rw [← hr]; exact congrArg Prod.fst hgr
      let a' : A'.obj.obj (op V.left) :=
        ((abelianSheafToGrpSheafObjEquiv (A'.over U) (op V)).symm g').toAdd
      have hg'_eq : g' = abelianSheafToGrpSheafObjEquiv (A'.over U) (op V) (Multiplicative.ofAdd a') := by
        dsimp only [a']; rw [ofAdd_toAdd, MulEquiv.apply_symm_apply]
      have hdiff : φ₁.hom.app (op V.left) (x.toB V pV - y.toB V q₀) = d'.hom.app (op V.left) a' := by
        have hcomp_w := w.compatible V ((x.torsor.toMap φG).hom.app (op V) pV)
        have hx_toB : (F.obj x).toB V ((x.torsor.toMap φG).hom.app (op V) pV) =
            φ₁.hom.app (op V.left) (x.toB V pV) := by
          have h0 := (Classical.choose_spec (x.exists_unique_pushforward_toB
            (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w
            V ((x.torsor.toMap φG).hom.app (op V) pV))).1 (𝟙 V) pV 0 (by
              rw [op_id, typeMap_id_app]; change _ = (1 : _) • _; rw [one_smul])
          rw [op_id, addMap_id_app (B'.over U).obj, addHom_zero, add_zero] at h0
          exact (QuotientObject.pushforwardToB_def _ _ _ _ _ _).trans h0
        have hy_toB : (F.obj y).toB V ((y.torsor.toMap φG).hom.app (op V) q₀) =
            φ₁.hom.app (op V.left) (y.toB V q₀) := by
          have h0 := (Classical.choose_spec (y.exists_unique_pushforward_toB
            (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w
            V ((y.torsor.toMap φG).hom.app (op V) q₀))).1 (𝟙 V) q₀ 0 (by
              rw [op_id, typeMap_id_app]; change _ = (1 : _) • _; rw [one_smul])
          rw [op_id, addMap_id_app (B'.over U).obj, addHom_zero, add_zero] at h0
          exact (QuotientObject.pushforwardToB_def _ _ _ _ _ _).trans h0
        have heq := (F.obj y).equivariant V a' ((y.torsor.toMap φG).hom.app (op V) q₀)
        have heq1 : (F.obj y).toB V (wT.hom.hom.app (op V) ((x.torsor.toMap φG).hom.app (op V) pV)) =
            (restrict.map d').hom.app (op V) a' + (F.obj y).toB V ((y.torsor.toMap φG).hom.app (op V) q₀) := by
          change (F.obj y).toB V (g' • (y.torsor.toMap φG).hom.app (op V) q₀) =
            (restrict.map d').hom.app (op V) a' + (F.obj y).toB V ((y.torsor.toMap φG).hom.app (op V) q₀) at heq
          rw [← hg'q]
          exact heq
        change (F.obj y).toB V (wT.hom.hom.app (op V) ((x.torsor.toMap φG).hom.app (op V) pV)) =
          (F.obj x).toB V ((x.torsor.toMap φG).hom.app (op V) pV) at hcomp_w
        rw [hcomp_w, hx_toB, hy_toB] at heq1
        let bx : B.obj.obj (op V.left) := x.toB V pV
        let by0 : B.obj.obj (op V.left) := y.toB V q₀
        have heq2 : φ₁.hom.app (op V.left) bx = d'.hom.app (op V.left) a' + φ₁.hom.app (op V.left) by0 := heq1
        change φ₁.hom.app (op V.left) (bx - by0) = d'.hom.app (op V.left) a'
        rw [addHom_sub, heq2]
        abel
      obtain ⟨a, ⟨hda, hφa⟩, _⟩ :=
        existsUnique_lift_of_map_eq J φ₀ φ₁ comm hker hcoker (x.toB V pV - y.toB V q₀) a' hdiff
      refine ⟨abelianSheafToGrpSheafObjEquiv (A.over U) (op V) (Multiplicative.ofAdd a) • q₀, ?_, ?_⟩
      · rw [y.equivariant V a q₀]
        let bx : B.obj.obj (op V.left) := x.toB V pV
        let by0 : B.obj.obj (op V.left) := y.toB V q₀
        let a_val : A.obj.obj (op V.left) := a
        have hda' : d.hom.app (op V.left) a_val = bx - by0 := hda
        change d.hom.app (op V.left) a_val + by0 = bx
        rw [hda', sub_add_cancel]
      · rw [Sheaf.Torsor.toMap_smul]
        have hφ_eq : φG.hom.app (op V)
            (abelianSheafToGrpSheafObjEquiv (A.over U) (op V) (Multiplicative.ofAdd a)) = g' := by
          rw [hg'_eq, ← hφa]; rfl
        rw [hφ_eq, hg'q]
    let fam : Presieve.FamilyOfElements y.torsor.sheaf.obj (R : Presieve W) :=
      fun V g hg => (hloc g hg).choose
    have hcomp : fam.Compatible := by
      intro V₁ V₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hsq
      change y.torsor.sheaf.obj.map g₁.op (hloc f₁ hf₁).choose =
        y.torsor.sheaf.obj.map g₂.op (hloc f₂ hf₂).choose
      refine huniq_q _ _ ?_ ?_
      · rw [← y.toB_natural g₁, ← y.toB_natural g₂,
          (hloc f₁ hf₁).choose_spec.1, (hloc f₂ hf₂).choose_spec.1,
          x.toB_natural g₁, x.toB_natural g₂,
          ← typeMap_comp_app x.torsor.sheaf.obj, ← typeMap_comp_app x.torsor.sheaf.obj,
          ← op_comp, ← op_comp, hsq]
      · rw [typeNat_app (y.torsor.toMap φG).hom g₁.op, typeNat_app (y.torsor.toMap φG).hom g₂.op,
          (hloc f₁ hf₁).choose_spec.2, (hloc f₂ hf₂).choose_spec.2,
          ← typeNat_app wT.hom.hom g₁.op, ← typeNat_app wT.hom.hom g₂.op,
          ← typeNat_app (x.torsor.toMap φG).hom g₁.op, ← typeNat_app (x.torsor.toMap φG).hom g₂.op,
          ← typeMap_comp_app x.torsor.sheaf.obj, ← typeMap_comp_app x.torsor.sheaf.obj,
          ← op_comp, ← op_comp, hsq]
    obtain ⟨q, hq, _⟩ := sheaf_existsUnique_of_sieve y.torsor.sheaf hR fam hcomp
    have hq_toB : y.toB W q = x.toB W p := by
      refine addSheaf_eq_of_locally_eq (A := B.over U) hR fun V g hg => ?_
      rw [y.toB_natural g q, hq g hg, (hloc g hg).choose_spec.1, ← x.toB_natural g p]
    have hq_toM : (y.torsor.toMap φG).hom.app (op W) q =
        wT.hom.hom.app (op W) ((x.torsor.toMap φG).hom.app (op W) p) := by
      refine sheaf_eq_of_locally_eq (S := (y.torsor.map φG).sheaf) hR fun V g hg => ?_
      rw [← typeNat_app (y.torsor.toMap φG).hom g.op q, hq g hg,
        (hloc g hg).choose_spec.2, typeNat_app (x.torsor.toMap φG).hom g.op p,
        typeNat_app wT.hom.hom g.op]
    exact ⟨q, ⟨hq_toB, hq_toM⟩, fun q' ⟨h1, h2⟩ =>
      huniq_q q' q (h1.trans hq_toB.symm) (h2.trans hq_toM.symm)⟩
  let u_hom : x.torsor ⟶ y.torsor :=
    { hom := ObjectProperty.homMk
        { app := fun W => TypeCat.ofHom fun p => (hex W.unop p).choose
          naturality := fun W V g => by
            ext p
            change (hex V.unop (x.torsor.sheaf.obj.map g p)).choose =
              y.torsor.sheaf.obj.map g (hex W.unop p).choose
            refine ((hex V.unop (x.torsor.sheaf.obj.map g p)).choose_spec.2
              (y.torsor.sheaf.obj.map g (hex W.unop p).choose) ⟨?_, ?_⟩).symm
            · have hg1 : g = g.unop.op := rfl
              rw [hg1, ← y.toB_natural g.unop, (hex W.unop p).choose_spec.1.1, x.toB_natural g.unop]
            · change (y.torsor.toMap φG).hom.app V (y.torsor.sheaf.obj.map g (hex W.unop p).choose) =
                wT.hom.hom.app V ((x.torsor.toMap φG).hom.app V (x.torsor.sheaf.obj.map g p))
              rw [typeNat_app (y.torsor.toMap φG).hom g, (hex W.unop p).choose_spec.1.2,
                typeNat_app (x.torsor.toMap φG).hom g, typeNat_app wT.hom.hom g] }
      map_smul := fun W g p => by
        change (hex W.unop (g • p)).choose = g • (hex W.unop p).choose
        let a : A.obj.obj (op W.unop.left) :=
          ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm g).toAdd
        have hg_eq : g = abelianSheafToGrpSheafObjEquiv (A.over U) W (Multiplicative.ofAdd a) := by
          dsimp only [a]; rw [ofAdd_toAdd, MulEquiv.apply_symm_apply]
        refine ((hex W.unop (g • p)).choose_spec.2 (g • (hex W.unop p).choose) ⟨?_, ?_⟩).symm
        · rw [hg_eq, y.equivariant W.unop a _, x.equivariant W.unop a p,
            (hex W.unop p).choose_spec.1.1]
        · change (y.torsor.toMap φG).hom.app W (g • (hex W.unop p).choose) =
            wT.hom.hom.app W ((x.torsor.toMap φG).hom.app W (g • p))
          rw [Sheaf.Torsor.toMap_smul, (hex W.unop p).choose_spec.1.2,
            Sheaf.Torsor.toMap_smul, wT.map_smul] }
  let u : x ⟶ y :=
    { toIso := torsorIsoOfHom u_hom
      compatible := fun W p => (hex W p).choose_spec.1.1 }
  have hu : F.map u = w := by
    apply QuotientIso.ext
    apply Iso.ext
    apply Sheaf.Torsor.map_hom_ext
    ext W p
    have hkey := congrArg (fun k => k.hom.app W p)
      (Sheaf.Torsor.toMap_mapLift _ _ :
        x.torsor.toMap φG ≫ (u.pushforwardCarrierMap (restrict.map φ₀)).hom = _)
    exact hkey.trans (hex W.unop p).choose_spec.1.2
  exact ⟨u, hu, fun u' hu' =>
    twoTermSlicePushforward_faithful_aux J φ₀ φ₁ comm hker U u' u (by rw [hu', hu])⟩

/-- Unique lifting of one morphism between pushforward quotient objects over a fixed slice:
every `w : F.obj x ⟶ F.obj y` is `F.map u` for a unique `u : x ⟶ y`. Existence is the local
construction (cokernel injectivity gives local lifts, kernel surjectivity corrects their
discrepancy, kernel injectivity gives uniqueness and hence descent); uniqueness is cancellation
for one pair, `twoTermSlicePushforward_faithful_aux`. This is the pointwise step used to prove
`twoTermQuasiIsomorphism_invariance_slice_pushforward_full`. -/
public theorem twoTermSlicePushforward_full_aux
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'}
    [HasKernel d] [HasKernel d'] [HasCokernel d] [HasCokernel d']
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm))
    (hcoker : IsIso (Limits.cokernel.map d d' φ₀ φ₁ comm.symm)) (U : C)
    {x y : QuotientObject (J.over U) (A.over U) (B.over U)
      ((J.overPullback AddCommGrpCat U).map d)} :
    let restrict := J.overPullback AddCommGrpCat U
    let F := QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁)
      (restrict.map_commSq (CommSq.mk comm)).w
    ∀ w : F.obj x ⟶ F.obj y, ∃! u : x ⟶ y, F.map u = w := by
  haveI := hcoker
  exact twoTermSlicePushforward_full_of_mono J φ₀ φ₁ comm hker inferInstance U

/-! ## Section 5: Public proofs for `two_term_quasi_iso_slice_fp.lean` -/

/-- Auxiliary proof of `twoTermEssSurjFpSheaf_coversTop_slice`.

The translating section of `A'` is taken over a member of a covering family
on the slice (after restricting `p'` to that member), not necessarily over `U`:
the cokernel isomorphism gives local surjectivity of `(b, a') ↦ φ₁(b) - d'(a')`. -/
public theorem twoTermEssSurjFpSheaf_coversTop_slice_aux
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'}
    [HasKernel d] [HasKernel d'] [HasCokernel d] [HasCokernel d']
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (_hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm))
    (hcoker : IsIso (Limits.cokernel.map d d' φ₀ φ₁ comm.symm))
    (U : C) (y : QuotientObject (J.over U) (A'.over U) (B'.over U)
      ((J.overPullback AddCommGrpCat U).map d'))
    (hcond : Presheaf.IsSheaf (J.over U)
      (twoTermEssSurjFpPresheaf ((J.overPullback AddCommGrpCat U).map φ₀)
        ((J.overPullback AddCommGrpCat U).map φ₁) y)) :
    (J.over U).CoversTop
      fun W : {W : Over U // Nonempty
        ((twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁) y).obj.obj (op W))} ↦
        W.val := by
  intro W
  refine (J.over U).transitive (y.torsor.coversTop W) _ ?_
  rintro V g ⟨Z, ⟨h₁⟩⟩
  rcases Z.2 with ⟨p₀'⟩
  let p' : y.torsor.sheaf.obj.obj (op V) := y.torsor.sheaf.obj.map h₁.op p₀'
  have hS := locally_exists_preimage_mod_range J φ₀ φ₁ comm hcoker (y.toB V p')
  have hS_over : (Sieve.overEquiv V).symm _ ∈ (J.over U) V :=
    GrothendieckTopology.overEquiv_symm_mem_over J V _ hS
  refine (J.over U).superset_covering ?_ hS_over
  intro T k hk
  obtain ⟨b, a', hb'⟩ := (Sieve.overEquiv_symm_iff _ k).1 hk
  let q : (twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
      ((J.overPullback AddCommGrpCat U).map φ₁) y).obj.obj (op T) :=
    ⟨(abelianSheafToGrpSheafObjEquiv (A'.over U) (op T) (Multiplicative.ofAdd (-a')) •
        y.torsor.sheaf.obj.map k.op p', b), by
      rw [y.equivariant T (-a') _, ← y.toB_natural k p']
      change d'.hom.app (op T.left) (-a') + B'.obj.map k.left.op (y.toB V p') =
        φ₁.hom.app (op T.left) b
      rw [hb', addHom_neg]
      abel⟩
  exact ⟨⟨T, ⟨q⟩⟩, ⟨𝟙 T⟩⟩

/-- Auxiliary proof of `twoTermEssSurjFpSheaf_bijective_slice`. -/
public theorem twoTermEssSurjFpSheaf_bijective_slice_aux
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'}
    [HasKernel d] [HasKernel d'] [HasCokernel d] [HasCokernel d']
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm))
    (hcoker : IsIso (Limits.cokernel.map d d' φ₀ φ₁ comm.symm))
    (U : C) (y : QuotientObject (J.over U) (A'.over U) (B'.over U)
      ((J.overPullback AddCommGrpCat U).map d'))
    (hcond : Presheaf.IsSheaf (J.over U)
      (twoTermEssSurjFpPresheaf ((J.overPullback AddCommGrpCat U).map φ₀)
        ((J.overPullback AddCommGrpCat U).map φ₁) y))
    (W : (Over U)ᵒᵖ) :
    Function.Bijective fun x :
      ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj W ×
        (twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁) y).obj.obj W ↦
        (twoTermEssSurjFpSmulAdd ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁)
          ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk comm)).w y
          ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm x.1).toAdd x.2, x.2) := by
  constructor
  · rintro ⟨g₁, q₁⟩ ⟨g₂, q₂⟩ heq
    have hq : q₁ = q₂ := congrArg Prod.snd heq
    subst hq
    have h1 := congrArg (fun t => t.1.1.1) heq
    have h2 := congrArg (fun t => t.1.1.2) heq
    let a₁ : A.obj.obj (op W.unop.left) := ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm g₁).toAdd
    let a₂ : A.obj.obj (op W.unop.left) := ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm g₂).toAdd
    let b0 : B.obj.obj (op W.unop.left) := q₁.1.2
    have hd : d.hom.app (op W.unop.left) (a₁ - a₂) = 0 := by
      rw [addHom_sub, sub_eq_zero]
      exact add_right_cancel (show d.hom.app (op W.unop.left) a₁ + b0 =
        d.hom.app (op W.unop.left) a₂ + b0 from h2)
    have hφ : φ₀.hom.app (op W.unop.left) (a₁ - a₂) = 0 := by
      have hpair := ((y.torsor.bijective W).1 (a₁ := (abelianSheafToGrpSheafObjEquiv (A'.over U) W
          (Multiplicative.ofAdd (φ₀.hom.app (op W.unop.left) a₁)), q₁.1.1))
        (a₂ := (abelianSheafToGrpSheafObjEquiv (A'.over U) W
          (Multiplicative.ofAdd (φ₀.hom.app (op W.unop.left) a₂)), q₁.1.1))
        (Prod.ext h1 rfl))
      have hEq : φ₀.hom.app (op W.unop.left) a₁ = φ₀.hom.app (op W.unop.left) a₂ :=
        Multiplicative.ofAdd.injective
          ((abelianSheafToGrpSheafObjEquiv (A'.over U) W).injective (congrArg Prod.fst hpair))
      rw [addHom_sub, hEq, sub_self]
    have ha : a₁ = a₂ := sub_eq_zero.1 (kernel_map_injective J φ₀ φ₁ comm hker hd hφ)
    have hg : g₁ = g₂ := by
      apply (abelianSheafToGrpSheafObjEquiv (A.over U) W).symm.injective
      exact Multiplicative.toAdd.injective ha
    exact Prod.ext hg rfl
  · rintro ⟨q₁, q₂⟩
    obtain ⟨⟨g', r⟩, hgr⟩ := (y.torsor.bijective W).2 (q₁.1.1, q₂.1.1)
    have hr : r = q₂.1.1 := congrArg Prod.snd hgr
    have hg'p : g' • q₂.1.1 = q₁.1.1 := by rw [← hr]; exact congrArg Prod.fst hgr
    let a' : A'.obj.obj (op W.unop.left) :=
      ((abelianSheafToGrpSheafObjEquiv (A'.over U) W).symm g').toAdd
    have hg'_eq : g' = abelianSheafToGrpSheafObjEquiv (A'.over U) W (Multiplicative.ofAdd a') := by
      dsimp only [a']; rw [ofAdd_toAdd, MulEquiv.apply_symm_apply]
    let b1 : B.obj.obj (op W.unop.left) := q₁.1.2
    let b2 : B.obj.obj (op W.unop.left) := q₂.1.2
    have hdiff : φ₁.hom.app (op W.unop.left) (b1 - b2) = d'.hom.app (op W.unop.left) a' := by
      have heq := y.equivariant W.unop a' q₂.1.1
      rw [← hg'_eq, hg'p] at heq
      have hq1 : y.toB W.unop q₁.1.1 = φ₁.hom.app (op W.unop.left) b1 := q₁.2
      have hq2 : y.toB W.unop q₂.1.1 = φ₁.hom.app (op W.unop.left) b2 := q₂.2
      rw [hq1, hq2] at heq
      change φ₁.hom.app (op W.unop.left) b1 =
        d'.hom.app (op W.unop.left) a' + φ₁.hom.app (op W.unop.left) b2 at heq
      rw [addHom_sub, heq]
      abel
    obtain ⟨a, ⟨hda, hφa⟩, _⟩ :=
      existsUnique_lift_of_map_eq J φ₀ φ₁ comm hker (by haveI := hcoker; infer_instance)
        (b1 - b2) a' hdiff
    refine ⟨(abelianSheafToGrpSheafObjEquiv (A.over U) W (Multiplicative.ofAdd a), q₂), ?_⟩
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) rfl
    · change abelianSheafToGrpSheafObjEquiv (A'.over U) W
          (Multiplicative.ofAdd (φ₀.hom.app (op W.unop.left)
            ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm
              (abelianSheafToGrpSheafObjEquiv (A.over U) W (Multiplicative.ofAdd a))).toAdd)) • q₂.1.1 =
        q₁.1.1
      rw [MulEquiv.symm_apply_apply]
      change abelianSheafToGrpSheafObjEquiv (A'.over U) W
          (Multiplicative.ofAdd (φ₀.hom.app (op W.unop.left) a)) • q₂.1.1 = q₁.1.1
      rw [hφa, ← hg'_eq, hg'p]
    · change d.hom.app (op W.unop.left)
          ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm
            (abelianSheafToGrpSheafObjEquiv (A.over U) W (Multiplicative.ofAdd a))).toAdd + b2 = b1
      rw [MulEquiv.symm_apply_apply]
      change d.hom.app (op W.unop.left) a + b2 = b1
      rw [hda, sub_add_cancel]

/-- Auxiliary proof of `twoTermEssSurjFpTorsor_map_smul_slice`. -/
public theorem twoTermEssSurjFpTorsor_map_smul_slice_aux
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'}
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (U : C) (y : QuotientObject (J.over U) (A'.over U) (B'.over U)
      ((J.overPullback AddCommGrpCat U).map d'))
    ⦃W V : (Over U)ᵒᵖ⦄ (f : W ⟶ V)
    (a : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj W)
    (q : (twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
        ((J.overPullback AddCommGrpCat U).map φ₁) y).obj.obj W) :
    (twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
        ((J.overPullback AddCommGrpCat U).map φ₁) y).obj.map f
      (twoTermEssSurjFpSmulAdd ((J.overPullback AddCommGrpCat U).map φ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁)
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk comm)).w y
        ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm a).toAdd q) =
    twoTermEssSurjFpSmulAdd ((J.overPullback AddCommGrpCat U).map φ₀)
        ((J.overPullback AddCommGrpCat U).map φ₁)
      ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk comm)).w y
      ((abelianSheafToGrpSheafObjEquiv (A.over U) V).symm
        (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f a)).toAdd
      ((twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
          ((J.overPullback AddCommGrpCat U).map φ₁) y).obj.map f q) := by
  let a0 := ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm a).toAdd
  have ha_eq : a = abelianSheafToGrpSheafObjEquiv (A.over U) W (Multiplicative.ofAdd a0) := by
    dsimp only [a0]; rw [ofAdd_toAdd, MulEquiv.apply_symm_apply]
  have hmap_a : ((abelianSheafToGrpSheafObjEquiv (A.over U) V).symm
      (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f a)).toAdd =
      (A.over U).obj.map f a0 := by
    rw [ha_eq, abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
    change ((abelianSheafToGrpSheafObjEquiv (A.over U) V).symm
      (abelianSheafToGrpSheafObjEquiv (A.over U) V (Multiplicative.ofAdd ((A.over U).obj.map f a0)))).toAdd = _
    rw [MulEquiv.symm_apply_apply, toAdd_ofAdd]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · change y.torsor.sheaf.obj.map f
        (abelianSheafToGrpSheafObjEquiv (A'.over U) W (Multiplicative.ofAdd (φ₀.hom.app (op W.unop.left) a0)) • q.1.1) =
      abelianSheafToGrpSheafObjEquiv (A'.over U) V
        (Multiplicative.ofAdd (φ₀.hom.app (op V.unop.left) _)) • y.torsor.sheaf.obj.map f q.1.1
    rw [hmap_a, y.torsor.map_smul, abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv]
    have hn : φ₀.hom.app (op V.unop.left) (A.obj.map f.unop.left.op a0) =
        A'.obj.map f.unop.left.op (φ₀.hom.app (op W.unop.left) a0) :=
      addNat_app φ₀.hom f.unop.left.op a0
    rw [show (A.over U).obj.map f a0 = A.obj.map f.unop.left.op a0 from rfl, hn]
    rfl
  · let b0 : B.obj.obj (op W.unop.left) := q.1.2
    change B.obj.map f.unop.left.op (d.hom.app (op W.unop.left) a0 + b0) =
      d.hom.app (op V.unop.left) _ + B.obj.map f.unop.left.op b0
    rw [hmap_a, addHom_add]
    have hn : d.hom.app (op V.unop.left) (A.obj.map f.unop.left.op a0) =
        B.obj.map f.unop.left.op (d.hom.app (op W.unop.left) a0) :=
      addNat_app d.hom f.unop.left.op a0
    rw [show (A.over U).obj.map f a0 = A.obj.map f.unop.left.op a0 from rfl, hn]

/-- Auxiliary proof of `twoTermEssSurjFpIso_slice` (with explicit `hx_toB` matching the
definition of `hx` in `twoTermQuasiIsomorphism_invariance_slice_pushforward_essSurj`). -/
public theorem twoTermEssSurjFpIso_slice_aux
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'}
    [HasKernel d] [HasKernel d'] [HasCokernel d] [HasCokernel d']
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (_hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm))
    (_hcoker : IsIso (Limits.cokernel.map d d' φ₀ φ₁ comm.symm))
    (U : C) (y : QuotientObject (J.over U) (A'.over U) (B'.over U)
      ((J.overPullback AddCommGrpCat U).map d'))
    (hcond : Presheaf.IsSheaf (J.over U)
      (twoTermEssSurjFpPresheaf ((J.overPullback AddCommGrpCat U).map φ₀)
        ((J.overPullback AddCommGrpCat U).map φ₁) y))
    (hcov : (J.over U).CoversTop
      fun W : {W : Over U // Nonempty
        ((twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁) y).obj.obj (op W))} ↦
        W.val)
    (hbij : ∀ (W : (Over U)ᵒᵖ), Function.Bijective fun x :
      ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj W ×
        (twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁) y).obj.obj W ↦
        (twoTermEssSurjFpSmulAdd ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁)
          ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk comm)).w y
          ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm x.1).toAdd x.2, x.2))
    (hmap : ∀ ⦃W V : (Over U)ᵒᵖ⦄ (f : W ⟶ V)
        (a : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj W)
        (q : (twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁) y).obj.obj W),
        (twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁) y).obj.map f
          (twoTermEssSurjFpSmulAdd ((J.overPullback AddCommGrpCat U).map φ₀)
              ((J.overPullback AddCommGrpCat U).map φ₁)
            ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk comm)).w y
            ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm a).toAdd q) =
        twoTermEssSurjFpSmulAdd ((J.overPullback AddCommGrpCat U).map φ₀)
            ((J.overPullback AddCommGrpCat U).map φ₁)
          ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk comm)).w y
          ((abelianSheafToGrpSheafObjEquiv (A.over U) V).symm
            (((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.map f a)).toAdd
          ((twoTermEssSurjFpSheaf ((J.overPullback AddCommGrpCat U).map φ₀)
              ((J.overPullback AddCommGrpCat U).map φ₁) y).obj.map f q))
    (x : QuotientObject (J.over U) (A.over U) (B.over U)
      ((J.overPullback AddCommGrpCat U).map d))
    (hx : x.torsor = twoTermEssSurjFpTorsor ((J.overPullback AddCommGrpCat U).map φ₀)
        ((J.overPullback AddCommGrpCat U).map φ₁)
        ((J.overPullback AddCommGrpCat U).map_commSq (CommSq.mk comm)).w y hcov hbij hmap)
    (hx_toB : ∀ (W : Over U) (q : x.torsor.sheaf.obj.obj (op W)),
      x.toB W q = (cast (congrArg (fun T : Sheaf.Torsor _ => T.sheaf.obj.obj (op W)) hx) q).1.2) :
    let restrict := J.overPullback AddCommGrpCat U
    let φG := (abelianSheafToGrpSheaf (J.over U)).map (restrict.map φ₀)
    ∃ e : QuotientObject.pushforwardObj (restrict.map φ₀) (restrict.map φ₁)
        (restrict.map_commSq (CommSq.mk comm)).w x ≅ y,
      ∀ (W : (Over U)ᵒᵖ) (p : x.torsor.sheaf.obj.obj W)
        (ν : ((abelianSheafToGrpSheaf (J.over U)).obj (A'.over U)).obj.obj W),
        e.hom.toIso.hom.hom.hom.app W (ν • (x.torsor.toMap φG).hom.app W p) =
          ν • (cast (congrArg (fun T : Sheaf.Torsor _ => T.sheaf.obj.obj W) hx) p).1.1 := by
  let restrict := J.overPullback AddCommGrpCat U
  let eφ₀ := restrict.map φ₀
  let eφ₁ := restrict.map φ₁
  let ecomm := (restrict.map_commSq (CommSq.mk comm)).w
  let φG := (abelianSheafToGrpSheaf (J.over U)).map eφ₀
  let eqT : x.torsor ≅ twoTermEssSurjFpTorsor eφ₀ eφ₁ ecomm y hcov hbij hmap := eqToIso hx
  let fst : x.torsor.sheaf ⟶ y.torsor.sheaf :=
    eqT.hom.hom ≫ twoTermEssSurjFpFstHom eφ₀ eφ₁ y
  have hfst_smul : ∀ (W : (Over U)ᵒᵖ) (g : ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U)).obj.obj W)
      (p : x.torsor.sheaf.obj.obj W),
      fst.hom.app W (g • p) = φG.hom.app W g • fst.hom.app W p := by
    intro W g p
    change (twoTermEssSurjFpFstHom eφ₀ eφ₁ y).hom.app W (eqT.hom.hom.hom.app W (g • p)) = _
    rw [eqT.hom.map_smul]
    let a0 := ((abelianSheafToGrpSheafObjEquiv (A.over U) W).symm g).toAdd
    have hg_eq : g = abelianSheafToGrpSheafObjEquiv (A.over U) W (Multiplicative.ofAdd a0) := by
      dsimp only [a0]; rw [ofAdd_toAdd, MulEquiv.apply_symm_apply]
    change abelianSheafToGrpSheafObjEquiv (A'.over U) W (Multiplicative.ofAdd (φ₀.hom.app (op W.unop.left) a0)) •
      (eqT.hom.hom.hom.app W p).1.1 = _
    rw [hg_eq]; rfl
  let u_hom : x.torsor.map φG ⟶ y.torsor := Sheaf.Torsor.mapLift fst hfst_smul
  have hkey (W : (Over U)ᵒᵖ) (p : x.torsor.sheaf.obj.obj W) :
      u_hom.hom.hom.app W ((x.torsor.toMap φG).hom.app W p) = fst.hom.app W p :=
    congrArg (fun k => k.hom.app W p) (Sheaf.Torsor.toMap_mapLift fst hfst_smul)
  have hcast_gen {W : (Over U)ᵒᵖ}
      {T₁ T₂ : Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over U)).obj (A.over U))}
      (hT : T₁ = T₂) (p₀ : T₁.sheaf.obj.obj W) :
      (eqToIso hT).hom.hom.hom.app W p₀ =
        cast (congrArg (fun T : Sheaf.Torsor _ => T.sheaf.obj.obj W) hT) p₀ := by
    cases hT
    rfl
  have hcomp : ∀ (W : Over U) (q : (x.torsor.map φG).sheaf.obj.obj (op W)),
      y.toB W (u_hom.hom.hom.app (op W) q) = x.pushforwardToB eφ₀ eφ₁ ecomm W q := by
    intro W q
    rw [QuotientObject.pushforwardToB_def]
    apply (Classical.choose_spec (x.exists_unique_pushforward_toB eφ₀ eφ₁ ecomm W q)).2
    intro V g p ν hq
    rw [y.toB_natural g (u_hom.hom.hom.app (op W) q),
      ← typeNat_app u_hom.hom.hom g.op q, hq, u_hom.map_smul]
    rw [hkey (op V) p, y.equivariant V ν (fst.hom.app (op V) p)]
    have hp_cond : y.toB V (fst.hom.app (op V) p) = eφ₁.hom.app (op V) (x.toB V p) := by
      rw [hx_toB V p]
      change y.toB V (eqT.hom.hom.hom.app (op V) p).1.1 = _
      rw [hcast_gen hx p]
      exact (cast (congrArg (fun T : Sheaf.Torsor _ => T.sheaf.obj.obj (op V)) hx) p).2
    rw [hp_cond, add_comm]
  let u : QuotientObject.pushforwardObj eφ₀ eφ₁ ecomm x ⟶ y :=
    { toIso := torsorIsoOfHom u_hom, compatible := hcomp }
  refine ⟨{
    hom := u
    inv := Groupoid.inv u
    hom_inv_id := Groupoid.comp_inv u
    inv_hom_id := Groupoid.inv_comp u
  }, ?_⟩
  intro W p ν
  change u_hom.hom.hom.app W (ν • (x.torsor.toMap φG).hom.app W p) = _
  rw [u_hom.map_smul, hkey W p]
  change ν • (eqT.hom.hom.hom.app W p).1.1 = _
  rw [hcast_gen hx p]


/-! ## Section 6: Local quasi-isomorphism facts (for the TauCeti `IsLocalQuasiIso` bridge) -/

/-- A chain map of two-term complexes of abelian sheaves inducing an isomorphism on kernel sheaves
restricts to a bijection between the kernels of the maps of sections over every object. -/
public theorem bijOn_ker_of_isIso_kernel_map {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'} [HasKernel d] [HasKernel d']
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm)) (W : C) :
    Set.BijOn (φ₀.hom.app (op W)).hom (d.hom.app (op W)).hom.ker
      (d'.hom.app (op W)).hom.ker := by
  refine ⟨fun a ha => ?_, fun a₁ ha₁ a₂ ha₂ he => ?_, fun a' ha' => ?_⟩
  · have hc : φ₁.hom.app (op W) (d.hom.app (op W) a) =
        d'.hom.app (op W) (φ₀.hom.app (op W) a) :=
      ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app (op W)) comm) a
    have ha0 : d.hom.app (op W) a = 0 := ha
    show d'.hom.app (op W) (φ₀.hom.app (op W) a) = 0
    rw [← hc, ha0, addHom_zero]
  · have h1 : d.hom.app (op W) a₁ = 0 := ha₁
    have h2 : d.hom.app (op W) a₂ = 0 := ha₂
    have he' : φ₀.hom.app (op W) a₁ = φ₀.hom.app (op W) a₂ := he
    have h0 := kernel_map_injective J φ₀ φ₁ comm hker (a := a₁ - a₂)
      (by rw [addHom_sub, h1, h2, sub_self]) (by rw [addHom_sub, he', sub_self])
    exact sub_eq_zero.1 h0
  · obtain ⟨a, hd, hφ⟩ := kernel_map_surjective J φ₀ φ₁ comm hker (a' := a') ha'
    exact ⟨a, hd, hφ⟩

/-- For a chain map inducing an isomorphism on cokernel sheaves, a section `b` of `B` whose image
under `φ₁` is a boundary is locally a boundary. -/
public theorem exists_covering_mem_range_of_isIso_cokernel_map
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'} [HasCokernel d] [HasCokernel d']
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hcoker : IsIso (Limits.cokernel.map d d' φ₀ φ₁ comm.symm))
    {W : C} (b : B.obj.obj (op W))
    (hb : (φ₁.hom.app (op W)).hom b ∈ (d'.hom.app (op W)).hom.range) :
    ∃ R ∈ J W, ∀ ⦃V : C⦄ (g : V ⟶ W), R g →
      (B.obj.map g.op).hom b ∈ (d.hom.app (op V)).hom.range := by
  obtain ⟨a', ha'⟩ := hb
  refine ⟨_, locally_mem_range_of_map_mem_range J φ₀ φ₁ comm
    (by haveI := hcoker; infer_instance) b a' ha'.symm, ?_⟩
  rintro V g ⟨a, ha⟩
  exact ⟨a, ha⟩

/-- For a chain map inducing an isomorphism on cokernel sheaves, every section `b'` of `B'` is
locally congruent modulo boundaries to the image under `φ₁` of a section of `B`. -/
public theorem exists_covering_sub_mem_range_of_isIso_cokernel_map
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    {d : A ⟶ B} {d' : A' ⟶ B'} [HasCokernel d] [HasCokernel d']
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (hcoker : IsIso (Limits.cokernel.map d d' φ₀ φ₁ comm.symm))
    {W : C} (b' : B'.obj.obj (op W)) :
    ∃ R ∈ J W, ∀ ⦃V : C⦄ (g : V ⟶ W), R g → ∃ b : B.obj.obj (op V),
      (B'.obj.map g.op).hom b' - (φ₁.hom.app (op V)).hom b ∈ (d'.hom.app (op V)).hom.range := by
  refine ⟨_, locally_exists_preimage_mod_range J φ₀ φ₁ comm hcoker b', ?_⟩
  rintro V g ⟨b, a', h⟩
  exact ⟨b, a', (sub_eq_of_eq_add' h).symm⟩

end SliceSheafify

end HodgeAtoms.Stack.TwoTermSliceExact
