module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Kaehler.TensorProduct
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Shrinking a slice of a smooth atlas to an étale neighborhood over the stack -/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-! ### Helper 1: Discrete / `schemeStack` and `SpaceRep` utilities -/

private lemma schemeStack_hom_subsingleton' {U : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
    {x y : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩} (f g : x ⟶ y) : f = g := by
  have h : ∀ a c : (x.down ⟶ y.down), a = c := fun a c => by
    cases a; cases c; rfl
  exact h f g

private def discIso' {U : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
    {x y : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩}
    (h : pt (yoneda.obj U) x = pt (yoneda.obj U) y) : x ≅ y :=
  CategoryTheory.Pseudofunctor.ofPresheaf.isoMk (P := yoneda.obj U) (X := b) h

private def discIsoOfHom {U : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
    {x y : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩} (h : x ⟶ y) : x ≅ y where
  hom := h
  inv := (discIso' (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U) h)).inv
  hom_inv_id := schemeStack_hom_subsingleton' _ _
  inv_hom_id := schemeStack_hom_subsingleton' _ _

private def mkPresheafObj {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ} (x : P.obj b) :
    (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ :=
  (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete (P.obj b)))

/-- Swapping the two factors of a self-2-fiber-product `SpaceRep p p`. -/
private noncomputable def spaceRepSwap {U : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {p : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep p p) : SpaceRep p p := by
  let swapF : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback (p.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (p.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun k => ⟨k.snd, k.fst, k.iso.symm⟩
      map := fun {k₁ k₂} h =>
        ⟨h.snd, h.fst, by
          have hw := h.w
          calc (p.app ⟨b⟩).toFunctor.map h.snd ≫ k₂.iso.inv
              = k₁.iso.inv ≫ (k₁.iso.hom ≫ (p.app ⟨b⟩).toFunctor.map h.snd) ≫ k₂.iso.inv := by
                  simp [Category.assoc]
            _ = k₁.iso.inv ≫ ((p.app ⟨b⟩).toFunctor.map h.fst ≫ k₂.iso.hom) ≫ k₂.iso.inv := by
                  rw [← hw]
            _ = k₁.iso.inv ≫ (p.app ⟨b⟩).toFunctor.map h.fst := by simp [Category.assoc]⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have hswap_equiv : ∀ b : Scheme.{u}ᵒᵖ, (swapF b).IsEquivalence := fun b =>
    Equivalence.isEquivalence_functor
      { functor := swapF b
        inverse := swapF b
        unitIso := NatIso.ofComponents (fun k => Iso.refl k) (fun _ => by
          refine CategoricalPullback.Hom.ext ?_ ?_ <;> apply schemeStack_hom_subsingleton')
        counitIso := NatIso.ofComponents (fun k => Iso.refl k) (fun _ => by
          refine CategoricalPullback.Hom.ext ?_ ?_ <;> apply schemeStack_hom_subsingleton') }
  refine
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ swapF b
      isEquivalence := fun b => by
        have := R.isEquivalence b
        have := hswap_equiv b
        infer_instance
      naturality := fun {b b'} u =>
        let hcomm : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p u ⋙ swapF b') ≅
            (swapF b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p p u) :=
          NatIso.ofComponents
            (fun k => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
              dsimp only [Functor.comp_obj, TauCeti.Stack.twoFiberProduct.map, swapF, Iso.refl_hom]
              rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id]
              simp [TauCeti.Stack.twoFiberProduct.mapIso]))
            (fun {k₁ k₂} h => by
              refine CategoricalPullback.Hom.ext ?_ ?_ <;> apply schemeStack_hom_subsingleton')
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) (swapF b') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b) hcomm ≪≫
          (Functor.associator _ _ _).symm }

/-- Build a presheaf map `yoneda.obj S ⟶ R.space` from a single element `ρ : R.space.obj (op S)`. -/
private def yonedaHomOfObj {S : Scheme.{u}} {P : SchemePresheaf.{u}} (ρ : P.obj (op S)) :
    yoneda.obj S ⟶ P where
  app c := TypeCat.ofHom fun k => P.map k.op ρ
  naturality c₁ c₂ k := by
    ext l
    change P.map (k.unop ≫ l).op ρ = P.map k (P.map l.op ρ)
    rw [op_comp, Functor.map_comp]
    rfl

private lemma yonedaHomOfObj_comp {S : Scheme.{u}} {P Q : SchemePresheaf.{u}}
    (ρ : P.obj (op S)) (φ : P ⟶ Q) :
    yonedaHomOfObj ρ ≫ φ = yonedaHomOfObj (φ.app (op S) ρ) := by
  ext c k
  exact NatTrans.naturality_apply φ k.op ρ

private lemma yonedaHomOfObj_yoneda {S T : Scheme.{u}} (f : S ⟶ T) :
    yonedaHomOfObj (P := yoneda.obj T) f = yoneda.map f := by
  ext c k
  rfl

/-- Pullback of a `yoneda.obj` square with a pointwise bijection is a pullback in `SchemePresheaf`,
hence an étale atlas `a : yoneda.obj U ⟶ F` pulls back along `Φ : yoneda.obj B ⟶ F` to an étale
map `g : K ⟶ B`. -/
private lemma etale_of_pointwise_pullback_atlas
    {U K B : Scheme.{u}} {F : SchemePresheaf.{u}}
    (a : yoneda.obj U ⟶ F) (ha : EtaleAtlas a)
    (f : K ⟶ U) (g : K ⟶ B) (Φ : yoneda.obj B ⟶ F)
    (hw : yoneda.map f ≫ a = yoneda.map g ≫ Φ)
    (hpb : ∀ (T : Scheme.{u}) (x : T ⟶ U) (y : T ⟶ B),
      a.app (op T) x = Φ.app (op T) y →
      ∃! z : T ⟶ K, z ≫ f = x ∧ z ≫ g = y) :
    Etale g := by
  let hr := ha.relativelyRepresentable
  have hsq : IsPullback (yoneda.map f) (yoneda.map g) a Φ := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (yoneda.map f) (yoneda.map g) hw) fun s => ?_)
    have hpt : ∀ (T : Scheme.{u}) (x : s.pt.obj (op T)),
        ∃! z : T ⟶ K, z ≫ f = s.fst.app (op T) x ∧ z ≫ g = s.snd.app (op T) x := by
      intro T x
      have hcomm : a.app (op T) (s.fst.app (op T) x) = Φ.app (op T) (s.snd.app (op T) x) :=
        congrArg (fun φ : s.pt ⟶ F => φ.app (op T) x) s.condition
      exact hpb T (s.fst.app (op T) x) (s.snd.app (op T) x) hcomm
    refine ⟨{
      app := fun c => TypeCat.ofHom fun x => (hpt c.unop x).choose
      naturality := fun c₁ c₂ u => by
        ext x
        have h1 := (hpt c₁.unop x).choose_spec.1
        have h2 := (hpt c₂.unop (s.pt.map u x)).choose_spec.2
        have hnat1 : u.unop ≫ s.fst.app c₁ x = s.fst.app c₂ (s.pt.map u x) :=
          (NatTrans.naturality_apply s.fst u x).symm
        have hnat2 : u.unop ≫ s.snd.app c₁ x = s.snd.app c₂ (s.pt.map u x) :=
          (NatTrans.naturality_apply s.snd u x).symm
        exact (h2 (u.unop ≫ (hpt c₁.unop x).choose) ⟨by rw [Category.assoc, h1.1, hnat1],
          by rw [Category.assoc, h1.2, hnat2]⟩).symm }, ?_, ?_, ?_⟩
    · ext c x; exact (hpt c.unop x).choose_spec.1.1
    · ext c x; exact (hpt c.unop x).choose_spec.1.2
    · intro m hm1 hm2
      ext c x
      exact (hpt c.unop x).choose_spec.2 (m.app c x)
        ⟨congrArg (fun φ => φ.app c x) hm1, congrArg (fun φ => φ.app c x) hm2⟩
  let eY : yoneda.obj K ≅ yoneda.obj (hr.pullback Φ) :=
    hsq.isoIsPullback _ _ (hr.isPullback Φ)
  let e : K ≅ hr.pullback Φ := yoneda.preimageIso eY
  have hg_eq : g = e.hom ≫ hr.snd Φ := by
    apply yoneda.map_injective
    rw [Functor.map_comp]
    change yoneda.map g = yoneda.map (yoneda.preimage eY.hom) ≫ yoneda.map (hr.snd Φ)
    rw [yoneda.map_preimage]
    exact (hsq.isoIsPullback_hom_snd _ _ (hr.isPullback Φ)).symm
  have het_snd : Etale (hr.snd Φ) := ha.etale_snd Φ
  have : IsIso e.hom := Iso.isIso_hom e
  rw [hg_eq]
  infer_instance

/-- Any étale surjective morphism `k : K ⟶ Y` gives an `EtalePresentation (yoneda.obj Y)`. -/
private noncomputable def etalePresentationOfEtaleSurj {K Y : Scheme.{u}} (k : K ⟶ Y)
    [Etale k] [Surjective k] : EtalePresentation (yoneda.obj Y) where
  U := K
  a := yoneda.map k
  isEtaleAtlas :=
    ⟨MorphismProperty.relative_map_iff.mpr inferInstance,
      MorphismProperty.relative_map_iff.mpr inferInstance⟩

/-- A morphism `g : Y ⟶ S` whose precomposition with an étale surjection `k : K ⟶ Y` is étale
is itself étale. -/
private lemma etale_of_etale_surjective_comp {K Y S : Scheme.{u}} (k : K ⟶ Y) (g : Y ⟶ S)
    [Etale k] [Surjective k] [Etale (k ≫ g)] : Etale g := by
  have hlfp_g : LocallyOfFinitePresentation g := by
    rw [← (scheme_agreement g).2.2.2.1]
    refine ⟨etalePresentationOfEtaleSurj k, ?_⟩
    have hpre : yoneda.preimage ((etalePresentationOfEtaleSurj k).a ≫ yoneda.map g) = k ≫ g := by
      apply yoneda.map_injective
      change yoneda.map (yoneda.preimage (yoneda.map k ≫ yoneda.map g)) = yoneda.map (k ≫ g)
      rw [yoneda.map_preimage, Functor.map_comp]
    rw [hpre]
    exact (Etale.iff_flat_and_formallyUnramified.mp (inferInstance : Etale (k ≫ g))).2.2
  exact Etale.of_comp_surjective k g

/-! ### Helper 2: Pure scheme-theoretic descent of étaleness from an open subset of a flat pullback -/

/-- If `B` is faithfully flat over `A` and `B ⊗[A] M` is subsingleton, then `M` is subsingleton. -/
private lemma subsingleton_of_faithfullyFlat_tensor
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    {M : Type u} [AddCommGroup M] [Module A M]
    (hsub : Subsingleton (B ⊗[A] M)) : Subsingleton M := by
  have hinj : Function.Injective ((0 : M →ₗ[A] M).lTensor B) :=
    fun x y _ => Subsingleton.elim x y
  have h0_inj : Function.Injective (0 : M →ₗ[A] M) :=
    (Module.FaithfullyFlat.lTensor_injective_iff_injective A B (0 : M →ₗ[A] M)).mp hinj
  exact ⟨fun x y => h0_inj rfl⟩

/-- If `f : X ⟶ S` is locally of finite presentation, `g : S' ⟶ S` is flat, and an open
subscheme `O ⊆ pullback f g` surjects onto `X` and is étale over `S'`, then `f` is étale. -/
private lemma etale_of_open_etale_flat_pullback {X S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) [LocallyOfFinitePresentation f] [Flat g]
    (O : (pullback f g).Opens)
    (hsurj : Surjective (O.ι ≫ pullback.fst f g))
    (het : Etale (O.ι ≫ pullback.snd f g)) : Etale f := by
  -- Step 1: `Flat f` via `Flat.of_comp_surjective`.
  have hcomp_flat : Flat ((O.ι ≫ pullback.fst f g) ≫ f) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    infer_instance
  have hflat_f : Flat f := Flat.of_comp_surjective (O.ι ≫ pullback.fst f g) f
  -- Step 2: Check `(f.stalkMap x).hom.FormallyUnramified` for every `x : X`, then use `etaleAt_iff_stalkMap`.
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_forall_exists_ι_comp fun x => ?_
  refine (f.etaleAt_iff_stalkMap x).mpr ⟨Flat.stalkMap f x, ?_⟩
  obtain ⟨y, hyx⟩ := hsurj.surj x
  have hyx_eq : pullback.fst f g (O.ι y) = x := by
    rw [← Scheme.Hom.comp_apply O.ι]; exact hyx
  let s' : S' := pullback.snd f g (O.ι y)
  let u : S := f x
  have hgs' : g s' = u := by
    change (pullback.snd f g ≫ g) (O.ι y) = f x
    rw [← pullback.condition, Scheme.Hom.comp_apply, hyx_eq]
  -- Pick affine opens `U ⊆ S`, `V ⊆ X`, `U' ⊆ S'` around `u`, `x`, `s'`.
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, huU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ u) isOpen_univ
  let U : S.Opens := U₀
  have hU : IsAffineOpen U := hU₀
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (f ⁻¹ᵁ U : Set X) from huU)
      (f ⁻¹ᵁ U).isOpen
  let V : X.Opens := V₀
  have hV : IsAffineOpen V := hV₀
  have hleV : V ≤ f ⁻¹ᵁ U := hVU
  obtain ⟨_, ⟨U'₀, hU'₀, rfl⟩, hs'U', hU'U⟩ :=
    S'.isBasis_affineOpens.exists_subset_of_mem_open
      (show s' ∈ (g ⁻¹ᵁ U : Set S') from by change g s' ∈ U; rw [hgs']; exact huU)
      (g ⁻¹ᵁ U).isOpen
  let U' : S'.Opens := U'₀
  have hU' : IsAffineOpen U' := hU'₀
  have hleU' : U' ≤ g ⁻¹ᵁ U := hU'U
  -- Set up the affine pullback `Spec (A ⊗[R] R') ≅ V ×_U U' ↪ pullback f g`.
  let R := Γ(S, U)
  let A := Γ(X, V)
  let R' := Γ(S', U')
  let : Algebra R A := (f.appLE U V hleV).hom.toAlgebra
  let : Algebra R R' := (g.appLE U U' hleU').hom.toAlgebra
  let B := A ⊗[R] R'
  let fV : V.toScheme ⟶ U.toScheme := f.resLE U V hleV
  let gU' : U'.toScheme ⟶ U.toScheme := g.resLE U U' hleU'
  let P_aff : Scheme.{u} := pullback fV gU'
  let W_open : (pullback f g).Opens := (pullback.fst f g ⁻¹ᵁ V) ⊓ (pullback.snd f g ⁻¹ᵁ U')
  have hyW : O.ι y ∈ W_open := ⟨by
    change pullback.fst f g (O.ι y) ∈ V
    rw [hyx_eq]; exact hxV, hs'U'⟩
  -- Identify `W_open.toScheme ≅ P_aff ≅ Spec (.of B)`.
  let pV : W_open.toScheme ⟶ V.toScheme :=
    (pullback.fst f g).resLE V W_open (fun _ h => h.1)
  let pU' : W_open.toScheme ⟶ U'.toScheme :=
    (pullback.snd f g).resLE U' W_open (fun _ h => h.2)
  have hp_comm : pV ≫ fV = pU' ≫ gU' := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc,
      Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι,
      ← Category.assoc, Scheme.Hom.resLE_comp_ι,
      ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc, Category.assoc,
      pullback.condition]
  let ι_P_raw : P_aff ⟶ pullback f g :=
    pullback.lift (pullback.fst fV gU' ≫ V.ι) (pullback.snd fV gU' ≫ U'.ι) (by
      rw [Category.assoc, Category.assoc, ← Scheme.Hom.resLE_comp_ι f hleV,
        ← Scheme.Hom.resLE_comp_ι g hleU', pullback.condition_assoc])
  have hι_P_range : Set.range ι_P_raw ⊆ Set.range W_open.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    refine ⟨?_, ?_⟩
    · change pullback.fst f g (ι_P_raw z) ∈ V
      rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]
      exact (pullback.fst fV gU' z).2
    · change pullback.snd f g (ι_P_raw z) ∈ U'
      rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Scheme.Hom.comp_apply]
      exact (pullback.snd fV gU' z).2
  let eW_P : W_open.toScheme ≅ P_aff :=
    { hom := pullback.lift pV pU' hp_comm
      inv := IsOpenImmersion.lift W_open.ι ι_P_raw hι_P_range
      hom_inv_id := by
        rw [← cancel_mono W_open.ι, Category.assoc, IsOpenImmersion.lift_fac, Category.id_comp]
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Scheme.Hom.resLE_comp_ι]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Scheme.Hom.resLE_comp_ι]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
          rw [← cancel_mono V.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
            ← Category.assoc, IsOpenImmersion.lift_fac, pullback.lift_fst]
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
          rw [← cancel_mono U'.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
            ← Category.assoc, IsOpenImmersion.lift_fac, pullback.lift_snd] }
  have hfV_spec : fV ≫ hU.isoSpec.hom = hV.isoSpec.hom ≫ Spec.map (f.appLE U V hleV) := by
    rw [← cancel_mono hU.fromSpec, Category.assoc, Category.assoc,
      IsAffineOpen.isoSpec_hom_fromSpec, IsAffineOpen.SpecMap_appLE_fromSpec f hU hV hleV,
      IsAffineOpen.isoSpec_hom_fromSpec_assoc, Scheme.Hom.resLE_comp_ι]
  have hgU'_spec : gU' ≫ hU.isoSpec.hom = hU'.isoSpec.hom ≫ Spec.map (g.appLE U U' hleU') := by
    rw [← cancel_mono hU.fromSpec, Category.assoc, Category.assoc,
      IsAffineOpen.isoSpec_hom_fromSpec, IsAffineOpen.SpecMap_appLE_fromSpec g hU hU' hleU',
      IsAffineOpen.isoSpec_hom_fromSpec_assoc, Scheme.Hom.resLE_comp_ι]
  let eP_Pb : P_aff ≅ pullback (Spec.map (f.appLE U V hleV)) (Spec.map (g.appLE U U' hleU')) :=
    { hom := pullback.map _ _ _ _ hV.isoSpec.hom hU'.isoSpec.hom hU.isoSpec.hom hfV_spec hgU'_spec
      inv := pullback.map _ _ _ _ hV.isoSpec.inv hU'.isoSpec.inv hU.isoSpec.inv
        (by rw [Iso.comp_inv_eq, Category.assoc, hfV_spec, Iso.inv_hom_id_assoc])
        (by rw [Iso.comp_inv_eq, Category.assoc, hgU'_spec, Iso.inv_hom_id_assoc])
      hom_inv_id := by
        apply pullback.hom_ext <;> simp [Category.assoc]
      inv_hom_id := by
        apply pullback.hom_ext <;> simp [Category.assoc] }
  let eP_Spec : P_aff ≅ Spec (.of B) := eP_Pb ≪≫ pullbackSpecIso R A R'
  let eB : W_open.toScheme ≅ Spec (.of B) := eW_P ≪≫ eP_Spec
  -- Compatibility of `eB` with the two projections.
  have heB_fst : eB.inv ≫ W_open.ι ≫ pullback.fst f g =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := R'))) ≫
        hV.fromSpec := by
    have h1 : eW_P.inv ≫ W_open.ι ≫ pullback.fst f g = pullback.fst fV gU' ≫ V.ι := by
      rw [← Category.assoc, IsOpenImmersion.lift_fac, pullback.lift_fst]
    simp only [eB, Iso.trans_inv, Category.assoc, h1, eP_Spec, eP_Pb, pullback.map]
    rw [pullback.lift_fst_assoc, Category.assoc (pullback.fst _ _), ← Category.assoc,
      show (pullbackSpecIso R A R').inv ≫
        pullback.fst (Spec.map (f.appLE U V hleV)) (Spec.map (g.appLE U U' hleU')) =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := R'))) from
        pullbackSpecIso_inv_fst R A R',
      IsAffineOpen.isoSpec_inv_ι]
  have heB_snd : eB.inv ≫ W_open.ι ≫ pullback.snd f g =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := R')).toRingHom) ≫
        hU'.fromSpec := by
    have h1 : eW_P.inv ≫ W_open.ι ≫ pullback.snd f g = pullback.snd fV gU' ≫ U'.ι := by
      rw [← Category.assoc, IsOpenImmersion.lift_fac, pullback.lift_snd]
    simp only [eB, Iso.trans_inv, Category.assoc, h1, eP_Spec, eP_Pb, pullback.map]
    rw [pullback.lift_snd_assoc, Category.assoc (pullback.snd _ _), ← Category.assoc,
      show (pullbackSpecIso R A R').inv ≫
        pullback.snd (Spec.map (f.appLE U V hleV)) (Spec.map (g.appLE U U' hleU')) =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := R')).toRingHom) from
        pullbackSpecIso_inv_snd R A R',
      IsAffineOpen.isoSpec_inv_ι]
  -- Let `q : Spec (.of B)` correspond to `O.ι y`, and `p : Spec A` correspond to `x`.
  let yW : W_open.toScheme := ⟨O.ι y, hyW⟩
  let xV : V.toScheme := ⟨x, hxV⟩
  let q : Spec (.of B) := eB.hom yW
  let p : Spec A := hV.isoSpec.hom xV
  have : q.asIdeal.IsPrime := PrimeSpectrum.isPrime q
  have : p.asIdeal.IsPrime := PrimeSpectrum.isPrime p
  have hcomap_qp : PrimeSpectrum.comap (algebraMap A B) q = p := by
    have hq_inv : eB.inv q = yW := by
      dsimp only [q]
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
      rfl
    have h1 := congrArg (fun k : Spec (.of B) ⟶ X => k q) heB_fst
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hq_inv] at h1
    change pullback.fst f g (O.ι y) =
      hV.fromSpec (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := R'))) q) at h1
    rw [hyx_eq] at h1
    have h2 : hV.fromSpec p = x := by
      dsimp only [p]
      rw [← Scheme.Hom.comp_apply, IsAffineOpen.isoSpec_hom_fromSpec]
      rfl
    rw [← h2] at h1
    exact (hV.fromSpec.injective h1).symm
  -- Step 2a: Show `Algebra.FormallyUnramified R' (Localization.AtPrime q.asIdeal)`.
  have hfu_snd_y : ((pullback.snd f g).stalkMap (O.ι y)).hom.FormallyUnramified :=
    Scheme.Hom.formallyUnramified_stalkMap_of_isOpenImmersion_comp (pullback.snd f g) O.ι y
  have hfu_spec_q :
      ((Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := R')).toRingHom)).stalkMap q).hom.FormallyUnramified := by
    have hq_inv : eB.inv q = yW := by
      dsimp only [q]; rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]; rfl
    have h2 : ((eB.inv ≫ W_open.ι ≫ pullback.snd f g).stalkMap q).hom.FormallyUnramified := by
      rw [RingHom.FormallyUnramified.respectsIso.stalkMap_comp_isOpenImmersion_iff,
        RingHom.FormallyUnramified.respectsIso.stalkMap_comp_isOpenImmersion_iff, hq_inv]
      exact hfu_snd_y
    rw [heB_snd] at h2
    have h3 : (hU'.fromSpec.stalkMap
        ((Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := R')).toRingHom)) q) ≫
        (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := R')).toRingHom)).stalkMap q).hom.FormallyUnramified := by
      rw [← Scheme.Hom.stalkMap_comp]
      exact h2
    exact (RingHom.FormallyUnramified.respectsIso.cancel_left_isIso
      (hU'.fromSpec.stalkMap _) ((Spec.map _).stalkMap q)).mp h3
  let : Algebra R' B := Algebra.TensorProduct.includeRight.toRingHom.toAlgebra
  have hfu_Bq : Algebra.FormallyUnramified R' (Localization.AtPrime q.asIdeal) :=
    (formallyUnramified_stalkMap_specMap_iff (R := R') (S := B) q).mp hfu_spec_q
  -- Step 2b: Base-change Kähler differentials and use faithful flatness of `A_p → B_q`!
  let A_p := Localization.AtPrime p.asIdeal
  let B_q := Localization.AtPrime q.asIdeal
  have hcomap_ideal : p.asIdeal = q.asIdeal.comap (algebraMap A B) := by
    exact congrArg PrimeSpectrum.asIdeal hcomap_qp.symm
  let φ_loc : A_p →+* B_q := Localization.localRingHom p.asIdeal q.asIdeal (algebraMap A B) hcomap_ideal
  let : Algebra A_p B_q := φ_loc.toAlgebra
  have : IsLocalHom (algebraMap A_p B_q) := Localization.isLocalHom_localRingHom _ _ _ _
  have : IsScalarTower A A_p B_q := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap B B_q (algebraMap A B a) = φ_loc (algebraMap A A_p a)
    exact (Localization.localRingHom_to_map _ _ _ _ a).symm
  have : IsScalarTower A B B_q := inferInstance
  have hflat_R' : Module.Flat R R' := by
    have hfl : (g.appLE U U' hleU').hom.Flat :=
      HasRingHomProperty.appLE @Flat g inferInstance ⟨U, hU⟩ ⟨U', hU'⟩ hleU'
    exact hfl
  have hflat_AB : Module.Flat A B := inferInstance
  have hflat_ABq : Module.Flat A B_q := Module.Flat.trans A B B_q
  have hflat_loc : Module.Flat A_p B_q :=
    (Module.flat_iff_of_isLocalization A_p p.asIdeal.primeCompl B_q).mpr hflat_ABq
  have hff_loc : Module.FaithfullyFlat A_p B_q := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hpush : Algebra.IsPushout R R' A B := Algebra.IsPushout.symm inferInstance
  let e1 : B_q ⊗[A_p] Ω[A_p⁄R] ≃ₗ[B_q] B_q ⊗[A_p] (A_p ⊗[A] Ω[A⁄R]) :=
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A A_p).symm.baseChange A_p B_q Ω[A_p⁄R] _
  let e2 : B_q ⊗[A_p] (A_p ⊗[A] Ω[A⁄R]) ≃ₗ[B_q] B_q ⊗[A] Ω[A⁄R] :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A A_p B_q B_q Ω[A⁄R]
  let e3 : B_q ⊗[A] Ω[A⁄R] ≃ₗ[B_q] B_q ⊗[B] (B ⊗[A] Ω[A⁄R]) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange A B B_q B_q Ω[A⁄R]).symm
  let e4 : B_q ⊗[B] (B ⊗[A] Ω[A⁄R]) ≃ₗ[B_q] B_q ⊗[B] Ω[B⁄R'] :=
    (KaehlerDifferential.tensorKaehlerEquiv R R' A B).baseChange B B_q _ _
  let e5 : B_q ⊗[B] Ω[B⁄R'] ≃ₗ[B_q] Ω[B_q⁄R'] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R' B B_q
  let eTot : B_q ⊗[A_p] Ω[A_p⁄R] ≃ₗ[B_q] Ω[B_q⁄R'] :=
    e1.trans (e2.trans (e3.trans (e4.trans e5)))
  have hsub_Bq : Subsingleton Ω[B_q⁄R'] :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  have hsub_ten : Subsingleton (B_q ⊗[A_p] Ω[A_p⁄R]) := eTot.toEquiv.subsingleton
  have hsub_Ap : Subsingleton Ω[A_p⁄R] := subsingleton_of_faithfullyFlat_tensor hsub_ten
  have hfu_Ap : Algebra.FormallyUnramified R A_p := ⟨hsub_Ap⟩
  rw [formallyUnramified_stalkMap_iff (f := f) (x := x) U hU V hV hleV hxV]
  exact hfu_Ap

/-! ### Helper 3: Main theorem -/

private noncomputable def schemeStackMap' {W U : Scheme.{u}} (ι : W ⟶ U) :
    (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
  CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map ι)

private lemma sourceProjection_eq_comp {U T : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {p : (schemeStack U).toSchPseudofunctor.StrongTrans G}
    {q : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    {R : SpaceRep p q} {π : EtalePresentation R.space} {t : π.U ⟶ U}
    (ht : yoneda.map t = π.a ≫ R.toSource) (b : Scheme.{u}ᵒᵖ) (m : b.unop ⟶ π.U) :
    pt (yoneda.obj U) ((R.equiv b).obj (mkPresheafObj (π.a.app b m))).fst = m ≫ t :=
  (R.toSource_app b (π.a.app b m)).symm.trans
    (congrArg (fun φ : yoneda.obj π.U ⟶ yoneda.obj U => φ.app b m) ht.symm)

private lemma etale_locus_descent_step4 {X : StackInGroupoids.{u}}
    (hX : IsAlgebraicStack X) (A : SmoothAtlas X.toSchPseudofunctor)
    (R : SpaceRep A.map A.map) (π : EtalePresentation R.space)
    (s t : π.U ⟶ A.U)
    (hs : yoneda.map s = π.a ≫ R.toBase)
    (ht : yoneda.map t = π.a ≫ R.toSource)
    (Z' : Scheme.{u}) (i' : Z' ⟶ A.U)
    (hs'_et : Etale (pullback.fst t i' ≫ s)) :
    IsRepresentableWith (HoldsViaSome @Etale)
      (schemeStackMap' i' ≫ A.map) := by
  classical
  let W' : Scheme.{u} := pullback t i'
  let p_π : W' ⟶ π.U := pullback.fst t i'
  let p_Z' : W' ⟶ Z' := pullback.snd t i'
  let s' : W' ⟶ A.U := p_π ≫ s
  have hR_fst := sourceProjection_eq_comp ht
  have hR_snd : ∀ (c : Scheme.{u}ᵒᵖ) (k : c.unop ⟶ π.U),
      pt (yoneda.obj A.U) ((R.equiv c).obj (mkPresheafObj (π.a.app c k))).snd = k ≫ s := by
    intro c k
    exact congrArg (fun φ : yoneda.obj π.U ⟶ yoneda.obj A.U => φ.app c k) hs.symm
  have hR_obj_eq : ∀ {c : Scheme.{u}ᵒᵖ} {x y : R.space.obj c},
      ((R.equiv c).obj (mkPresheafObj x) ≅ (R.equiv c).obj (mkPresheafObj y)) → x = y := by
    intro c x y e
    have := R.isEquivalence c
    exact hom_eq R.space ((R.equiv c).preimage e.hom)
  let q' : (schemeStack Z').toSchPseudofunctor ⟶ X.toSchPseudofunctor := schemeStackMap' i' ≫ A.map
  refine ⟨(hX.diagonal Z' q').1, (hX.diagonal Z' q').2.1, fun T f => ?_⟩
  obtain ⟨R_T, _⟩ := (hX.diagonal Z' q').2.2 T f
  obtain ⟨U_T, a_T, ha_T⟩ := R_T.isAlgebraicSpace.exists_etaleAtlas
  let π_T : EtalePresentation R_T.space := ⟨U_T, a_T, ha_T⟩
  let p_T : π_T.U ⟶ T := yoneda.preimage (π_T.a ≫ R_T.toBase)
  have hp_T_eq : yoneda.map p_T = π_T.a ≫ R_T.toBase := yoneda.map_preimage _
  refine ⟨R_T, ⟨π_T, ?_⟩⟩
  change Etale p_T
  -- Pull back `A.map` along `f` to get a smooth surjective cover `u_T : π_A.U ⟶ T`.
  obtain ⟨R_A, hR_A_sm⟩ := A.isSmooth.2.2 T f
  obtain ⟨π_A, hπ_A_sm⟩ := hR_A_sm
  let u_T : π_A.U ⟶ T := yoneda.preimage (π_A.a ≫ R_A.toBase)
  have hu_T_eq : yoneda.map u_T = π_A.a ≫ R_A.toBase := yoneda.map_preimage _
  have hu_T_sm : Smooth u_T := hπ_A_sm
  have hu_T_su : Surjective u_T := by
    obtain ⟨R_A_su, hR_A_su⟩ := A.isSurjective.2.2 T f
    obtain ⟨e_su, he_su⟩ := space_representation_iso_over_base R_A R_A_su
    obtain ⟨π_su, hπ_su⟩ := hR_A_su
    let π_su' : EtalePresentation R_A.space :=
      ⟨π_su.U, π_su.a ≫ e_su.inv, π_su.isEtaleAtlas.comp_iso e_su.symm⟩
    have hsome : HoldsViaSome @Surjective R_A.toBase := by
      refine ⟨π_su', ?_⟩
      have hcomp : π_su'.a ≫ R_A.toBase = π_su.a ≫ R_A_su.toBase := by
        dsimp only [π_su']; rw [Category.assoc, ← he_su, Iso.inv_hom_id_assoc]
      rw [hcomp]; exact hπ_su
    exact (holdsViaSome_iff_holdsViaEvery (P := @Surjective) (Or.inr (Or.inl rfl))
      R_A.isAlgebraicSpace R_A.toBase).mp hsome π_A
  -- By fppf descent of `@Etale`, it suffices to show `Etale (pullback.snd p_T u_T)`.
  have : IsZariskiLocalAtTarget @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtTarget _
  have : MorphismProperty.DescendsAlong @Etale.{u}
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    (fun (P : MorphismProperty Scheme.{u}) [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
      [IsZariskiLocalAtTarget P] ↦ (inferInstance :
        P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)))
      @Etale
  refine MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @Etale) (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (f := p_T) (g := u_T) ⟨⟨hu_T_su, inferInstance⟩, inferInstance⟩ ?_
  -- Build `K` comparing `P₁ := pullback p_T u_T` and `P₂ := pullback s' a_A` over `π_A.U`!
  let a_A : π_A.U ⟶ A.U := yoneda.preimage (π_A.a ≫ R_A.toSource)
  have ha_A_eq : yoneda.map a_A = π_A.a ≫ R_A.toSource := yoneda.map_preimage _
  let z_T : π_T.U ⟶ Z' := yoneda.preimage (π_T.a ≫ R_T.toSource)
  have hz_T_eq : yoneda.map z_T = π_T.a ≫ R_T.toSource := yoneda.map_preimage _
  have hRT_fst := sourceProjection_eq_comp hz_T_eq
  have hRT_snd : ∀ (c : Scheme.{u}ᵒᵖ) (k : c.unop ⟶ π_T.U),
      pt (yoneda.obj T) ((R_T.equiv c).obj (mkPresheafObj (π_T.a.app c k))).snd = k ≫ p_T := fun c k =>
    (congrArg (fun φ : yoneda.obj π_T.U ⟶ yoneda.obj T => φ.app c k) hp_T_eq).symm
  have hRA_fst := sourceProjection_eq_comp ha_A_eq
  have hRA_snd : ∀ (c : Scheme.{u}ᵒᵖ) (k : c.unop ⟶ π_A.U),
      pt (yoneda.obj T) ((R_A.equiv c).obj (mkPresheafObj (π_A.a.app c k))).snd = k ≫ u_T := fun c k =>
    (congrArg (fun φ : yoneda.obj π_A.U ⟶ yoneda.obj T => φ.app c k) hu_T_eq).symm
  -- Helper: given `S`, `y_T : S ⟶ π_T.U`, `y_A : S ⟶ π_A.U` with `y_T ≫ p_T = y_A ≫ u_T`,
  -- build `ρ : R.space.obj (op S)` representing `(y_T ≫ z_T ≫ i', y_A ≫ a_A, e_T ∘ e_A⁻¹)`.
  let compTA_to_R : ∀ {S : Scheme.{u}} (y_T : S ⟶ π_T.U) (y_A : S ⟶ π_A.U),
      y_T ≫ p_T = y_A ≫ u_T → R.space.obj (op S) := fun {S} y_T y_A hpu =>
    letI := R.isEquivalence (op S)
    let oT := (R_T.equiv (op S)).obj (mkPresheafObj (π_T.a.app (op S) y_T))
    let oA := (R_A.equiv (op S)).obj (mkPresheafObj (π_A.a.app (op S) y_A))
    let e_T_A : oT.snd ≅ oA.snd := discIso' ((hRT_snd (op S) y_T).trans (hpu.trans (hRA_snd (op S) y_A).symm))
    let u₁ : (schemeStack A.U).toSchPseudofunctor.obj ⟨op S⟩ :=
      ((schemeStackMap' i').app ⟨op S⟩).toFunctor.obj oT.fst
    let iso_TA : (A.map.app ⟨op S⟩).toFunctor.obj u₁ ≅ (A.map.app ⟨op S⟩).toFunctor.obj oA.fst :=
      oT.iso ≪≫ (f.app ⟨op S⟩).toFunctor.mapIso e_T_A ≪≫ oA.iso.symm
    pt R.space ((R.equiv (op S)).asEquivalence.inverse.obj ⟨u₁, oA.fst, iso_TA⟩)
  -- Helper: given `S`, `r : S ⟶ π.U`, `y_A : S ⟶ π_A.U`, `z : S ⟶ Z'` with `r ≫ t = z ≫ i'` and `r ≫ s = y_A ≫ a_A`,
  -- build `ρ : R_T.space.obj (op S)` representing `(z, y_A ≫ u_T, e_r ∘ e_A)`.
  let compRA_to_RT : ∀ {S : Scheme.{u}} (r : S ⟶ π.U) (y_A : S ⟶ π_A.U) (z : S ⟶ Z'),
      r ≫ t = z ≫ i' → r ≫ s = y_A ≫ a_A → R_T.space.obj (op S) := fun {S} r y_A z hrt hrs =>
    letI := R_T.isEquivalence (op S)
    let oR := (R.equiv (op S)).obj (mkPresheafObj (π.a.app (op S) r))
    let oA := (R_A.equiv (op S)).obj (mkPresheafObj (π_A.a.app (op S) y_A))
    let zObj : (schemeStack Z').toSchPseudofunctor.obj ⟨op S⟩ := mkPresheafObj z
    let e_z : ((schemeStackMap' i').app ⟨op S⟩).toFunctor.obj zObj ≅ oR.fst :=
      discIso' (hrt.symm.trans (hR_fst (op S) r).symm)
    let e_s : oR.snd ≅ oA.fst := discIso' ((hR_snd (op S) r).trans (hrs.trans (hRA_fst (op S) y_A).symm))
    let iso_RA : (q'.app ⟨op S⟩).toFunctor.obj zObj ≅ (f.app ⟨op S⟩).toFunctor.obj oA.snd :=
      (A.map.app ⟨op S⟩).toFunctor.mapIso e_z ≪≫ oR.iso ≪≫
        (A.map.app ⟨op S⟩).toFunctor.mapIso e_s ≪≫ oA.iso
    pt R_T.space ((R_T.equiv (op S)).asEquivalence.inverse.obj ⟨zObj, oA.snd, iso_RA⟩)
  let P₁ : Scheme.{u} := pullback p_T u_T
  let q₁ : P₁ ⟶ π_T.U := pullback.fst p_T u_T
  let v₁ : P₁ ⟶ π_A.U := pullback.snd p_T u_T
  let Θ₁ : yoneda.obj P₁ ⟶ R.space :=
    yonedaHomOfObj (compTA_to_R q₁ v₁ pullback.condition)
  let hr := π.isEtaleAtlas.relativelyRepresentable
  let K : Scheme.{u} := hr.pullback Θ₁
  let k₁ : K ⟶ P₁ := hr.snd Θ₁
  let k_π : K ⟶ π.U := yoneda.preimage (hr.fst Θ₁)
  have hk₁_et : Etale k₁ := π.isEtaleAtlas.etale_snd Θ₁
  have hk₁_su : Surjective k₁ := π.isEtaleAtlas.surjective_snd Θ₁
  have hk_w : yoneda.map k_π ≫ π.a = yoneda.map k₁ ≫ Θ₁ := by
    rw [yoneda.map_preimage]; exact hr.w Θ₁
  have hΘ₁_fst : Θ₁ ≫ R.toSource = yoneda.map (q₁ ≫ z_T ≫ i') := by
    rw [yonedaHomOfObj_comp, ← yonedaHomOfObj_yoneda]
    congr 1
    have := R.isEquivalence (op P₁)
    have h1 : R.toSource.app (op P₁) (compTA_to_R q₁ v₁ pullback.condition) =
        pt (yoneda.obj A.U) (((schemeStackMap' i').app ⟨op P₁⟩).toFunctor.obj
          ((R_T.equiv (op P₁)).obj (mkPresheafObj (π_T.a.app (op P₁) q₁))).fst) :=
      (R.toSource_app _ _).trans
        (hom_eq (yoneda.obj A.U) ((R.equiv (op P₁)).asEquivalence.counitIso.app _).hom.fst)
    rw [h1]
    exact congrArg (· ≫ i') (hRT_fst (op P₁) q₁) |>.trans (Category.assoc _ _ _)
  have hΘ₁_base : Θ₁ ≫ R.toBase = yoneda.map (v₁ ≫ a_A) := by
    rw [yonedaHomOfObj_comp, ← yonedaHomOfObj_yoneda]
    congr 1
    have := R.isEquivalence (op P₁)
    have h1 : R.toBase.app (op P₁) (compTA_to_R q₁ v₁ pullback.condition) =
        pt (yoneda.obj A.U) ((R_A.equiv (op P₁)).obj (mkPresheafObj (π_A.a.app (op P₁) v₁))).fst :=
      hom_eq (yoneda.obj A.U) ((R.equiv (op P₁)).asEquivalence.counitIso.app _).hom.snd
    exact h1.trans (hRA_fst (op P₁) v₁)
  have hk_t : k_π ≫ t = k₁ ≫ q₁ ≫ z_T ≫ i' := by
    apply yoneda.map_injective
    rw [Functor.map_comp, ht, ← Category.assoc, hk_w, Category.assoc, hΘ₁_fst, ← Functor.map_comp]
  have hk_s : k_π ≫ s = k₁ ≫ v₁ ≫ a_A := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hs, ← Category.assoc, hk_w, Category.assoc, hΘ₁_base, ← Functor.map_comp]
  let k_W' : K ⟶ W' := pullback.lift k_π (k₁ ≫ q₁ ≫ z_T) (by simpa only [Category.assoc] using hk_t)
  let P₂ : Scheme.{u} := pullback s' a_A
  let k₂ : K ⟶ P₂ := pullback.lift k_W' (k₁ ≫ v₁) (by
    dsimp only [k_W', s']; rw [pullback.lift_fst_assoc, hk_s, Category.assoc])
  have hk_comm_v : k₁ ≫ v₁ = k₂ ≫ pullback.snd s' a_A := (pullback.lift_snd _ _ _).symm
  -- Prove `Etale k₂` via `etale_of_pointwise_pullback_atlas` against `π_T.a : yoneda.obj π_T.U ⟶ R_T.space`!
  have hP₂_rt : (pullback.fst s' a_A ≫ p_π) ≫ t = (pullback.fst s' a_A ≫ p_Z') ≫ i' := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hP₂_rs : (pullback.fst s' a_A ≫ p_π) ≫ s = pullback.snd s' a_A ≫ a_A := by
    rw [Category.assoc]; exact pullback.condition
  let Θ₂ : yoneda.obj P₂ ⟶ R_T.space :=
    yonedaHomOfObj (compRA_to_RT (pullback.fst s' a_A ≫ p_π) (pullback.snd s' a_A)
      (pullback.fst s' a_A ≫ p_Z') hP₂_rt hP₂_rs)
  -- Naturality of `Θ₁` and `Θ₂` + equivalence between `π.a(r) = compTA_to_R` and `π_T.a(y_T) = compRA_to_RT`!
  have hΘ₁_eval : ∀ (S : Scheme.{u}) (m : S ⟶ P₁),
      (R.equiv (op S)).obj (mkPresheafObj (Θ₁.app (op S) m)) ≅
        (R.equiv (op S)).obj (mkPresheafObj (compTA_to_R (m ≫ q₁) (m ≫ v₁) (by
          rw [Category.assoc, Category.assoc, pullback.condition]))) := by
    intro S m
    have := R.isEquivalence (op S)
    have := R.isEquivalence (op P₁)
    let eNat := (R.naturality m.op).app (mkPresheafObj (compTA_to_R q₁ v₁ pullback.condition))
    let Q := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map m.op
    let QT := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q' f m.op
    let QA := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map f m.op
    let oT1 := (R_T.equiv (op P₁)).obj (mkPresheafObj (π_T.a.app (op P₁) q₁))
    let oA1 := (R_A.equiv (op P₁)).obj (mkPresheafObj (π_A.a.app (op P₁) v₁))
    let oTS := (R_T.equiv (op S)).obj (mkPresheafObj (π_T.a.app (op S) (m ≫ q₁)))
    let oAS := (R_A.equiv (op S)).obj (mkPresheafObj (π_A.a.app (op S) (m ≫ v₁)))
    have hcondS : (m ≫ q₁) ≫ p_T = (m ≫ v₁) ≫ u_T := by
      rw [Category.assoc, Category.assoc, pullback.condition]
    let eTA1 : oT1.snd ≅ oA1.snd :=
      discIso' ((hRT_snd (op P₁) q₁).trans (pullback.condition.trans (hRA_snd (op P₁) v₁).symm))
    let eTAS : oTS.snd ≅ oAS.snd :=
      discIso' ((hRT_snd (op S) (m ≫ q₁)).trans (hcondS.trans (hRA_snd (op S) (m ≫ v₁)).symm))
    let obj1 : CategoricalPullback (A.map.app ⟨op P₁⟩).toFunctor (A.map.app ⟨op P₁⟩).toFunctor :=
      ⟨((schemeStackMap' i').app ⟨op P₁⟩).toFunctor.obj oT1.fst, oA1.fst,
        oT1.iso ≪≫ (f.app ⟨op P₁⟩).toFunctor.mapIso eTA1 ≪≫ oA1.iso.symm⟩
    let objS : CategoricalPullback (A.map.app ⟨op S⟩).toFunctor (A.map.app ⟨op S⟩).toFunctor :=
      ⟨((schemeStackMap' i').app ⟨op S⟩).toFunctor.obj oTS.fst, oAS.fst,
        oTS.iso ≪≫ (f.app ⟨op S⟩).toFunctor.mapIso eTAS ≪≫ oAS.iso.symm⟩
    let eCounit1 := (R.equiv (op P₁)).asEquivalence.counitIso.app obj1
    let eCounitS := (R.equiv (op S)).asEquivalence.counitIso.app objS
    have heT : oTS ≅ QT.obj oT1 := by
      have hnat : π_T.a.app (op S) (m ≫ q₁) = R_T.space.map m.op (π_T.a.app (op P₁) q₁) :=
        NatTrans.naturality_apply π_T.a m.op q₁
      exact (eqToIso (by dsimp only [oTS]; rw [hnat]; rfl)) ≪≫ (R_T.naturality m.op).app _
    have heA : oAS ≅ QA.obj oA1 := by
      have hnat : π_A.a.app (op S) (m ≫ v₁) = R_A.space.map m.op (π_A.a.app (op P₁) v₁) :=
        NatTrans.naturality_apply π_A.a m.op v₁
      exact (eqToIso (by dsimp only [oAS]; rw [hnat]; rfl)) ≪≫ (R_A.naturality m.op).app _
    let eMid : Q.obj obj1 ≅ objS := by
      refine CategoricalPullback.mkIso
        (discIsoOfHom (((schemeStackMap' i').app ⟨op S⟩).toFunctor.map heT.inv.fst))
        (discIsoOfHom heA.inv.fst) ?_
      have hwT := heT.inv.w
      have hwA := heA.inv.w
      let mTA1 : (QT.obj oT1).snd ⟶ (QA.obj oA1).snd :=
        ((schemeStack T).toSchPseudofunctor.map m.op.toLoc).toFunctor.map eTA1.hom
      have hTA_map : (f.app ⟨op S⟩).toFunctor.map heT.inv.snd ≫ (f.app ⟨op S⟩).toFunctor.map eTAS.hom =
          (f.app ⟨op S⟩).toFunctor.map mTA1 ≫ (f.app ⟨op S⟩).toFunctor.map heA.inv.snd := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        exact schemeStack_hom_subsingleton' _ _
      have hA_inv : (f.app ⟨op S⟩).toFunctor.map heA.inv.snd ≫ oAS.iso.inv =
          (QA.obj oA1).iso.inv ≫ (A.map.app ⟨op S⟩).toFunctor.map heA.inv.fst := by
        rw [← cancel_epi (QA.obj oA1).iso.hom, Iso.hom_inv_id_assoc,
          ← Category.assoc _ _ oAS.iso.inv, ← hwA, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      have hnat_f_inv := (f.naturality m.op.toLoc).inv.toNatTrans.naturality eTA1.hom
      have hhom_inv_f : (f.naturality m.op.toLoc).inv.toNatTrans.app oA1.snd ≫
          (f.naturality m.op.toLoc).hom.toNatTrans.app oA1.snd = 𝟙 _ :=
        congrArg (fun η => η.toNatTrans.app oA1.snd) (f.naturality m.op.toLoc).inv_hom_id
      dsimp only [obj1, objS, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      change (q'.app ⟨op S⟩).toFunctor.map heT.inv.fst ≫
          (oTS.iso.hom ≫ (f.app ⟨op S⟩).toFunctor.map eTAS.hom ≫ oAS.iso.inv) =
        (Q.obj obj1).iso.hom ≫ (A.map.app ⟨op S⟩).toFunctor.map heA.inv.fst
      rw [← Category.assoc ((q'.app ⟨op S⟩).toFunctor.map heT.inv.fst) oTS.iso.hom, hwT, Category.assoc]
      rw [← Category.assoc ((f.app ⟨op S⟩).toFunctor.map heT.inv.snd), hTA_map,
        Category.assoc, hA_inv]
      rw [← Category.assoc _ _ ((A.map.app ⟨op S⟩).toFunctor.map heA.inv.fst),
        ← Category.assoc _ _ ((A.map.app ⟨op S⟩).toFunctor.map heA.inv.fst)]
      congr 1
      dsimp only [mTA1, Q, QT, QA, obj1, TauCeti.Stack.twoFiberProduct.map]
      simp only [TauCeti.Stack.twoFiberProduct.mapIso, Cat.Hom.toNatIso, Iso.app_hom,
        Iso.app_inv, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
        Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]
      have hmap_rhs : (X.toSchPseudofunctor.map m.op.toLoc).toFunctor.map
            (oT1.iso ≪≫ (f.app ⟨op P₁⟩).toFunctor.mapIso eTA1 ≪≫ oA1.iso.symm).hom ≫
            (A.map.naturality m.op.toLoc).inv.toNatTrans.app oA1.fst =
          (X.toSchPseudofunctor.map m.op.toLoc).toFunctor.map oT1.iso.hom ≫
            (X.toSchPseudofunctor.map m.op.toLoc).toFunctor.map ((f.app ⟨op P₁⟩).toFunctor.map eTA1.hom) ≫
            (X.toSchPseudofunctor.map m.op.toLoc).toFunctor.map oA1.iso.inv ≫
            (A.map.naturality m.op.toLoc).inv.toNatTrans.app oA1.fst := by
        let oT1_iso : (A.map.app ⟨op P₁⟩).toFunctor.obj (((schemeStackMap' i').app ⟨op P₁⟩).toFunctor.obj oT1.fst) ≅
            (f.app ⟨op P₁⟩).toFunctor.obj oT1.snd := oT1.iso
        change (X.toSchPseudofunctor.map m.op.toLoc).toFunctor.map
            (oT1_iso ≪≫ (f.app ⟨op P₁⟩).toFunctor.mapIso eTA1 ≪≫ oA1.iso.symm).hom ≫ _ = _
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
        rfl
      have hq'_nat : (q'.naturality m.op.toLoc).hom.toNatTrans.app oT1.fst =
          (A.map.naturality m.op.toLoc).hom.toNatTrans.app
            (((schemeStackMap' i').app ⟨op P₁⟩).toFunctor.obj oT1.fst) := by
        dsimp only [q']
        rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app (schemeStackMap' i') A.map m.op.toLoc oT1.fst]
        have hid : ((schemeStackMap' i').naturality m.op.toLoc).hom.toNatTrans.app oT1.fst = 𝟙 _ :=
          schemeStack_hom_subsingleton' _ _
        rw [hid]
        exact (congrArg (· ≫ _) ((A.map.app ⟨op S⟩).toFunctor.map_id _)).trans (Category.id_comp _)
      rw [hq'_nat]
      refine Eq.trans ?_ (congrArg (fun k =>
        (A.map.naturality m.op.toLoc).hom.toNatTrans.app
          (((schemeStackMap' i').app ⟨op P₁⟩).toFunctor.obj oT1.fst) ≫ k) hmap_rhs.symm)
      congr 1; congr 1
      change (X.toSchPseudofunctor.map m.op.toLoc).toFunctor.map ((f.app ⟨op P₁⟩).toFunctor.map eTA1.hom) ≫
          (f.naturality m.op.toLoc).inv.toNatTrans.app oA1.snd =
        (f.naturality m.op.toLoc).inv.toNatTrans.app oT1.snd ≫
          (f.app ⟨op S⟩).toFunctor.map (((schemeStack T).toSchPseudofunctor.map m.op.toLoc).toFunctor.map eTA1.hom)
        at hnat_f_inv
      rw [← Category.assoc ((f.naturality m.op.toLoc).inv.toNatTrans.app oT1.snd),
        ← hnat_f_inv, Category.assoc,
        ← Category.assoc ((f.naturality m.op.toLoc).inv.toNatTrans.app oA1.snd),
        hhom_inv_f, Category.id_comp]
    exact eNat ≪≫ Q.mapIso eCounit1 ≪≫ eMid ≪≫ eCounitS.symm
  have hΘ₂_eval : ∀ (S : Scheme.{u}) (m : S ⟶ P₂),
      (R_T.equiv (op S)).obj (mkPresheafObj (Θ₂.app (op S) m)) ≅
        (R_T.equiv (op S)).obj (mkPresheafObj (compRA_to_RT
          (m ≫ pullback.fst s' a_A ≫ p_π) (m ≫ pullback.snd s' a_A)
          (m ≫ pullback.fst s' a_A ≫ p_Z')
          (by simp only [Category.assoc]; exact congrArg (m ≫ ·) (by simpa only [Category.assoc] using hP₂_rt))
          (by simp only [Category.assoc]; exact congrArg (m ≫ ·) (by simpa only [Category.assoc] using hP₂_rs)))) := by
    intro S m
    have := R_T.isEquivalence (op S)
    have := R_T.isEquivalence (op P₂)
    let r2 := pullback.fst s' a_A ≫ p_π
    let yA2 := pullback.snd s' a_A
    let z2 := pullback.fst s' a_A ≫ p_Z'
    let eNat := (R_T.naturality m.op).app (mkPresheafObj (compRA_to_RT r2 yA2 z2 hP₂_rt hP₂_rs))
    let QT := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q' f m.op
    let QR := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map m.op
    let QA := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map f m.op
    let oR2 := (R.equiv (op P₂)).obj (mkPresheafObj (π.a.app (op P₂) r2))
    let oA2 := (R_A.equiv (op P₂)).obj (mkPresheafObj (π_A.a.app (op P₂) yA2))
    let oRS := (R.equiv (op S)).obj (mkPresheafObj (π.a.app (op S) (m ≫ r2)))
    let oAS := (R_A.equiv (op S)).obj (mkPresheafObj (π_A.a.app (op S) (m ≫ yA2)))
    have heR : oRS ≅ QR.obj oR2 := by
      have hnat : π.a.app (op S) (m ≫ r2) = R.space.map m.op (π.a.app (op P₂) r2) :=
        NatTrans.naturality_apply π.a m.op r2
      exact (eqToIso (by dsimp only [oRS]; rw [hnat]; rfl)) ≪≫ (R.naturality m.op).app _
    have heA : oAS ≅ QA.obj oA2 := by
      have hnat : π_A.a.app (op S) (m ≫ yA2) = R_A.space.map m.op (π_A.a.app (op P₂) yA2) :=
        NatTrans.naturality_apply π_A.a m.op yA2
      exact (eqToIso (by dsimp only [oAS]; rw [hnat]; rfl)) ≪≫ (R_A.naturality m.op).app _
    let zObj2 : (schemeStack Z').toSchPseudofunctor.obj ⟨op P₂⟩ := mkPresheafObj z2
    let zObjS : (schemeStack Z').toSchPseudofunctor.obj ⟨op S⟩ := mkPresheafObj (m ≫ z2)
    have hm_rt : (m ≫ r2) ≫ t = (m ≫ z2) ≫ i' := by
      rw [Category.assoc m r2 t, Category.assoc m z2 i', hP₂_rt]
    have hm_rs : (m ≫ r2) ≫ s = (m ≫ yA2) ≫ a_A := by
      rw [Category.assoc m r2 s, Category.assoc m yA2 a_A, hP₂_rs]
    let e_z2 : ((schemeStackMap' i').app ⟨op P₂⟩).toFunctor.obj zObj2 ≅ oR2.fst :=
      discIso' (hP₂_rt.symm.trans (hR_fst (op P₂) r2).symm)
    let e_s2 : oR2.snd ≅ oA2.fst :=
      discIso' ((hR_snd (op P₂) r2).trans (hP₂_rs.trans (hRA_fst (op P₂) yA2).symm))
    let e_zS : ((schemeStackMap' i').app ⟨op S⟩).toFunctor.obj zObjS ≅ oRS.fst :=
      discIso' (hm_rt.symm.trans (hR_fst (op S) (m ≫ r2)).symm)
    let e_sS : oRS.snd ≅ oAS.fst :=
      discIso' ((hR_snd (op S) (m ≫ r2)).trans (hm_rs.trans (hRA_fst (op S) (m ≫ yA2)).symm))
    let obj2 : CategoricalPullback (q'.app ⟨op P₂⟩).toFunctor (f.app ⟨op P₂⟩).toFunctor :=
      ⟨zObj2, oA2.snd,
        (A.map.app ⟨op P₂⟩).toFunctor.mapIso e_z2 ≪≫ oR2.iso ≪≫
          (A.map.app ⟨op P₂⟩).toFunctor.mapIso e_s2 ≪≫ oA2.iso⟩
    let objS : CategoricalPullback (q'.app ⟨op S⟩).toFunctor (f.app ⟨op S⟩).toFunctor :=
      ⟨zObjS, oAS.snd,
        (A.map.app ⟨op S⟩).toFunctor.mapIso e_zS ≪≫ oRS.iso ≪≫
          (A.map.app ⟨op S⟩).toFunctor.mapIso e_sS ≪≫ oAS.iso⟩
    let eCounit2 := (R_T.equiv (op P₂)).asEquivalence.counitIso.app obj2
    let eCounitS := (R_T.equiv (op S)).asEquivalence.counitIso.app objS
    let e_zObj : ((schemeStack Z').toSchPseudofunctor.map m.op.toLoc).toFunctor.obj zObj2 ≅ zObjS :=
      discIso' rfl
    let eMid : QT.obj obj2 ≅ objS := by
      refine CategoricalPullback.mkIso e_zObj (discIsoOfHom heA.inv.snd) ?_
      have hwR := heR.inv.w
      have hwA := heA.inv.w
      let mz2 : ((schemeStackMap' i').app ⟨op S⟩).toFunctor.obj
          (((schemeStack Z').toSchPseudofunctor.map m.op.toLoc).toFunctor.obj zObj2) ⟶ (QR.obj oR2).fst :=
        ((schemeStack A.U).toSchPseudofunctor.map m.op.toLoc).toFunctor.map e_z2.hom
      let ms2 : (QR.obj oR2).snd ⟶ (QA.obj oA2).fst :=
        ((schemeStack A.U).toSchPseudofunctor.map m.op.toLoc).toFunctor.map e_s2.hom
      have hz_map : (A.map.app ⟨op S⟩).toFunctor.map (((schemeStackMap' i').app ⟨op S⟩).toFunctor.map e_zObj.hom) ≫
            (A.map.app ⟨op S⟩).toFunctor.map e_zS.hom =
          (A.map.app ⟨op S⟩).toFunctor.map mz2 ≫ (A.map.app ⟨op S⟩).toFunctor.map heR.inv.fst := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        exact schemeStack_hom_subsingleton' _ _
      have hs_map : (A.map.app ⟨op S⟩).toFunctor.map heR.inv.snd ≫ (A.map.app ⟨op S⟩).toFunctor.map e_sS.hom =
          (A.map.app ⟨op S⟩).toFunctor.map ms2 ≫ (A.map.app ⟨op S⟩).toFunctor.map heA.inv.fst := by
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        exact schemeStack_hom_subsingleton' _ _
      have hq'_nat : (q'.naturality m.op.toLoc).hom.toNatTrans.app zObj2 =
          (A.map.naturality m.op.toLoc).hom.toNatTrans.app
            (((schemeStackMap' i').app ⟨op P₂⟩).toFunctor.obj zObj2) := by
        dsimp only [q']
        rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app (schemeStackMap' i') A.map m.op.toLoc zObj2]
        have hid : ((schemeStackMap' i').naturality m.op.toLoc).hom.toNatTrans.app zObj2 = 𝟙 _ :=
          schemeStack_hom_subsingleton' _ _
        rw [hid]
        exact (congrArg (· ≫ _) ((A.map.app ⟨op S⟩).toFunctor.map_id _)).trans (Category.id_comp _)
      have hnat_z := (A.map.naturality m.op.toLoc).hom.toNatTrans.naturality e_z2.hom
      have hnat_s := (A.map.naturality m.op.toLoc).inv.toNatTrans.naturality e_s2.hom
      have hhom_inv_A : (A.map.naturality m.op.toLoc).inv.toNatTrans.app oA2.fst ≫
          (A.map.naturality m.op.toLoc).hom.toNatTrans.app oA2.fst = 𝟙 _ :=
        congrArg (fun η => η.toNatTrans.app oA2.fst) (A.map.naturality m.op.toLoc).inv_hom_id
      dsimp only [obj2, objS, Iso.trans_hom, Functor.mapIso_hom]
      change (A.map.app ⟨op S⟩).toFunctor.map (((schemeStackMap' i').app ⟨op S⟩).toFunctor.map e_zObj.hom) ≫
          ((A.map.app ⟨op S⟩).toFunctor.map e_zS.hom ≫ oRS.iso.hom ≫
            (A.map.app ⟨op S⟩).toFunctor.map e_sS.hom ≫ oAS.iso.hom) =
        (QT.obj obj2).iso.hom ≫ (f.app ⟨op S⟩).toFunctor.map heA.inv.snd
      rw [← Category.assoc _ ((A.map.app ⟨op S⟩).toFunctor.map e_zS.hom), hz_map, Category.assoc]
      rw [← Category.assoc ((A.map.app ⟨op S⟩).toFunctor.map heR.inv.fst) oRS.iso.hom, hwR, Category.assoc]
      rw [← Category.assoc ((A.map.app ⟨op S⟩).toFunctor.map heR.inv.snd), hs_map,
        Category.assoc, hwA]
      rw [← Category.assoc _ _ ((f.app ⟨op S⟩).toFunctor.map heA.inv.snd),
        ← Category.assoc _ _ ((f.app ⟨op S⟩).toFunctor.map heA.inv.snd),
        ← Category.assoc _ _ ((f.app ⟨op S⟩).toFunctor.map heA.inv.snd)]
      congr 1
      change (A.map.app ⟨op S⟩).toFunctor.map (((schemeStack A.U).toSchPseudofunctor.map m.op.toLoc).toFunctor.map e_z2.hom) ≫
          (QR.obj oR2).iso.hom ≫
          (A.map.app ⟨op S⟩).toFunctor.map (((schemeStack A.U).toSchPseudofunctor.map m.op.toLoc).toFunctor.map e_s2.hom) ≫
          (QA.obj oA2).iso.hom = (QT.obj obj2).iso.hom
      dsimp only [QT, QR, QA, obj2, TauCeti.Stack.twoFiberProduct.map]
      simp only [TauCeti.Stack.twoFiberProduct.mapIso, Cat.Hom.toNatIso, Iso.app_hom,
        Iso.app_inv, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
      have hmap_rhs : (X.toSchPseudofunctor.map m.op.toLoc).toFunctor.map
            ((A.map.app ⟨op P₂⟩).toFunctor.mapIso e_z2 ≪≫
              oR2.iso ≪≫ (A.map.app ⟨op P₂⟩).toFunctor.mapIso e_s2 ≪≫ oA2.iso).hom =
          (X.toSchPseudofunctor.map m.op.toLoc).toFunctor.map ((A.map.app ⟨op P₂⟩).toFunctor.map e_z2.hom) ≫
            (X.toSchPseudofunctor.map m.op.toLoc).toFunctor.map oR2.iso.hom ≫
            (X.toSchPseudofunctor.map m.op.toLoc).toFunctor.map ((A.map.app ⟨op P₂⟩).toFunctor.map e_s2.hom) ≫
            (X.toSchPseudofunctor.map m.op.toLoc).toFunctor.map oA2.iso.hom := by
        simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp]
      rw [hq'_nat]
      refine Eq.trans ?_ (congrArg (fun k =>
        (A.map.naturality m.op.toLoc).hom.toNatTrans.app
          (((schemeStackMap' i').app ⟨op P₂⟩).toFunctor.obj zObj2) ≫
          k ≫ (f.naturality m.op.toLoc).inv.toNatTrans.app oA2.snd) hmap_rhs.symm)
      simp only [Category.assoc]
      change (A.map.app ⟨op S⟩).toFunctor.map
            (((schemeStack A.U).toSchPseudofunctor.map m.op.toLoc).toFunctor.map e_z2.hom) ≫
          (A.map.naturality m.op.toLoc).hom.toNatTrans.app oR2.fst =
        (A.map.naturality m.op.toLoc).hom.toNatTrans.app
            (((schemeStackMap' i').app ⟨op P₂⟩).toFunctor.obj zObj2) ≫
          (X.toSchPseudofunctor.map m.op.toLoc).toFunctor.map ((A.map.app ⟨op P₂⟩).toFunctor.map e_z2.hom)
        at hnat_z
      change (X.toSchPseudofunctor.map m.op.toLoc).toFunctor.map ((A.map.app ⟨op P₂⟩).toFunctor.map e_s2.hom) ≫
          (A.map.naturality m.op.toLoc).inv.toNatTrans.app oA2.fst =
        (A.map.naturality m.op.toLoc).inv.toNatTrans.app oR2.snd ≫
          (A.map.app ⟨op S⟩).toFunctor.map
            (((schemeStack A.U).toSchPseudofunctor.map m.op.toLoc).toFunctor.map e_s2.hom)
        at hnat_s
      rw [← Category.assoc _ ((A.map.naturality m.op.toLoc).hom.toNatTrans.app oR2.fst), hnat_z,
        Category.assoc]
      congr 1; congr 1; congr 1
      rw [← Category.assoc ((A.map.naturality m.op.toLoc).inv.toNatTrans.app oR2.snd), ← hnat_s,
        Category.assoc,
        ← Category.assoc ((A.map.naturality m.op.toLoc).inv.toNatTrans.app oA2.fst),
        hhom_inv_A, Category.id_comp]
    exact eNat ≪≫ QT.mapIso eCounit2 ≪≫ eMid ≪≫ eCounitS.symm
  have hiff_T : ∀ {S : Scheme.{u}} (y_T : S ⟶ π_T.U) (y_A : S ⟶ π_A.U) (r : S ⟶ π.U)
      (hpu : y_T ≫ p_T = y_A ≫ u_T) (hrt : r ≫ t = y_T ≫ z_T ≫ i') (hrs : r ≫ s = y_A ≫ a_A),
      (π.a.app (op S) r = compTA_to_R y_T y_A hpu) ↔
      (π_T.a.app (op S) y_T = compRA_to_RT r y_A (y_T ≫ z_T) (by simpa only [Category.assoc] using hrt) hrs) := by
    intro S y_T y_A r hpu hrt hrs
    have := R.isEquivalence (op S)
    have := R_T.isEquivalence (op S)
    let oT := (R_T.equiv (op S)).obj (mkPresheafObj (π_T.a.app (op S) y_T))
    let oA := (R_A.equiv (op S)).obj (mkPresheafObj (π_A.a.app (op S) y_A))
    let oR := (R.equiv (op S)).obj (mkPresheafObj (π.a.app (op S) r))
    let zObj : (schemeStack Z').toSchPseudofunctor.obj ⟨op S⟩ := mkPresheafObj (y_T ≫ z_T)
    let e_zT : oT.fst ≅ zObj := discIso' (hRT_fst (op S) y_T)
    let e_T_A : oT.snd ≅ oA.snd := discIso' ((hRT_snd (op S) y_T).trans (hpu.trans (hRA_snd (op S) y_A).symm))
    let e_zR : ((schemeStackMap' i').app ⟨op S⟩).toFunctor.obj zObj ≅ oR.fst :=
      discIso' ((by simpa only [Category.assoc] using hrt : r ≫ t = (y_T ≫ z_T) ≫ i').symm.trans
        (hR_fst (op S) r).symm)
    let e_sR : oR.snd ≅ oA.fst := discIso' ((hR_snd (op S) r).trans (hrs.trans (hRA_fst (op S) y_A).symm))
    have hRT_obj_eq : ∀ {c : Scheme.{u}ᵒᵖ} {x y : R_T.space.obj c},
        ((R_T.equiv c).obj (mkPresheafObj x) ≅ (R_T.equiv c).obj (mkPresheafObj y)) → x = y := by
      intro c x y e
      have := R_T.isEquivalence c
      exact hom_eq R_T.space ((R_T.equiv c).preimage e.hom)
    let oT_iso : (A.map.app ⟨op S⟩).toFunctor.obj (((schemeStackMap' i').app ⟨op S⟩).toFunctor.obj oT.fst) ≅
        (f.app ⟨op S⟩).toFunctor.obj oT.snd := oT.iso
    let tgtR_T : CategoricalPullback (q'.app ⟨op S⟩).toFunctor (f.app ⟨op S⟩).toFunctor :=
      ⟨zObj, oA.snd,
        (A.map.app ⟨op S⟩).toFunctor.mapIso e_zR ≪≫ oR.iso ≪≫
          (A.map.app ⟨op S⟩).toFunctor.mapIso e_sR ≪≫ oA.iso⟩
    let tgtR_R : CategoricalPullback (A.map.app ⟨op S⟩).toFunctor (A.map.app ⟨op S⟩).toFunctor :=
      ⟨((schemeStackMap' i').app ⟨op S⟩).toFunctor.obj oT.fst, oA.fst,
        oT_iso ≪≫ (f.app ⟨op S⟩).toFunctor.mapIso e_T_A ≪≫ oA.iso.symm⟩
    constructor
    · intro hL
      apply hRT_obj_eq
      have heq_oR : oR ≅ tgtR_R :=
        (eqToIso (by dsimp only [oR]; rw [hL]; rfl)) ≪≫ (R.equiv (op S)).asEquivalence.counitIso.app tgtR_R
      refine (CategoricalPullback.mkIso (x := oT) (y := tgtR_T) e_zT e_T_A ?_) ≪≫
        ((R_T.equiv (op S)).asEquivalence.counitIso.app tgtR_T).symm
      have hw := heq_oR.inv.w
      have hfst_eq : ((schemeStackMap' i').app ⟨op S⟩).toFunctor.map e_zT.hom ≫ e_zR.hom = heq_oR.inv.fst :=
        schemeStack_hom_subsingleton' _ _
      have hsnd_eq : heq_oR.inv.snd = e_sR.inv := schemeStack_hom_subsingleton' _ _
      have hw' : (A.map.app ⟨op S⟩).toFunctor.map heq_oR.inv.fst ≫ oR.iso.hom =
          oT_iso.hom ≫ (f.app ⟨op S⟩).toFunctor.map e_T_A.hom ≫ oA.iso.inv ≫
            (A.map.app ⟨op S⟩).toFunctor.map e_sR.inv := by
        simpa only [tgtR_R, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, hsnd_eq,
          Category.assoc] using hw
      change (A.map.app ⟨op S⟩).toFunctor.map (((schemeStackMap' i').app ⟨op S⟩).toFunctor.map e_zT.hom) ≫
          ((A.map.app ⟨op S⟩).toFunctor.map e_zR.hom ≫ oR.iso.hom ≫
            (A.map.app ⟨op S⟩).toFunctor.map e_sR.hom ≫ oA.iso.hom) =
        oT_iso.hom ≫ (f.app ⟨op S⟩).toFunctor.map e_T_A.hom
      rw [← Category.assoc _ ((A.map.app ⟨op S⟩).toFunctor.map e_zR.hom), ← Functor.map_comp, hfst_eq]
      calc (A.map.app ⟨op S⟩).toFunctor.map heq_oR.inv.fst ≫ oR.iso.hom ≫
            (A.map.app ⟨op S⟩).toFunctor.map e_sR.hom ≫ oA.iso.hom
          = (oT_iso.hom ≫ (f.app ⟨op S⟩).toFunctor.map e_T_A.hom ≫ oA.iso.inv ≫
              (A.map.app ⟨op S⟩).toFunctor.map e_sR.inv) ≫
            (A.map.app ⟨op S⟩).toFunctor.map e_sR.hom ≫ oA.iso.hom := by
              rw [← Category.assoc _ oR.iso.hom, hw']
        _ = oT_iso.hom ≫ (f.app ⟨op S⟩).toFunctor.map e_T_A.hom := by
              simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
                CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
    · intro hR
      apply hR_obj_eq
      have heq_oT : oT ≅ tgtR_T :=
        (eqToIso (by dsimp only [oT]; rw [hR]; rfl)) ≪≫ (R_T.equiv (op S)).asEquivalence.counitIso.app tgtR_T
      refine (CategoricalPullback.mkIso (x := oR) (y := tgtR_R)
        (e_zR.symm ≪≫ ((schemeStackMap' i').app ⟨op S⟩).toFunctor.mapIso e_zT.symm) e_sR ?_) ≪≫
        ((R.equiv (op S)).asEquivalence.counitIso.app tgtR_R).symm
      have hw := heq_oT.inv.w
      have hfst_eq : heq_oT.inv.fst = e_zT.inv := schemeStack_hom_subsingleton' _ _
      have hsnd_eq : heq_oT.inv.snd = e_T_A.inv := schemeStack_hom_subsingleton' _ _
      have hw_u : (A.map.app ⟨op S⟩).toFunctor.map (((schemeStackMap' i').app ⟨op S⟩).toFunctor.map e_zT.inv) ≫
            oT_iso.hom =
          (A.map.app ⟨op S⟩).toFunctor.map e_zR.hom ≫ oR.iso.hom ≫
            (A.map.app ⟨op S⟩).toFunctor.map e_sR.hom ≫ oA.iso.hom ≫
              (f.app ⟨op S⟩).toFunctor.map e_T_A.inv := by
        have h1 : (A.map.app ⟨op S⟩).toFunctor.map (((schemeStackMap' i').app ⟨op S⟩).toFunctor.map e_zT.inv) ≫
              oT_iso.hom =
            ((A.map.app ⟨op S⟩).toFunctor.mapIso e_zR ≪≫ oR.iso ≪≫
              (A.map.app ⟨op S⟩).toFunctor.mapIso e_sR ≪≫ oA.iso).hom ≫
              (f.app ⟨op S⟩).toFunctor.map e_T_A.inv := by
          rw [← hfst_eq, ← hsnd_eq]; exact hw
        simpa only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc] using h1
      have hw' : (A.map.app ⟨op S⟩).toFunctor.map (((schemeStackMap' i').app ⟨op S⟩).toFunctor.map e_zT.inv) ≫
            oT_iso.hom ≫ (f.app ⟨op S⟩).toFunctor.map e_T_A.hom =
          (A.map.app ⟨op S⟩).toFunctor.map e_zR.hom ≫ oR.iso.hom ≫
            (A.map.app ⟨op S⟩).toFunctor.map e_sR.hom ≫ oA.iso.hom := by
        rw [← cancel_mono ((f.app ⟨op S⟩).toFunctor.map e_T_A.inv)]
        simp only [Category.assoc]
        rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
        exact hw_u
      change (A.map.app ⟨op S⟩).toFunctor.map (e_zR.inv ≫ ((schemeStackMap' i').app ⟨op S⟩).toFunctor.map e_zT.inv) ≫
          (oT_iso.hom ≫ (f.app ⟨op S⟩).toFunctor.map e_T_A.hom ≫ oA.iso.inv) =
        oR.iso.hom ≫ (A.map.app ⟨op S⟩).toFunctor.map e_sR.hom
      rw [Functor.map_comp, Category.assoc]
      calc (A.map.app ⟨op S⟩).toFunctor.map e_zR.inv ≫
            (A.map.app ⟨op S⟩).toFunctor.map (((schemeStackMap' i').app ⟨op S⟩).toFunctor.map e_zT.inv) ≫
            oT_iso.hom ≫ (f.app ⟨op S⟩).toFunctor.map e_T_A.hom ≫ oA.iso.inv
          = (A.map.app ⟨op S⟩).toFunctor.map e_zR.inv ≫
            ((A.map.app ⟨op S⟩).toFunctor.map (((schemeStackMap' i').app ⟨op S⟩).toFunctor.map e_zT.inv) ≫
              oT_iso.hom ≫ (f.app ⟨op S⟩).toFunctor.map e_T_A.hom) ≫ oA.iso.inv := by
                simp only [Category.assoc]
        _ = (A.map.app ⟨op S⟩).toFunctor.map e_zR.inv ≫
            ((A.map.app ⟨op S⟩).toFunctor.map e_zR.hom ≫ oR.iso.hom ≫
              (A.map.app ⟨op S⟩).toFunctor.map e_sR.hom ≫ oA.iso.hom) ≫ oA.iso.inv := by
                rw [hw']
        _ = oR.iso.hom ≫ (A.map.app ⟨op S⟩).toFunctor.map e_sR.hom := by
                simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
                  CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  have hk₂_et : Etale k₂ := by
    refine etale_of_pointwise_pullback_atlas π_T.a π_T.isEtaleAtlas (k₁ ≫ q₁) k₂ Θ₂ ?_ ?_
    · ext c m
      change π_T.a.app c (m ≫ k₁ ≫ q₁) = Θ₂.app c (m ≫ k₂)
      have hpu : (m ≫ k₁ ≫ q₁) ≫ p_T = (m ≫ k₁ ≫ v₁) ≫ u_T := by
        rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, pullback.condition]
      have hrt : (m ≫ k_π) ≫ t = (m ≫ k₁ ≫ q₁) ≫ z_T ≫ i' := by
        rw [Category.assoc, hk_t, Category.assoc, Category.assoc]
      have hrs : (m ≫ k_π) ≫ s = (m ≫ k₁ ≫ v₁) ≫ a_A := by
        simp only [Category.assoc, hk_s]
      have hL : π.a.app c (m ≫ k_π) = compTA_to_R (m ≫ k₁ ≫ q₁) (m ≫ k₁ ≫ v₁) hpu := by
        have hw_m : π.a.app c (m ≫ k_π) = Θ₁.app c (m ≫ k₁) :=
          congrArg (fun φ : yoneda.obj K ⟶ R.space => φ.app c m) hk_w
        rw [hw_m]
        exact hR_obj_eq (hΘ₁_eval c.unop (m ≫ k₁))
      have hR := (hiff_T _ _ _ hpu hrt hrs).mp hL
      have hR2 : Θ₂.app c (m ≫ k₂) =
          compRA_to_RT (m ≫ k_π) (m ≫ k₁ ≫ v₁) ((m ≫ k₁ ≫ q₁) ≫ z_T)
            (by simpa only [Category.assoc] using hrt) hrs := by
        have := R_T.isEquivalence c
        have h1 := hom_eq R_T.space ((R_T.equiv c).preimage (hΘ₂_eval c.unop (m ≫ k₂)).hom)
        have hf1 : (m ≫ k₂) ≫ pullback.fst s' a_A ≫ p_π = m ≫ k_π := by
          dsimp only [k₂, k_W']; rw [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst]
        have hf2 : (m ≫ k₂) ≫ pullback.snd s' a_A = m ≫ k₁ ≫ v₁ := by
          dsimp only [k₂]; rw [Category.assoc, pullback.lift_snd]
        have hf3 : (m ≫ k₂) ≫ pullback.fst s' a_A ≫ p_Z' = (m ≫ k₁ ≫ q₁) ≫ z_T := by
          dsimp only [k₂, k_W']; rw [Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
            Category.assoc, Category.assoc]
        exact h1.trans (by simp only [hf1, hf2, hf3]; rfl)
      exact hR.trans hR2.symm
    · intro S y_T y₂ hy
      let w'S : S ⟶ W' := y₂ ≫ pullback.fst s' a_A
      let y_A : S ⟶ π_A.U := y₂ ≫ pullback.snd s' a_A
      let rS : S ⟶ π.U := w'S ≫ p_π
      let zS : S ⟶ Z' := w'S ≫ p_Z'
      have hrtS : rS ≫ t = zS ≫ i' := by
        dsimp only [rS, zS, w'S, p_π, p_Z']
        simp only [Category.assoc]
        rw [pullback.condition]
      have hrsS : rS ≫ s = y_A ≫ a_A := by
        dsimp only [rS, w'S, y_A]; rw [Category.assoc, Category.assoc]; exact congrArg (y₂ ≫ ·) hP₂_rs
      have hy' : π_T.a.app (op S) y_T = compRA_to_RT rS y_A zS hrtS hrsS := by
        rw [hy]
        have := R_T.isEquivalence (op S)
        have h1 : Θ₂.app (op S) y₂ = compRA_to_RT (y₂ ≫ pullback.fst s' a_A ≫ p_π)
            (y₂ ≫ pullback.snd s' a_A) (y₂ ≫ pullback.fst s' a_A ≫ p_Z')
            (by simp only [Category.assoc]; exact congrArg (y₂ ≫ ·) (by simpa only [Category.assoc] using hP₂_rt))
            (by simp only [Category.assoc]; exact congrArg (y₂ ≫ ·) (by simpa only [Category.assoc] using hP₂_rs)) :=
          hom_eq R_T.space ((R_T.equiv (op S)).preimage (hΘ₂_eval S y₂).hom)
        simpa only [rS, y_A, zS, w'S, Category.assoc] using h1
      have hpuS : y_T ≫ p_T = y_A ≫ u_T := by
        have := R_T.isEquivalence (op S)
        rw [← hRT_snd (op S) y_T, hy']
        have h1 : pt (yoneda.obj T) ((R_T.equiv (op S)).obj
            (mkPresheafObj (compRA_to_RT rS y_A zS hrtS hrsS))).snd =
            pt (yoneda.obj T) ((R_A.equiv (op S)).obj (mkPresheafObj (π_A.a.app (op S) y_A))).snd :=
          hom_eq (yoneda.obj T) ((R_T.equiv (op S)).asEquivalence.counitIso.app _).hom.snd
        exact h1.trans (hRA_snd (op S) y_A)
      have hzS_eq : y_T ≫ z_T = zS := by
        have := R_T.isEquivalence (op S)
        rw [← hRT_fst (op S) y_T, hy']
        exact hom_eq (yoneda.obj Z') ((R_T.equiv (op S)).asEquivalence.counitIso.app _).hom.fst
      let y₁ : S ⟶ P₁ := pullback.lift y_T y_A hpuS
      have hrtS' : rS ≫ t = y_T ≫ z_T ≫ i' := by rw [← Category.assoc, hzS_eq]; exact hrtS
      have hrS_eq : π.a.app (op S) rS = Θ₁.app (op S) y₁ := by
        have hL := (hiff_T y_T y_A rS hpuS hrtS' hrsS).mpr (by simpa only [hzS_eq] using hy')
        have hEv := hR_obj_eq (hΘ₁_eval S y₁)
        rw [hEv]
        simpa only [y₁, q₁, v₁, pullback.lift_fst, pullback.lift_snd] using hL
      have hcone : yoneda.map rS ≫ π.a = yoneda.map y₁ ≫ Θ₁ := by
        ext c k
        rcases c with ⟨T'⟩
        have h1 := NatTrans.naturality_apply π.a k.op rS
        have h2 := NatTrans.naturality_apply Θ₁ k.op y₁
        change π.a.app (op T') (k ≫ rS) = Θ₁.app (op T') (k ≫ y₁)
        change π.a.app (op T') (k ≫ rS) = R.space.map k.op (π.a.app (op S) rS) at h1
        change Θ₁.app (op T') (k ≫ y₁) = R.space.map k.op (Θ₁.app (op S) y₁) at h2
        rw [h1, h2, hrS_eq]
      let sqK := hr.isPullback Θ₁
      let zK : S ⟶ K := yoneda.preimage (sqK.lift (yoneda.map rS) (yoneda.map y₁) hcone)
      have hzK_π : zK ≫ k_π = rS := by
        apply yoneda.map_injective
        rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage]
        exact sqK.lift_fst _ _ hcone
      have hzK_1 : zK ≫ k₁ = y₁ := by
        apply yoneda.map_injective
        rw [Functor.map_comp, yoneda.map_preimage]
        exact sqK.lift_snd _ _ hcone
      refine ⟨zK, ⟨by rw [← Category.assoc, hzK_1, pullback.lift_fst], by
          apply pullback.hom_ext
          · rw [Category.assoc, pullback.lift_fst]
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, hzK_π]
            · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, ← Category.assoc,
                hzK_1, pullback.lift_fst, hzS_eq]
          · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hzK_1, pullback.lift_snd]⟩, ?_⟩
      intro z' ⟨hz'1, hz'2⟩
      apply yoneda.map_injective
      apply sqK.hom_ext
      · rw [← yoneda.map_preimage (hr.fst Θ₁), ← Functor.map_comp, ← Functor.map_comp]
        change yoneda.map (z' ≫ k_π) = yoneda.map (zK ≫ k_π)
        rw [hzK_π]
        congr 1
        have := congrArg (· ≫ pullback.fst s' a_A ≫ p_π) hz'2
        dsimp only [k₂, k_W', p_π, rS, w'S] at this ⊢
        simpa only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc] using this
      · rw [← Functor.map_comp, ← Functor.map_comp, hzK_1]
        congr 1
        apply pullback.hom_ext
        · simpa only [y₁, q₁, Category.assoc, pullback.lift_fst] using hz'1
        · have := congrArg (· ≫ pullback.snd s' a_A) hz'2
          simpa only [y₁, v₁, y_A, k₂, Category.assoc, pullback.lift_snd] using this
  -- Conclude `Etale v₁` from `k₁ ≫ v₁ = k₂ ≫ pullback.snd s' a_A`!
  have hk₁v₁_et : Etale (k₁ ≫ v₁) := by
    rw [hk_comm_v]
    have : Etale (pullback.snd s' a_A) := inferInstance
    infer_instance
  exact etale_of_etale_surjective_comp k₁ v₁


section ComposeRHelpers

private lemma hR_snd_of_hs {X : StackInGroupoids.{u}} {A : SmoothAtlas X.toSchPseudofunctor}
    {R : SpaceRep A.map A.map} {π : EtalePresentation R.space} {s : π.U ⟶ A.U}
    (hs : yoneda.map s = π.a ≫ R.toBase) (c : Scheme.{u}ᵒᵖ) (k : c.unop ⟶ π.U) :
    pt (yoneda.obj A.U) ((R.equiv c).obj (mkPresheafObj (π.a.app c k))).snd = k ≫ s :=
  congrArg (fun φ : yoneda.obj π.U ⟶ yoneda.obj A.U => φ.app c k) hs.symm

private lemma hR_obj_eq_of {X : StackInGroupoids.{u}} {A : SmoothAtlas X.toSchPseudofunctor}
    {R : SpaceRep A.map A.map} {c : Scheme.{u}ᵒᵖ} {x y : R.space.obj c}
    (e : (R.equiv c).obj (mkPresheafObj x) ≅ (R.equiv c).obj (mkPresheafObj y)) : x = y := by
  have := R.isEquivalence c
  exact hom_eq R.space ((R.equiv c).preimage e.hom)

private noncomputable def composeR_invLeft {X : StackInGroupoids.{u}} {A : SmoothAtlas X.toSchPseudofunctor}
    {R : SpaceRep A.map A.map} {π : EtalePresentation R.space} {t : π.U ⟶ A.U}
    (ht : yoneda.map t = π.a ≫ R.toSource)
    {S : Scheme.{u}} (r₁ r₂ : S ⟶ π.U) (hrt : r₁ ≫ t = r₂ ≫ t) : R.space.obj (op S) :=
  letI := R.isEquivalence (op S)
  let o₁ := (R.equiv (op S)).obj (mkPresheafObj (π.a.app (op S) r₁))
  let o₂ := (R.equiv (op S)).obj (mkPresheafObj (π.a.app (op S) r₂))
  let hfst := sourceProjection_eq_comp ht (op S)
  let e_fst : o₁.fst ≅ o₂.fst := discIso' ((hfst r₁).trans (hrt.trans (hfst r₂).symm))
  let iso12 : (A.map.app ⟨op S⟩).toFunctor.obj o₁.snd ≅ (A.map.app ⟨op S⟩).toFunctor.obj o₂.snd :=
    o₁.iso.symm ≪≫ (A.map.app ⟨op S⟩).toFunctor.mapIso e_fst ≪≫ o₂.iso
  pt R.space ((R.equiv (op S)).asEquivalence.inverse.obj ⟨o₁.snd, o₂.snd, iso12⟩)

private noncomputable def composeR_invRight {X : StackInGroupoids.{u}} {A : SmoothAtlas X.toSchPseudofunctor}
    {R : SpaceRep A.map A.map} {π : EtalePresentation R.space} {s : π.U ⟶ A.U}
    (hs : yoneda.map s = π.a ≫ R.toBase)
    {S : Scheme.{u}} (r₀ r : S ⟶ π.U) (hrs : r₀ ≫ s = r ≫ s) : R.space.obj (op S) :=
  letI := R.isEquivalence (op S)
  let o₀ := (R.equiv (op S)).obj (mkPresheafObj (π.a.app (op S) r₀))
  let o := (R.equiv (op S)).obj (mkPresheafObj (π.a.app (op S) r))
  let e_snd : o₀.snd ≅ o.snd := discIso' ((hR_snd_of_hs hs (op S) r₀).trans (hrs.trans (hR_snd_of_hs hs (op S) r).symm))
  let iso0 : (A.map.app ⟨op S⟩).toFunctor.obj o₀.fst ≅ (A.map.app ⟨op S⟩).toFunctor.obj o.fst :=
    o₀.iso ≪≫ (A.map.app ⟨op S⟩).toFunctor.mapIso e_snd ≪≫ o.iso.symm
  pt R.space ((R.equiv (op S)).asEquivalence.inverse.obj ⟨o₀.fst, o.fst, iso0⟩)

private noncomputable def composeR_both {X : StackInGroupoids.{u}} {A : SmoothAtlas X.toSchPseudofunctor}
    {R : SpaceRep A.map A.map} {π : EtalePresentation R.space} {s t : π.U ⟶ A.U}
    (hs : yoneda.map s = π.a ≫ R.toBase)
    (ht : yoneda.map t = π.a ≫ R.toSource)
    {S : Scheme.{u}} (r₁ r : S ⟶ π.U) (hrs : r₁ ≫ s = r ≫ t) : R.space.obj (op S) :=
  letI := R.isEquivalence (op S)
  let o₁ := (R.equiv (op S)).obj (mkPresheafObj (π.a.app (op S) r₁))
  let o := (R.equiv (op S)).obj (mkPresheafObj (π.a.app (op S) r))
  let e_mid : o₁.snd ≅ o.fst :=
    discIso' ((hR_snd_of_hs hs (op S) r₁).trans (hrs.trans (sourceProjection_eq_comp ht (op S) r).symm))
  let iso0 : (A.map.app ⟨op S⟩).toFunctor.obj o₁.fst ≅ (A.map.app ⟨op S⟩).toFunctor.obj o.snd :=
    o₁.iso ≪≫ (A.map.app ⟨op S⟩).toFunctor.mapIso e_mid ≪≫ o.iso
  pt R.space ((R.equiv (op S)).asEquivalence.inverse.obj ⟨o₁.fst, o.snd, iso0⟩)

private noncomputable def composeR_invLeft_natural {X : StackInGroupoids.{u}} {A : SmoothAtlas X.toSchPseudofunctor}
    {R : SpaceRep A.map A.map} {π : EtalePresentation R.space} {t : π.U ⟶ A.U}
    (ht : yoneda.map t = π.a ≫ R.toSource)
    {B T : Scheme.{u}} (r₁ r₂ : B ⟶ π.U) (hrt : r₁ ≫ t = r₂ ≫ t) (z : T ⟶ B) :
    (R.equiv (op T)).obj (mkPresheafObj ((yonedaHomOfObj (composeR_invLeft ht r₁ r₂ hrt)).app (op T) z)) ≅
      (R.equiv (op T)).obj (mkPresheafObj (composeR_invLeft ht (z ≫ r₁) (z ≫ r₂)
        (by rw [Category.assoc z r₁ t, Category.assoc z r₂ t, hrt]))) := by
  have := R.isEquivalence (op T)
  have := R.isEquivalence (op B)
  let eNat := (R.naturality z.op).app (mkPresheafObj (composeR_invLeft ht r₁ r₂ hrt))
  let Q := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map z.op
  let o₁Pb := (R.equiv (op B)).obj (mkPresheafObj (π.a.app (op B) r₁))
  let o₂Pb := (R.equiv (op B)).obj (mkPresheafObj (π.a.app (op B) r₂))
  let o₁T := (R.equiv (op T)).obj (mkPresheafObj (π.a.app (op T) (z ≫ r₁)))
  let o₂T := (R.equiv (op T)).obj (mkPresheafObj (π.a.app (op T) (z ≫ r₂)))
  have hrt_T : (z ≫ r₁) ≫ t = (z ≫ r₂) ≫ t := by rw [Category.assoc z r₁ t, Category.assoc z r₂ t, hrt]
  let hfst := sourceProjection_eq_comp ht
  let e_Pb : o₁Pb.fst ≅ o₂Pb.fst :=
    discIso' ((hfst (op B) r₁).trans (hrt.trans (hfst (op B) r₂).symm))
  let e_T : o₁T.fst ≅ o₂T.fst :=
    discIso' ((hfst (op T) (z ≫ r₁)).trans (hrt_T.trans (hfst (op T) (z ≫ r₂)).symm))
  let objPb : CategoricalPullback (A.map.app ⟨op B⟩).toFunctor (A.map.app ⟨op B⟩).toFunctor :=
    ⟨o₁Pb.snd, o₂Pb.snd, o₁Pb.iso.symm ≪≫ (A.map.app ⟨op B⟩).toFunctor.mapIso e_Pb ≪≫ o₂Pb.iso⟩
  let objT : CategoricalPullback (A.map.app ⟨op T⟩).toFunctor (A.map.app ⟨op T⟩).toFunctor :=
    ⟨o₁T.snd, o₂T.snd, o₁T.iso.symm ≪≫ (A.map.app ⟨op T⟩).toFunctor.mapIso e_T ≪≫ o₂T.iso⟩
  let eCounitPb := (R.equiv (op B)).asEquivalence.counitIso.app objPb
  let eCounitT := (R.equiv (op T)).asEquivalence.counitIso.app objT
  have he₁ : o₁T ≅ Q.obj o₁Pb := by
    have hnat1 : π.a.app (op T) (z ≫ r₁) = R.space.map z.op (π.a.app (op B) r₁) :=
      NatTrans.naturality_apply π.a z.op r₁
    exact (eqToIso (by dsimp only [o₁T]; rw [hnat1]; rfl)) ≪≫ (R.naturality z.op).app _
  have he₂ : o₂T ≅ Q.obj o₂Pb := by
    have hnat2 : π.a.app (op T) (z ≫ r₂) = R.space.map z.op (π.a.app (op B) r₂) :=
      NatTrans.naturality_apply π.a z.op r₂
    exact (eqToIso (by dsimp only [o₂T]; rw [hnat2]; rfl)) ≪≫ (R.naturality z.op).app _
  let eMid : Q.obj objPb ≅ objT := by
    refine CategoricalPullback.mkIso (discIsoOfHom he₁.inv.snd) (discIsoOfHom he₂.inv.snd) ?_
    have hw1 := he₁.inv.w
    have hw2 := he₂.inv.w
    let mePb : (Q.obj o₁Pb).fst ⟶ (Q.obj o₂Pb).fst :=
      ((schemeStack A.U).toSchPseudofunctor.map z.op.toLoc).toFunctor.map e_Pb.hom
    have hfst_map : (A.map.app ⟨op T⟩).toFunctor.map he₁.inv.fst ≫ (A.map.app ⟨op T⟩).toFunctor.map e_T.hom =
        (A.map.app ⟨op T⟩).toFunctor.map mePb ≫ (A.map.app ⟨op T⟩).toFunctor.map he₂.inv.fst := by
      rw [← Functor.map_comp, ← Functor.map_comp]; congr 1; exact schemeStack_hom_subsingleton' _ _
    have h1 : (A.map.app ⟨op T⟩).toFunctor.map he₁.inv.snd ≫ o₁T.iso.inv =
        (Q.obj o₁Pb).iso.inv ≫ (A.map.app ⟨op T⟩).toFunctor.map he₁.inv.fst := by
      rw [← cancel_epi (Q.obj o₁Pb).iso.hom, Iso.hom_inv_id_assoc,
        ← Category.assoc _ _ o₁T.iso.inv, ← hw1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    dsimp only [objPb, objT, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    change (A.map.app ⟨op T⟩).toFunctor.map he₁.inv.snd ≫
        (o₁T.iso.inv ≫ (A.map.app ⟨op T⟩).toFunctor.map e_T.hom ≫ o₂T.iso.hom) =
      (Q.obj objPb).iso.hom ≫ (A.map.app ⟨op T⟩).toFunctor.map he₂.inv.snd
    rw [← Category.assoc ((A.map.app ⟨op T⟩).toFunctor.map he₁.inv.snd) o₁T.iso.inv, h1, Category.assoc]
    rw [← Category.assoc ((A.map.app ⟨op T⟩).toFunctor.map he₁.inv.fst), hfst_map, Category.assoc, hw2]
    rw [← Category.assoc _ _ ((A.map.app ⟨op T⟩).toFunctor.map he₂.inv.snd),
      ← Category.assoc _ _ ((A.map.app ⟨op T⟩).toFunctor.map he₂.inv.snd)]
    congr 1
    dsimp only [mePb, Q, objPb, TauCeti.Stack.twoFiberProduct.map]
    simp only [TauCeti.Stack.twoFiberProduct.mapIso, Cat.Hom.toNatIso, Iso.app_hom,
      Iso.app_inv, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc]
    have hhom_inv2 : (A.map.naturality z.op.toLoc).inv.toNatTrans.app o₂Pb.fst ≫
        (A.map.naturality z.op.toLoc).hom.toNatTrans.app o₂Pb.fst = 𝟙 _ :=
      congrArg (fun η => η.toNatTrans.app o₂Pb.fst) (A.map.naturality z.op.toLoc).inv_hom_id
    have hnat_inv := (A.map.naturality z.op.toLoc).inv.toNatTrans.naturality e_Pb.hom
    change (X.toSchPseudofunctor.map z.op.toLoc).toFunctor.map ((A.map.app ⟨op B⟩).toFunctor.map e_Pb.hom) ≫
        (A.map.naturality z.op.toLoc).inv.toNatTrans.app o₂Pb.fst =
      (A.map.naturality z.op.toLoc).inv.toNatTrans.app o₁Pb.fst ≫
        (A.map.app ⟨op T⟩).toFunctor.map
          (((schemeStack A.U).toSchPseudofunctor.map z.op.toLoc).toFunctor.map e_Pb.hom)
      at hnat_inv
    congr 1; congr 1
    rw [← Category.assoc ((A.map.naturality z.op.toLoc).inv.toNatTrans.app o₁Pb.fst),
      ← hnat_inv, Category.assoc,
      ← Category.assoc ((A.map.naturality z.op.toLoc).inv.toNatTrans.app o₂Pb.fst),
      hhom_inv2, Category.id_comp]
  exact eNat ≪≫ Q.mapIso eCounitPb ≪≫ eMid ≪≫ eCounitT.symm

private noncomputable def composeR_invRight_natural {X : StackInGroupoids.{u}} {A : SmoothAtlas X.toSchPseudofunctor}
    {R : SpaceRep A.map A.map} {π : EtalePresentation R.space} {s : π.U ⟶ A.U}
    (hs : yoneda.map s = π.a ≫ R.toBase)
    {B T : Scheme.{u}} (r₀ r : B ⟶ π.U) (hrs : r₀ ≫ s = r ≫ s) (y : T ⟶ B) :
    (R.equiv (op T)).obj (mkPresheafObj ((yonedaHomOfObj (composeR_invRight hs r₀ r hrs)).app (op T) y)) ≅
      (R.equiv (op T)).obj (mkPresheafObj (composeR_invRight hs (y ≫ r₀) (y ≫ r)
        (by rw [Category.assoc y r₀ s, Category.assoc y r s, hrs]))) := by
  have := R.isEquivalence (op T)
  have := R.isEquivalence (op B)
  let eNat := (R.naturality y.op).app (mkPresheafObj (composeR_invRight hs r₀ r hrs))
  let Q := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map y.op
  let o₀Pb := (R.equiv (op B)).obj (mkPresheafObj (π.a.app (op B) r₀))
  let oPb := (R.equiv (op B)).obj (mkPresheafObj (π.a.app (op B) r))
  let o₀T := (R.equiv (op T)).obj (mkPresheafObj (π.a.app (op T) (y ≫ r₀)))
  let oT := (R.equiv (op T)).obj (mkPresheafObj (π.a.app (op T) (y ≫ r)))
  have hrs_T : (y ≫ r₀) ≫ s = (y ≫ r) ≫ s := by rw [Category.assoc y r₀ s, Category.assoc y r s, hrs]
  let e_Pb : o₀Pb.snd ≅ oPb.snd :=
    discIso' ((hR_snd_of_hs hs (op B) r₀).trans (hrs.trans (hR_snd_of_hs hs (op B) r).symm))
  let e_T : o₀T.snd ≅ oT.snd :=
    discIso' ((hR_snd_of_hs hs (op T) (y ≫ r₀)).trans (hrs_T.trans (hR_snd_of_hs hs (op T) (y ≫ r)).symm))
  let objPb : CategoricalPullback (A.map.app ⟨op B⟩).toFunctor (A.map.app ⟨op B⟩).toFunctor :=
    ⟨o₀Pb.fst, oPb.fst, o₀Pb.iso ≪≫ (A.map.app ⟨op B⟩).toFunctor.mapIso e_Pb ≪≫ oPb.iso.symm⟩
  let objT : CategoricalPullback (A.map.app ⟨op T⟩).toFunctor (A.map.app ⟨op T⟩).toFunctor :=
    ⟨o₀T.fst, oT.fst, o₀T.iso ≪≫ (A.map.app ⟨op T⟩).toFunctor.mapIso e_T ≪≫ oT.iso.symm⟩
  let eCounitPb := (R.equiv (op B)).asEquivalence.counitIso.app objPb
  let eCounitT := (R.equiv (op T)).asEquivalence.counitIso.app objT
  have he₀ : o₀T ≅ Q.obj o₀Pb := by
    have hnat : π.a.app (op T) (y ≫ r₀) = R.space.map y.op (π.a.app (op B) r₀) :=
      NatTrans.naturality_apply π.a y.op r₀
    exact (eqToIso (by dsimp only [o₀T]; rw [hnat]; rfl)) ≪≫ (R.naturality y.op).app _
  have he : oT ≅ Q.obj oPb := by
    have hnat : π.a.app (op T) (y ≫ r) = R.space.map y.op (π.a.app (op B) r) :=
      NatTrans.naturality_apply π.a y.op r
    exact (eqToIso (by dsimp only [oT]; rw [hnat]; rfl)) ≪≫ (R.naturality y.op).app _
  let eMid : Q.obj objPb ≅ objT := by
    refine CategoricalPullback.mkIso (discIsoOfHom he₀.inv.fst) (discIsoOfHom he.inv.fst) ?_
    have hw0 := he₀.inv.w
    have hw := he.inv.w
    let mePb : (Q.obj o₀Pb).snd ⟶ (Q.obj oPb).snd :=
      ((schemeStack A.U).toSchPseudofunctor.map y.op.toLoc).toFunctor.map e_Pb.hom
    have hsnd_map : (A.map.app ⟨op T⟩).toFunctor.map he₀.inv.snd ≫ (A.map.app ⟨op T⟩).toFunctor.map e_T.hom =
        (A.map.app ⟨op T⟩).toFunctor.map mePb ≫ (A.map.app ⟨op T⟩).toFunctor.map he.inv.snd := by
      rw [← Functor.map_comp, ← Functor.map_comp]; congr 1; exact schemeStack_hom_subsingleton' _ _
    have h2 : (A.map.app ⟨op T⟩).toFunctor.map he.inv.snd ≫ oT.iso.inv =
        (Q.obj oPb).iso.inv ≫ (A.map.app ⟨op T⟩).toFunctor.map he.inv.fst := by
      rw [← cancel_epi (Q.obj oPb).iso.hom, Iso.hom_inv_id_assoc,
        ← Category.assoc _ _ oT.iso.inv, ← hw, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hnat_inv := (A.map.naturality y.op.toLoc).inv.toNatTrans.naturality e_Pb.hom
    have hhom_inv2 : (A.map.naturality y.op.toLoc).inv.toNatTrans.app oPb.snd ≫
        (A.map.naturality y.op.toLoc).hom.toNatTrans.app oPb.snd = 𝟙 _ :=
      congrArg (fun η => η.toNatTrans.app oPb.snd) (A.map.naturality y.op.toLoc).inv_hom_id
    dsimp only [objPb, objT, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    change (A.map.app ⟨op T⟩).toFunctor.map he₀.inv.fst ≫
        (o₀T.iso.hom ≫ (A.map.app ⟨op T⟩).toFunctor.map e_T.hom ≫ oT.iso.inv) =
      (Q.obj objPb).iso.hom ≫ (A.map.app ⟨op T⟩).toFunctor.map he.inv.fst
    rw [← Category.assoc ((A.map.app ⟨op T⟩).toFunctor.map he₀.inv.fst) o₀T.iso.hom, hw0, Category.assoc]
    rw [← Category.assoc ((A.map.app ⟨op T⟩).toFunctor.map he₀.inv.snd), hsnd_map, Category.assoc, h2]
    rw [← Category.assoc _ _ ((A.map.app ⟨op T⟩).toFunctor.map he.inv.fst),
      ← Category.assoc _ _ ((A.map.app ⟨op T⟩).toFunctor.map he.inv.fst)]
    congr 1
    dsimp only [mePb, Q, objPb, TauCeti.Stack.twoFiberProduct.map]
    simp only [TauCeti.Stack.twoFiberProduct.mapIso, Cat.Hom.toNatIso, Iso.app_hom,
      Iso.app_inv, Iso.trans_inv, Iso.symm_inv, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc]
    change (X.toSchPseudofunctor.map y.op.toLoc).toFunctor.map ((A.map.app ⟨op B⟩).toFunctor.map e_Pb.hom) ≫
        (A.map.naturality y.op.toLoc).inv.toNatTrans.app oPb.snd =
      (A.map.naturality y.op.toLoc).inv.toNatTrans.app o₀Pb.snd ≫
        (A.map.app ⟨op T⟩).toFunctor.map
          (((schemeStack A.U).toSchPseudofunctor.map y.op.toLoc).toFunctor.map e_Pb.hom)
      at hnat_inv
    congr 1; congr 1
    rw [← Category.assoc ((A.map.naturality y.op.toLoc).inv.toNatTrans.app o₀Pb.snd),
      ← hnat_inv, Category.assoc,
      ← Category.assoc ((A.map.naturality y.op.toLoc).inv.toNatTrans.app oPb.snd),
      hhom_inv2, Category.id_comp]
  exact eNat ≪≫ Q.mapIso eCounitPb ≪≫ eMid ≪≫ eCounitT.symm

private noncomputable def composeR_both_natural {X : StackInGroupoids.{u}} {A : SmoothAtlas X.toSchPseudofunctor}
    {R : SpaceRep A.map A.map} {π : EtalePresentation R.space} {s t : π.U ⟶ A.U}
    (hs : yoneda.map s = π.a ≫ R.toBase)
    (ht : yoneda.map t = π.a ≫ R.toSource)
    {B T : Scheme.{u}} (r₁ r : B ⟶ π.U) (hst : r₁ ≫ s = r ≫ t) (y : T ⟶ B) :
    (R.equiv (op T)).obj (mkPresheafObj ((yonedaHomOfObj (composeR_both hs ht r₁ r hst)).app (op T) y)) ≅
      (R.equiv (op T)).obj (mkPresheafObj (composeR_both hs ht (y ≫ r₁) (y ≫ r)
        (by rw [Category.assoc y r₁ s, Category.assoc y r t, hst]))) := by
  have := R.isEquivalence (op T)
  have := R.isEquivalence (op B)
  let eNat := (R.naturality y.op).app (mkPresheafObj (composeR_both hs ht r₁ r hst))
  let Q := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} A.map A.map y.op
  let o₁Y := (R.equiv (op B)).obj (mkPresheafObj (π.a.app (op B) r₁))
  let oY := (R.equiv (op B)).obj (mkPresheafObj (π.a.app (op B) r))
  let o₁T := (R.equiv (op T)).obj (mkPresheafObj (π.a.app (op T) (y ≫ r₁)))
  let oT := (R.equiv (op T)).obj (mkPresheafObj (π.a.app (op T) (y ≫ r)))
  have hst_T : (y ≫ r₁) ≫ s = (y ≫ r) ≫ t := by rw [Category.assoc y r₁ s, Category.assoc y r t, hst]
  let e_Y : o₁Y.snd ≅ oY.fst :=
    discIso' ((hR_snd_of_hs hs (op B) r₁).trans (hst.trans (sourceProjection_eq_comp ht (op B) r).symm))
  let e_T : o₁T.snd ≅ oT.fst :=
    discIso' ((hR_snd_of_hs hs (op T) (y ≫ r₁)).trans (hst_T.trans (sourceProjection_eq_comp ht (op T) (y ≫ r)).symm))
  let objY : CategoricalPullback (A.map.app ⟨op B⟩).toFunctor (A.map.app ⟨op B⟩).toFunctor :=
    ⟨o₁Y.fst, oY.snd, o₁Y.iso ≪≫ (A.map.app ⟨op B⟩).toFunctor.mapIso e_Y ≪≫ oY.iso⟩
  let objT : CategoricalPullback (A.map.app ⟨op T⟩).toFunctor (A.map.app ⟨op T⟩).toFunctor :=
    ⟨o₁T.fst, oT.snd, o₁T.iso ≪≫ (A.map.app ⟨op T⟩).toFunctor.mapIso e_T ≪≫ oT.iso⟩
  let eCounitY := (R.equiv (op B)).asEquivalence.counitIso.app objY
  let eCounitT := (R.equiv (op T)).asEquivalence.counitIso.app objT
  have he₁ : o₁T ≅ Q.obj o₁Y := by
    have hnat : π.a.app (op T) (y ≫ r₁) = R.space.map y.op (π.a.app (op B) r₁) :=
      NatTrans.naturality_apply π.a y.op r₁
    exact (eqToIso (by dsimp only [o₁T]; rw [hnat]; rfl)) ≪≫ (R.naturality y.op).app _
  have he : oT ≅ Q.obj oY := by
    have hnat : π.a.app (op T) (y ≫ r) = R.space.map y.op (π.a.app (op B) r) :=
      NatTrans.naturality_apply π.a y.op r
    exact (eqToIso (by dsimp only [oT]; rw [hnat]; rfl)) ≪≫ (R.naturality y.op).app _
  let eMid : Q.obj objY ≅ objT := by
    refine CategoricalPullback.mkIso (discIsoOfHom he₁.inv.fst) (discIsoOfHom he.inv.snd) ?_
    have hw1 := he₁.inv.w
    have hw := he.inv.w
    let meY : (Q.obj o₁Y).snd ⟶ (Q.obj oY).fst :=
      ((schemeStack A.U).toSchPseudofunctor.map y.op.toLoc).toFunctor.map e_Y.hom
    have hmid_map : (A.map.app ⟨op T⟩).toFunctor.map he₁.inv.snd ≫ (A.map.app ⟨op T⟩).toFunctor.map e_T.hom =
        (A.map.app ⟨op T⟩).toFunctor.map meY ≫ (A.map.app ⟨op T⟩).toFunctor.map he.inv.fst := by
      rw [← Functor.map_comp, ← Functor.map_comp]; congr 1; exact schemeStack_hom_subsingleton' _ _
    have hnat_inv := (A.map.naturality y.op.toLoc).inv.toNatTrans.naturality e_Y.hom
    have hhom_inv2 : (A.map.naturality y.op.toLoc).inv.toNatTrans.app oY.fst ≫
        (A.map.naturality y.op.toLoc).hom.toNatTrans.app oY.fst = 𝟙 _ :=
      congrArg (fun η => η.toNatTrans.app oY.fst) (A.map.naturality y.op.toLoc).inv_hom_id
    dsimp only [objY, objT, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    change (A.map.app ⟨op T⟩).toFunctor.map he₁.inv.fst ≫
        (o₁T.iso.hom ≫ (A.map.app ⟨op T⟩).toFunctor.map e_T.hom ≫ oT.iso.hom) =
      (Q.obj objY).iso.hom ≫ (A.map.app ⟨op T⟩).toFunctor.map he.inv.snd
    rw [← Category.assoc ((A.map.app ⟨op T⟩).toFunctor.map he₁.inv.fst) o₁T.iso.hom, hw1, Category.assoc]
    rw [← Category.assoc ((A.map.app ⟨op T⟩).toFunctor.map he₁.inv.snd), hmid_map, Category.assoc, hw]
    rw [← Category.assoc _ _ ((A.map.app ⟨op T⟩).toFunctor.map he.inv.snd),
      ← Category.assoc _ _ ((A.map.app ⟨op T⟩).toFunctor.map he.inv.snd)]
    congr 1
    dsimp only [meY, Q, objY, TauCeti.Stack.twoFiberProduct.map]
    simp only [TauCeti.Stack.twoFiberProduct.mapIso, Cat.Hom.toNatIso, Iso.app_hom,
      Iso.app_inv, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
      Category.assoc]
    change (X.toSchPseudofunctor.map y.op.toLoc).toFunctor.map ((A.map.app ⟨op B⟩).toFunctor.map e_Y.hom) ≫
        (A.map.naturality y.op.toLoc).inv.toNatTrans.app oY.fst =
      (A.map.naturality y.op.toLoc).inv.toNatTrans.app o₁Y.snd ≫
        (A.map.app ⟨op T⟩).toFunctor.map
          (((schemeStack A.U).toSchPseudofunctor.map y.op.toLoc).toFunctor.map e_Y.hom)
      at hnat_inv
    congr 1; congr 1
    rw [← Category.assoc ((A.map.naturality y.op.toLoc).inv.toNatTrans.app o₁Y.snd),
      ← hnat_inv, Category.assoc,
      ← Category.assoc ((A.map.naturality y.op.toLoc).inv.toNatTrans.app oY.fst),
      hhom_inv2, Category.id_comp]
  exact eNat ≪≫ Q.mapIso eCounitY ≪≫ eMid ≪≫ eCounitT.symm

private lemma composeR_iff_invRight {X : StackInGroupoids.{u}} {A : SmoothAtlas X.toSchPseudofunctor}
    {R : SpaceRep A.map A.map} {π : EtalePresentation R.space} {s t : π.U ⟶ A.U}
    (hs : yoneda.map s = π.a ≫ R.toBase)
    (ht : yoneda.map t = π.a ≫ R.toSource)
    {T : Scheme.{u}} (r₁ r₀ r : T ⟶ π.U) (hrt : r₁ ≫ t = r₀ ≫ t) (hrs : r₀ ≫ s = r ≫ s) :
    (π.a.app (op T) r = composeR_invLeft ht r₁ r₀ hrt) ↔
    (π.a.app (op T) r₁ = composeR_invRight hs r₀ r hrs) := by
  have hR_fst := sourceProjection_eq_comp ht
  have hR_snd := hR_snd_of_hs hs
  have hR_obj_eq : ∀ {c : Scheme.{u}ᵒᵖ} {x y : R.space.obj c},
      ((R.equiv c).obj (mkPresheafObj x) ≅ (R.equiv c).obj (mkPresheafObj y)) → x = y := hR_obj_eq_of
  have := R.isEquivalence (op T)
  let o₁ := (R.equiv (op T)).obj (mkPresheafObj (π.a.app (op T) r₁))
  let o₀ := (R.equiv (op T)).obj (mkPresheafObj (π.a.app (op T) r₀))
  let o := (R.equiv (op T)).obj (mkPresheafObj (π.a.app (op T) r))
  let e_t : o₁.fst ≅ o₀.fst := discIso' ((hR_fst (op T) r₁).trans (hrt.trans (hR_fst (op T) r₀).symm))
  let e_s : o₀.snd ≅ o.snd := discIso' ((hR_snd (op T) r₀).trans (hrs.trans (hR_snd (op T) r).symm))
  constructor
  · intro hL
    apply hR_obj_eq
    let tgtL : CategoricalPullback (A.map.app ⟨op T⟩).toFunctor (A.map.app ⟨op T⟩).toFunctor :=
      ⟨o₁.snd, o₀.snd, o₁.iso.symm ≪≫ (A.map.app ⟨op T⟩).toFunctor.mapIso e_t ≪≫ o₀.iso⟩
    let tgtR : CategoricalPullback (A.map.app ⟨op T⟩).toFunctor (A.map.app ⟨op T⟩).toFunctor :=
      ⟨o₀.fst, o.fst, o₀.iso ≪≫ (A.map.app ⟨op T⟩).toFunctor.mapIso e_s ≪≫ o.iso.symm⟩
    have heq_o : o ≅ tgtL :=
      (eqToIso (by dsimp only [o]; rw [hL]; rfl)) ≪≫ (R.equiv (op T)).asEquivalence.counitIso.app tgtL
    refine (CategoricalPullback.mkIso (x := o₁) (y := tgtR) e_t (discIsoOfHom heq_o.inv.fst) ?_) ≪≫
      ((R.equiv (op T)).asEquivalence.counitIso.app tgtR).symm
    have hw := heq_o.inv.w
    have hs_eq : heq_o.inv.snd = e_s.hom := schemeStack_hom_subsingleton' _ _
    dsimp only [tgtL, tgtR, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom] at hw ⊢
    rw [hs_eq] at hw
    calc (A.map.app ⟨op T⟩).toFunctor.map e_t.hom ≫ o₀.iso.hom ≫
          (A.map.app ⟨op T⟩).toFunctor.map e_s.hom ≫ o.iso.inv
        = o₁.iso.hom ≫ ((o₁.iso.inv ≫ (A.map.app ⟨op T⟩).toFunctor.map e_t.hom ≫
          o₀.iso.hom) ≫ (A.map.app ⟨op T⟩).toFunctor.map e_s.hom) ≫ o.iso.inv := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = o₁.iso.hom ≫ ((A.map.app ⟨op T⟩).toFunctor.map heq_o.inv.fst ≫ o.iso.hom) ≫ o.iso.inv := by
            rw [← hw]
      _ = o₁.iso.hom ≫ (A.map.app ⟨op T⟩).toFunctor.map heq_o.inv.fst := by
            simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro hR
    apply hR_obj_eq
    let tgtL : CategoricalPullback (A.map.app ⟨op T⟩).toFunctor (A.map.app ⟨op T⟩).toFunctor :=
      ⟨o₁.snd, o₀.snd, o₁.iso.symm ≪≫ (A.map.app ⟨op T⟩).toFunctor.mapIso e_t ≪≫ o₀.iso⟩
    let tgtR : CategoricalPullback (A.map.app ⟨op T⟩).toFunctor (A.map.app ⟨op T⟩).toFunctor :=
      ⟨o₀.fst, o.fst, o₀.iso ≪≫ (A.map.app ⟨op T⟩).toFunctor.mapIso e_s ≪≫ o.iso.symm⟩
    have heq_o₁ : o₁ ≅ tgtR :=
      (eqToIso (by dsimp only [o₁]; rw [hR]; rfl)) ≪≫ (R.equiv (op T)).asEquivalence.counitIso.app tgtR
    refine (CategoricalPullback.mkIso (x := o) (y := tgtL) (discIsoOfHom heq_o₁.inv.snd) e_s.symm ?_) ≪≫
      ((R.equiv (op T)).asEquivalence.counitIso.app tgtL).symm
    have hw := heq_o₁.inv.w
    have ht_eq : heq_o₁.inv.fst = e_t.inv := schemeStack_hom_subsingleton' _ _
    have hsnd_eq : (discIsoOfHom heq_o₁.inv.snd).hom = heq_o₁.inv.snd := schemeStack_hom_subsingleton' _ _
    dsimp only [tgtL, tgtR, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom] at hw ⊢
    rw [ht_eq] at hw
    rw [hsnd_eq]
    have hw' : o.iso.inv ≫ (A.map.app ⟨op T⟩).toFunctor.map heq_o₁.inv.snd =
        (A.map.app ⟨op T⟩).toFunctor.map e_s.inv ≫ o₀.iso.inv ≫
          (A.map.app ⟨op T⟩).toFunctor.map e_t.inv ≫ o₁.iso.hom := by
      rw [← cancel_epi ((A.map.app ⟨op T⟩).toFunctor.map e_s.hom),
        ← cancel_epi o₀.iso.hom]
      simp only [← Functor.map_comp_assoc, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_assoc]
      simpa only [Category.assoc] using hw.symm
    calc (A.map.app ⟨op T⟩).toFunctor.map heq_o₁.inv.snd ≫
          o₁.iso.inv ≫ (A.map.app ⟨op T⟩).toFunctor.map e_t.hom ≫ o₀.iso.hom
        = o.iso.hom ≫ (o.iso.inv ≫ (A.map.app ⟨op T⟩).toFunctor.map heq_o₁.inv.snd) ≫
          o₁.iso.inv ≫ (A.map.app ⟨op T⟩).toFunctor.map e_t.hom ≫ o₀.iso.hom := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = o.iso.hom ≫ ((A.map.app ⟨op T⟩).toFunctor.map e_s.inv ≫ o₀.iso.inv ≫
          (A.map.app ⟨op T⟩).toFunctor.map e_t.inv ≫ o₁.iso.hom) ≫
          o₁.iso.inv ≫ (A.map.app ⟨op T⟩).toFunctor.map e_t.hom ≫ o₀.iso.hom := by
            rw [hw']
      _ = o.iso.hom ≫ (A.map.app ⟨op T⟩).toFunctor.map e_s.inv := by
            simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc,
              Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

private lemma composeR_iff_both {X : StackInGroupoids.{u}} {A : SmoothAtlas X.toSchPseudofunctor}
    {R : SpaceRep A.map A.map} {π : EtalePresentation R.space} {s t : π.U ⟶ A.U}
    (hs : yoneda.map s = π.a ≫ R.toBase)
    (ht : yoneda.map t = π.a ≫ R.toSource)
    {T : Scheme.{u}} (r₁ r₀ r : T ⟶ π.U) (hrt : r₁ ≫ t = r₀ ≫ t) (hst : r₁ ≫ s = r ≫ t) :
    (π.a.app (op T) r = composeR_invLeft ht r₁ r₀ hrt) ↔
    (π.a.app (op T) r₀ = composeR_both hs ht r₁ r hst) := by
  have hR_fst := sourceProjection_eq_comp ht
  have hR_snd := hR_snd_of_hs hs
  have hR_obj_eq : ∀ {c : Scheme.{u}ᵒᵖ} {x y : R.space.obj c},
      ((R.equiv c).obj (mkPresheafObj x) ≅ (R.equiv c).obj (mkPresheafObj y)) → x = y := hR_obj_eq_of
  have := R.isEquivalence (op T)
  let o₁ := (R.equiv (op T)).obj (mkPresheafObj (π.a.app (op T) r₁))
  let o₀ := (R.equiv (op T)).obj (mkPresheafObj (π.a.app (op T) r₀))
  let o := (R.equiv (op T)).obj (mkPresheafObj (π.a.app (op T) r))
  let e_t : o₁.fst ≅ o₀.fst := discIso' ((hR_fst (op T) r₁).trans (hrt.trans (hR_fst (op T) r₀).symm))
  let e_m : o₁.snd ≅ o.fst := discIso' ((hR_snd (op T) r₁).trans (hst.trans (hR_fst (op T) r).symm))
  constructor
  · intro hL
    apply hR_obj_eq
    let tgtL : CategoricalPullback (A.map.app ⟨op T⟩).toFunctor (A.map.app ⟨op T⟩).toFunctor :=
      ⟨o₁.snd, o₀.snd, o₁.iso.symm ≪≫ (A.map.app ⟨op T⟩).toFunctor.mapIso e_t ≪≫ o₀.iso⟩
    let tgtR : CategoricalPullback (A.map.app ⟨op T⟩).toFunctor (A.map.app ⟨op T⟩).toFunctor :=
      ⟨o₁.fst, o.snd, o₁.iso ≪≫ (A.map.app ⟨op T⟩).toFunctor.mapIso e_m ≪≫ o.iso⟩
    have heq_o : o ≅ tgtL :=
      (eqToIso (by dsimp only [o]; rw [hL]; rfl)) ≪≫ (R.equiv (op T)).asEquivalence.counitIso.app tgtL
    refine (CategoricalPullback.mkIso (x := o₀) (y := tgtR) e_t.symm (discIsoOfHom heq_o.inv.snd) ?_) ≪≫
      ((R.equiv (op T)).asEquivalence.counitIso.app tgtR).symm
    have hw := heq_o.hom.w
    have hm_eq : heq_o.hom.fst = e_m.inv := schemeStack_hom_subsingleton' _ _
    have hsd_eq : (discIsoOfHom heq_o.inv.snd).hom = heq_o.inv.snd := schemeStack_hom_subsingleton' _ _
    dsimp only [tgtL, tgtR, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom] at hw ⊢
    rw [hm_eq] at hw
    rw [hsd_eq]
    have hinv_hw : o₀.iso.inv ≫ (A.map.app ⟨op T⟩).toFunctor.map e_t.inv ≫
        o₁.iso.hom ≫ (A.map.app ⟨op T⟩).toFunctor.map e_m.hom ≫ o.iso.hom =
        (A.map.app ⟨op T⟩).toFunctor.map heq_o.inv.snd := by
      rw [← cancel_epi (o₁.iso.inv ≫ (A.map.app ⟨op T⟩).toFunctor.map e_t.hom ≫ o₀.iso.hom)]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_assoc]
      rw [← cancel_epi ((A.map.app ⟨op T⟩).toFunctor.map e_m.inv)]
      rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
      rw [← cancel_mono ((A.map.app ⟨op T⟩).toFunctor.map heq_o.hom.snd)]
      simp only [Category.assoc, ← Functor.map_comp,
        show heq_o.inv.snd ≫ heq_o.hom.snd = 𝟙 _ from schemeStack_hom_subsingleton' _ _,
        CategoryTheory.Functor.map_id]
      dsimp only [tgtL]
      rw [Category.comp_id]
      exact hw.symm
    calc (A.map.app ⟨op T⟩).toFunctor.map e_t.inv ≫
          o₁.iso.hom ≫ (A.map.app ⟨op T⟩).toFunctor.map e_m.hom ≫ o.iso.hom
        = o₀.iso.hom ≫ (o₀.iso.inv ≫ (A.map.app ⟨op T⟩).toFunctor.map e_t.inv ≫
          o₁.iso.hom ≫ (A.map.app ⟨op T⟩).toFunctor.map e_m.hom ≫ o.iso.hom) := by
            simp only [Iso.hom_inv_id_assoc]
      _ = o₀.iso.hom ≫ (A.map.app ⟨op T⟩).toFunctor.map heq_o.inv.snd := by rw [hinv_hw]
  · intro hR
    apply hR_obj_eq
    let tgtL : CategoricalPullback (A.map.app ⟨op T⟩).toFunctor (A.map.app ⟨op T⟩).toFunctor :=
      ⟨o₁.snd, o₀.snd, o₁.iso.symm ≪≫ (A.map.app ⟨op T⟩).toFunctor.mapIso e_t ≪≫ o₀.iso⟩
    let tgtR : CategoricalPullback (A.map.app ⟨op T⟩).toFunctor (A.map.app ⟨op T⟩).toFunctor :=
      ⟨o₁.fst, o.snd, o₁.iso ≪≫ (A.map.app ⟨op T⟩).toFunctor.mapIso e_m ≪≫ o.iso⟩
    have heq_o₀ : o₀ ≅ tgtR :=
      (eqToIso (by dsimp only [o₀]; rw [hR]; rfl)) ≪≫ (R.equiv (op T)).asEquivalence.counitIso.app tgtR
    refine (CategoricalPullback.mkIso (x := o) (y := tgtL) e_m.symm (discIsoOfHom heq_o₀.inv.snd) ?_) ≪≫
      ((R.equiv (op T)).asEquivalence.counitIso.app tgtL).symm
    have hw := heq_o₀.inv.w
    have ht_eq : heq_o₀.inv.fst = e_t.hom := schemeStack_hom_subsingleton' _ _
    have hsd_eq : (discIsoOfHom heq_o₀.inv.snd).hom = heq_o₀.inv.snd := schemeStack_hom_subsingleton' _ _
    dsimp only [tgtL, tgtR, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom] at hw ⊢
    rw [ht_eq] at hw
    rw [hsd_eq]
    calc (A.map.app ⟨op T⟩).toFunctor.map e_m.inv ≫
          o₁.iso.inv ≫ (A.map.app ⟨op T⟩).toFunctor.map e_t.hom ≫ o₀.iso.hom
        = (A.map.app ⟨op T⟩).toFunctor.map e_m.inv ≫ o₁.iso.inv ≫
          (o₁.iso.hom ≫ (A.map.app ⟨op T⟩).toFunctor.map e_m.hom ≫ o.iso.hom ≫
            (A.map.app ⟨op T⟩).toFunctor.map heq_o₀.inv.snd) := by
            simp only [Category.assoc] at hw ⊢
            rw [← hw]
      _ = o.iso.hom ≫ (A.map.app ⟨op T⟩).toFunctor.map heq_o₀.inv.snd := by
            simp only [Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc,
              Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

end ComposeRHelpers

/-- If a locally of finite presentation morphism `i : Z ⟶ A.U` into a smooth atlas of an algebraic
stack `X` pulls back the self-fibre-product presentation `(W, s, t)` to a scheme `W ×_{t, A.U, i} Z`
whose map to `A.U` via `s` is étale on an open neighborhood `W₀` of a point `w₀`, then there is an
open neighborhood `Z'` of the image of `w₀` in `Z` such that `h_{Z'} ⟶ h_{A.U} ⟶ X` is representable
by algebraic spaces and étale. -/
@[blueprint "def.stack_layer.users.dm_realization.v1.dm_etale_atlas_criterion.etale_locus_descent_of_smooth_atlas"]
theorem etale_locus_descent_of_smooth_atlas {X : StackInGroupoids.{u}}
    (hX : IsAlgebraicStack X) (A : SmoothAtlas X.toSchPseudofunctor)
    (R : SpaceRep A.map A.map) (π : EtalePresentation R.space)
    (s t : π.U ⟶ A.U)
    (hs : yoneda.map s = π.a ≫ R.toBase)
    (ht : yoneda.map t = π.a ≫ R.toSource)
    {Z : Scheme.{u}} (i : Z ⟶ A.U) [LocallyOfFinitePresentation i]
    (W₀ : (pullback t i).Opens) (w₀ : W₀)
    (het : Etale (W₀.ι ≫ pullback.fst t i ≫ s)) :
    ∃ (Z' : Z.Opens), pullback.snd t i w₀.1 ∈ Z' ∧
      IsRepresentableWith (HoldsViaSome @Etale)
        ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map (Z'.ι ≫ i)) :
          (schemeStack Z').toSchPseudofunctor ⟶ (schemeStack A.U).toSchPseudofunctor) ≫ A.map :
          (schemeStack Z').toSchPseudofunctor ⟶ X.toSchPseudofunctor) := by
  classical
  -- Step 1: Establish `Smooth s`, `Surjective s`, `Smooth t`, `Surjective t`.
  let R_swap : SpaceRep A.map A.map := spaceRepSwap R
  have hR_swap_space : R_swap.space = R.space := rfl
  let π_swap : EtalePresentation R_swap.space := π
  have ht_eq : yoneda.map t = π_swap.a ≫ R_swap.toBase := by
    ext b m
    exact (congrArg (fun φ : yoneda.obj π.U ⟶ yoneda.obj A.U => φ.app b m) ht).trans
      (R.toSource_app b (π.a.app b m))
  have hsmooth_surj_of_rep : ∀ (R' : SpaceRep A.map A.map) (π' : EtalePresentation R'.space)
      (m : π'.U ⟶ A.U), yoneda.map m = π'.a ≫ R'.toBase → Smooth m ∧ Surjective m := by
    intro R' π' m hm
    have hpre : yoneda.preimage (π'.a ≫ R'.toBase) = m := by
      apply yoneda.map_injective; rw [yoneda.map_preimage, hm]
    obtain ⟨R_sm, hR_sm⟩ := A.isSmooth.2.2 A.U A.map
    obtain ⟨e_sm, he_sm⟩ := space_representation_iso_over_base R' R_sm
    obtain ⟨π_sm, hπ_sm⟩ := hR_sm
    let π_sm' : EtalePresentation R'.space :=
      ⟨π_sm.U, π_sm.a ≫ e_sm.inv, π_sm.isEtaleAtlas.comp_iso e_sm.symm⟩
    have hsome_sm : HoldsViaSome @Smooth R'.toBase := by
      refine ⟨π_sm', ?_⟩
      have hcomp : π_sm'.a ≫ R'.toBase = π_sm.a ≫ R_sm.toBase := by
        dsimp only [π_sm']
        rw [Category.assoc, ← he_sm, Iso.inv_hom_id_assoc]
      rw [hcomp]
      exact hπ_sm
    have hsm_m : Smooth m := by
      rw [← hpre]
      exact (holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl)
        R'.isAlgebraicSpace R'.toBase).mp hsome_sm π'
    obtain ⟨R_su, hR_su⟩ := A.isSurjective.2.2 A.U A.map
    obtain ⟨e_su, he_su⟩ := space_representation_iso_over_base R' R_su
    obtain ⟨π_su, hπ_su⟩ := hR_su
    let π_su' : EtalePresentation R'.space :=
      ⟨π_su.U, π_su.a ≫ e_su.inv, π_su.isEtaleAtlas.comp_iso e_su.symm⟩
    have hsome_su : HoldsViaSome @Surjective R'.toBase := by
      refine ⟨π_su', ?_⟩
      have hcomp : π_su'.a ≫ R'.toBase = π_su.a ≫ R_su.toBase := by
        dsimp only [π_su']
        rw [Category.assoc, ← he_su, Iso.inv_hom_id_assoc]
      rw [hcomp]
      exact hπ_su
    have hsu_m : Surjective m := by
      rw [← hpre]
      exact (holdsViaSome_iff_holdsViaEvery (P := @Surjective) (Or.inr (Or.inl rfl))
        R'.isAlgebraicSpace R'.toBase).mp hsome_su π'
    exact ⟨hsm_m, hsu_m⟩
  obtain ⟨hs_sm, hs_su⟩ := hsmooth_surj_of_rep R π s hs
  obtain ⟨ht_sm, ht_su⟩ := hsmooth_surj_of_rep R_swap π_swap t ht_eq
  -- Step 2: Define `Z' := (pullback.snd t i) '' W₀`, `i' := Z'.ι ≫ i`, `W' := pullback t i'`, `s' := p_π ≫ s`.
  have hpb_snd_open : IsOpenMap (pullback.snd t i) := by
    have : Smooth (pullback.snd t i) := inferInstance
    have : UniversallyOpen (pullback.snd t i) := inferInstance
    exact (pullback.snd t i).isOpenMap
  let Z' : Z.Opens := ⟨(pullback.snd t i) '' W₀.carrier, hpb_snd_open _ W₀.isOpen⟩
  have hz'₀ : pullback.snd t i w₀.1 ∈ Z' := ⟨w₀.1, w₀.2, rfl⟩
  let i' : Z'.toScheme ⟶ A.U := Z'.ι ≫ i
  have hi'_lfp : LocallyOfFinitePresentation i' := inferInstance
  let W' : Scheme.{u} := pullback t i'
  let p_π : W' ⟶ π.U := pullback.fst t i'
  let p_Z' : W' ⟶ Z'.toScheme := pullback.snd t i'
  let s' : W' ⟶ A.U := p_π ≫ s
  have hs'_lfp : LocallyOfFinitePresentation s' := inferInstance
  -- Factor `W₀` through `W'` via open immersion `j₀ : W₀.toScheme ⟶ W'`.
  let q₀ : W₀.toScheme ⟶ Z'.toScheme :=
    IsOpenImmersion.lift Z'.ι (W₀.ι ≫ pullback.snd t i) (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact ⟨x.1, x.2, rfl⟩)
  have hq₀_ι : q₀ ≫ Z'.ι = W₀.ι ≫ pullback.snd t i := IsOpenImmersion.lift_fac _ _ _
  have hq₀_surj : Surjective q₀ := ⟨fun ⟨z, x, hxW₀, hxz⟩ =>
    ⟨⟨x, hxW₀⟩, Z'.ι.injective (by
      change (q₀ ≫ Z'.ι) ⟨x, hxW₀⟩ = z
      rw [hq₀_ι]
      exact hxz)⟩⟩
  let j₀ : W₀.toScheme ⟶ W' :=
    pullback.lift (W₀.ι ≫ pullback.fst t i) q₀ (by
      dsimp only [i']
      rw [Category.assoc, ← Category.assoc q₀, hq₀_ι, Category.assoc, pullback.condition])
  have hj₀_π : j₀ ≫ p_π = W₀.ι ≫ pullback.fst t i := pullback.lift_fst _ _ _
  have hj₀_Z' : j₀ ≫ p_Z' = q₀ := pullback.lift_snd _ _ _
  let g₀ : W₀.toScheme ⟶ A.U := j₀ ≫ s'
  have hg₀_eq : g₀ = W₀.ι ≫ pullback.fst t i ≫ s := by
    dsimp only [g₀, s']; rw [← Category.assoc, hj₀_π, Category.assoc]
  have hg₀_et : Etale g₀ := by rw [hg₀_eq]; exact het
  have hj₀_open : IsOpenImmersion j₀ := by
    let jW' : W' ⟶ pullback t i :=
      pullback.lift p_π (p_Z' ≫ Z'.ι) (by rw [Category.assoc]; exact pullback.condition)
    have hjW'_open : IsOpenImmersion jW' := by
      let O_Z' : (pullback t i).Opens := (pullback.snd t i) ⁻¹ᵁ Z'
      let liftW' : W' ⟶ O_Z'.toScheme := IsOpenImmersion.lift O_Z'.ι jW' (by
        rintro _ ⟨x, rfl⟩
        rw [Scheme.Opens.range_ι]
        change pullback.snd t i (jW' x) ∈ Z'
        rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Scheme.Hom.comp_apply]
        exact (p_Z' x).2)
      have hliftW' : liftW' ≫ O_Z'.ι = jW' := IsOpenImmersion.lift_fac _ _ _
      let eOZ' : W' ≅ O_Z'.toScheme :=
        { hom := liftW'
          inv := pullback.lift (O_Z'.ι ≫ pullback.fst t i)
            ((pullback.snd t i).resLE Z' O_Z' le_rfl) (by
              dsimp only [i']
              rw [Category.assoc, ← Category.assoc _ Z'.ι, Scheme.Hom.resLE_comp_ι,
                Category.assoc, pullback.condition])
          hom_inv_id := by
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
                hliftW', pullback.lift_fst, Category.id_comp]
            · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
              rw [← cancel_mono Z'.ι, Category.assoc, Scheme.Hom.resLE_comp_ι,
                ← Category.assoc, hliftW', pullback.lift_snd]
          inv_hom_id := by
            rw [← cancel_mono O_Z'.ι, Category.assoc, hliftW', Category.id_comp]
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
            · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Scheme.Hom.resLE_comp_ι] }
      have hjW'_eq : jW' = eOZ'.hom ≫ O_Z'.ι := hliftW'.symm
      have : IsIso eOZ'.hom := Iso.isIso_hom eOZ'
      rw [hjW'_eq]
      infer_instance
    have hcomp : j₀ ≫ jW' = W₀.ι := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hj₀_π]
      · rw [Category.assoc, pullback.lift_snd, ← Category.assoc j₀, hj₀_Z', hq₀_ι]
    have : IsOpenImmersion (j₀ ≫ jW') := by rw [hcomp]; infer_instance
    exact IsOpenImmersion.of_comp j₀ jW'
  -- Helper for extracting `R.equiv` objects and pulling back along scheme maps.
  have hR_fst := sourceProjection_eq_comp ht
  have hR_snd : ∀ (c : Scheme.{u}ᵒᵖ) (k : c.unop ⟶ π.U),
      pt (yoneda.obj A.U) ((R.equiv c).obj (mkPresheafObj (π.a.app c k))).snd = k ≫ s := by
    intro c k
    have h := congrArg (fun φ : yoneda.obj π.U ⟶ yoneda.obj A.U => φ.app c k) hs.symm
    exact h
  -- Helper: canonical equivalence `E_R b` of `R.equiv b` and naturality for checking equality in `R.space`.
  have hR_obj_eq : ∀ {c : Scheme.{u}ᵒᵖ} {x y : R.space.obj c},
      ((R.equiv c).obj (mkPresheafObj x) ≅ (R.equiv c).obj (mkPresheafObj y)) → x = y := by
    intro c x y e
    have := R.isEquivalence c
    exact hom_eq R.space ((R.equiv c).preimage e.hom)
  -- Helper: given `S : Scheme` and `r₁ r₂ : S ⟶ π.U` with `r₁ ≫ t = r₂ ≫ t`, build
  -- `ρ : R.space.obj (op S)` representing `(r₁ ≫ s, r₂ ≫ s, e₁⁻¹ ∘ e₂)`!
  let composeR_invLeft := fun {S : Scheme.{u}} =>
    HodgeAtoms.Stack.composeR_invLeft (R := R) (π := π) (S := S) ht
  -- Step 3: Prove `Etale s'` via `H = (W' ×_{Z'} W₀) ×_{R.space} π.U` and Helper 2!
  have hs'_et : Etale s' := by
    let PbZ : Scheme.{u} := pullback p_Z' q₀
    let r₁Z : PbZ ⟶ π.U := pullback.fst p_Z' q₀ ≫ p_π
    let r₀Z : PbZ ⟶ π.U := pullback.snd p_Z' q₀ ≫ j₀ ≫ p_π
    have hrtZ : r₁Z ≫ t = r₀Z ≫ t := by
      dsimp only [r₁Z, r₀Z]
      rw [Category.assoc, pullback.condition, Category.assoc, Category.assoc,
        pullback.condition, ← Category.assoc j₀, hj₀_Z', pullback.condition_assoc]
    let ρZ : R.space.obj (op PbZ) := composeR_invLeft r₁Z r₀Z hrtZ
    let Φ : yoneda.obj PbZ ⟶ R.space := yonedaHomOfObj ρZ
    -- Check `Φ ≫ R.toBase` and `Φ ≫ R_swap.toBase`.
    have hΦ_base : Φ ≫ R.toBase = yoneda.map (pullback.snd p_Z' q₀ ≫ g₀) := by
      rw [yonedaHomOfObj_comp, ← yonedaHomOfObj_yoneda]
      congr 1
      have := R.isEquivalence (op PbZ)
      have h1 : R.toBase.app (op PbZ) ρZ =
          pt (yoneda.obj A.U) ((R.equiv (op PbZ)).obj (mkPresheafObj (π.a.app (op PbZ) r₀Z))).snd :=
        hom_eq (yoneda.obj A.U) ((R.equiv (op PbZ)).asEquivalence.counitIso.app _).hom.snd
      exact h1.trans ((hR_snd (op PbZ) r₀Z).trans (by
        dsimp only [r₀Z, g₀, s']; simp only [Category.assoc]))
    have hΦ_fst : Φ ≫ R.toSource = yoneda.map (pullback.fst p_Z' q₀ ≫ s') := by
      rw [yonedaHomOfObj_comp, ← yonedaHomOfObj_yoneda]
      congr 1
      have := R.isEquivalence (op PbZ)
      have h1 : R.toSource.app (op PbZ) ρZ =
          pt (yoneda.obj A.U) ((R.equiv (op PbZ)).obj (mkPresheafObj (π.a.app (op PbZ) r₁Z))).snd :=
        (R.toSource_app _ _).trans
          (hom_eq (yoneda.obj A.U) ((R.equiv (op PbZ)).asEquivalence.counitIso.app _).hom.fst)
      exact h1.trans ((hR_snd (op PbZ) r₁Z).trans (by
        dsimp only [r₁Z, s']; simp only [Category.assoc]))
    -- Pullback `Φ` along `π.a` to get `H`.
    let hr := π.isEtaleAtlas.relativelyRepresentable
    let H : Scheme.{u} := hr.pullback Φ
    let h_pb : H ⟶ PbZ := hr.snd Φ
    let h_π : H ⟶ π.U := yoneda.preimage (hr.fst Φ)
    have hh_pb_et : Etale h_pb := π.isEtaleAtlas.etale_snd Φ
    have hh_pb_su : Surjective h_pb := π.isEtaleAtlas.surjective_snd Φ
    have hh_w : yoneda.map h_π ≫ π.a = yoneda.map h_pb ≫ Φ := by
      rw [yoneda.map_preimage]; exact hr.w Φ
    have hh_t : h_π ≫ t = h_pb ≫ pullback.fst p_Z' q₀ ≫ s' := by
      apply yoneda.map_injective
      rw [Functor.map_comp, ht, ← Category.assoc, hh_w, Category.assoc, hΦ_fst,
        ← Functor.map_comp]
    have hh_s : h_π ≫ s = h_pb ≫ pullback.snd p_Z' q₀ ≫ g₀ := by
      apply yoneda.map_injective
      rw [Functor.map_comp, hs, ← Category.assoc, hh_w, Category.assoc, hΦ_base,
        ← Functor.map_comp]
    -- Define `Φ₁ : H ⟶ pullback s' t` and `Φ₂ : H ⟶ pullback g₀ s`.
    let Y : Scheme.{u} := pullback s' t
    let Φ₁ : H ⟶ Y := pullback.lift (h_pb ≫ pullback.fst p_Z' q₀) h_π (by
      rw [Category.assoc, hh_t])
    let Φ₂ : H ⟶ pullback g₀ s := pullback.lift (h_pb ≫ pullback.snd p_Z' q₀) h_π (by
      rw [Category.assoc, hh_s])
    -- Step 3a: Key characterization of `π.a.app (op T) r = Φ.app (op T) z` via `R.equiv (op T)`!
    have hΦ_eval : ∀ (T : Scheme.{u}) (z : T ⟶ PbZ),
        (R.equiv (op T)).obj (mkPresheafObj (Φ.app (op T) z)) ≅
          (R.equiv (op T)).obj (mkPresheafObj (composeR_invLeft (z ≫ r₁Z) (z ≫ r₀Z) (by
            rw [Category.assoc z r₁Z t, Category.assoc z r₀Z t, hrtZ]))) :=
      fun T z => composeR_invLeft_natural ht r₁Z r₀Z hrtZ z
    -- Step 3b: Prove `Etale Φ₂` via `etale_of_pointwise_pullback_atlas`!
    -- Build `Ψ₂ : yoneda.obj (pullback g₀ s) ⟶ R.space` sending `(w₀, r)` to `(i'(q₀ w₀), t r, e_{w₀} ∘ e_r⁻¹)`.
    let Pb2 : Scheme.{u} := pullback g₀ s
    let composeR_invRight := fun {S : Scheme.{u}} =>
      HodgeAtoms.Stack.composeR_invRight (R := R) (π := π) (S := S) hs
    have hPb2_s : (pullback.fst g₀ s ≫ j₀ ≫ p_π) ≫ s = (pullback.snd g₀ s) ≫ s := by
      rw [Category.assoc, Category.assoc]
      exact pullback.condition
    let Ψ₂ : yoneda.obj Pb2 ⟶ R.space :=
      yonedaHomOfObj (composeR_invRight (pullback.fst g₀ s ≫ j₀ ≫ p_π) (pullback.snd g₀ s) hPb2_s)
    -- Step 3c: Prove `hΨ₂_eval` (same 30-line naturality as `hΦ_eval`)!
    have hΨ₂_eval : ∀ (T : Scheme.{u}) (y : T ⟶ Pb2),
        (R.equiv (op T)).obj (mkPresheafObj (Ψ₂.app (op T) y)) ≅
          (R.equiv (op T)).obj (mkPresheafObj (composeR_invRight
            (y ≫ pullback.fst g₀ s ≫ j₀ ≫ p_π) (y ≫ pullback.snd g₀ s) (by
              rw [Category.assoc y (pullback.fst g₀ s ≫ j₀ ≫ p_π) s,
                Category.assoc y (pullback.snd g₀ s) s, hPb2_s]))) :=
      fun T y => composeR_invRight_natural hs (pullback.fst g₀ s ≫ j₀ ≫ p_π) (pullback.snd g₀ s) hPb2_s y
    have hiff_iso : ∀ {T : Scheme.{u}} (r₁ r₀ r : T ⟶ π.U)
        (hrt : r₁ ≫ t = r₀ ≫ t) (hrs : r₀ ≫ s = r ≫ s),
        (π.a.app (op T) r = composeR_invLeft r₁ r₀ hrt) ↔
        (π.a.app (op T) r₁ = composeR_invRight r₀ r hrs) :=
      composeR_iff_invRight hs ht
    have hΦ₂_et : Etale Φ₂ := by
      refine etale_of_pointwise_pullback_atlas π.a π.isEtaleAtlas (h_pb ≫ r₁Z) Φ₂ Ψ₂ ?_ ?_
      · ext c m
        change π.a.app c (m ≫ h_pb ≫ r₁Z) = Ψ₂.app c (m ≫ Φ₂)
        have hcomp_s : (m ≫ h_pb ≫ r₀Z) ≫ s = (m ≫ h_π) ≫ s := by
          rw [Category.assoc m h_π s, hh_s]
          dsimp only [r₀Z, g₀, s']; simp only [Category.assoc]
        have hcomp_t : (m ≫ h_pb ≫ r₁Z) ≫ t = (m ≫ h_pb ≫ r₀Z) ≫ t := by
          rw [Category.assoc m (h_pb ≫ r₁Z) t, Category.assoc h_pb r₁Z t, hrtZ]
          simp only [Category.assoc]
        have hL : π.a.app c (m ≫ h_π) = composeR_invLeft (m ≫ h_pb ≫ r₁Z) (m ≫ h_pb ≫ r₀Z) hcomp_t := by
          have hw_m : π.a.app c (m ≫ h_π) = Φ.app c (m ≫ h_pb) :=
            congrArg (fun φ : yoneda.obj H ⟶ R.space => φ.app c m) hh_w
          rw [hw_m]
          exact hR_obj_eq (hΦ_eval c.unop (m ≫ h_pb))
        have hR : π.a.app c (m ≫ h_pb ≫ r₁Z) =
            composeR_invRight (m ≫ h_pb ≫ r₀Z) (m ≫ h_π) hcomp_s :=
          (hiff_iso _ _ _ hcomp_t hcomp_s).mp hL
        have hR2 : Ψ₂.app c (m ≫ Φ₂) =
            composeR_invRight (m ≫ h_pb ≫ r₀Z) (m ≫ h_π) hcomp_s := by
          have h1 := hR_obj_eq (hΨ₂_eval c.unop (m ≫ Φ₂))
          have hfst2 : (m ≫ Φ₂) ≫ pullback.fst g₀ s ≫ j₀ ≫ p_π = m ≫ h_pb ≫ r₀Z := by
            dsimp only [Φ₂, r₀Z]; rw [Category.assoc, pullback.lift_fst_assoc, Category.assoc]
          have hsnd2 : (m ≫ Φ₂) ≫ pullback.snd g₀ s = m ≫ h_π := by
            dsimp only [Φ₂]; rw [Category.assoc, pullback.lift_snd]
          exact h1.trans (by simp only [hfst2, hsnd2])
        exact hR.trans hR2.symm
      · intro T x y hxy
        -- Given `x : T ⟶ π.U` and `y : T ⟶ pullback g₀ s` with `π.a(x) = Ψ₂(y)`,
        -- build the unique `z : T ⟶ H` with `z ≫ h_pb ≫ r₁Z = x` and `z ≫ Φ₂ = y`.
        let w₀T : T ⟶ W₀.toScheme := y ≫ pullback.fst g₀ s
        let rT : T ⟶ π.U := y ≫ pullback.snd g₀ s
        have hrsT : (w₀T ≫ j₀ ≫ p_π) ≫ s = rT ≫ s := by
          dsimp only [w₀T, rT]; rw [Category.assoc, Category.assoc, Category.assoc]; exact congrArg (y ≫ ·) hPb2_s
        have hxy' : π.a.app (op T) x = composeR_invRight (w₀T ≫ j₀ ≫ p_π) rT hrsT := by
          rw [hxy]
          have h1 := hR_obj_eq (hΨ₂_eval T y)
          simpa only [w₀T, rT, Category.assoc] using h1
        have hxt : x ≫ t = (w₀T ≫ q₀) ≫ i' := by
          have := R.isEquivalence (op T)
          have h1 : x ≫ t = pt (yoneda.obj A.U) ((R.equiv (op T)).obj (mkPresheafObj (π.a.app (op T) x))).fst :=
            (hR_fst (op T) x).symm
          rw [h1, hxy']
          have h2 : pt (yoneda.obj A.U) ((R.equiv (op T)).obj
              (mkPresheafObj (composeR_invRight (w₀T ≫ j₀ ≫ p_π) rT hrsT))).fst =
              pt (yoneda.obj A.U) ((R.equiv (op T)).obj (mkPresheafObj (π.a.app (op T) (w₀T ≫ j₀ ≫ p_π)))).fst :=
            hom_eq (yoneda.obj A.U) ((R.equiv (op T)).asEquivalence.counitIso.app _).hom.fst
          rw [h2, hR_fst]
          dsimp only [p_π]
          rw [Category.assoc w₀T, Category.assoc j₀, pullback.condition, ← Category.assoc j₀,
            hj₀_Z', ← Category.assoc]
        let w'T : T ⟶ W' := pullback.lift x (w₀T ≫ q₀) hxt
        let zPbZ : T ⟶ PbZ := pullback.lift w'T w₀T (pullback.lift_snd _ _ _)
        have hzPbZ_r₁ : zPbZ ≫ r₁Z = x := by
          dsimp only [zPbZ, r₁Z, w'T, p_π]; rw [pullback.lift_fst_assoc, pullback.lift_fst]
        have hzPbZ_r₀ : zPbZ ≫ r₀Z = w₀T ≫ j₀ ≫ p_π := by
          dsimp only [zPbZ, r₀Z]; rw [pullback.lift_snd_assoc]
        have hrtT : x ≫ t = (w₀T ≫ j₀ ≫ p_π) ≫ t := by
          rw [hxt]
          dsimp only [p_π]
          simp only [Category.assoc]
          rw [pullback.condition, ← Category.assoc j₀, hj₀_Z', Category.assoc]
        have hr_eq : π.a.app (op T) rT = Φ.app (op T) zPbZ := by
          have hL := (hiff_iso x (w₀T ≫ j₀ ≫ p_π) rT hrtT hrsT).mpr hxy'
          have hPhi := hR_obj_eq (hΦ_eval T zPbZ)
          rw [hPhi]
          simpa only [hzPbZ_r₁, hzPbZ_r₀] using hL
        -- Lift `(rT, zPbZ)` into `H = hr.pullback Φ`!
        let sqH := hr.isPullback Φ
        have hcone : yoneda.map rT ≫ π.a = yoneda.map zPbZ ≫ Φ := by
          ext c k
          rcases c with ⟨S⟩
          have h1 := NatTrans.naturality_apply π.a k.op rT
          have h2 := NatTrans.naturality_apply Φ k.op zPbZ
          change π.a.app (op S) (k ≫ rT) = Φ.app (op S) (k ≫ zPbZ)
          change π.a.app (op S) (k ≫ rT) = R.space.map k.op (π.a.app (op T) rT) at h1
          change Φ.app (op S) (k ≫ zPbZ) = R.space.map k.op (Φ.app (op T) zPbZ) at h2
          rw [h1, h2, hr_eq]
        let zH_y : yoneda.obj T ⟶ yoneda.obj H := sqH.lift (yoneda.map rT) (yoneda.map zPbZ) hcone
        let zH : T ⟶ H := yoneda.preimage zH_y
        have hzH_π : zH ≫ h_π = rT := by
          apply yoneda.map_injective
          rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage]
          exact sqH.lift_fst _ _ hcone
        have hzH_pb : zH ≫ h_pb = zPbZ := by
          apply yoneda.map_injective
          rw [Functor.map_comp, yoneda.map_preimage]
          exact sqH.lift_snd _ _ hcone
        refine ⟨zH, ⟨by rw [← Category.assoc, hzH_pb, hzPbZ_r₁], by
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hzH_pb, pullback.lift_snd]
            · rw [Category.assoc, pullback.lift_snd, hzH_π]⟩, ?_⟩
        intro z' ⟨hz'1, hz'2⟩
        apply yoneda.map_injective
        apply sqH.hom_ext
        · rw [← yoneda.map_preimage (hr.fst Φ), ← Functor.map_comp, ← Functor.map_comp]
          change yoneda.map (z' ≫ h_π) = yoneda.map (zH ≫ h_π)
          rw [hzH_π]
          congr 1
          have := congrArg (· ≫ pullback.snd g₀ s) hz'2
          simpa only [Φ₂, Category.assoc, pullback.lift_snd] using this
        · rw [← Functor.map_comp, ← Functor.map_comp]
          change yoneda.map (z' ≫ h_pb) = yoneda.map (zH ≫ h_pb)
          rw [hzH_pb]
          congr 1
          apply pullback.hom_ext
          · apply pullback.hom_ext
            · dsimp only [zPbZ, w'T]
              rw [pullback.lift_fst, pullback.lift_fst]
              simpa only [r₁Z, Category.assoc] using hz'1
            · dsimp only [zPbZ, w'T]
              rw [pullback.lift_fst, pullback.lift_snd]
              have h1 := congrArg (· ≫ pullback.fst g₀ s) hz'2
              simp only [Φ₂, Category.assoc, pullback.lift_fst] at h1
              rw [Category.assoc, pullback.condition, ← Category.assoc, Category.assoc z' h_pb, h1]
          · have h1 := congrArg (· ≫ pullback.fst g₀ s) hz'2
            simpa only [zPbZ, Φ₂, Category.assoc, pullback.lift_fst, pullback.lift_snd] using h1
    -- Step 3d: `h_π = Φ₂ ≫ pullback.snd g₀ s` is ÉTALE!
    have hh_π_et : Etale h_π := by
      have hfac : h_π = Φ₂ ≫ pullback.snd g₀ s := (pullback.lift_snd _ _ _).symm
      rw [hfac]
      have : Etale (pullback.snd g₀ s) := inferInstance
      infer_instance
    -- Step 3e: Prove `Etale Φ₁ : H ⟶ Y = pullback s' t` by factoring `Φ₁` as an open immersion
    -- `H ↪ H_full` followed by an étale map `H_full ⟶ Y` (base change of `π.a` along `Ψ₁ : yoneda.obj Y ⟶ R.space`)!
    let composeR_both := fun {S : Scheme.{u}} =>
      HodgeAtoms.Stack.composeR_both (R := R) (π := π) (S := S) hs ht
    have hY_st : (pullback.fst s' t ≫ p_π) ≫ s = (pullback.snd s' t) ≫ t := by
      rw [Category.assoc]; exact pullback.condition
    let Ψ₁ : yoneda.obj Y ⟶ R.space :=
      yonedaHomOfObj (composeR_both (pullback.fst s' t ≫ p_π) (pullback.snd s' t) hY_st)
    have hΨ₁_eval : ∀ (T : Scheme.{u}) (y : T ⟶ Y),
        (R.equiv (op T)).obj (mkPresheafObj (Ψ₁.app (op T) y)) ≅
          (R.equiv (op T)).obj (mkPresheafObj (composeR_both
            (y ≫ pullback.fst s' t ≫ p_π) (y ≫ pullback.snd s' t) (by
              rw [Category.assoc y (pullback.fst s' t ≫ p_π) s,
                Category.assoc y (pullback.snd s' t) t, hY_st]))) :=
      fun T y => composeR_both_natural hs ht (pullback.fst s' t ≫ p_π) (pullback.snd s' t) hY_st y
    have hiff_both : ∀ {T : Scheme.{u}} (r₁ r₀ r : T ⟶ π.U)
        (hrt : r₁ ≫ t = r₀ ≫ t) (hst : r₁ ≫ s = r ≫ t),
        (π.a.app (op T) r = composeR_invLeft r₁ r₀ hrt) ↔
        (π.a.app (op T) r₀ = composeR_both r₁ r hst) :=
      composeR_iff_both hs ht
    let H_full : Scheme.{u} := hr.pullback Ψ₁
    let hf_Y : H_full ⟶ Y := hr.snd Ψ₁
    let hf_π : H_full ⟶ π.U := yoneda.preimage (hr.fst Ψ₁)
    have hhf_Y_et : Etale hf_Y := π.isEtaleAtlas.etale_snd Ψ₁
    have hhf_t : hf_π ≫ t = hf_Y ≫ pullback.fst s' t ≫ p_Z' ≫ i' := by
      have hw1 : yoneda.map hf_π ≫ π.a = yoneda.map hf_Y ≫ Ψ₁ := by
        rw [yoneda.map_preimage]; exact hr.w Ψ₁
      have hΨ₁_fst : Ψ₁ ≫ R.toSource = yoneda.map (pullback.fst s' t ≫ p_Z' ≫ i') := by
        rw [yonedaHomOfObj_comp, ← yonedaHomOfObj_yoneda]
        congr 1
        have := R.isEquivalence (op Y)
        have h1 : R.toSource.app (op Y) (composeR_both _ _ hY_st) =
            pt (yoneda.obj A.U) ((R.equiv (op Y)).obj (mkPresheafObj (π.a.app (op Y) (pullback.fst s' t ≫ p_π)))).fst :=
          (R.toSource_app _ _).trans
            (hom_eq (yoneda.obj A.U) ((R.equiv (op Y)).asEquivalence.counitIso.app _).hom.fst)
        exact h1.trans ((hR_fst (op Y) _).trans (by rw [Category.assoc, pullback.condition]))
      apply yoneda.map_injective
      rw [Functor.map_comp, ht, ← Category.assoc, hw1, Category.assoc, hΨ₁_fst, ← Functor.map_comp]
    let hf_W' : H_full ⟶ W' := pullback.lift hf_π (hf_Y ≫ pullback.fst s' t ≫ p_Z') (by
      simpa only [Category.assoc] using hhf_t)
    -- Show `H ≅ pullback hf_W' j₀` over `Y`!
    have hΦ₁_lift_comm : yoneda.map (h_pb ≫ r₀Z) ≫ π.a = yoneda.map Φ₁ ≫ Ψ₁ := by
      ext c m
      change π.a.app c (m ≫ h_pb ≫ r₀Z) = Ψ₁.app c (m ≫ Φ₁)
      have hcomp_t : (m ≫ h_pb ≫ r₁Z) ≫ t = (m ≫ h_pb ≫ r₀Z) ≫ t := by
        rw [Category.assoc m (h_pb ≫ r₁Z) t, Category.assoc h_pb r₁Z t, hrtZ]
        simp only [Category.assoc]
      have hcomp_st : (m ≫ h_pb ≫ r₁Z) ≫ s = (m ≫ h_π) ≫ t := by
        rw [Category.assoc m h_π t, hh_t]; dsimp only [r₁Z, s']; simp only [Category.assoc]
      have hL : π.a.app c (m ≫ h_π) = composeR_invLeft (m ≫ h_pb ≫ r₁Z) (m ≫ h_pb ≫ r₀Z) hcomp_t := by
        have hw_m : π.a.app c (m ≫ h_π) = Φ.app c (m ≫ h_pb) :=
          congrArg (fun φ : yoneda.obj H ⟶ R.space => φ.app c m) hh_w
        rw [hw_m]
        exact hR_obj_eq (hΦ_eval c.unop (m ≫ h_pb))
      have hR := (hiff_both _ _ _ hcomp_t hcomp_st).mp hL
      have hR2 : Ψ₁.app c (m ≫ Φ₁) = composeR_both (m ≫ h_pb ≫ r₁Z) (m ≫ h_π) hcomp_st := by
        have h1 := hR_obj_eq (hΨ₁_eval c.unop (m ≫ Φ₁))
        have hfst1 : (m ≫ Φ₁) ≫ pullback.fst s' t ≫ p_π = m ≫ h_pb ≫ r₁Z := by
          dsimp only [Φ₁, r₁Z]; rw [Category.assoc, pullback.lift_fst_assoc, Category.assoc]
        have hsnd1 : (m ≫ Φ₁) ≫ pullback.snd s' t = m ≫ h_π := by
          dsimp only [Φ₁]; rw [Category.assoc, pullback.lift_snd]
        exact h1.trans (by simp only [hfst1, hsnd1])
      exact hR.trans hR2.symm
    let jH : H ⟶ H_full := yoneda.preimage ((hr.isPullback Ψ₁).lift
      (yoneda.map (h_pb ≫ r₀Z)) (yoneda.map Φ₁) hΦ₁_lift_comm)
    have hjH_Y : jH ≫ hf_Y = Φ₁ := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage]
      exact (hr.isPullback Ψ₁).lift_snd _ _ hΦ₁_lift_comm
    have hjH_π : jH ≫ hf_π = h_pb ≫ r₀Z := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage]
      exact (hr.isPullback Ψ₁).lift_fst _ _ hΦ₁_lift_comm
    have hjH_W' : jH ≫ hf_W' = (h_pb ≫ pullback.snd p_Z' q₀) ≫ j₀ := by
      apply pullback.hom_ext
      · dsimp only [hf_W', p_π]
        rw [Category.assoc, pullback.lift_fst, hjH_π]
        dsimp only [r₀Z, p_π]; simp only [Category.assoc]
      · dsimp only [hf_W', p_Z']
        rw [Category.assoc, pullback.lift_snd, ← Category.assoc jH, hjH_Y]
        dsimp only [Φ₁]
        rw [pullback.lift_fst_assoc, Category.assoc h_pb, pullback.condition,
          Category.assoc, Category.assoc, hj₀_Z']
    have hjH_open : IsOpenImmersion jH := by
      -- Show `jH` is an isomorphism onto `pullback hf_W' j₀ ⟶ H_full`!
      let H_sub := pullback hf_W' j₀
      let toSub : H ⟶ H_sub := pullback.lift jH (h_pb ≫ pullback.snd p_Z' q₀) hjH_W'
      -- Build inverse `H_sub ⟶ H` via `hr.isPullback Φ`!
      let q_full : H_sub ⟶ H_full := pullback.fst hf_W' j₀
      let q_W₀ : H_sub ⟶ W₀.toScheme := pullback.snd hf_W' j₀
      let q_W' : H_sub ⟶ W' := q_full ≫ hf_Y ≫ pullback.fst s' t
      let q_π : H_sub ⟶ π.U := q_full ≫ hf_Y ≫ pullback.snd s' t
      have hq_Z' : q_W' ≫ p_Z' = q_W₀ ≫ q₀ := by
        have h1 : q_full ≫ hf_W' ≫ p_Z' = q_W₀ ≫ j₀ ≫ p_Z' := by
          rw [← Category.assoc, pullback.condition, Category.assoc]
        rw [hj₀_Z'] at h1
        dsimp only [hf_W', p_Z', q_W'] at h1 ⊢
        simpa only [pullback.lift_snd, Category.assoc] using h1
      let q_PbZ : H_sub ⟶ PbZ := pullback.lift q_W' q_W₀ hq_Z'
      have hq_comm : yoneda.map q_π ≫ π.a = yoneda.map q_PbZ ≫ Φ := by
        ext c m
        change π.a.app c (m ≫ q_π) = Φ.app c (m ≫ q_PbZ)
        have h1 : (m ≫ q_PbZ) ≫ r₁Z = m ≫ q_W' ≫ p_π := by
          dsimp only [q_PbZ, r₁Z]; rw [Category.assoc, pullback.lift_fst_assoc]
        have h2 : (m ≫ q_PbZ) ≫ r₀Z = m ≫ q_full ≫ hf_π := by
          have hw' : q_full ≫ hf_π = q_W₀ ≫ j₀ ≫ p_π := by
            have := congrArg (· ≫ p_π) (pullback.condition (f := hf_W') (g := j₀))
            dsimp only [hf_W', p_π, q_full, q_W₀] at this ⊢
            simpa only [Category.assoc, pullback.lift_fst] using this
          dsimp only [q_PbZ, r₀Z]
          rw [Category.assoc, pullback.lift_snd_assoc, hw']
        have hrt_m : (m ≫ q_W' ≫ p_π) ≫ t = (m ≫ q_full ≫ hf_π) ≫ t := by
          rw [← h1, ← h2, Category.assoc (m ≫ q_PbZ) r₁Z t, Category.assoc (m ≫ q_PbZ) r₀Z t, hrtZ]
        have hst_m : (m ≫ q_W' ≫ p_π) ≫ s = (m ≫ q_π) ≫ t := by
          dsimp only [q_W', q_π]; rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
          exact congrArg (fun k => m ≫ q_full ≫ hf_Y ≫ k) pullback.condition
        have hR : π.a.app c (m ≫ q_full ≫ hf_π) = composeR_both (m ≫ q_W' ≫ p_π) (m ≫ q_π) hst_m := by
          have hw1 : π.a.app c (m ≫ q_full ≫ hf_π) = Ψ₁.app c (m ≫ q_full ≫ hf_Y) := by
            have hwf := congrArg (fun φ : yoneda.obj H_full ⟶ R.space => φ.app c (m ≫ q_full))
              (show yoneda.map hf_π ≫ π.a = yoneda.map hf_Y ≫ Ψ₁ by rw [yoneda.map_preimage]; exact hr.w Ψ₁)
            change π.a.app c ((m ≫ q_full) ≫ hf_π) = Ψ₁.app c ((m ≫ q_full) ≫ hf_Y) at hwf
            simpa only [Category.assoc] using hwf
          rw [hw1]
          have hEv := hR_obj_eq (hΨ₁_eval c.unop (m ≫ q_full ≫ hf_Y))
          simpa only [q_W', q_π, Category.assoc] using hEv
        have hL := (hiff_both _ _ _ hrt_m hst_m).mpr hR
        have hPhi := hR_obj_eq (hΦ_eval c.unop (m ≫ q_PbZ))
        rw [hPhi]
        simpa only [h1, h2] using hL
      let fromSub : H_sub ⟶ H := yoneda.preimage ((hr.isPullback Φ).lift
        (yoneda.map q_π) (yoneda.map q_PbZ) hq_comm)
      have hfrom_π : fromSub ≫ h_π = q_π := by
        apply yoneda.map_injective
        rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage]
        exact (hr.isPullback Φ).lift_fst _ _ hq_comm
      have hfrom_pb : fromSub ≫ h_pb = q_PbZ := by
        apply yoneda.map_injective
        rw [Functor.map_comp, yoneda.map_preimage]
        exact (hr.isPullback Φ).lift_snd _ _ hq_comm
      let eSub : H ≅ H_sub :=
        { hom := toSub
          inv := fromSub
          hom_inv_id := by
            apply yoneda.map_injective
            apply (hr.isPullback Φ).hom_ext
            · rw [← yoneda.map_preimage (hr.fst Φ), ← Functor.map_comp, ← Functor.map_comp]
              change yoneda.map ((toSub ≫ fromSub) ≫ h_π) = yoneda.map (𝟙 H ≫ h_π)
              rw [Category.assoc, hfrom_π, Category.id_comp]
              dsimp only [toSub, q_π, q_full]
              rw [pullback.lift_fst_assoc, ← Category.assoc jH, hjH_Y, pullback.lift_snd]
            · rw [← Functor.map_comp, ← Functor.map_comp]
              change yoneda.map ((toSub ≫ fromSub) ≫ h_pb) = yoneda.map (𝟙 H ≫ h_pb)
              rw [Category.assoc, hfrom_pb, Category.id_comp]
              congr 1
              apply pullback.hom_ext
              · dsimp only [toSub, q_PbZ, q_W', q_full]
                rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, ← Category.assoc jH,
                  hjH_Y, pullback.lift_fst]
              · dsimp only [toSub, q_PbZ, q_W₀]
                rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
          inv_hom_id := by
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
              apply yoneda.map_injective
              apply (hr.isPullback Ψ₁).hom_ext
              · rw [← yoneda.map_preimage (hr.fst Ψ₁), ← Functor.map_comp, ← Functor.map_comp]
                change yoneda.map ((fromSub ≫ jH) ≫ hf_π) = yoneda.map (q_full ≫ hf_π)
                rw [Category.assoc, hjH_π, ← Category.assoc, hfrom_pb]
                congr 1
                dsimp only [q_PbZ, r₀Z]
                rw [pullback.lift_snd_assoc]
                have := congrArg (· ≫ p_π) (pullback.condition (f := hf_W') (g := j₀))
                dsimp only [hf_W', p_π, q_full, q_W₀] at this ⊢
                simpa only [Category.assoc, pullback.lift_fst] using this.symm
              · rw [← Functor.map_comp, ← Functor.map_comp]
                change yoneda.map ((fromSub ≫ jH) ≫ hf_Y) = yoneda.map (q_full ≫ hf_Y)
                rw [Category.assoc, hjH_Y]
                congr 1
                apply pullback.hom_ext
                · dsimp only [Φ₁]; rw [Category.assoc, pullback.lift_fst, ← Category.assoc,
                    hfrom_pb, pullback.lift_fst]; rfl
                · dsimp only [Φ₁]; rw [Category.assoc, pullback.lift_snd, hfrom_π]; rfl
            · rw [Category.assoc, pullback.lift_snd, Category.id_comp, ← Category.assoc,
                hfrom_pb, pullback.lift_snd] }
      have hjH_eq : jH = eSub.hom ≫ pullback.fst hf_W' j₀ := (pullback.lift_fst _ _ _).symm
      have : IsIso eSub.hom := Iso.isIso_hom eSub
      have : IsOpenImmersion (pullback.fst hf_W' j₀) := inferInstance
      rw [hjH_eq]
      infer_instance
    have hΦ₁_et : Etale Φ₁ := by rw [← hjH_Y]; infer_instance
    -- Step 3f: Let `O := Set.range Φ₁ ⊆ Y = pullback s' t` and apply Helper 2!
    have hΦ₁_open : IsOpen (Set.range Φ₁) := by
      have : UniversallyOpen Φ₁ := inferInstance
      simpa [Set.image_univ] using Φ₁.isOpenMap Set.univ isOpen_univ
    let O : Y.Opens := ⟨Set.range Φ₁, hΦ₁_open⟩
    let Φ₁' : H ⟶ O.toScheme := IsOpenImmersion.lift O.ι Φ₁ (by rw [Scheme.Opens.range_ι]; exact le_rfl)
    have hΦ₁'_ι : Φ₁' ≫ O.ι = Φ₁ := IsOpenImmersion.lift_fac _ _ _
    have hΦ₁'_et : Etale Φ₁' := by
      have : Etale (Φ₁' ≫ O.ι) := by rw [hΦ₁'_ι]; exact hΦ₁_et
      exact Etale.of_comp Φ₁' O.ι
    have hΦ₁'_su : Surjective Φ₁' := ⟨fun ⟨y, h, hy⟩ =>
      ⟨h, O.ι.injective (by
        change (Φ₁' ≫ O.ι) h = y
        rw [hΦ₁'_ι]
        exact hy)⟩⟩
    have hO_snd_et : Etale (O.ι ≫ pullback.snd s' t) := by
      have hcomp : Φ₁' ≫ O.ι ≫ pullback.snd s' t = h_π := by
        rw [← Category.assoc, hΦ₁'_ι, pullback.lift_snd]
      have : Etale (Φ₁' ≫ O.ι ≫ pullback.snd s' t) := by rw [hcomp]; exact hh_π_et
      have : LocallyOfFinitePresentation (O.ι ≫ pullback.snd s' t) := inferInstance
      exact Etale.of_comp_surjective Φ₁' (O.ι ≫ pullback.snd s' t)
    have hO_fst_su : Surjective (O.ι ≫ pullback.fst s' t) := by
      have hcomp : Φ₁' ≫ O.ι ≫ pullback.fst s' t = h_pb ≫ pullback.fst p_Z' q₀ := by
        rw [← Category.assoc, hΦ₁'_ι, pullback.lift_fst]
      have : Surjective (pullback.fst p_Z' q₀) := inferInstance
      have hsu : Surjective (Φ₁' ≫ O.ι ≫ pullback.fst s' t) := by rw [hcomp]; infer_instance
      exact ⟨fun x => let ⟨h, hh⟩ := hsu.surj x; ⟨Φ₁' h, hh⟩⟩
    exact etale_of_open_etale_flat_pullback s' t O hO_fst_su hO_snd_et
  -- Step 4: Deduce `IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap' i' ≫ A.map)`!
  exact ⟨Z', hz'₀, etale_locus_descent_step4 hX A R π s t hs ht Z'.toScheme i' hs'_et⟩

end HodgeAtoms.Stack
