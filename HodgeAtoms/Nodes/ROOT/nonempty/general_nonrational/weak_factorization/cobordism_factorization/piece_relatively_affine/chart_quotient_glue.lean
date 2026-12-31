module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.AlgebraicGeometry.AffineScheme
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.local_on_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.torus_affine_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chart_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.modObjRestrict_invariantOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.whiskerLeft_open_immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.Restrict

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- The function of the chart map `h ≫ U.toSpecΓ ≫ Spec φ` given by an element of the ring. -/
private theorem appTop_chart {Z X : Scheme.{0}} (U : X.Opens) {R : CommRingCat.{0}}
    (φ : R →+* Γ(X, U)) (h : Z ⟶ U.toScheme) (e : ⊤ ≤ (h ≫ U.ι) ⁻¹ᵁ U) (r : R) :
    (h ≫ U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso R).inv r) =
      (h ≫ U.ι).appLE U ⊤ e (φ r) := by
  have h1 : (Scheme.ΓSpecIso R).inv ≫ (U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)).appTop =
      CommRingCat.ofHom φ ≫ U.topIso.inv := by
    rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.Opens.toSpecΓ_appTop,
      Iso.inv_hom_id_assoc]
  have h2 : U.topIso.inv ≫ h.appTop = (h ≫ U.ι).appLE U ⊤ e := by
    have h3 : U.topIso.inv = U.ι.appLE U ⊤ (by simp) := by
      rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
      rfl
    have h5 : h.appTop = h.appLE ⊤ ⊤ le_top := by
      rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
      rfl
    rw [h3, h5]
    exact Scheme.Hom.appLE_comp_appLE h U.ι U ⊤ ⊤ _ le_top
  have h4 : (Scheme.ΓSpecIso R).inv ≫
      (h ≫ U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)).appTop =
      CommRingCat.ofHom φ ≫ (h ≫ U.ι).appLE U ⊤ e := by
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, h1, Category.assoc, h2]
  exact ConcreteCategory.congr_hom h4 r

/-- Pullback of functions along an open immersion from an open contained in its image to the whole
source is injective. -/
private theorem appLE_top_injective {Z X : Scheme.{0}} (k : Z ⟶ X) [IsOpenImmersion k]
    (V : X.Opens) (hV : V ≤ k.opensRange) (e : ⊤ ≤ k ⁻¹ᵁ V) :
    Function.Injective (k.appLE V ⊤ e) := by
  have h1 : IsIso (k.app V) := k.isIso_app V hV
  have h2 : k ⁻¹ᵁ V = ⊤ := top_le_iff.mp e
  have h3 : IsIso (homOfLE e) := ⟨homOfLE h2.le, rfl, rfl⟩
  have h4 : IsIso (k.appLE V ⊤ e) := by
    rw [Scheme.Hom.appLE]
    infer_instance
  exact (ConcreteCategory.bijective_of_isIso (k.appLE V ⊤ e)).1

/-- The gluing theorem `exists_chartQuotient` for a scheme over `S` given as an object of the slice
category. -/
private theorem exists_chartQuotient_aux {S : Scheme.{0}} (X : Over S)
    [ModObj (splitTorusOver S (Fin 1)).X X] {Y Z : Scheme.{0}} (p : X.left ⟶ Y) (y : Y ⟶ S)
    (hp : p ≫ y = X.hom) (z : Z ⟶ Y) {I : Type} (U : I → X.left.Opens) (V : X.left.Opens)
    (hV : V = ⨆ i, U i)
    (hVinv : (snd (splitTorusOver S (Fin 1)).X X).left ⁻¹ᵁ V ≤
      (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := X)).left ⁻¹ᵁ V)
    (hUinv : ∀ i, (snd (splitTorusOver S (Fin 1)).X X).left ⁻¹ᵁ U i ≤
      (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := X)).left ⁻¹ᵁ U i)
    (hUaff : ∀ i, IsAffineOpen (U i))
    (R : I → CommRingCat.{0}) (j : ∀ i, Spec (R i) ⟶ Z) [∀ i, IsOpenImmersion (j i)]
    (hj : ∀ w : Z, ∃ i c, j i c = w)
    (φ : ∀ i, R i →+* Γ(X.left, U i)) (hφ : ∀ i, Function.Injective (φ i))
    (hrange : ∀ i (g : Γ(X.left, U i)), g ∈ Set.range (φ i) ↔
      (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := X)).left.appLE (U i)
          ((snd (splitTorusOver S (Fin 1)).X X).left ⁻¹ᵁ U i) (hUinv i) g =
        (snd (splitTorusOver S (Fin 1)).X X).left.appLE (U i)
          ((snd (splitTorusOver S (Fin 1)).X X).left ⁻¹ᵁ U i) le_rfl g)
    (hz : ∀ i, ((U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ i)) ≫ j i) ≫ z = (U i).ι ≫ p)
    (hagree : ∀ i k,
      X.left.homOfLE (inf_le_left : U i ⊓ U k ≤ U i) ≫
          (U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ i)) ≫ j i =
        X.left.homOfLE (inf_le_right : U i ⊓ U k ≤ U k) ≫
          (U k).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ k)) ≫ j k)
    (hpre : ∀ i k, ((U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ i)) ≫ j i) ⁻¹ᵁ
      (j k).opensRange = (U i).ι ⁻¹ᵁ U k) :
    ∃ q : Over.mk (V.ι ≫ X.hom) ⟶ Over.mk (z ≫ y),
      q.left ≫ z = V.ι ≫ p ∧
      (∀ i (h : U i ≤ V), IsPullback (X.left.homOfLE h)
        ((U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ i))) q.left (j i)) ∧
      ∃ act : ModObj (splitTorusOver S (Fin 1)).X (Over.mk (V.ι ≫ X.hom)),
        act.smul ≫ (Over.homMk V.ι rfl : Over.mk (V.ι ≫ X.hom) ⟶ X) =
          ((splitTorusOver S (Fin 1)).X ◁
              (Over.homMk V.ι rfl : Over.mk (V.ι ≫ X.hom) ⟶ X)) ≫
            ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := X) ∧
        ∃ hq : act.smul ≫ q = snd (splitTorusOver S (Fin 1)).X (Over.mk (V.ι ≫ X.hom)) ≫ q,
          affineGoodQuotient (splitTorusOver S (Fin 1)).X (Over.mk (V.ι ≫ X.hom))
            (Over.mk (z ≫ y)) act q hq := by
  let G := (splitTorusOver S (Fin 1)).X
  have hUV : ∀ i, U i ≤ V := fun i => (le_iSup U i).trans hV.ge
  obtain ⟨π, hπ, hπO⟩ := exists_hom_of_opens_family U V hV
    (fun i => (U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ i)) ≫ j i) hagree
    (fun k => (j k).opensRange) hpre
  have hπz : π ≫ z = V.ι ≫ p := by
    refine homOfLE_hom_ext_of_forall_mem V _ _ fun w hw => ?_
    rw [hV] at hw
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hw
    refine ⟨U i, hUV i, hi, ?_⟩
    rw [← Category.assoc, hπ, hz, ← Category.assoc, Scheme.homOfLE_ι]
  let q : Over.mk (V.ι ≫ X.hom) ⟶ Over.mk (z ≫ y) := Over.homMk π (by
    change π ≫ z ≫ y = V.ι ≫ X.hom
    rw [reassoc_of% hπz, hp])
  have hpb : ∀ i (h : U i ≤ V), IsPullback (X.left.homOfLE h)
      ((U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ i))) π (j i) := fun i h =>
    isPullback_of_opensRange_eq_preimage _ _ _ _ (by rw [hπ, Category.assoc])
      (by rw [hπO, Scheme.opensRange_homOfLE])
  obtain ⟨act, iV, hiV, -, hact⟩ := modObjRestrict_invariantOpen G X V hVinv
  obtain rfl : iV = Over.homMk V.ι rfl := Over.OverMorphism.ext hiV
  refine ⟨q, hπz, hpb, act, hact, ?_⟩
  choose actU κX hκX hmodU hactU using fun i =>
    modObjRestrict_invariantOpen G X (U i) (hUinv i)
  let P : I → Over S := fun i => Over.mk ((U i).ι ≫ X.hom)
  let N : I → Over S := fun i => Over.mk (j i ≫ z ≫ y)
  let κ : ∀ i, P i ⟶ Over.mk (V.ι ≫ X.hom) := fun i =>
    Over.homMk (X.left.homOfLE (hUV i)) (by
      change X.left.homOfLE (hUV i) ≫ V.ι ≫ X.hom = (U i).ι ≫ X.hom
      rw [Scheme.homOfLE_ι_assoc])
  have hmono : Mono (Over.homMk V.ι rfl : Over.mk (V.ι ≫ X.hom) ⟶ X) :=
    Over.mono_of_mono_left _
  have hκi : ∀ i, κ i ≫ (Over.homMk V.ι rfl : Over.mk (V.ι ≫ X.hom) ⟶ X) = κX i := fun i => by
    refine Over.OverMorphism.ext ?_
    rw [hκX]
    exact X.left.homOfLE_ι (hUV i)
  have hκ : ∀ i, (actU i).smul ≫ κ i = (G ◁ κ i) ≫ act.smul := fun i => by
    rw [← cancel_mono (Over.homMk V.ι rfl : Over.mk (V.ι ≫ X.hom) ⟶ X), Category.assoc, hκi,
      Category.assoc, hact, ← MonoidalCategory.whiskerLeft_comp_assoc, hκi]
    exact hactU i
  have hw : ∀ i, (U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ i)) ≫ j i ≫ z ≫ y =
      (U i).ι ≫ X.hom := fun i => by
    have h := congrArg (· ≫ y) (hz i)
    simp only [Category.assoc] at h
    rw [h, hp]
  let qi : ∀ i, P i ⟶ N i := fun i =>
    Over.homMk ((U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ i))) (by
      change ((U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ i))) ≫ j i ≫ z ≫ y =
        (U i).ι ≫ X.hom
      rw [Category.assoc]
      exact hw i)
  let jN : ∀ i, N i ⟶ Over.mk (z ≫ y) := fun i => Over.homMk (j i) (Category.assoc _ _ _).symm
  have hqj : ∀ i, qi i ≫ jN i = κ i ≫ q := fun i =>
    Over.OverMorphism.ext (hpb i (hUV i)).w.symm
  -- The torus action on each chart.
  have hopen : ∀ i, IsOpenImmersion (κX i).left := fun i => by
    rw [hκX]
    infer_instance
  have hrangeκ : ∀ i, Set.range (κX i).left = (U i : Set X.left) := fun i => by
    rw [hκX]
    exact (U i).range_ι
  have hgood : ∀ i, ∃ hq : (actU i).smul ≫ qi i = snd G (P i) ≫ qi i,
      affineGoodQuotient G (P i) (N i) (actU i) (qi i) hq := by
    intro i
    let := actU i
    have := hopen i
    have : IsAffine (P i).left := hUaff i
    have : IsAffine (N i).left := inferInstanceAs (IsAffine (Spec (R i)))
    let k : (G ⊗ P i).left ⟶ (G ⊗ X).left := (G ◁ κX i).left
    have hk : IsOpenImmersion k := (whiskerLeft_isOpenImmersion_range G (κX i)).1
    have hrk : (snd G X).left ⁻¹ᵁ U i ≤ k.opensRange := by
      intro w hw'
      refine (whiskerLeft_isOpenImmersion_range G (κX i)).2 w ?_
      rw [hrangeκ]
      exact hw'
    have ha : (actU i).smul.left ≫ (U i).ι =
        k ≫ (ModObj.smul (M := G) (X := X)).left :=
      (congrArg (fun f => (actU i).smul.left ≫ f) (hκX i)).symm.trans
        (congrArg Over.Hom.left (hactU i))
    have hb : (snd G (P i)).left ≫ (U i).ι = k ≫ (snd G X).left :=
      (congrArg (fun f => (snd G (P i)).left ≫ f) (hκX i)).symm.trans
        (congrArg Over.Hom.left (whiskerLeft_snd G (κX i)).symm)
    have ek : ⊤ ≤ k ⁻¹ᵁ ((snd G X).left ⁻¹ᵁ U i) := by
      have h1 : (k ≫ (snd G X).left) ⁻¹ᵁ U i = ⊤ := by
        rw [← hb]
        simp
      exact h1.ge
    have ea : ⊤ ≤ ((actU i).smul.left ≫ (U i).ι) ⁻¹ᵁ U i := by simp
    have eb : ⊤ ≤ ((snd G (P i)).left ≫ (U i).ι) ⁻¹ᵁ U i := by simp
    have hA : ∀ g : Γ(X.left, U i), ((actU i).smul.left ≫ (U i).ι).appLE (U i) ⊤ ea g =
        k.appLE ((snd G X).left ⁻¹ᵁ U i) ⊤ ek
          ((ModObj.smul (M := G) (X := X)).left.appLE (U i) _ (hUinv i) g) := fun g => by
      have h1 := Scheme.Hom.appLE_comp_appLE k (ModObj.smul (M := G) (X := X)).left (U i)
        ((snd G X).left ⁻¹ᵁ U i) ⊤ (hUinv i) ek
      refine Eq.trans ?_ (ConcreteCategory.congr_hom h1 g).symm
      congr 3
    have hB : ∀ g : Γ(X.left, U i), ((snd G (P i)).left ≫ (U i).ι).appLE (U i) ⊤ eb g =
        k.appLE ((snd G X).left ⁻¹ᵁ U i) ⊤ ek
          ((snd G X).left.appLE (U i) _ le_rfl g) := fun g => by
      have h1 := Scheme.Hom.appLE_comp_appLE k (snd G X).left (U i)
        ((snd G X).left ⁻¹ᵁ U i) ⊤ le_rfl ek
      refine Eq.trans ?_ (ConcreteCategory.congr_hom h1 g).symm
      congr 3
    have hq : (actU i).smul ≫ qi i = snd G (P i) ≫ qi i := by
      refine Over.OverMorphism.ext ?_
      change (actU i).smul.left ≫ (U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ i)) =
        (snd G (P i)).left ≫ (U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ i))
      refine ext_of_isAffine ?_
      rw [← cancel_epi (Scheme.ΓSpecIso (R i)).inv]
      ext r
      change (_ ≫ (U i).toSpecΓ ≫ _).appTop ((Scheme.ΓSpecIso (R i)).inv r) =
        (_ ≫ (U i).toSpecΓ ≫ _).appTop ((Scheme.ΓSpecIso (R i)).inv r)
      rw [appTop_chart (U i) (φ i) _ ea, appTop_chart (U i) (φ i) _ eb, hA, hB,
        (hrange i (φ i r)).mp ⟨r, rfl⟩]
    refine ⟨hq, ?_⟩
    have e1 : ⊤ ≤ (𝟙 (U i).toScheme ≫ (U i).ι) ⁻¹ᵁ U i := by simp
    have htop : ∀ r : R i, (qi i).left.appTop ((Scheme.ΓSpecIso (R i)).inv r) =
        (𝟙 (U i).toScheme ≫ (U i).ι).appLE (U i) ⊤ e1 (φ i r) := fun r => by
      have h := appTop_chart (U i) (φ i) (𝟙 _) e1 r
      rw [Category.id_comp] at h
      exact h
    have hιinj : Function.Injective ((𝟙 (U i).toScheme ≫ (U i).ι).appLE (U i) ⊤ e1) := by
      have : IsOpenImmersion (𝟙 (U i).toScheme ≫ (U i).ι) := by
        rw [Category.id_comp]
        infer_instance
      refine appLE_top_injective _ _ ?_ _
      simp
    have hsurj : ∀ t : Γ((N i).left, ⊤), ∃ r, (Scheme.ΓSpecIso (R i)).inv r = t := fun t =>
      ⟨(Scheme.ΓSpecIso (R i)).hom t,
        (Scheme.ΓSpecIso (R i)).hom_inv_id_apply t⟩
    refine affineGoodQuotient_of_splitTorus_invariants (P i) (N i) (qi i) hq ?_ ?_
    · intro t t' h
      obtain ⟨r, rfl⟩ := hsurj t
      obtain ⟨r', rfl⟩ := hsurj t'
      rw [htop, htop] at h
      rw [hφ i (hιinj h)]
    · intro g hg
      let g' : Γ(X.left, U i) := (U i).topIso.hom g
      have hg' : (𝟙 (U i).toScheme ≫ (U i).ι).appLE (U i) ⊤ e1 g' = g := by
        have h1 : (U i).topIso.inv = (𝟙 (U i).toScheme ≫ (U i).ι).appLE (U i) ⊤ e1 := by
          simp only [Category.id_comp]
          rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
          rfl
        rw [← h1]
        exact (U i).topIso.hom_inv_id_apply g
      have hmv : ∀ (a : (G ⊗ P i).left ⟶ (U i).toScheme) (e : ⊤ ≤ (a ≫ (U i).ι) ⁻¹ᵁ U i),
          a.appTop g = (a ≫ (U i).ι).appLE (U i) ⊤ e g' := by
        intro a e
        have h1 : (𝟙 (U i).toScheme ≫ (U i).ι).appLE (U i) ⊤ e1 ≫ a.appTop =
            (a ≫ (U i).ι).appLE (U i) ⊤ e := by
          have h5 : a.appTop = a.appLE ⊤ ⊤ le_top := by
            rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
            rfl
          rw [h5]
          refine (Scheme.Hom.appLE_comp_appLE a (𝟙 (U i).toScheme ≫ (U i).ι) (U i) ⊤ ⊤ e1
            le_top).trans ?_
          congr 1
        conv_lhs => rw [← hg']
        exact ConcreteCategory.congr_hom h1 g'
      have hinvg : g' ∈ Set.range (φ i) := by
        refine (hrange i g').mpr (appLE_top_injective k _ hrk ek ?_)
        rw [← hA, ← hB, ← hmv _ ea, ← hmv _ eb]
        exact hg
      obtain ⟨r, hr⟩ := hinvg
      refine ⟨(Scheme.ΓSpecIso (R i)).inv r, ?_⟩
      rw [htop, hr, hg']
  choose hqi hgoodi using hgood
  have hmod : ∀ i, let := actU i; IsModHom G (κ i) := fun i => by
    let := actU i
    exact ⟨hκ i⟩
  have hqinv : act.smul ≫ q = snd G (Over.mk (V.ι ≫ X.hom)) ≫ q := by
    have hop : ∀ i, IsOpenImmersion (κ i).left := fun i =>
      inferInstanceAs (IsOpenImmersion (X.left.homOfLE (hUV i)))
    let 𝒰 : (G ⊗ Over.mk (V.ι ≫ X.hom)).left.OpenCover :=
      Scheme.Cover.mkOfCovers I (fun i => (G ⊗ P i).left) (fun i => (G ◁ κ i).left)
        (fun w => by
          have hv : ((snd G (Over.mk (V.ι ≫ X.hom))).left w).1 ∈ V :=
            ((snd G (Over.mk (V.ι ≫ X.hom))).left w).2
          have hv' := hv
          conv at hv' => arg 1; rw [hV]
          obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hv'
          have := hop i
          refine ⟨i, (whiskerLeft_isOpenImmersion_range G (κ i)).2 w ?_⟩
          change _ ∈ Set.range (X.left.homOfLE (hUV i))
          have h1 : (snd G (Over.mk (V.ι ≫ X.hom))).left w ∈
              (X.left.homOfLE (hUV i)).opensRange := by
            rw [Scheme.opensRange_homOfLE]
            exact hi
          exact h1)
        (fun i => by
          have := hop i
          exact (whiskerLeft_isOpenImmersion_range G (κ i)).1)
    refine Over.OverMorphism.ext (𝒰.hom_ext _ _ fun i => ?_)
    change I at i
    have h : (G ◁ κ i) ≫ act.smul ≫ q = (G ◁ κ i) ≫ snd G (Over.mk (V.ι ≫ X.hom)) ≫ q := by
      rw [← Category.assoc, ← hκ, Category.assoc, ← hqj, ← Category.assoc, hqi,
        Category.assoc, hqj, whiskerLeft_snd_assoc]
    exact congrArg Over.Hom.left h
  refine ⟨hqinv, ?_⟩
  have : ∀ i, IsOpenImmersion (jN i).left := fun i => inferInstanceAs (IsOpenImmersion (j i))
  exact affineGoodQuotient_of_openCover G q hqinv P N actU qi hqi hgoodi κ hmod jN hj
    fun i => (hpb i (hUV i)).flip

/-- Gluing chart quotients. Let the rank-one split torus act on `X`, let `U i` be invariant affine
opens covering the invariant open `V`, and let `φ i : R i → Γ(X, U i)` be injective ring maps with
image the invariant functions. If the resulting chart maps `U i ⟶ Spec (R i) ⟶ Z` into open charts
`j i` of `Z` over `Y` cover `Z`, agree on overlaps, and pull the chart `j k` back to `U i ⊓ U k`,
then they glue to a morphism `V ⟶ Z` which is an affine good quotient. -/
@[blueprint "chart_quotient_glue"]
theorem exists_chartQuotient {S X : Scheme.{0}} (x : X ⟶ S)
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)] {Y Z : Scheme.{0}} (p : X ⟶ Y) (y : Y ⟶ S)
    (hp : p ≫ y = x) (z : Z ⟶ Y) {I : Type} (U : I → X.Opens) (V : X.Opens)
    (hV : V = ⨆ i, U i)
    (hVinv : (snd (splitTorusOver S (Fin 1)).X (Over.mk x)).left ⁻¹ᵁ V ≤
      (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x)).left ⁻¹ᵁ V)
    (hUinv : ∀ i, (snd (splitTorusOver S (Fin 1)).X (Over.mk x)).left ⁻¹ᵁ U i ≤
      (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x)).left ⁻¹ᵁ U i)
    (hUaff : ∀ i, IsAffineOpen (U i))
    (R : I → CommRingCat.{0}) (j : ∀ i, Spec (R i) ⟶ Z) [∀ i, IsOpenImmersion (j i)]
    (hj : ∀ w : Z, ∃ i c, j i c = w)
    (φ : ∀ i, R i →+* Γ(X, U i)) (hφ : ∀ i, Function.Injective (φ i))
    (hrange : ∀ i (g : Γ(X, U i)), g ∈ Set.range (φ i) ↔
      (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x)).left.appLE (U i)
          ((snd (splitTorusOver S (Fin 1)).X (Over.mk x)).left ⁻¹ᵁ U i) (hUinv i) g =
        (snd (splitTorusOver S (Fin 1)).X (Over.mk x)).left.appLE (U i)
          ((snd (splitTorusOver S (Fin 1)).X (Over.mk x)).left ⁻¹ᵁ U i) le_rfl g)
    (hz : ∀ i, ((U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ i)) ≫ j i) ≫ z = (U i).ι ≫ p)
    (hagree : ∀ i k,
      X.homOfLE (inf_le_left : U i ⊓ U k ≤ U i) ≫
          (U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ i)) ≫ j i =
        X.homOfLE (inf_le_right : U i ⊓ U k ≤ U k) ≫
          (U k).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ k)) ≫ j k)
    (hpre : ∀ i k, ((U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ i)) ≫ j i) ⁻¹ᵁ
      (j k).opensRange = (U i).ι ⁻¹ᵁ U k) :
    ∃ q : Over.mk (V.ι ≫ x) ⟶ Over.mk (z ≫ y),
      q.left ≫ z = V.ι ≫ p ∧
      (∀ i (h : U i ≤ V), IsPullback (X.homOfLE h)
        ((U i).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (φ i))) q.left (j i)) ∧
      ∃ act : ModObj (splitTorusOver S (Fin 1)).X (Over.mk (V.ι ≫ x)),
        act.smul ≫ (Over.homMk V.ι rfl : Over.mk (V.ι ≫ x) ⟶ Over.mk x) =
          ((splitTorusOver S (Fin 1)).X ◁
              (Over.homMk V.ι rfl : Over.mk (V.ι ≫ x) ⟶ Over.mk x)) ≫
            ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := Over.mk x) ∧
        ∃ hq : act.smul ≫ q = snd (splitTorusOver S (Fin 1)).X (Over.mk (V.ι ≫ x)) ≫ q,
          affineGoodQuotient (splitTorusOver S (Fin 1)).X (Over.mk (V.ι ≫ x))
            (Over.mk (z ≫ y)) act q hq :=
  exists_chartQuotient_aux (Over.mk x) p y hp z U V hV hVinv hUinv hUaff R j hj φ hφ hrange hz
    hagree hpre

end HodgeAtoms
