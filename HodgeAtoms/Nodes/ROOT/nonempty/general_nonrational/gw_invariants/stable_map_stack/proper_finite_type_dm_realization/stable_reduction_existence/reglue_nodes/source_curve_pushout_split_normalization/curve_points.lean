module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import TauCeti.AlgebraicGeometry.Morphisms.Immersion

public section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace

universe u

namespace HodgeAtoms.Stack

/-- Over a reduced scheme, a section is determined by its pullbacks along a jointly surjective
family of morphisms. -/
theorem eq_of_app_eq_of_jointly_surjective {X : Scheme.{u}} [IsReduced X] {ι : Type*}
    {Y : ι → Scheme.{u}} (ν : ∀ i, Y i ⟶ X) (hsurj : ∀ x : X, ∃ i y, ν i y = x)
    (W : X.Opens) (s s' : Γ(X, W)) (h : ∀ i, ((ν i).app W).hom s = ((ν i).app W).hom s') :
    s = s' := by
  rw [← sub_eq_zero]
  refine (basicOpen_eq_bot_iff _).mp ?_
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨i, y, rfl⟩ := hsurj x
  have hy : y ∈ ν i ⁻¹ᵁ X.basicOpen (s - s') := hx
  have h0 : ((ν i).app W).hom (s - s') = 0 := by rw [map_sub, h i, sub_self]
  rw [Scheme.preimage_basicOpen, h0, Scheme.basicOpen_zero] at hy
  exact hy.elim

/-- A jointly surjective finite family of quasi-compact morphisms to a reduced scheme is
jointly epimorphic. -/
theorem hom_ext_of_jointly_surjective {X : Scheme.{u}} [IsReduced X] {ι : Type u} [Finite ι]
    {Y : ι → Scheme.{u}} (ν : ∀ i, Y i ⟶ X) [∀ i, QuasiCompact (ν i)]
    (hsurj : ∀ x : X, ∃ i y, ν i y = x) {Z : Scheme.{u}} (f g : X ⟶ Z)
    (h : ∀ i, ν i ≫ f = ν i ≫ g) : f = g := by
  let p := Sigma.desc ν
  have : Surjective p := ⟨fun x => by
    obtain ⟨i, y, hy⟩ := hsurj x
    exact ⟨Sigma.ι Y i y, by rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]; exact hy⟩⟩
  have : QuasiCompact p := by
    refine ⟨fun U hU hUc => ?_⟩
    have hpre : p ⁻¹' U = ⋃ i, Sigma.ι Y i '' (ν i ⁻¹' U) := by
      have happ : ∀ i y, p (Sigma.ι Y i y) = ν i y := fun i y => by
        rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      constructor
      · intro hz
        obtain ⟨i, y, rfl⟩ : ∃ i y, Sigma.ι Y i y = z := by
          obtain ⟨⟨i, y⟩, h⟩ := (sigmaMk Y).surjective z
          exact ⟨i, y, by rw [← h, sigmaMk_mk]⟩
        exact ⟨i, y, by rwa [happ] at hz, rfl⟩
      · rintro ⟨i, y, hy, rfl⟩
        rwa [happ]
    rw [hpre]
    exact isCompact_iUnion fun i =>
      (QuasiCompact.isCompact_preimage (f := ν i) U hU hUc).image (Sigma.ι Y i).continuous
  have : IsSchemeTheoreticallyDominant p :=
    (isSchemeTheoreticallyDominant_iff_isDominant p).mpr inferInstance
  have hp : p ≫ f = p ≫ g := Sigma.hom_ext _ _ fun i => by simp [p, h i]
  obtain ⟨l, hl, -⟩ := Scheme.Hom.existsUnique_lift_of_surjective_of_isSchemeTheoreticallyDominant
    (equalizer.ι f g) (𝟙 X) p (equalizer.lift p hp) (by simp)
  have := congrArg (· ≫ f) hl
  have := congrArg (· ≫ g) hl
  simp only [Category.assoc, Category.id_comp] at *
  rw [equalizer.condition] at *
  simp_all

/-- A function on the spectrum of a field, pulled back from `b` along a point, is nonzero
exactly when the point lies in the locus where `b` is invertible. -/
theorem appLE_ne_zero_iff {K : Type u} [Field K] {P : Scheme.{u}} (q : Spec (.of K) ⟶ P)
    (V : P.Opens) (e : ⊤ ≤ q ⁻¹ᵁ V) (b : Γ(P, V)) :
    (q.appLE V ⊤ e ≫ (Scheme.ΓSpecIso (.of K)).hom).hom b ≠ 0 ↔
      q (IsLocalRing.closedPoint K) ∈ P.basicOpen b := by
  set c := (q.appLE V ⊤ e).hom b with hc
  have h1 : (q.appLE V ⊤ e ≫ (Scheme.ΓSpecIso (.of K)).hom).hom b =
      (Scheme.ΓSpecIso (.of K)).hom.hom c := rfl
  have h2 : (Spec (.of K)).basicOpen c = q ⁻¹ᵁ P.basicOpen b := by
    rw [hc, Scheme.basicOpen_appLE, top_inf_eq]
  have h3 : (Scheme.ΓSpecIso (.of K)).hom.hom c ≠ 0 ↔ IsUnit c := by
    rw [← isUnit_iff_ne_zero]
    exact isUnit_map_iff (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv c
  rw [h1, h3]
  constructor
  · intro hu
    have h4 : IsLocalRing.closedPoint K ∈ (Spec (.of K)).basicOpen c := by
      rw [Scheme.basicOpen_of_isUnit _ hu]
      trivial
    rw [h2] at h4
    exact h4
  · intro hm
    have h4 : (Spec (.of K)).basicOpen c = ⊤ := by
      rw [h2, eq_top_iff]
      intro t _
      change q t ∈ P.basicOpen b
      rwa [Subsingleton.elim t (IsLocalRing.closedPoint K)]
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, Scheme.basicOpen_zero] at h4
      have : IsLocalRing.closedPoint K ∈ (⊥ : (Spec (.of K)).Opens) := h4 ▸ trivial
      exact this.elim
    have : IsUnit ((Scheme.ΓSpecIso (.of K)).hom.hom c) := by
      rw [isUnit_iff_ne_zero]
      intro h0
      apply hc0
      apply (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.injective
      rw [map_zero]
      exact h0
    exact (isUnit_map_iff (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv c).mp this

/-- Over an open set of smooth points, where the maps of the family are open immersions with
disjoint images covering it, any family of sections upstairs comes from one section. -/
theorem exists_app_eq_of_le_of_isOpenImmersion {X : Scheme.{u}} {ι : Type*}
    {Y : ι → Scheme.{u}} (ν : ∀ i, Y i ⟶ X) (U : X.Opens)
    [hopen : ∀ i, IsOpenImmersion ((ν i ⁻¹ᵁ U).ι ≫ ν i)]
    (hinj : ∀ i i' y y', ν i y = ν i' y' → ν i y ∈ U → i = i')
    (hsurj : ∀ x : X, ∃ i y, ν i y = x) (W : X.Opens) (hW : W ≤ U)
    (t : ∀ i, Γ(Y i, ν i ⁻¹ᵁ W)) :
    ∃ s : Γ(X, W), ∀ i, ((ν i).app W).hom s = t i := by
  let k : ∀ i, (ν i ⁻¹ᵁ U).toScheme ⟶ X := fun i => (ν i ⁻¹ᵁ U).ι ≫ ν i
  have : ∀ i, IsOpenImmersion (k i) := hopen
  let V : ∀ i, (ν i ⁻¹ᵁ U).toScheme.Opens := fun i => (ν i ⁻¹ᵁ U).ι ⁻¹ᵁ (ν i ⁻¹ᵁ W)
  have hV : ∀ i, V i = k i ⁻¹ᵁ W := fun i => rfl
  let T : ∀ i, X.Opens := fun i => k i ''ᵁ V i
  have hTW : ∀ i, T i ≤ W := fun i => by
    rintro x ⟨y, hy, rfl⟩
    exact hy
  have hcover : W ≤ iSup T := by
    intro x hx
    obtain ⟨i, y, rfl⟩ := hsurj x
    refine Opens.mem_iSup.mpr ⟨i, ?_⟩
    exact ⟨⟨y, hW hx⟩, hx, rfl⟩
  let σ : ∀ i, Γ((ν i ⁻¹ᵁ U).toScheme, V i) := fun i =>
    ((ν i ⁻¹ᵁ U).ι.app (ν i ⁻¹ᵁ W)).hom (t i)
  let sf : ∀ i, Γ(X, T i) := fun i => ((k i).appIso (V i)).inv.hom (σ i)
  have hdisj : ∀ i j, i ≠ j → T i ⊓ T j = ⊥ := by
    intro i j hij
    rw [eq_bot_iff]
    rintro x ⟨⟨y, hy, hyx⟩, ⟨y', hy', hy'x⟩⟩
    refine (hij (hinj i j y.1 y'.1 (hyx.trans hy'x.symm) ?_)).elim
    have h0 : ν i y.1 ∈ W := hy
    exact hW h0
  have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.1 T sf := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · have : Subsingleton Γ(X, T i ⊓ T j) := by
        rw [hdisj i j hij]
        infer_instance
      exact Subsingleton.elim (α := Γ(X, T i ⊓ T j)) _ _
  obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' T W (fun i => homOfLE (hTW i)) hcover sf hcomp
  refine ⟨s, fun i => ?_⟩
  have hinjι : Function.Injective ((ν i ⁻¹ᵁ U).ι.app (ν i ⁻¹ᵁ W)).hom := by
    have hle : ν i ⁻¹ᵁ W ≤ (ν i ⁻¹ᵁ U).ι.opensRange := by
      rw [Scheme.Opens.opensRange_ι]
      exact fun y hy => hW hy
    have := (ν i ⁻¹ᵁ U).ι.isIso_app (ν i ⁻¹ᵁ W) hle
    exact (ConcreteCategory.bijective_of_isIso ((ν i ⁻¹ᵁ U).ι.app (ν i ⁻¹ᵁ W))).injective
  apply hinjι
  change ((k i).app W).hom s = σ i
  have h1 : (k i).app W = X.presheaf.map (homOfLE (hTW i)).op ≫ (k i).app (T i) ≫
      (ν i ⁻¹ᵁ U).toScheme.presheaf.map
        (homOfLE (show V i ≤ k i ⁻¹ᵁ T i from ((k i).preimage_image_eq (V i)).ge)).op := by
    rw [(k i).naturality_assoc, ← Functor.map_comp]
    symm
    refine (congrArg ((k i).app W ≫ ·) ?_).trans (Category.comp_id _)
    exact (congrArg (ν i ⁻¹ᵁ U).toScheme.presheaf.map (Subsingleton.elim _ (𝟙 _))).trans
      (CategoryTheory.Functor.map_id _ _)
  have h2 : ((k i).app W).hom s =
      ((ν i ⁻¹ᵁ U).toScheme.presheaf.map
        (homOfLE (show V i ≤ k i ⁻¹ᵁ T i from ((k i).preimage_image_eq (V i)).ge)).op).hom
        (((k i).app (T i)).hom ((X.presheaf.map (homOfLE (hTW i)).op).hom s)) := by
    rw [h1]
    rfl
  have h3 : (X.presheaf.map (homOfLE (hTW i)).op).hom s = sf i := hs i
  rw [h2, h3]
  have h4 := (k i).appIso_inv_app (V i)
  have h5 : ((k i).app (T i)).hom (sf i) =
      ((ν i ⁻¹ᵁ U).toScheme.presheaf.map
        (eqToHom ((k i).preimage_image_eq (V i))).op).hom (σ i) := by
    have := congrArg (fun φ => φ.hom (σ i)) h4
    exact this
  rw [h5, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rw [show ((eqToHom ((k i).preimage_image_eq (V i))).op ≫
      (homOfLE (show V i ≤ k i ⁻¹ᵁ T i from ((k i).preimage_image_eq (V i)).ge)).op) = 𝟙 _
    from Subsingleton.elim _ _, CategoryTheory.Functor.map_id]
  rfl

/-- Over a reduced scheme, a family of sections upstairs that locally comes from below comes
from one section. -/
theorem exists_app_eq_of_locally {X : Scheme.{u}} [IsReduced X] {ι : Type*}
    {Y : ι → Scheme.{u}} (ν : ∀ i, Y i ⟶ X) (hsurj : ∀ x : X, ∃ i y, ν i y = x) (W : X.Opens)
    (t : ∀ i, Γ(Y i, ν i ⁻¹ᵁ W))
    (hloc : ∀ x ∈ W, ∃ (U : X.Opens) (hU : U ≤ W), x ∈ U ∧ ∃ a : Γ(X, U), ∀ i,
      ((ν i).app U).hom a =
        ((Y i).presheaf.map (homOfLE ((ν i).preimage_mono hU)).op).hom (t i)) :
    ∃ s : Γ(X, W), ∀ i, ((ν i).app W).hom s = t i := by
  choose U hU hxU a ha using hloc
  have hnat : ∀ (i : ι) {V V' : X.Opens} (h : V ≤ V') (b : Γ(X, V')),
      ((ν i).app V).hom ((X.presheaf.map (homOfLE h).op).hom b) =
        ((Y i).presheaf.map (homOfLE ((ν i).preimage_mono h)).op).hom (((ν i).app V').hom b) :=
    fun i V V' h b => ConcreteCategory.congr_hom ((ν i).naturality (homOfLE h).op) b
  have hres : ∀ (i : ι) {V V' V'' : (Y i).Opens} (h : V ≤ V') (h' : V' ≤ V'')
      (b : Γ(Y i, V'')),
      ((Y i).presheaf.map (homOfLE h).op).hom (((Y i).presheaf.map (homOfLE h').op).hom b) =
        ((Y i).presheaf.map (homOfLE (h.trans h')).op).hom b := fun i V V' V'' h h' b => by
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  let T : W → X.Opens := fun x => U x.1 x.2
  let sf : ∀ x : W, Γ(X, T x) := fun x => a x.1 x.2
  have hcover : W ≤ iSup T := fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxU x hx⟩
  have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.1 T sf := by
    intro x y
    change (X.presheaf.map (homOfLE (inf_le_left : T x ⊓ T y ≤ T x)).op).hom (sf x) =
      (X.presheaf.map (homOfLE (inf_le_right : T x ⊓ T y ≤ T y)).op).hom (sf y)
    refine eq_of_app_eq_of_jointly_surjective ν hsurj _ _ _ fun i => ?_
    rw [hnat, hnat, ha, ha, hres, hres]
  obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' T W (fun x => homOfLE (hU x.1 x.2)) hcover
    sf hcomp
  refine ⟨s, fun i => ?_⟩
  refine (Y i).sheaf.eq_of_locally_eq' (fun x : W => ν i ⁻¹ᵁ T x) (ν i ⁻¹ᵁ W)
    (fun x => homOfLE ((ν i).preimage_mono (hU x.1 x.2))) (fun y hy => ?_) _ _ fun x => ?_
  · exact Opens.mem_iSup.mpr ⟨⟨_, hy⟩, hxU _ hy⟩
  · change ((Y i).presheaf.map (homOfLE ((ν i).preimage_mono (hU x.1 x.2))).op).hom
        (((ν i).app W).hom s) =
      ((Y i).presheaf.map (homOfLE ((ν i).preimage_mono (hU x.1 x.2))).op).hom (t i)
    rw [← hnat i (hU x.1 x.2)]
    have : (X.presheaf.map (homOfLE (hU x.1 x.2)).op).hom s = sf x := hs x
    rw [this]
    exact ha x.1 x.2 i

end HodgeAtoms.Stack
