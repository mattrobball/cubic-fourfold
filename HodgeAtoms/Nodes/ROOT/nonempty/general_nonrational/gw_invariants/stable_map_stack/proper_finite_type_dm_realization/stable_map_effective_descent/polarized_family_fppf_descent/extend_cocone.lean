module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.HilbertGraph

universe w

/-- Cartesian squares over a family of schemes indexed by the arrows of a sieve on `S`: if the
members of an fppf covering family in the sieve carry compatible Cartesian squares to a scheme
`C` over `S`, then every arrow of the sieve does, compatibly with the transition maps. -/
@[blueprint "cartesian_cocone_extend_fppf"]
theorem exists_cartesian_cocone_of_fppf_cover {S C : Scheme.{0}} (π : C ⟶ S) (R : Sieve S)
    (X : R.arrows.category → Scheme.{0}) (p : ∀ i, X i ⟶ i.obj.left)
    (c : ∀ {i j : R.arrows.category} (_ : i ⟶ j), X i ⟶ X j)
    (sq : ∀ {i j : R.arrows.category} (w : i ⟶ j), IsPullback (c w) (p i) (p j) w.hom.left)
    (c_comp : ∀ {i j k : R.arrows.category} (w : i ⟶ j) (w' : j ⟶ k),
      c (w ≫ w') = c w ≫ c w')
    {α : Type w} (I : α → R.arrows.category)
    (hI : Sieve.ofArrows (fun n => (I n).obj.left) (fun n => (I n).obj.hom) ∈
      Scheme.fppfTopology S)
    (a : ∀ n, X (I n) ⟶ C)
    (ha : ∀ n, IsPullback (a n) (p (I n)) π (I n).obj.hom)
    (hab : ∀ ⦃k : R.arrows.category⦄ (n m : α) (u : k ⟶ I n) (v : k ⟶ I m),
      c u ≫ a n = c v ≫ a m) :
    ∃ b : ∀ i, X i ⟶ C, (∀ i, IsPullback (b i) (p i) π i.obj.hom) ∧
      ∀ {i j : R.arrows.category} (w : i ⟶ j), c w ≫ b j = b i := by
  set Q : Sieve S := Sieve.ofArrows (fun n => (I n).obj.left) (fun n => (I n).obj.hom) with hQdef
  have hsheaf : ∀ Z : Scheme.{0}, Presieve.IsSheaf Scheme.fppfTopology (yoneda.obj Z) :=
    fun _ => GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have hfac : ∀ k : R.arrows.category, Q k.obj.hom → ∃ n, Nonempty (k ⟶ I n) := by
    intro k hk
    obtain ⟨n, g, hg⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hk
    exact ⟨n, ⟨ObjectProperty.homMk (Over.homMk g hg.symm)⟩⟩
  have hφ₀ : ∀ k : R.arrows.category, Q k.obj.hom →
      ∃ f : X k ⟶ C, ∀ n (u : k ⟶ I n), f = c u ≫ a n := by
    intro k hk
    obtain ⟨n, ⟨u⟩⟩ := hfac k hk
    exact ⟨c u ≫ a n, fun m v => hab n m u v⟩
  choose φ hφ using hφ₀
  have φ_comp : ∀ ⦃k k' : R.arrows.category⦄ (w : k ⟶ k') (hk : Q k.obj.hom)
      (hk' : Q k'.obj.hom), c w ≫ φ k' hk' = φ k hk := by
    intro k k' w hk hk'
    obtain ⟨n, ⟨u⟩⟩ := hfac k' hk'
    rw [hφ k' hk' n u, hφ k hk n (w ≫ u), c_comp, Category.assoc]
  have φ_cart : ∀ (k : R.arrows.category) (hk : Q k.obj.hom),
      IsPullback (φ k hk) (p k) π k.obj.hom := by
    intro k hk
    obtain ⟨n, ⟨u⟩⟩ := hfac k hk
    rw [hφ k hk n u]
    have h := (sq u).paste_horiz (ha n)
    rwa [Over.w u.hom] at h
  -- the arrow of the sieve obtained by restricting `i` along `j`, and its map to `i`
  let r : ∀ (i : R.arrows.category) {Y : Scheme.{0}} (_ : Y ⟶ i.obj.left), R.arrows.category :=
    fun i Y j => ⟨Over.mk (j ≫ i.obj.hom), R.downward_closed i.property j⟩
  let rι : ∀ (i : R.arrows.category) {Y : Scheme.{0}} (j : Y ⟶ i.obj.left), r i j ⟶ i :=
    fun i Y j => ObjectProperty.homMk (Over.homMk j rfl)
  have hloc : ∀ (i : R.arrows.category) {Z : Scheme.{0}} (f g : X i ⟶ Z),
      (∀ (k : R.arrows.category) (v : k ⟶ i), Q k.obj.hom → c v ≫ f = c v ≫ g) → f = g := by
    intro i Z f g H
    have hM : Sieve.pullback (p i) (Sieve.pullback i.obj.hom Q) ∈ Scheme.fppfTopology (X i) :=
      Scheme.fppfTopology.pullback_stable _ (Scheme.fppfTopology.pullback_stable _ hI)
    refine (hsheaf Z _ hM).isSeparatedFor.ext fun Y t ht => ?_
    change t ≫ f = t ≫ g
    have hs : t ≫ p i = 𝟙 Y ≫ (rι i (t ≫ p i)).hom.left := (Category.id_comp _).symm
    have hk : Q (r i (t ≫ p i)).obj.hom := by
      change Q ((t ≫ p i) ≫ i.obj.hom)
      rw [Category.assoc]
      simpa only [Sieve.pullback_apply, Category.assoc] using ht
    have H' := H _ (rι i (t ≫ p i)) hk
    have hlift := (sq (rι i (t ≫ p i))).lift_fst t (𝟙 Y) hs
    calc t ≫ f = (sq (rι i (t ≫ p i))).lift t (𝟙 Y) hs ≫ c (rι i (t ≫ p i)) ≫ f := by
          rw [reassoc_of% hlift]
      _ = (sq (rι i (t ≫ p i))).lift t (𝟙 Y) hs ≫ c (rι i (t ≫ p i)) ≫ g := by rw [H']
      _ = t ≫ g := by rw [reassoc_of% hlift]
  have hb₀ : ∀ i : R.arrows.category, ∃ b : X i ⟶ C,
      ∀ (k : R.arrows.category) (v : k ⟶ i) (hk : Q k.obj.hom), c v ≫ b = φ k hk := by
    intro i
    have hM : Sieve.pullback (p i) (Sieve.pullback i.obj.hom Q) ∈ Scheme.fppfTopology (X i) :=
      Scheme.fppfTopology.pullback_stable _ (Scheme.fppfTopology.pullback_stable _ hI)
    set M := Sieve.pullback (p i) (Sieve.pullback i.obj.hom Q) with hMdef
    have hgood : ∀ {Y : Scheme.{0}} (t : Y ⟶ X i), M t → Q (r i (t ≫ p i)).obj.hom := by
      intro Y t ht
      change Q ((t ≫ p i) ≫ i.obj.hom)
      rw [Category.assoc]
      simpa only [hMdef, Sieve.pullback_apply, Category.assoc] using ht
    have hs : ∀ {Y : Scheme.{0}} (t : Y ⟶ X i),
        t ≫ p i = 𝟙 Y ≫ (rι i (t ≫ p i)).hom.left := fun _ => (Category.id_comp _).symm
    let s : ∀ {Y : Scheme.{0}} (t : Y ⟶ X i), Y ⟶ X (r i (t ≫ p i)) :=
      fun {Y} t => (sq (rι i (t ≫ p i))).lift t (𝟙 Y) (hs t)
    have s_fst : ∀ {Y : Scheme.{0}} (t : Y ⟶ X i), s t ≫ c (rι i (t ≫ p i)) = t :=
      fun t => (sq (rι i (t ≫ p i))).lift_fst _ _ _
    have s_snd : ∀ {Y : Scheme.{0}} (t : Y ⟶ X i), s t ≫ p (r i (t ≫ p i)) = 𝟙 Y :=
      fun t => (sq (rι i (t ≫ p i))).lift_snd _ _ _
    let x : Presieve.FamilyOfElements (yoneda.obj C) M.arrows :=
      fun Y t ht => s t ≫ φ (r i (t ≫ p i)) (hgood t ht)
    have hx : x.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro Y Z t g ht
      change s (g ≫ t) ≫ φ _ (hgood (g ≫ t) (M.downward_closed ht g)) =
        g ≫ s t ≫ φ _ (hgood t ht)
      let u : r i ((g ≫ t) ≫ p i) ⟶ r i (t ≫ p i) :=
        ObjectProperty.homMk (Over.homMk g (by
          change g ≫ (t ≫ p i) ≫ i.obj.hom = ((g ≫ t) ≫ p i) ≫ i.obj.hom
          simp only [Category.assoc]))
      have hu : u ≫ rι i (t ≫ p i) = rι i ((g ≫ t) ≫ p i) := by
        apply ObjectProperty.hom_ext
        apply Over.OverMorphism.ext
        change g ≫ t ≫ p i = (g ≫ t) ≫ p i
        rw [Category.assoc]
      have hsu : s (g ≫ t) ≫ c u = g ≫ s t := by
        apply (sq (rι i (t ≫ p i))).hom_ext
        · rw [Category.assoc, ← c_comp, hu, s_fst, Category.assoc, s_fst]
        · refine (Category.assoc _ _ _).trans
            ((congrArg (s (g ≫ t) ≫ ·) (sq u).w).trans ?_)
          refine (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ u.hom.left) (s_snd (g ≫ t))).trans ?_)
          refine (Category.id_comp _).trans ?_
          exact ((Category.assoc _ _ _).trans
            ((congrArg (g ≫ ·) (s_snd t)).trans (Category.comp_id _))).symm
      rw [← φ_comp u (hgood (g ≫ t) (M.downward_closed ht g)) (hgood t ht), reassoc_of% hsu]
    refine ⟨(hsheaf C M hM).amalgamate x hx, fun k v hk => ?_⟩
    have ht : M (c v) := by
      change Q ((c v ≫ p i) ≫ i.obj.hom)
      have hw : (c v ≫ p i) ≫ i.obj.hom = p k ≫ k.obj.hom := by
        rw [(sq v).w, Category.assoc, Over.w v.hom]
      rw [hw]
      exact Q.downward_closed hk (p k)
    have hglue := (hsheaf C M hM).valid_glue hx (c v) ht
    change c v ≫ (hsheaf C M hM).amalgamate x hx = s (c v) ≫ φ _ (hgood (c v) ht) at hglue
    rw [hglue]
    let u : r i (c v ≫ p i) ⟶ k :=
      ObjectProperty.homMk (Over.homMk (p k) (by
        change p k ≫ k.obj.hom = (c v ≫ p i) ≫ i.obj.hom
        rw [(sq v).w, Category.assoc, Over.w v.hom]))
    have hu : u ≫ v = rι i (c v ≫ p i) := by
      apply ObjectProperty.hom_ext
      apply Over.OverMorphism.ext
      exact (sq v).w.symm
    have hsu : s (c v) ≫ c u = 𝟙 (X k) := by
      apply (sq v).hom_ext
      · rw [Category.assoc, ← c_comp, hu, s_fst, Category.id_comp]
      · rw [Category.assoc, (sq u).w, reassoc_of% (s_snd (c v)), Category.id_comp]
        rfl
    rw [← φ_comp u (hgood (c v) ht) hk, reassoc_of% hsu]
  choose b hb using hb₀
  refine ⟨b, fun i => ?_, fun {i j} v => ?_⟩
  swap
  · refine hloc i _ _ fun k u hk => ?_
    rw [← Category.assoc, ← c_comp, hb j k (u ≫ v) hk, hb i k u hk]
  have comm : b i ≫ π = p i ≫ i.obj.hom := by
    refine hloc i _ _ fun k v hk => ?_
    rw [reassoc_of% (hb i k v hk), (φ_cart k hk).w, reassoc_of% (sq v).w, Over.w v.hom]
  -- morphisms into `X i` are determined by their two composites
  have uniq : ∀ {T : Scheme.{0}} (m m' : T ⟶ X i), m ≫ b i = m' ≫ b i → m ≫ p i = m' ≫ p i →
      m = m' := by
    intro T m m' hmb hmp
    have hN : Sieve.pullback (m ≫ p i) (Sieve.pullback i.obj.hom Q) ∈ Scheme.fppfTopology T :=
      Scheme.fppfTopology.pullback_stable _ (Scheme.fppfTopology.pullback_stable _ hI)
    refine (hsheaf (X i) _ hN).isSeparatedFor.ext fun Z g hg => ?_
    change g ≫ m = g ≫ m'
    have hk : Q (r i (g ≫ m ≫ p i)).obj.hom := by
      change Q ((g ≫ m ≫ p i) ≫ i.obj.hom)
      simpa only [Sieve.pullback_apply, Category.assoc] using hg
    let v := rι i (g ≫ m ≫ p i)
    have h₁ : (g ≫ m) ≫ p i = 𝟙 Z ≫ v.hom.left := by
      rw [Category.assoc]
      exact (Category.id_comp _).symm
    have h₂ : (g ≫ m') ≫ p i = 𝟙 Z ≫ v.hom.left := by
      rw [Category.assoc, ← hmp]
      exact (Category.id_comp _).symm
    have e₁ := (sq v).lift_fst (g ≫ m) (𝟙 Z) h₁
    have e₂ := (sq v).lift_fst (g ≫ m') (𝟙 Z) h₂
    have hn : (sq v).lift (g ≫ m) (𝟙 Z) h₁ = (sq v).lift (g ≫ m') (𝟙 Z) h₂ := by
      apply (φ_cart _ hk).hom_ext
      · rw [← hb i _ v hk, reassoc_of% e₁, reassoc_of% e₂, hmb]
      · rw [(sq v).lift_snd, (sq v).lift_snd]
    rw [← e₁, ← e₂, hn]
  refine IsPullback.mk' comm (fun T m m' h₁ h₂ => uniq m m' h₁ h₂) fun T f y hfy => ?_
  have hN : Sieve.pullback y (Sieve.pullback i.obj.hom Q) ∈ Scheme.fppfTopology T :=
    Scheme.fppfTopology.pullback_stable _ (Scheme.fppfTopology.pullback_stable _ hI)
  set N := Sieve.pullback y (Sieve.pullback i.obj.hom Q) with hNdef
  have hex : ∀ {Z : Scheme.{0}} (g : Z ⟶ T), N g →
      ∃ e : Z ⟶ X i, e ≫ b i = g ≫ f ∧ e ≫ p i = g ≫ y := by
    intro Z g hg
    have hk : Q (r i (g ≫ y)).obj.hom := by
      change Q ((g ≫ y) ≫ i.obj.hom)
      simpa only [hNdef, Sieve.pullback_apply, Category.assoc] using hg
    let v := rι i (g ≫ y)
    have hl : (g ≫ f) ≫ π = 𝟙 Z ≫ (r i (g ≫ y)).obj.hom := by
      rw [Category.assoc, hfy, ← Category.assoc]
      exact (Category.id_comp _).symm
    refine ⟨(φ_cart _ hk).lift (g ≫ f) (𝟙 Z) hl ≫ c v, ?_, ?_⟩
    · rw [Category.assoc, hb i _ v hk, (φ_cart _ hk).lift_fst]
    · rw [Category.assoc, (sq v).w, reassoc_of% ((φ_cart _ hk).lift_snd (g ≫ f) (𝟙 Z) hl)]
      rfl
  let e : ∀ (Z : Scheme.{0}) (g : Z ⟶ T), N g → (Z ⟶ X i) :=
    fun _ g hg => Classical.choose (hex g hg)
  have heb : ∀ (Z : Scheme.{0}) (g : Z ⟶ T) (hg : N g), e Z g hg ≫ b i = g ≫ f :=
    fun _ g hg => (Classical.choose_spec (hex g hg)).1
  have hep : ∀ (Z : Scheme.{0}) (g : Z ⟶ T) (hg : N g), e Z g hg ≫ p i = g ≫ y :=
    fun _ g hg => (Classical.choose_spec (hex g hg)).2
  let x : Presieve.FamilyOfElements (yoneda.obj (X i)) N.arrows := fun Z g hg => e Z g hg
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro Y Z g h hg
    change e Z (h ≫ g) (N.downward_closed hg h) = h ≫ e Y g hg
    refine uniq _ _ ?_ ?_
    · exact (heb _ _ (N.downward_closed hg h)).trans ((Category.assoc _ _ _).trans
        ((congrArg (h ≫ ·) (heb _ g hg)).symm.trans (Category.assoc _ _ _).symm))
    · exact (hep _ _ (N.downward_closed hg h)).trans ((Category.assoc _ _ _).trans
        ((congrArg (h ≫ ·) (hep _ g hg)).symm.trans (Category.assoc _ _ _).symm))
  have hglue : ∀ {Z : Scheme.{0}} (g : Z ⟶ T) (hg : N g),
      g ≫ (hsheaf (X i) N hN).amalgamate x hx = e _ g hg := fun g hg =>
    (hsheaf (X i) N hN).valid_glue hx g hg
  refine ⟨(hsheaf (X i) N hN).amalgamate x hx, ?_, ?_⟩
  · refine (hsheaf C N hN).isSeparatedFor.ext fun Z g hg => ?_
    change g ≫ (hsheaf (X i) N hN).amalgamate x hx ≫ b i = g ≫ f
    exact (reassoc_of% (hglue g hg)) (b i) |>.trans (heb _ g hg)
  · refine (hsheaf i.obj.left N hN).isSeparatedFor.ext fun Z g hg => ?_
    change g ≫ (hsheaf (X i) N hN).amalgamate x hx ≫ p i = g ≫ y
    exact (reassoc_of% (hglue g hg)) (p i) |>.trans (hep _ g hg)

end HodgeAtoms.HilbertGraph
