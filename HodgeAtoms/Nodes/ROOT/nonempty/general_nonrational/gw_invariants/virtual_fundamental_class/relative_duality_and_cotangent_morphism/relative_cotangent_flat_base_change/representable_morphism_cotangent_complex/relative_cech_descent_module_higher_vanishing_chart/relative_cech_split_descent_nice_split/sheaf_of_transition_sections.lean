module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.chart_functors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.lifted_topology_generated
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

variable {C : Type} [SmallCategory C] {X : Cᵒᵖ ⥤ AlgSpace.{u}}

/-- Groups of sections attached to the spaces over the members of a diagram of spaces, with a
pullback along maps of spaces and a transition along the maps of the diagram: both are additive,
functorial, and commute with one another; the transitions are bijective; and sections glue along
étale covering families. -/
structure TransitionSections (X : Cᵒᵖ ⥤ AlgSpace.{u}) where
  /-- The group of sections over a space lying over a member of the diagram. -/
  sec : ∀ (n : Cᵒᵖ) (T : AlgSpace.{u}), (T ⟶ X.obj n) → Type (u + 1)
  [group : ∀ n T q, AddCommGroup (sec n T q)]
  /-- Pullback of sections along a map of spaces. -/
  pull : ∀ {n : Cᵒᵖ} {T' T : AlgSpace.{u}} (t : T' ⟶ T) {q : T ⟶ X.obj n} {s : T' ⟶ X.obj n},
    t ≫ q = s → sec n T q → sec n T' s
  /-- Transition of sections along a map of the diagram. -/
  tr : ∀ {m n : Cᵒᵖ} (φ : m ⟶ n) {T : AlgSpace.{u}} (q : T ⟶ X.obj m) (q' : T ⟶ X.obj n),
    q ≫ X.map φ = q' → sec n T q' → sec m T q
  pull_add : ∀ {n : Cᵒᵖ} {T' T : AlgSpace.{u}} (t : T' ⟶ T) {q : T ⟶ X.obj n}
    {s : T' ⟶ X.obj n} (h : t ≫ q = s) (x y : sec n T q), pull t h (x + y) = pull t h x + pull t h y
  tr_add : ∀ {m n : Cᵒᵖ} (φ : m ⟶ n) {T : AlgSpace.{u}} (q : T ⟶ X.obj m) (q' : T ⟶ X.obj n)
    (h : q ≫ X.map φ = q') (x y : sec n T q'), tr φ q q' h (x + y) = tr φ q q' h x + tr φ q q' h y
  pull_id : ∀ {n : Cᵒᵖ} {T : AlgSpace.{u}} (q : T ⟶ X.obj n) (h : 𝟙 T ≫ q = q) (x : sec n T q),
    pull (𝟙 T) h x = x
  pull_comp : ∀ {n : Cᵒᵖ} {T'' T' T : AlgSpace.{u}} (t' : T'' ⟶ T') (t : T' ⟶ T)
    {q : T ⟶ X.obj n} {s : T' ⟶ X.obj n} {s' : T'' ⟶ X.obj n} (h : t ≫ q = s) (h' : t' ≫ s = s')
    (h'' : (t' ≫ t) ≫ q = s') (x : sec n T q), pull t' h' (pull t h x) = pull (t' ≫ t) h'' x
  tr_pull : ∀ {m n : Cᵒᵖ} (φ : m ⟶ n) {T T' : AlgSpace.{u}} (t : T' ⟶ T) (q : T ⟶ X.obj m)
    (q' : T ⟶ X.obj n) (h : q ≫ X.map φ = q') (s : T' ⟶ X.obj m) (s' : T' ⟶ X.obj n)
    (h₁ : t ≫ q = s) (h₂ : t ≫ q' = s') (h' : s ≫ X.map φ = s') (z : sec n T q'),
    tr φ s s' h' (pull t h₂ z) = pull t h₁ (tr φ q q' h z)
  tr_comp : ∀ {m n k : Cᵒᵖ} (φ : m ⟶ n) (ψ : n ⟶ k) (χ : m ⟶ k), φ ≫ ψ = χ →
    ∀ {T : AlgSpace.{u}} (q : T ⟶ X.obj m) (q' : T ⟶ X.obj n) (q'' : T ⟶ X.obj k)
      (h : q ≫ X.map φ = q') (h' : q' ≫ X.map ψ = q'') (h'' : q ≫ X.map χ = q'') (z : sec k T q''),
      tr χ q q'' h'' z = tr φ q q' h (tr ψ q' q'' h' z)
  tr_bijective : ∀ {m n : Cᵒᵖ} (φ : m ⟶ n) {T : AlgSpace.{u}} (q : T ⟶ X.obj m)
    (q' : T ⟶ X.obj n) (h : q ≫ X.map φ = q'), Function.Bijective (tr φ q q' h)
  glue : ∀ {n : Cᵒᵖ} {T : AlgSpace.{u}} (q : T ⟶ X.obj n), ∀ R ∈ etaleSpaceCoverings T,
    ∀ x : ∀ ⦃T' : AlgSpace.{u}⦄ (t : T' ⟶ T), R t → sec n T' (t ≫ q),
      (∀ ⦃T₁ T₂ Z : AlgSpace.{u}⦄ (t₁ : T₁ ⟶ T) (t₂ : T₂ ⟶ T) (h₁ : R t₁) (h₂ : R t₂)
        (g₁ : Z ⟶ T₁) (g₂ : Z ⟶ T₂), g₁ ≫ t₁ = g₂ ≫ t₂ → ∀ (s : Z ⟶ X.obj n)
          (e₁ : g₁ ≫ t₁ ≫ q = s) (e₂ : g₂ ≫ t₂ ≫ q = s),
            pull g₁ e₁ (x t₁ h₁) = pull g₂ e₂ (x t₂ h₂)) →
      ∃! z : sec n T q, ∀ ⦃T' : AlgSpace.{u}⦄ (t : T' ⟶ T) (ht : R t), pull t rfl z = x t ht

namespace TransitionSections

attribute [instance] TransitionSections.group

variable (S : TransitionSections X)

/-- Restriction of sections along an arrow of the site of all charts. -/
private def restr {a b : SimplicialSpaceEtaleSite X ⊤} (r : a ⟶ b) :
    S.sec b.obj.right b.obj.left b.obj.hom →+ S.sec a.obj.right a.obj.left a.obj.hom where
  toFun x := S.tr r.hom.right a.obj.hom (r.hom.left ≫ b.obj.hom) r.hom.w.symm
    (S.pull r.hom.left rfl x)
  map_zero' := by
    have h : ∀ {A B : Type (u + 1)} [AddCommGroup A] [AddCommGroup B] (f : A → B)
        (_ : ∀ x y, f (x + y) = f x + f y), f 0 = 0 := fun f hf => by simpa using hf 0 0
    exact h (fun x => S.tr r.hom.right a.obj.hom (r.hom.left ≫ b.obj.hom) r.hom.w.symm
      (S.pull r.hom.left rfl x)) fun x y => (congrArg _ (S.pull_add _ _ x y)).trans (S.tr_add _ _ _ _ _ _)
  map_add' x y := (congrArg _ (S.pull_add _ _ x y)).trans (S.tr_add _ _ _ _ _ _)

private theorem restr_apply {a b : SimplicialSpaceEtaleSite X ⊤} (r : a ⟶ b)
    (x : S.sec b.obj.right b.obj.left b.obj.hom) :
    S.restr r x = S.tr r.hom.right a.obj.hom (r.hom.left ≫ b.obj.hom) r.hom.w.symm
      (S.pull r.hom.left rfl x) := by
  rfl

/-- The transition along an identity does nothing. -/
private theorem tr_id {n : Cᵒᵖ} {T : AlgSpace.{u}} (q : T ⟶ X.obj n) (h : q ≫ X.map (𝟙 n) = q)
    (z : S.sec n T q) : S.tr (𝟙 n) q q h z = z :=
  (S.tr_bijective (𝟙 n) q q h).1 (S.tr_comp (𝟙 n) (𝟙 n) (𝟙 n) (Category.id_comp _) q q q h h h z).symm

private theorem restr_id (a : SimplicialSpaceEtaleSite X ⊤)
    (x : S.sec a.obj.right a.obj.left a.obj.hom) : S.restr (𝟙 a) x = x := by
  have h : ∀ {T : AlgSpace.{u}} {n : Cᵒᵖ} (q s : T ⟶ X.obj n) (hs : 𝟙 T ≫ q = s)
      (e : q ≫ X.map (𝟙 n) = s) (x : S.sec n T q), S.tr (𝟙 n) q s e (S.pull (𝟙 T) hs x) = x := by
    intro T n q s hs e x
    obtain rfl : q = s := (Category.id_comp q).symm.trans hs
    rw [S.pull_id, S.tr_id]
  exact h a.obj.hom _ rfl _ x

private theorem restr_comp {a b c : SimplicialSpaceEtaleSite X ⊤} (r : a ⟶ b) (r' : b ⟶ c)
    (x : S.sec c.obj.right c.obj.left c.obj.hom) :
    S.restr (r ≫ r') x = S.restr r (S.restr r' x) := by
  have key : ∀ {k n m : Cᵒᵖ} {T T' T'' : AlgSpace.{u}} (φ : m ⟶ n) (ψ : n ⟶ k) (t' : T'' ⟶ T')
      (t : T' ⟶ T) (q : T ⟶ X.obj k) (s : T' ⟶ X.obj n) (p : T'' ⟶ X.obj m)
      (h : s ≫ X.map ψ = t ≫ q) (h' : p ≫ X.map φ = t' ≫ s)
      (h'' : p ≫ X.map (φ ≫ ψ) = (t' ≫ t) ≫ q) (x : S.sec k T q),
      S.tr (φ ≫ ψ) p ((t' ≫ t) ≫ q) h'' (S.pull (t' ≫ t) rfl x) =
        S.tr φ p (t' ≫ s) h' (S.pull t' rfl (S.tr ψ s (t ≫ q) h (S.pull t rfl x))) := by
    intro k n m T T' T'' φ ψ t' t q s p h h' h'' x
    have e : (t' ≫ s) ≫ X.map ψ = (t' ≫ t) ≫ q :=
      (Category.assoc _ _ _).trans ((congrArg (t' ≫ ·) h).trans (Category.assoc _ _ _).symm)
    rw [S.tr_comp φ ψ _ rfl p (t' ≫ s) _ h' e h'',
      ← S.pull_comp t' t rfl (Category.assoc _ _ _).symm rfl x,
      S.tr_pull ψ t' s (t ≫ q) h (t' ≫ s) _ rfl _ e]
  exact key r.hom.right r'.hom.right r.hom.left r'.hom.left c.obj.hom b.obj.hom a.obj.hom
    r'.hom.w.symm r.hom.w.symm _ x

/-- The presheaf of sections on the site of all charts. -/
private def presheaf : (SimplicialSpaceEtaleSite X ⊤)ᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj a := AddCommGrpCat.of (S.sec a.unop.obj.right a.unop.obj.left a.unop.obj.hom)
  map r := AddCommGrpCat.ofHom (S.restr r.unop)
  map_id a := by
    ext x
    exact S.restr_id a.unop x
  map_comp r r' := by
    ext x
    exact S.restr_comp r'.unop r.unop x

/-- The arrow of charts given by a map of spaces and a map of indices. -/
private def chartArrow {a b : SimplicialSpaceEtaleSite X ⊤} (l : a.obj.left ⟶ b.obj.left)
    (r : a.obj.right ⟶ b.obj.right) (w : l ≫ b.obj.hom = a.obj.hom ≫ X.map r) : a ⟶ b :=
  ObjectProperty.homMk { left := l, right := r, w := w }

private theorem chartArrow_ext {a b : SimplicialSpaceEtaleSite X ⊤} {f g : a ⟶ b}
    (h : f.hom.left = g.hom.left) (h' : f.hom.right = g.hom.right) : f = g := by
  apply ObjectProperty.hom_ext
  exact CommaMorphism.ext h h'

/-- The chart with the same index given by a map to the space of a chart. -/
private abbrev over (a : SimplicialSpaceEtaleSite X ⊤) {V : AlgSpace.{u}} (t : V ⟶ a.obj.left) :
    SimplicialSpaceEtaleSite X ⊤ :=
  ⟨⟨V, a.obj.right, t ≫ a.obj.hom⟩, trivial⟩

private theorem id_square {T : AlgSpace.{u}} {n : Cᵒᵖ} {T' : AlgSpace.{u}} (g : T' ⟶ T)
    (q : T ⟶ X.obj n) (s : T' ⟶ X.obj n) (h : g ≫ q = s) : g ≫ q = s ≫ X.map (𝟙 n) := by
  rw [X.map_id, Category.comp_id, h]

private abbrev overHom (a : SimplicialSpaceEtaleSite X ⊤) {V : AlgSpace.{u}}
    (t : V ⟶ a.obj.left) : over a t ⟶ a :=
  chartArrow t (𝟙 _) (id_square t a.obj.hom _ rfl)

private theorem tr_id_pull {n : Cᵒᵖ} {T T' : AlgSpace.{u}} (g : T' ⟶ T) (q : T ⟶ X.obj n)
    (s : T' ⟶ X.obj n) (h : g ≫ q = s) (h' : s ≫ X.map (𝟙 n) = g ≫ q) (z : S.sec n T q) :
    S.tr (𝟙 n) s (g ≫ q) h' (S.pull g rfl z) = S.pull g h z := by
  subst h
  exact S.tr_id _ _ _

private theorem restr_overHom (a : SimplicialSpaceEtaleSite X ⊤) {V : AlgSpace.{u}}
    (t : V ⟶ a.obj.left) (z : S.sec a.obj.right a.obj.left a.obj.hom) :
    S.restr (overHom a t) z = S.pull t rfl z :=
  S.tr_id_pull t a.obj.hom _ rfl _ z

/-- Sections glue along the covering sieves of the site of all charts. -/
private theorem existsUnique_restr {a : SimplicialSpaceEtaleSite X ⊤} (U : Sieve a)
    (hU : U ∈ SimplicialSpaceEtaleSite.topology X ⊤ a)
    (x : ∀ ⦃b : SimplicialSpaceEtaleSite X ⊤⦄ (f : b ⟶ a), U f →
      S.sec b.obj.right b.obj.left b.obj.hom)
    (hx : ∀ ⦃b c : SimplicialSpaceEtaleSite X ⊤⦄ (f : b ⟶ a) (g : c ⟶ b) (hf : U f)
      (hgf : U (g ≫ f)), x (g ≫ f) hgf = S.restr g (x f hf)) :
    ∃! z : S.sec a.obj.right a.obj.left a.obj.hom,
      ∀ ⦃b : SimplicialSpaceEtaleSite X ⊤⦄ (f : b ⟶ a) (hf : U f), S.restr f z = x f hf := by
  have hJ := (isLiftedTopology_iff _ _ _).1 (isLiftedTopology_source X ⊤ fun _ _ _ _ _ _ _ => trivial)
  obtain ⟨R, hR, hRU⟩ := (hJ a U).1 hU
  -- arrows whose map of spaces factors through the covering family
  let U' : Sieve a :=
    { arrows := fun b f => ∃ (V : AlgSpace.{u}) (t : V ⟶ a.obj.left) (_ : R t)
        (g : b.obj.left ⟶ V), g ≫ t = f.hom.left
      downward_closed := by
        rintro b c f ⟨V, t, ht, g, hg⟩ k
        exact ⟨V, t, ht, k.hom.left ≫ g, (Category.assoc _ _ _).trans (congrArg (k.hom.left ≫ ·) hg)⟩ }
  have hU'U : ∀ ⦃b : SimplicialSpaceEtaleSite X ⊤⦄ (f : b ⟶ a), U' f → U f := by
    rintro b f ⟨V, t, ht, g, hg⟩
    obtain ⟨a', φ, hφ, hc⟩ := hRU t ht
    exact sieve_of_isCartesianLiftOf U hφ hc f g hg
  have hov : ∀ ⦃V : AlgSpace.{u}⦄ (t : V ⟶ a.obj.left), R t → U' (overHom a t) := fun V t ht =>
    ⟨V, t, ht, 𝟙 V, Category.id_comp t⟩
  have hU' : U' ∈ SimplicialSpaceEtaleSite.topology X ⊤ a := by
    refine (hJ a U').2 ⟨R, hR, fun V t ht => ?_⟩
    obtain ⟨a', φ, hφ, hc⟩ := hRU t ht
    obtain ⟨-, e, he⟩ := (isCartesianLiftOf_iff _ _ _).1 hc
    exact ⟨a', φ, ⟨V, t, ht, e.hom, he⟩, hc⟩
  obtain ⟨z, hz, huniq⟩ := S.glue a.obj.hom R hR
    (fun V t ht => x (overHom a t) (hU'U _ (hov t ht))) (by
      intro T₁ T₂ Z t₁ t₂ h₁ h₂ g₁ g₂ hg s e₁ e₂
      let c : SimplicialSpaceEtaleSite X ⊤ := ⟨⟨Z, a.obj.right, s⟩, trivial⟩
      let k₁ : c ⟶ over a t₁ := chartArrow g₁ (𝟙 _) (id_square g₁ (t₁ ≫ a.obj.hom) s e₁)
      let k₂ : c ⟶ over a t₂ := chartArrow g₂ (𝟙 _) (id_square g₂ (t₂ ≫ a.obj.hom) s e₂)
      have hk : k₁ ≫ overHom a t₁ = k₂ ≫ overHom a t₂ := chartArrow_ext hg rfl
      have r₁ : S.restr k₁ (x (overHom a t₁) (hU'U _ (hov t₁ h₁))) = S.pull g₁ e₁ _ :=
        S.tr_id_pull g₁ (t₁ ≫ a.obj.hom) s e₁ _ _
      have r₂ : S.restr k₂ (x (overHom a t₂) (hU'U _ (hov t₂ h₂))) = S.pull g₂ e₂ _ :=
        S.tr_id_pull g₂ (t₂ ≫ a.obj.hom) s e₂ _ _
      have h₁' := U.downward_closed (hU'U _ (hov t₁ h₁)) k₁
      have h₂' := U.downward_closed (hU'U _ (hov t₂ h₂)) k₂
      have aux : ∀ (f f' : c ⟶ a) (_ : f = f') (hf : U f) (hf' : U f'), x f hf = x f' hf' := by
        intro f f' h hf hf'
        subst h
        rfl
      exact r₁.symm.trans ((hx _ k₁ _ h₁').symm.trans ((aux _ _ hk h₁' h₂').trans
        ((hx _ k₂ _ h₂').trans r₂))))
  refine ⟨z, fun b f hf => ?_, fun z' hz' => huniq z' fun V t ht => ?_⟩
  · have hcov := (SimplicialSpaceEtaleSite.topology X ⊤).pullback_stable f hU'
    obtain ⟨R', hR', hR'U⟩ := (hJ b _).1 hcov
    have hsep := (S.glue b.obj.hom R' hR' (fun V t _ => S.pull t rfl (x f hf)) (by
      intro T₁ T₂ Z t₁ t₂ h₁ h₂ g₁ g₂ hg s e₁ e₂
      have e₁' : (g₁ ≫ t₁) ≫ b.obj.hom = s := (Category.assoc _ _ _).trans e₁
      have e₂' : (g₂ ≫ t₂) ≫ b.obj.hom = s := (Category.assoc _ _ _).trans e₂
      rw [S.pull_comp g₁ t₁ rfl e₁ e₁', S.pull_comp g₂ t₂ rfl e₂ e₂']
      have aux : ∀ (g g' : Z ⟶ b.obj.left) (_ : g = g') (h : g ≫ b.obj.hom = s)
          (h' : g' ≫ b.obj.hom = s), S.pull g h (x f hf) = S.pull g' h' (x f hf) := by
        intro g g' hgg h h'
        subst hgg
        rfl
      exact aux _ _ hg e₁' e₂')).unique (y₁ := S.restr f z) (y₂ := x f hf) ?_ fun V t _ => rfl
    · exact hsep
    · intro V t ht
      obtain ⟨a', φ, hφ, hc⟩ := hR'U t ht
      have hmem : (U'.pullback f) (overHom b t) :=
        sieve_of_isCartesianLiftOf (U'.pullback f) hφ hc (overHom b t) (𝟙 V) (Category.id_comp t)
      obtain ⟨V', t', ht', g, hg⟩ := hmem
      have hw : g ≫ (t' ≫ a.obj.hom) = (over b t).obj.hom ≫ X.map (𝟙 _ ≫ f.hom.right) := by
        have h₁ : (overHom b t ≫ f).hom.left ≫ a.obj.hom =
          (over b t).obj.hom ≫ X.map (overHom b t ≫ f).hom.right := (overHom b t ≫ f).hom.w
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.obj.hom) hg).trans h₁)
      let k : over b t ⟶ over a t' := chartArrow g (𝟙 _ ≫ f.hom.right) hw
      have hk : k ≫ overHom a t' = overHom b t ≫ f := chartArrow_ext hg (Category.comp_id _)
      have h₁ : S.restr (overHom b t) (S.restr f z) = S.restr k (S.restr (overHom a t') z) := by
        rw [← S.restr_comp, ← S.restr_comp, hk]
      have h₂ : S.restr (overHom a t') z = x (overHom a t') (hU'U _ (hov t' ht')) :=
        (S.restr_overHom a t' z).trans (hz t' ht')
      have h₃ := U.downward_closed (hU'U _ (hov t' ht')) k
      have h₄ := U.downward_closed hf (overHom b t)
      have aux : ∀ (f f' : over b t ⟶ a) (_ : f = f') (hf : U f) (hf' : U f'),
          x f hf = x f' hf' := by
        intro f f' h hf hf'
        subst h
        rfl
      refine (S.restr_overHom b t (S.restr f z)).symm.trans (h₁.trans ((congrArg _ h₂).trans ?_))
      exact (hx _ k _ h₃).symm.trans ((aux _ _ hk h₃ h₄).trans ((hx f _ hf h₄).trans
        (S.restr_overHom b t (x f hf))))
  · exact (S.restr_overHom a t z').symm.trans (hz' _ _)

private theorem presheaf_isSheaf :
    Presheaf.IsSheaf (SimplicialSpaceEtaleSite.topology X ⊤) S.presheaf := by
  refine (Presheaf.isSheaf_iff_isSheaf_forget _ S.presheaf
    (CategoryTheory.forget AddCommGrpCat.{u + 1})).2 ((isSheaf_iff_isSheaf_of_type _ _).2 ?_)
  intro a U hU x hx
  have hx' := (Presieve.compatible_iff_sieveCompatible x).1 hx
  exact S.existsUnique_restr U hU (fun b f hf => x f hf) fun b c f g hf hgf => hx' f g hf

private theorem restr_bijective {a b : SimplicialSpaceEtaleSite X ⊤} (r : a ⟶ b)
    (hr : IsIso r.hom.left) : Function.Bijective (S.restr r) := by
  have h : ∀ {n : Cᵒᵖ} {T' T : AlgSpace.{u}} (t : T' ⟶ T) (_ : IsIso t) (q : T ⟶ X.obj n),
      Function.Bijective (S.pull t (rfl : t ≫ q = t ≫ q)) := by
    intro n T' T t _ q
    have aux : ∀ {A : AlgSpace.{u}} (g : A ⟶ A) (hg : g = 𝟙 A) (s : A ⟶ X.obj n) (h : g ≫ s = s)
        (x : S.sec n A s), S.pull g h x = x := by
      intro A g hg s h x
      subst hg
      exact S.pull_id s h x
    refine Function.bijective_iff_has_inverse.2
      ⟨S.pull (inv t) (IsIso.inv_hom_id_assoc t q), fun x => ?_, fun x => ?_⟩
    · have e : (inv t ≫ t) ≫ q = q := (Category.assoc _ _ _).trans (IsIso.inv_hom_id_assoc t q)
      exact (S.pull_comp _ _ rfl _ e x).trans (aux _ (IsIso.inv_hom_id t) q e x)
    · have e : (t ≫ inv t) ≫ t ≫ q = t ≫ q := by rw [IsIso.hom_inv_id, Category.id_comp]
      exact (S.pull_comp _ _ _ _ e x).trans (aux _ (IsIso.hom_inv_id t) _ e x)
  exact (S.tr_bijective r.hom.right a.obj.hom (r.hom.left ≫ b.obj.hom) r.hom.w.symm).comp
    (h r.hom.left hr b.obj.hom)

/-- Groups of sections with transitions form a sheaf of abelian groups on the site of all charts,
whose restriction is pullback followed by a transition. An arrow of charts with invertible map of
spaces has invertible restriction. -/
theorem exists_sheaf (S : TransitionSections X) :
    ∃ (K' : Sheaf (SimplicialSpaceEtaleSite.topology X ⊤) AddCommGrpCat.{u + 1})
      (e : ∀ a : SimplicialSpaceEtaleSite X ⊤,
        K'.obj.obj (op a) ≃+ S.sec a.obj.right a.obj.left a.obj.hom),
      (∀ {a b : SimplicialSpaceEtaleSite X ⊤} (r : a ⟶ b) (x : K'.obj.obj (op b)),
        e a (K'.obj.map r.op x) = S.tr r.hom.right a.obj.hom (r.hom.left ≫ b.obj.hom)
          r.hom.w.symm (S.pull r.hom.left rfl (e b x))) ∧
      ∀ {a b : SimplicialSpaceEtaleSite X ⊤} (r : a ⟶ b), IsIso r.hom.left →
        IsIso (K'.obj.map r.op) := by
  refine ⟨⟨S.presheaf, S.presheaf_isSheaf⟩, fun a => AddEquiv.refl _, fun r x => rfl,
    fun r hr => ?_⟩
  exact (ConcreteCategory.isIso_iff_bijective _).2 (S.restr_bijective r hr)

/-- A sheaf of abelian groups on the étale charts whose sections are the given sections over the
étale charts, compatibly with restriction, is the restriction of a sheaf on the site of all charts
for which arrows with invertible map of spaces have invertible restriction. -/
theorem exists_sheaf_iso_restriction (S : TransitionSections X)
    (K : Sheaf (SimplicialSpaceEtaleSite.topology X) AddCommGrpCat.{u + 1})
    (θ : ∀ a : SimplicialSpaceEtaleSite X,
      K.obj.obj (op a) ≃+ S.sec a.obj.right a.obj.left a.obj.hom)
    (hθ : ∀ {a b : SimplicialSpaceEtaleSite X} (r : a ⟶ b) (x : K.obj.obj (op b)),
      θ a (K.obj.map r.op x) = S.tr r.hom.right a.obj.hom (r.hom.left ≫ b.obj.hom)
        r.hom.w.symm (S.pull r.hom.left rfl (θ b x))) :
    ∃ (K' : Sheaf (SimplicialSpaceEtaleSite.topology X ⊤) AddCommGrpCat.{u + 1})
      (α : K ⟶ ((chartInclusion X @IsEtaleSpaceHom).sheafPushforwardContinuous
        AddCommGrpCat.{u + 1} (SimplicialSpaceEtaleSite.topology X)
          (SimplicialSpaceEtaleSite.topology X ⊤)).obj K'),
      IsIso α ∧ ∀ {a b : SimplicialSpaceEtaleSite X ⊤} (r : a ⟶ b), IsIso r.hom.left →
        IsIso (K'.obj.map r.op) := by
  obtain ⟨K', e, he, hK'⟩ := S.exists_sheaf
  let r := chartInclusion X @IsEtaleSpaceHom
  let α : K.obj ≅ r.op ⋙ K'.obj := NatIso.ofComponents
    (fun a => ((θ a.unop).trans (e (r.obj a.unop)).symm).toAddCommGrpIso) (by
      intro b a f
      ext x
      refine (e (r.obj a.unop)).injective ?_
      have h₁ := hθ f.unop x
      have h₂ := he (r.map f.unop) ((e (r.obj b.unop)).symm (θ b.unop x))
      have h₃ := (e (r.obj b.unop)).apply_symm_apply (θ b.unop x)
      have h₄ := (e (r.obj a.unop)).apply_symm_apply (θ a.unop (K.obj.map f x))
      exact h₄.trans (h₁.trans ((congrArg (fun z => S.tr f.unop.hom.right a.unop.obj.hom
        (f.unop.hom.left ≫ b.unop.obj.hom) f.unop.hom.w.symm (S.pull f.unop.hom.left rfl z))
          h₃.symm).trans h₂.symm)))
  refine ⟨K', ⟨α.hom⟩, ?_, hK'⟩
  have : IsIso ((sheafToPresheaf _ _).map (⟨α.hom⟩ : K ⟶
      ((chartInclusion X @IsEtaleSpaceHom).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        (SimplicialSpaceEtaleSite.topology X) (SimplicialSpaceEtaleSite.topology X ⊤)).obj K')) :=
    inferInstanceAs (IsIso α.hom)
  exact isIso_of_reflects_iso _ (sheafToPresheaf _ _)

end TransitionSections

end HodgeAtoms.Stack
