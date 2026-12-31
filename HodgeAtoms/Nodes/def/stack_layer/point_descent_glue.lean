module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Functor.Category

public section

open CategoryTheory

universe w v₁ u₁ v₂ u₂ v₃ u₃ t

namespace HodgeAtoms.Stack

variable {T : Type u₁} [Category.{v₁} T] {B : Type u₂} [Category.{v₂} B] (Q : T ⥤ B ⥤ Type w)

/-- Two points with one image come from one point, which moreover separates arrows. -/
def JointPoints : Prop :=
  ∀ {Y Y' Z : T} (a : Y ⟶ Z) (a' : Y' ⟶ Z) (c : B) (x : (Q.obj Y).obj c) (x' : (Q.obj Y').obj c),
    (Q.map a).app c x = (Q.map a').app c x' →
      ∃ (Y'' : T) (n : Y'' ⟶ Y) (n' : Y'' ⟶ Y') (x'' : (Q.obj Y'').obj c),
        n ≫ a = n' ≫ a' ∧ (Q.map n).app c x'' = x ∧ (Q.map n').app c x'' = x' ∧
          ∀ {W W' : T} (g : W ⟶ W') (k k' : Y'' ⟶ W), k ≫ g = k' ≫ g →
            (Q.map k).app c x'' = (Q.map k').app c x'' → k = k'

/-- The defining property of joint points. -/
lemma jointPoints_iff : JointPoints Q ↔
    ∀ {Y Y' Z : T} (a : Y ⟶ Z) (a' : Y' ⟶ Z) (c : B) (x : (Q.obj Y).obj c)
      (x' : (Q.obj Y').obj c), (Q.map a).app c x = (Q.map a').app c x' →
        ∃ (Y'' : T) (n : Y'' ⟶ Y) (n' : Y'' ⟶ Y') (x'' : (Q.obj Y'').obj c),
          n ≫ a = n' ≫ a' ∧ (Q.map n).app c x'' = x ∧ (Q.map n').app c x'' = x' ∧
            ∀ {W W' : T} (g : W ⟶ W') (k k' : Y'' ⟶ W), k ≫ g = k' ≫ g →
              (Q.map k).app c x'' = (Q.map k').app c x'' → k = k' := Iff.of_eq (by rfl)

variable {Q} {U : T} {I : Type t} {y : I → T} (f : ∀ i, y i ⟶ U)
  (E : Type u₃) [Category.{v₃} E]

lemma point_map_comp {Y Y' Y'' : T} (a : Y ⟶ Y') (a' : Y' ⟶ Y'') (c : B) (x : (Q.obj Y).obj c) :
    (Q.map (a ≫ a')).app c x = (Q.map a').app c ((Q.map a).app c x) := by
  rw [Q.map_comp]; rfl

lemma point_map_id {Y : T} (c : B) (x : (Q.obj Y).obj c) : (Q.map (𝟙 Y)).app c x = x := by
  rw [Q.map_id]; rfl

lemma point_restrict_comp {Y : T} {c c' c'' : B} (β : c ⟶ c') (β' : c' ⟶ c'')
    (x : (Q.obj Y).obj c) :
    (Q.obj Y).map (β ≫ β') x = (Q.obj Y).map β' ((Q.obj Y).map β x) := by
  rw [(Q.obj Y).map_comp]; rfl

lemma point_restrict_id {Y : T} {c : B} (x : (Q.obj Y).obj c) : (Q.obj Y).map (𝟙 c) x = x := by
  rw [(Q.obj Y).map_id]; rfl

lemma point_naturality {Y Y' : T} (a : Y ⟶ Y') {c c' : B} (β : c ⟶ c') (x : (Q.obj Y).obj c) :
    (Q.map a).app c' ((Q.obj Y).map β x) = (Q.obj Y').map β ((Q.map a).app c x) :=
  ConcreteCategory.congr_hom ((Q.map a).naturality β) x

variable (Q) in
/-- Descent data on points: values at the points of the members of a family, and transition maps
at the points of anything mapping to two members. -/
structure PointDescent where
  /-- The value at a point of a member. -/
  obj : ∀ (i : I) (c : B), (Q.obj (y i)).obj c → E
  /-- The map along a restriction. -/
  map : ∀ (i : I) {c c' : B} (β : c ⟶ c') (q : (Q.obj (y i)).obj c) (q' : (Q.obj (y i)).obj c'),
    (Q.obj (y i)).map β q = q' → (obj i c q ⟶ obj i c' q')
  map_id : ∀ (i : I) {c : B} (q : (Q.obj (y i)).obj c) (h : (Q.obj (y i)).map (𝟙 c) q = q),
    map i (𝟙 c) q q h = 𝟙 _
  map_comp : ∀ (i : I) {c c' c'' : B} (β : c ⟶ c') (β' : c' ⟶ c'') (q : (Q.obj (y i)).obj c)
    (q' : (Q.obj (y i)).obj c') (q'' : (Q.obj (y i)).obj c'') (h : (Q.obj (y i)).map β q = q')
    (h' : (Q.obj (y i)).map β' q' = q'') (h'' : (Q.obj (y i)).map (β ≫ β') q = q''),
    map i β q q' h ≫ map i β' q' q'' h' = map i (β ≫ β') q q'' h''
  /-- The transition map. -/
  trans : ∀ {Y : T} (i j : I) (m : Y ⟶ y i) (m' : Y ⟶ y j), m ≫ f i = m' ≫ f j →
    ∀ (c : B) (x : (Q.obj Y).obj c) (q : (Q.obj (y i)).obj c) (q' : (Q.obj (y j)).obj c),
      (Q.map m).app c x = q → (Q.map m').app c x = q' → (obj i c q ⟶ obj j c q')
  trans_naturality : ∀ {Y : T} (i j : I) (m : Y ⟶ y i) (m' : Y ⟶ y j) (h : m ≫ f i = m' ≫ f j)
    {c c' : B} (β : c ⟶ c') (x : (Q.obj Y).obj c) (x' : (Q.obj Y).obj c')
    (_ : (Q.obj Y).map β x = x')
    (q : (Q.obj (y i)).obj c) (q' : (Q.obj (y j)).obj c) (h₁ : (Q.map m).app c x = q)
    (h₂ : (Q.map m').app c x = q') (r : (Q.obj (y i)).obj c') (r' : (Q.obj (y j)).obj c')
    (h₃ : (Q.map m).app c' x' = r) (h₄ : (Q.map m').app c' x' = r')
    (h₅ : (Q.obj (y i)).map β q = r) (h₆ : (Q.obj (y j)).map β q' = r'),
    trans i j m m' h c x q q' h₁ h₂ ≫ map j β q' r' h₆ =
      map i β q r h₅ ≫ trans i j m m' h c' x' r r' h₃ h₄
  trans_self : ∀ {Y : T} (i : I) (m : Y ⟶ y i) (c : B) (x : (Q.obj Y).obj c)
    (q : (Q.obj (y i)).obj c) (h : (Q.map m).app c x = q),
    trans i i m m rfl c x q q h h = 𝟙 _
  trans_comp : ∀ {Y : T} (i j k : I) (m : Y ⟶ y i) (m' : Y ⟶ y j) (m'' : Y ⟶ y k)
    (h : m ≫ f i = m' ≫ f j) (h' : m' ≫ f j = m'' ≫ f k) (c : B) (x : (Q.obj Y).obj c)
    (q : (Q.obj (y i)).obj c) (q' : (Q.obj (y j)).obj c) (q'' : (Q.obj (y k)).obj c)
    (h₁ : (Q.map m).app c x = q) (h₂ : (Q.map m').app c x = q') (h₃ : (Q.map m'').app c x = q''),
    trans i j m m' h c x q q' h₁ h₂ ≫ trans j k m' m'' h' c x q' q'' h₂ h₃ =
      trans i k m m'' (h.trans h') c x q q'' h₁ h₃
  trans_pull : ∀ {Y Y' : T} (n : Y' ⟶ Y) (i j : I) (m : Y ⟶ y i) (m' : Y ⟶ y j)
    (h : m ≫ f i = m' ≫ f j) (nm : Y' ⟶ y i) (nm' : Y' ⟶ y j) (_ : n ≫ m = nm)
    (_ : n ≫ m' = nm') (h' : nm ≫ f i = nm' ≫ f j) (c : B) (x' : (Q.obj Y').obj c)
    (x : (Q.obj Y).obj c) (_ : (Q.map n).app c x' = x) (q : (Q.obj (y i)).obj c)
    (q' : (Q.obj (y j)).obj c) (h₁ : (Q.map nm).app c x' = q) (h₂ : (Q.map nm').app c x' = q')
    (h₃ : (Q.map m).app c x = q) (h₄ : (Q.map m').app c x = q'),
    trans i j nm nm' h' c x' q q' h₁ h₂ = trans i j m m' h c x q q' h₃ h₄

namespace PointDescent

variable {f E}

variable (D : PointDescent Q f E)

/-- Transition maps depend only on the two points. -/
theorem trans_unique (hQ : JointPoints Q) {Y Y' : T} (i j : I) (m : Y ⟶ y i) (m' : Y ⟶ y j)
    (h : m ≫ f i = m' ≫ f j) (n : Y' ⟶ y i) (n' : Y' ⟶ y j) (h' : n ≫ f i = n' ≫ f j) (c : B)
    (x : (Q.obj Y).obj c) (x' : (Q.obj Y').obj c) (q : (Q.obj (y i)).obj c)
    (q' : (Q.obj (y j)).obj c) (h₁ : (Q.map m).app c x = q) (h₂ : (Q.map m').app c x = q')
    (h₃ : (Q.map n).app c x' = q) (h₄ : (Q.map n').app c x' = q') :
    D.trans i j m m' h c x q q' h₁ h₂ = D.trans i j n n' h' c x' q q' h₃ h₄ := by
  obtain ⟨Y'', l, l', x'', hl, hx, hx', hc⟩ := hQ (m ≫ f i) (n ≫ f i) c x x' (by
    rw [point_map_comp, point_map_comp, h₁, h₃])
  have e₁ : l ≫ m = l' ≫ n := hc (f i) _ _ (by simpa only [Category.assoc] using hl) (by
    rw [point_map_comp, point_map_comp, hx, hx', h₁, h₃])
  have e₂ : l ≫ m' = l' ≫ n' := hc (f j) _ _ (by
    simpa only [Category.assoc, h, h'] using hl) (by
    rw [point_map_comp, point_map_comp, hx, hx', h₂, h₄])
  have p₁ : (Q.map (l ≫ m)).app c x'' = q := by rw [point_map_comp, hx, h₁]
  have p₂ : (Q.map (l ≫ m')).app c x'' = q' := by rw [point_map_comp, hx, h₂]
  have h'' : (l ≫ m) ≫ f i = (l ≫ m') ≫ f j := by rw [Category.assoc, Category.assoc, h]
  exact (D.trans_pull l i j m m' h (l ≫ m) (l ≫ m') rfl rfl h'' c x'' x hx q q' p₁ p₂ h₁ h₂).symm.trans
    (D.trans_pull l' i j n n' h' (l ≫ m) (l ≫ m') e₁.symm e₂.symm h'' c x'' x' hx' q q' p₁ p₂ h₃ h₄)

theorem exists_glue (hQ : JointPoints Q) (i j : I) (c : B) (q : (Q.obj (y i)).obj c)
    (q' : (Q.obj (y j)).obj c) (h : (Q.map (f i)).app c q = (Q.map (f j)).app c q') :
    ∃ σ : D.obj i c q ⟶ D.obj j c q', ∀ {Y : T} (m : Y ⟶ y i) (m' : Y ⟶ y j)
      (h : m ≫ f i = m' ≫ f j) (x : (Q.obj Y).obj c) (h₁ : (Q.map m).app c x = q)
      (h₂ : (Q.map m').app c x = q'), D.trans i j m m' h c x q q' h₁ h₂ = σ := by
  obtain ⟨Y, n, n', x, hn, hx, hx', -⟩ := hQ (f i) (f j) c q q' h
  exact ⟨D.trans i j n n' hn c x q q' hx hx', fun m m' h x' h₁ h₂ =>
    D.trans_unique hQ i j m m' h n n' hn c x' x q q' h₁ h₂ hx hx'⟩

/-- The comparison of the values at two points with one image. -/
noncomputable def glue (hQ : JointPoints Q) (i j : I) (c : B) (q : (Q.obj (y i)).obj c)
    (q' : (Q.obj (y j)).obj c) (h : (Q.map (f i)).app c q = (Q.map (f j)).app c q') :
    D.obj i c q ⟶ D.obj j c q' := (D.exists_glue hQ i j c q q' h).choose

theorem trans_eq_glue (hQ : JointPoints Q) (i j : I) (c : B) (q : (Q.obj (y i)).obj c)
    (q' : (Q.obj (y j)).obj c) (h : (Q.map (f i)).app c q = (Q.map (f j)).app c q') {Y : T}
    (m : Y ⟶ y i) (m' : Y ⟶ y j) (hm : m ≫ f i = m' ≫ f j) (x : (Q.obj Y).obj c)
    (h₁ : (Q.map m).app c x = q) (h₂ : (Q.map m').app c x = q') :
    D.trans i j m m' hm c x q q' h₁ h₂ = D.glue hQ i j c q q' h :=
  (D.exists_glue hQ i j c q q' h).choose_spec m m' hm x h₁ h₂

theorem glue_self (hQ : JointPoints Q) (i : I) (c : B) (q : (Q.obj (y i)).obj c) :
    D.glue hQ i i c q q rfl = 𝟙 _ :=
  (D.trans_eq_glue hQ i i c q q rfl (𝟙 _) (𝟙 _) rfl q (point_map_id c q)
    (point_map_id c q)).symm.trans (D.trans_self i (𝟙 _) c q q (point_map_id c q))

theorem glue_comp (hQ : JointPoints Q) (i j k : I) (c : B) (q : (Q.obj (y i)).obj c)
    (q' : (Q.obj (y j)).obj c) (q'' : (Q.obj (y k)).obj c)
    (h : (Q.map (f i)).app c q = (Q.map (f j)).app c q')
    (h' : (Q.map (f j)).app c q' = (Q.map (f k)).app c q'') :
    D.glue hQ i j c q q' h ≫ D.glue hQ j k c q' q'' h' = D.glue hQ i k c q q'' (h.trans h') := by
  obtain ⟨Y, n, n', x, hn, hx, hx', -⟩ := hQ (f i) (f j) c q q' h
  obtain ⟨Y', l, l', x', hl, hz, hz', -⟩ := hQ (f j) (f k) c q' q'' h'
  obtain ⟨Y'', a, a', x'', ha, hw, hw', -⟩ := hQ n' l c x x' (hx'.trans hz.symm)
  have e₁ : (a ≫ n) ≫ f i = (a ≫ n') ≫ f j := by rw [Category.assoc, hn, Category.assoc]
  have e₂ : (a ≫ n') ≫ f j = (a' ≫ l') ≫ f k := by rw [ha, Category.assoc, hl, Category.assoc]
  have p₁ : (Q.map (a ≫ n)).app c x'' = q := by rw [point_map_comp, hw, hx]
  have p₂ : (Q.map (a ≫ n')).app c x'' = q' := by rw [point_map_comp, hw, hx']
  have p₃ : (Q.map (a' ≫ l')).app c x'' = q'' := by rw [point_map_comp, hw', hz']
  rw [← D.trans_eq_glue hQ i j c q q' h _ _ e₁ x'' p₁ p₂,
    ← D.trans_eq_glue hQ j k c q' q'' h' _ _ e₂ x'' p₂ p₃,
    ← D.trans_eq_glue hQ i k c q q'' (h.trans h') _ _ (e₁.trans e₂) x'' p₁ p₃]
  exact D.trans_comp i j k _ _ _ e₁ e₂ c x'' q q' q'' p₁ p₂ p₃

theorem glue_naturality (hQ : JointPoints Q) (i j : I) {c c' : B} (β : c ⟶ c')
    (q : (Q.obj (y i)).obj c) (q' : (Q.obj (y j)).obj c)
    (h : (Q.map (f i)).app c q = (Q.map (f j)).app c q') (r : (Q.obj (y i)).obj c')
    (r' : (Q.obj (y j)).obj c') (h₁ : (Q.obj (y i)).map β q = r) (h₂ : (Q.obj (y j)).map β q' = r')
    (h' : (Q.map (f i)).app c' r = (Q.map (f j)).app c' r') :
    D.glue hQ i j c q q' h ≫ D.map j β q' r' h₂ = D.map i β q r h₁ ≫ D.glue hQ i j c' r r' h' := by
  obtain ⟨Y, n, n', x, hn, hx, hx', -⟩ := hQ (f i) (f j) c q q' h
  have p₁ : (Q.map n).app c' ((Q.obj Y).map β x) = r := by rw [point_naturality, hx, h₁]
  have p₂ : (Q.map n').app c' ((Q.obj Y).map β x) = r' := by rw [point_naturality, hx', h₂]
  rw [← D.trans_eq_glue hQ i j c q q' h _ _ hn x hx hx',
    ← D.trans_eq_glue hQ i j c' r r' h' _ _ hn _ p₁ p₂]
  exact D.trans_naturality i j n n' hn β x _ rfl q q' hx hx' r r' p₁ p₂ h₁ h₂

/-- The value of the glued functor on an arrow over the base `β` between two points of members,
after they are mapped to the common target. -/
noncomputable def arrow (hQ : JointPoints Q) (i j : I) {c c' : B} (β : c ⟶ c')
    (q : (Q.obj (y i)).obj c) (q' : (Q.obj (y j)).obj c')
    (h : (Q.obj U).map β ((Q.map (f i)).app c q) = (Q.map (f j)).app c' q') :
    D.obj i c q ⟶ D.obj j c' q' :=
  D.map i β q _ rfl ≫ D.glue hQ i j c' _ q' ((point_naturality (f i) β q).trans h)

theorem arrow_eq (hQ : JointPoints Q) (i j : I) {c c' : B} (β : c ⟶ c')
    (q : (Q.obj (y i)).obj c) (q' : (Q.obj (y j)).obj c')
    (h : (Q.obj U).map β ((Q.map (f i)).app c q) = (Q.map (f j)).app c' q')
    (r : (Q.obj (y i)).obj c') (hr : (Q.obj (y i)).map β q = r)
    (h' : (Q.map (f i)).app c' r = (Q.map (f j)).app c' q') :
    D.arrow hQ i j β q q' h = D.map i β q r hr ≫ D.glue hQ i j c' r q' h' := by
  subst hr; rfl

theorem arrow_self (hQ : JointPoints Q) (i : I) {c c' : B} (β : c ⟶ c')
    (q : (Q.obj (y i)).obj c) (q' : (Q.obj (y i)).obj c') (hq : (Q.obj (y i)).map β q = q')
    (h : (Q.obj U).map β ((Q.map (f i)).app c q) = (Q.map (f i)).app c' q') :
    D.arrow hQ i i β q q' h = D.map i β q q' hq := by
  rw [D.arrow_eq hQ i i β q q' h q' hq rfl]
  exact (congrArg (D.map i β q q' hq ≫ ·) (D.glue_self hQ i c' q')).trans (Category.comp_id _)

theorem arrow_comp (hQ : JointPoints Q) (i j k : I) {c c' c'' : B} (β : c ⟶ c') (β' : c' ⟶ c'')
    (q : (Q.obj (y i)).obj c) (q' : (Q.obj (y j)).obj c') (q'' : (Q.obj (y k)).obj c'')
    (h : (Q.obj U).map β ((Q.map (f i)).app c q) = (Q.map (f j)).app c' q')
    (h' : (Q.obj U).map β' ((Q.map (f j)).app c' q') = (Q.map (f k)).app c'' q'')
    (h'' : (Q.obj U).map (β ≫ β') ((Q.map (f i)).app c q) = (Q.map (f k)).app c'' q'') :
    D.arrow hQ i j β q q' h ≫ D.arrow hQ j k β' q' q'' h' = D.arrow hQ i k (β ≫ β') q q'' h'' := by
  have e₁ := (point_naturality (f i) β q).trans h
  have e₂ := (point_naturality (f j) β' q').trans h'
  have e₃ : (Q.map (f i)).app c'' ((Q.obj (y i)).map β' ((Q.obj (y i)).map β q)) =
      (Q.map (f j)).app c'' ((Q.obj (y j)).map β' q') := by
    rw [point_naturality, e₁, point_naturality]
  rw [D.arrow_eq hQ i k (β ≫ β') q q'' h'' _ (point_restrict_comp β β' q) (e₃.trans e₂)]
  unfold arrow
  rw [← D.glue_comp hQ i j k c'' _ _ q'' e₃ e₂,
    ← D.map_comp i β β' q _ _ rfl rfl (point_restrict_comp β β' q)]
  simp only [Category.assoc]
  rw [← Category.assoc (D.glue hQ i j c' _ q' e₁),
    D.glue_naturality hQ i j β' _ q' e₁ _ _ rfl rfl e₃, Category.assoc]

end PointDescent

end HodgeAtoms.Stack
