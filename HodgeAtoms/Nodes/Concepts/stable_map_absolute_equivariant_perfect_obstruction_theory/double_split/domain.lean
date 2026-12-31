module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.semi_simplex_double
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_higher_vanishing_chart.relative_cech_split_descent_nice_split.etale_covering_families

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
namespace HodgeAtoms.Stack
universe u

/-- Two maps of semisimplicial algebraic spaces have a fibre product, computed degree by degree,
also on test schemes. -/
theorem exists_semiSimplicialSpace_isPullback {Y W U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (k : Y ⟶ U) (p : W ⟶ U) :
    ∃ (E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) (q : E ⟶ Y) (r : E ⟶ W),
      IsPullback q r k p ∧ ∀ n, IsPullback (q.app n) (r.app n) (k.app n) (p.app n) ∧
        IsPullback (q.app n).hom (r.app n).hom (k.app n).hom (p.app n).hom := by
  have hlim : ∀ {X Y Z : AlgSpace.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}, HasLimit (cospan f g) := by
    intro X Y Z f g
    obtain ⟨_, _, _, h, -⟩ := exists_isPullback_algSpace f g
    exact h.hasPullback
  have : HasPullbacks AlgSpace.{u} := hasPullbacks_of_hasLimit_cospan _
  have h := IsPullback.of_hasPullback k p
  refine ⟨pullback k p, pullback.fst k p, pullback.snd k p, h, fun n => ?_⟩
  have hn := h.map ((evaluation _ _).obj n)
  refine ⟨hn, ?_⟩
  obtain ⟨Q, a, b, h₁, h₂⟩ := exists_isPullback_algSpace (k.app n) (p.app n)
  have e₁ := congrArg InducedCategory.Hom.hom (h₁.isoIsPullback_hom_fst _ _ hn)
  have e₂ := congrArg InducedCategory.Hom.hom (h₁.isoIsPullback_hom_snd _ _ hn)
  exact h₂.of_iso (AlgSpace.toPresheaf.mapIso (h₁.isoIsPullback _ _ hn)) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) ((Category.comp_id _).trans e₁.symm) ((Category.comp_id _).trans e₂.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- Points of a semisimplicial space over a doubled level are glued from their two halves: the
property of `p : W ⟶ U` that a point of `W` in degree `2n+1` is the same as a point of `U` in
degree `2n+1` with a lift of each of its two halves. -/
def GluesDoubled {W U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (p : W ⟶ U) : Prop :=
  ∀ (n : SemiSimplexCategoryᵒᵖ) (T : Scheme.{u}ᵒᵖ)
    (z : (U.obj (semiSimplexDoubleFunctor.op.obj n)).obj.obj T) (w₁ w₂ : (W.obj n).obj.obj T),
    (p.app n).hom.app T w₁ = ((semiSimplexDoubleMap₁ U).app n).hom.app T z →
    (p.app n).hom.app T w₂ = ((semiSimplexDoubleMap₂ U).app n).hom.app T z →
    ∃! w : (W.obj (semiSimplexDoubleFunctor.op.obj n)).obj.obj T,
      (p.app (semiSimplexDoubleFunctor.op.obj n)).hom.app T w = z ∧
      ((semiSimplexDoubleMap₁ W).app n).hom.app T w = w₁ ∧
      ((semiSimplexDoubleMap₂ W).app n).hom.app T w = w₂

/-- The gluing property of `p`, written out on points. -/
theorem gluesDoubled_iff {W U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (p : W ⟶ U) :
    GluesDoubled p ↔ ∀ (n : SemiSimplexCategoryᵒᵖ) (T : Scheme.{u}ᵒᵖ)
      (z : (U.obj (semiSimplexDoubleFunctor.op.obj n)).obj.obj T) (w₁ w₂ : (W.obj n).obj.obj T),
      (p.app n).hom.app T w₁ = ((semiSimplexDoubleMap₁ U).app n).hom.app T z →
      (p.app n).hom.app T w₂ = ((semiSimplexDoubleMap₂ U).app n).hom.app T z →
      ∃! w : (W.obj (semiSimplexDoubleFunctor.op.obj n)).obj.obj T,
        (p.app (semiSimplexDoubleFunctor.op.obj n)).hom.app T w = z ∧
        ((semiSimplexDoubleMap₁ W).app n).hom.app T w = w₁ ∧
        ((semiSimplexDoubleMap₂ W).app n).hom.app T w = w₂ := Iff.rfl

/-- A map to the doubled space is glued from its two halves. -/
theorem GluesDoubled.existsUnique_lift {W U X : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {p : W ⟶ U}
    (H : GluesDoubled p) (a : X ⟶ semiSimplexDoubleFunctor.op ⋙ U) (b₁ b₂ : X ⟶ W)
    (h₁ : b₁ ≫ p = a ≫ semiSimplexDoubleMap₁ U) (h₂ : b₂ ≫ p = a ≫ semiSimplexDoubleMap₂ U) :
    ∃! m : X ⟶ semiSimplexDoubleFunctor.op ⋙ W,
      m ≫ Functor.whiskerLeft semiSimplexDoubleFunctor.op p = a ∧
      m ≫ semiSimplexDoubleMap₁ W = b₁ ∧ m ≫ semiSimplexDoubleMap₂ W = b₂ := by
  have pt : ∀ {A B : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {f g : A ⟶ B} (_ : f = g) (n T)
      (x : (A.obj n).obj.obj T), (f.app n).hom.app T x = (g.app n).hom.app T x := by
    rintro A B f _ rfl n T x; rfl
  have ptT : ∀ {A B : AlgSpace.{u}} (f : A ⟶ B) {T T' : Scheme.{u}ᵒᵖ} (t : T ⟶ T') (x : A.obj.obj T),
      f.hom.app T' (A.obj.map t x) = B.obj.map t (f.hom.app T x) := by
    intro A B f T T' t x
    exact ConcreteCategory.congr_hom (f.hom.naturality t) x
  have ptN : ∀ {A B : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (f : A ⟶ B) {n m} (g : n ⟶ m) (T)
      (x : (A.obj n).obj.obj T), (f.app m).hom.app T ((A.map g).hom.app T x) =
        (B.map g).hom.app T ((f.app n).hom.app T x) := by
    intro A B f n m g T x
    exact ConcreteCategory.congr_hom 
      (congrArg (fun (q : A.obj n ⟶ B.obj m) => q.hom.app T) (f.naturality g)) x
  have key := fun n T (x : (X.obj n).obj.obj T) =>
    H n T ((a.app n).hom.app T x) ((b₁.app n).hom.app T x) ((b₂.app n).hom.app T x)
      (pt h₁ n T x) (pt h₂ n T x)
  let f := fun n T (x : (X.obj n).obj.obj T) => (key n T x).choose
  have hf := fun n T (x : (X.obj n).obj.obj T) => (key n T x).choose_spec.1
  have hu := fun n T (x : (X.obj n).obj.obj T) w hw => (key n T x).unique (y₁ := w) hw (hf n T x)
  have natT : ∀ n {T T' : Scheme.{u}ᵒᵖ} (t : T ⟶ T') (x : (X.obj n).obj.obj T),
      (W.obj (semiSimplexDoubleFunctor.op.obj n)).obj.map t (f n T x) =
        f n T' ((X.obj n).obj.map t x) := by
    intro n T T' t x
    refine hu n T' _ _ ⟨?_, ?_, ?_⟩
    · exact (ptT _ t _).trans ((congrArg _ (hf n T x).1).trans (ptT (a.app n) t x).symm)
    · exact (ptT _ t _).trans ((congrArg _ (hf n T x).2.1).trans (ptT (b₁.app n) t x).symm)
    · exact (ptT _ t _).trans ((congrArg _ (hf n T x).2.2).trans (ptT (b₂.app n) t x).symm)
  have natN : ∀ {n m} (g : n ⟶ m) (T : Scheme.{u}ᵒᵖ) (x : (X.obj n).obj.obj T),
      (W.map (semiSimplexDoubleFunctor.op.map g)).hom.app T (f n T x) =
        f m T ((X.map g).hom.app T x) := by
    intro n m g T x
    refine hu m T _ _ ⟨?_, ?_, ?_⟩
    · exact (ptN p _ T _).trans ((congrArg _ (hf n T x).1).trans (ptN a g T x).symm)
    · exact (ptN (semiSimplexDoubleMap₁ W) g T _).trans
        ((congrArg _ (hf n T x).2.1).trans (ptN b₁ g T x).symm)
    · exact (ptN (semiSimplexDoubleMap₂ W) g T _).trans
        ((congrArg _ (hf n T x).2.2).trans (ptN b₂ g T x).symm)
  let apT : ∀ n T, (X.obj n).obj.obj T ⟶
      (W.obj (semiSimplexDoubleFunctor.op.obj n)).obj.obj T := fun n T =>
    TypeCat.ofHom (fun x => f n T x)
  let ap : ∀ n, X.obj n ⟶ (semiSimplexDoubleFunctor.op ⋙ W).obj n := fun n =>
    ObjectProperty.homMk
      { app := apT n
        naturality := fun T T' t => ConcreteCategory.hom_ext _ _ fun x => (natT n t x).symm }
  let m : X ⟶ semiSimplexDoubleFunctor.op ⋙ W :=
    { app := ap
      naturality := fun n n' g => InducedCategory.hom_ext <| NatTrans.ext <| funext fun T =>
        ConcreteCategory.hom_ext _ _ fun x => (natN g T x).symm }
  refine ⟨m, ⟨?_, ?_, ?_⟩, ?_⟩
  · refine NatTrans.ext (funext fun n => InducedCategory.hom_ext (NatTrans.ext (funext fun T =>
      ConcreteCategory.hom_ext _ _ fun x => (hf n T x).1)))
  · refine NatTrans.ext (funext fun n => InducedCategory.hom_ext (NatTrans.ext (funext fun T =>
      ConcreteCategory.hom_ext _ _ fun x => (hf n T x).2.1)))
  · refine NatTrans.ext (funext fun n => InducedCategory.hom_ext (NatTrans.ext (funext fun T =>
      ConcreteCategory.hom_ext _ _ fun x => (hf n T x).2.2)))
  · rintro m' ⟨h, h', h''⟩
    refine NatTrans.ext (funext fun n => InducedCategory.hom_ext (NatTrans.ext (funext fun T =>
      ConcreteCategory.hom_ext _ _ fun x => hu n T x _ ⟨pt h n T x, pt h' n T x, pt h'' n T x⟩)))

/-- The domain of the double retraction. Let `p : W ⟶ U` have a section `s` and glue over doubled
levels, and let `δ` be a map from `Y` to its double whose two halves are the identity. The fibre
product `E` of `Y` and `W` over `U`, with its section `σ` over `Y`, has a map `ν` to its double
whose first half is the identity and whose second half is `E ⟶ Y ⟶ E`; it restricts to `δ` on
`Y` and lies over `δ`. -/
theorem GluesDoubled.exists_domain {W U Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {p : W ⟶ U}
    (H : GluesDoubled p) (s : U ⟶ W) (hs : s ≫ p = 𝟙 U) (k : Y ⟶ U)
    (δ : Y ⟶ semiSimplexDoubleFunctor.op ⋙ Y)
    (hp : δ ≫ semiSimplexDoubleMap₁ Y = 𝟙 Y) (hq : δ ≫ semiSimplexDoubleMap₂ Y = 𝟙 Y) :
    ∃ (E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}) (q : E ⟶ Y) (r : E ⟶ W) (σ : Y ⟶ E)
      (ν : E ⟶ semiSimplexDoubleFunctor.op ⋙ E),
      (∀ n, IsPullback (q.app n) (r.app n) (k.app n) (p.app n) ∧
        IsPullback (q.app n).hom (r.app n).hom (k.app n).hom (p.app n).hom) ∧
      q ≫ k = r ≫ p ∧ σ ≫ q = 𝟙 Y ∧ σ ≫ r = k ≫ s ∧
      ν ≫ semiSimplexDoubleMap₁ E = 𝟙 E ∧ ν ≫ semiSimplexDoubleMap₂ E = q ≫ σ ∧
      σ ≫ ν = δ ≫ Functor.whiskerLeft semiSimplexDoubleFunctor.op σ ∧
      ν ≫ Functor.whiskerLeft semiSimplexDoubleFunctor.op q = q ≫ δ := by
  obtain ⟨E, q, r, hE, hn⟩ := exists_semiSimplicialSpace_isPullback k p
  have nat₁ : ∀ {A B : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (f : A ⟶ B),
      Functor.whiskerLeft semiSimplexDoubleFunctor.op f ≫ semiSimplexDoubleMap₁ B =
        semiSimplexDoubleMap₁ A ≫ f := by
    intro A B f; ext n : 2
    simp only [NatTrans.comp_app, semiSimplexDoubleMap₁_app, Functor.whiskerLeft_app]
    exact (f.naturality _).symm
  have nat₂ : ∀ {A B : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (f : A ⟶ B),
      Functor.whiskerLeft semiSimplexDoubleFunctor.op f ≫ semiSimplexDoubleMap₂ B =
        semiSimplexDoubleMap₂ A ≫ f := by
    intro A B f; ext n : 2
    simp only [NatTrans.comp_app, semiSimplexDoubleMap₂_app, Functor.whiskerLeft_app]
    exact (f.naturality _).symm
  let σ : Y ⟶ E := hE.lift (𝟙 Y) (k ≫ s) (by simp [hs])
  have σq : σ ≫ q = 𝟙 Y := hE.lift_fst _ _ _
  have σr : σ ≫ r = k ≫ s := hE.lift_snd _ _ _
  obtain ⟨μ, ⟨hμ, hμ₁, hμ₂⟩, -⟩ := H.existsUnique_lift
    (q ≫ δ ≫ Functor.whiskerLeft semiSimplexDoubleFunctor.op k) r (q ≫ k ≫ s)
    (by simp only [Category.assoc, nat₁]; rw [reassoc_of% hp]; exact hE.w.symm)
    (by simp only [Category.assoc, nat₂, hs]; rw [reassoc_of% hq, Category.comp_id])
  have hG : IsPullback (Functor.whiskerLeft semiSimplexDoubleFunctor.op q)
      (Functor.whiskerLeft semiSimplexDoubleFunctor.op r)
      (Functor.whiskerLeft semiSimplexDoubleFunctor.op k)
      (Functor.whiskerLeft semiSimplexDoubleFunctor.op p) :=
    IsPullback.of_forall_isPullback_app fun n => (hn _).1
  let ν := hG.lift (q ≫ δ) μ (by rw [Category.assoc]; exact hμ.symm)
  have νq : ν ≫ Functor.whiskerLeft semiSimplexDoubleFunctor.op q = q ≫ δ := hG.lift_fst _ _ _
  have νr : ν ≫ Functor.whiskerLeft semiSimplexDoubleFunctor.op r = μ := hG.lift_snd _ _ _
  refine ⟨E, q, r, σ, ν, hn, hE.w, σq, σr, ?_, ?_, ?_, νq⟩
  · refine hE.hom_ext ?_ ?_
    · rw [Category.assoc, ← nat₁, reassoc_of% νq, hp, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, ← nat₁, reassoc_of% νr, hμ₁, Category.id_comp]
  · refine hE.hom_ext ?_ ?_
    · rw [Category.assoc, ← nat₂, reassoc_of% νq, hq, Category.assoc, σq]
    · rw [Category.assoc, ← nat₂, reassoc_of% νr, hμ₂, Category.assoc, σr]
  · refine hG.hom_ext ?_ ?_
    · rw [Category.assoc, νq, reassoc_of% σq, Category.assoc, ← Functor.whiskerLeft_comp, σq]
      simp
    · rw [Category.assoc, νr, Category.assoc, ← Functor.whiskerLeft_comp, σr]
      refine (H.existsUnique_lift (δ ≫ Functor.whiskerLeft semiSimplexDoubleFunctor.op k)
        (k ≫ s) (k ≫ s) ?_ ?_).unique ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩
      · rw [Category.assoc, Category.assoc, hs, nat₁, reassoc_of% hp, Category.comp_id]
      · rw [Category.assoc, Category.assoc, hs, nat₂, reassoc_of% hq, Category.comp_id]
      · rw [Category.assoc, hμ, reassoc_of% σq]
      · rw [Category.assoc, hμ₁, σr]
      · rw [Category.assoc, hμ₂, reassoc_of% σq]
      · rw [Category.assoc, ← Functor.whiskerLeft_comp, Category.assoc, hs, Category.comp_id]
      · rw [Category.assoc, nat₁, reassoc_of% hp]
      · rw [Category.assoc, nat₂, reassoc_of% hq]

end HodgeAtoms.Stack
