module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_reindex_comp
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients

public section
open CategoryTheory AlgebraicGeometry Scheme.Modules Stacks.Groupoids TauCeti.AlgebraicGeometry

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Assemble descent comparisons on marked arrows. The relation P singles
out arrows on which the comparison is idempotent, including identities. -/
theorem contact_transition_system {Q : StackInGroupoids.{0}}
    (Sec : Q.toSchPseudofunctor.CoGrothendieck → Type)
    {X R : Scheme} {a p : R ⟶ X} {L : X.Modules}
    (φ : (pullback a).obj L ⟶ (pullback p).obj L) [IsIso φ]
    (f : ∀ x : Q.toSchPseudofunctor.CoGrothendieck, Sec x → (x.base ⟶ X))
    (u : ∀ {x y : Q.toSchPseudofunctor.CoGrothendieck}, (x ⟶ y) → Sec x → Sec y → (x.base ⟶ R))
    (P : ∀ {x y : Q.toSchPseudofunctor.CoGrothendieck}, (x ⟶ y) → Sec x → Sec y → Prop)
    (hi : ∀ x s, P (𝟙 x) s s)
    (he : ∀ {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) s t, u k s t ≫ a = k.base ≫ f y t ∧ u k s t ≫ p = f x s)
    (hc : ∀ {x y z : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (l : y ⟶ z) s t w,
      let b := k.base ≫ u l t w
      let r := u k s t
      let m := u (k ≫ l) s w
      ∀ (ht : m ≫ a = b ≫ a) (hm : b ≫ p = r ≫ a) (hs : m ≫ p = r ≫ p),
        IsDescentCocycle b r m a p ht hm hs φ)
    (hu : ∀ {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) s t, P k s t →
      ∃ e : u k s t ≫ p = u k s t ≫ a, IsDescentCocycle (u k s t) (u k s t) (u k s t) a p rfl e rfl φ) :
    let M := fun x (s : Sec x) => (pullback (f x s)).obj L
    ∃ c : ∀ {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Sec x) (t : Sec y),
        (pullback k.base).obj (M y t) ≅ M x s,
      (∀ x s, (c (𝟙 x) s s).hom = (pullbackId x.base).hom.app (M x s)) ∧
      (∀ {x y z : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (l : y ⟶ z) s t w,
        (c (k ≫ l) s w).hom = (pullbackComp k.base l.base).inv.app (M z w) ≫
          (pullback k.base).map (c l t w).hom ≫ (c k s t).hom) ∧
      (∀ {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) s t, P k s t →
        ∃ h : k.base ≫ f y t = f x s,
          (c k s t).hom = (pullbackComp k.base (f y t)).hom.app L ≫
            (pullbackCongr h).hom.app L) ∧
      ∀ x (s t : Sec x),
        let d := u (𝟙 x) s t
        ∃ (ha : d ≫ a = f x t) (hp : d ≫ p = f x s),
          (c (𝟙 x) t t).hom ≫ (pullbackCongr ha.symm).hom.app L ≫
            (pullbackComp d a).inv.app L ≫ (pullback d).map φ ≫
            (pullbackComp d p).hom.app L ≫ (pullbackCongr hp).hom.app L =
            (c (𝟙 x) s t).hom := by
  intro M
  let d := fun {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Sec x) (t : Sec y) =>
    (pullbackCongr (he k s t).1.symm).hom.app L ≫ reindexHom (u k s t) φ ≫
      (pullbackCongr (he k s t).2).hom.app L
  have hd {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) s t : IsIso (d k s t) := by
    dsimp only [d, reindexHom]
    infer_instance
  let c := fun {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Sec x) (t : Sec y) =>
    (pullbackComp k.base (f y t)).app L ≪≫ asIso (d k s t)
  have keep {x y : Q.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) s t (h : P k s t) :
      ∃ e : k.base ≫ f y t = f x s,
        (c k s t).hom = (pullbackComp k.base (f y t)).hom.app L ≫ (pullbackCongr e).hom.app L := by
    obtain ⟨e, h'⟩ := hu k s t h
    obtain ⟨i, eq⟩ := contact_reindex_preserving k.base (f x s) (f y t) φ (u k s t)
      (he k s t).1 (he k s t).2 e h'
    exact ⟨i, congrArg ((pullbackComp k.base (f y t)).hom.app L ≫ ·) eq⟩
  have idc (x) (s : Sec x) : (c (𝟙 x) s s).hom = (pullbackId x.base).hom.app (M x s) := by
    obtain ⟨e, h⟩ := keep (𝟙 x) s s (hi x s)
    exact h.trans (Stacks.Modules.pullbackComp_id_left_hom_app (f x s) L)
  refine ⟨c, idc, ?_, @keep, ?_⟩
  · intro x y z k l s t w
    apply contact_flatten_comp k.base l.base (f x s) (f y t) (f z w) L (d k s t) (d l t w)
      (d (k ≫ l) s w)
    have ht : u (k ≫ l) s w ≫ a = (k.base ≫ u l t w) ≫ a := by
      rw [(he (k ≫ l) s w).1, Category.assoc k.base (u l t w), (he l t w).1]
      exact Category.assoc k.base l.base _
    have hm : (k.base ≫ u l t w) ≫ p = u k s t ≫ a := by
      rw [Category.assoc, (he l t w).2, (he k s t).1]
    exact contact_reindex_comp k.base l.base (f x s) (f y t) (f z w) φ _ _ _
      (he k s t).1 (he k s t).2 (he l t w).1 (he l t w).2 (he (k ≫ l) s w).1
      (he (k ≫ l) s w).2 (hc k l s t w ht hm ((he (k ≫ l) s w).2.trans (he k s t).2.symm))
  · intro x s t
    have ha := (he (𝟙 x) s t).1.trans (Category.id_comp (f x t))
    refine ⟨ha, (he (𝟙 x) s t).2, ?_⟩
    rw [idc]
    exact contact_reindex_unit _ _ φ _ (he (𝟙 x) s t).1 (he (𝟙 x) s t).2 ha

end HodgeAtoms
