module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.vertical_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stack_weight

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

universe u

variable {Z : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule Z)
    {x y : Z.toSchPseudofunctor.CoGrothendieck}

/-- Composing with a vertical scalar at either end of a cartesian
arrow multiplies its transition by that scalar on the source. -/
theorem bigJFixed_vertical_baseChange
    (α : x ⟶ x) (hα : α.base = 𝟙 x.base) (r : Γ(x.base, ⊤))
    (hr : (bigJFixed_transition L α (𝟙 _) hα).hom =
      (bigJFixed_transition L (𝟙 x) (𝟙 _) rfl).hom ≫ (L.pullback x).obj.globalSectionsSmul r) :
    (∀ (f : y ⟶ x) (b : y.base ⟶ x.base) (hb : f.base = b),
      (bigJFixed_transition L (f ≫ α) b
        (show f.base ≫ α.base = b by rw [hα, Category.comp_id, hb])).hom =
        (bigJFixed_transition L f b hb).hom ≫
          (L.pullback y).obj.globalSectionsSmul (b.appTop.hom r)) ∧
    (∀ (f : x ⟶ y) (b : x.base ⟶ y.base) (hb : f.base = b),
      (bigJFixed_transition L (α ≫ f) b
        (show α.base ≫ f.base = b by rw [hα, Category.id_comp, hb])).hom =
        (bigJFixed_transition L f b hb).hom ≫ (L.pullback x).obj.globalSectionsSmul r) := by
  constructor
  · intro f b hb
    have h := bigJFixed_transition_comp L f α b (𝟙 _) hb hα
    have h' := bigJFixed_transition_comp L f (𝟙 x) b (𝟙 _) hb rfl
    rw [← Category.assoc] at h'
    rw [hr, Functor.map_comp, Scheme.Modules.pullback_map_globalSectionsSmul,
      Category.assoc, Scheme.Modules.globalSectionsSmul_naturality,
      ← Category.assoc, ← Category.assoc, h'.symm] at h
    simp only [Category.comp_id] at h
    exact h
  · intro f b hb
    have h := bigJFixed_transition_comp L α f (𝟙 _) b hα hb
    have h' := bigJFixed_transition_comp L (𝟙 x) f (𝟙 _) b rfl hb
    rw [← Category.assoc] at h'
    rw [hr, ← Category.assoc, ← Category.assoc, h'.symm] at h
    simp only [Category.id_comp] at h
    exact h

set_option quotPrecheck false in
local notation "J(" j ")" => Pseudofunctor.CoGrothendieck.map j

/-- A natural vertical action on a line over a connected finite type
stack is a single character, including on infinitesimal test schemes. -/
theorem bigJFixed_vertical_unit_action {B : Scheme.{u}} [IsLocallyNoetherian B]
    {X : StackOver B} (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    [ConnectedSpace (StackPoints X.X)]
    (j : StackInGroupoids.Hom X.X Z) (M : StackFiniteLocallyFreeModule Z)
    (hM : ∀ x, ∀ t : x.base, (M.pullback x).rank t = 1)
    (a : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, Γ(x.base, ⊤)ˣ → ((J(j)).obj x ⟶ (J(j)).obj x))
    (ha : ∀ x u, (a x u).base = 𝟙 x.base)
    (ho : ∀ x, a x 1 = 𝟙 ((J(j)).obj x))
    (hm : ∀ x u v, a x (u * v) = a x u ≫ a x v)
    (hn : ∀ {x y : X.X.toSchPseudofunctor.CoGrothendieck} (f : y ⟶ x) (u : Γ(x.base, ⊤)ˣ),
      (J(j)).map f ≫ a x u = a y (Units.map f.base.appTop.hom.toMonoidHom u) ≫ (J(j)).map f) :
    ∃ n : ℤ, ∀ x u, (bigJFixed_transition M (a x u) (𝟙 _) (ha x u)).hom =
      (bigJFixed_transition M (𝟙 ((J(j)).obj x)) (𝟙 _) rfl).hom ≫
        (M.pullback ((J(j)).obj x)).obj.globalSectionsSmul (u ^ n).val := by
  have hex := fun x u => bigJFixed_vertical_scalar M (hM ((J(j)).obj x)) (a x u) (ha x u)
  unfold ExistsUnique at hex
  choose s hs hu using hex
  have h1 (x) : s x 1 = 1 := by
    refine (hu x 1 1 ?_).symm
    simp only [ho, Scheme.Modules.globalSectionsSmul_one, Category.comp_id]
  have hmul (x : X.X.toSchPseudofunctor.CoGrothendieck) (u v : Γ(x.base, ⊤)ˣ) : s x (u * v) = s x u * s x v := by
    refine (hu x (u * v) _ ?_).symm
    have h := (bigJFixed_vertical_baseChange M (a x u) (ha x u) _ (hs x u)
      (y := (J(j)).obj x)).2 (a x v) (𝟙 _) (ha x v)
    rw [hs x v, Category.assoc, ← Scheme.Modules.globalSectionsSmul_mul] at h
    simp only [hm]
    exact h
  let t (x : X.X.toSchPseudofunctor.CoGrothendieck) : Γ(x.base, ⊤)ˣ →* Γ(x.base, ⊤) := ⟨⟨s x, h1 x⟩, hmul x⟩
  have hnat {x y : X.X.toSchPseudofunctor.CoGrothendieck} (f : y ⟶ x) (u : Γ(x.base, ⊤)ˣ) :
      f.base.appTop.hom (t x u) = t y (Units.map f.base.appTop.hom.toMonoidHom u) := by
    let v := Units.map f.base.appTop.hom.toMonoidHom u
    have h := (bigJFixed_vertical_baseChange M (a x u) (ha x u) _ (hs x u)
      (y := (J(j)).obj y)).1 ((J(j)).map f) f.base rfl
    have h' := (bigJFixed_vertical_baseChange M (a y v) (ha y v) _ (hs y v)
      (y := (J(j)).obj x)).2 ((J(j)).map f) f.base rfl
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible ((J(j)).obj y).base (M.pullback ((J(j)).obj y)).obj :=
      (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one _).mpr (hM ((J(j)).obj y))
    apply (M.pullback ((J(j)).obj y)).obj.globalSectionsSmul_injective
    apply (cancel_epi (bigJFixed_transition M ((J(j)).map f) f.base rfl).hom).mp
    simp only [hn] at h
    exact h.symm.trans h'
  obtain ⟨n, h⟩ := bigJFixed_stack_weight hX t hnat
  refine ⟨n, fun x u => ?_⟩
  rw [← h x u]
  exact hs x u

end HodgeAtoms
