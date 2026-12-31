module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

/-!
# Squares of stacks in which one map has a retraction
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace HodgeAtoms.Stack

section

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D] [IsGroupoid A]
  [IsGroupoid B] [IsGroupoid C] {T : A ⥤ B} {M : A ⥤ C} {R : B ⥤ D} {L : C ⥤ D} {S : B ⥤ A}
  (i : T ⋙ S ⟶ 𝟭 A) (θ θ' : T ⋙ R ⟶ M ⋙ L)
  (full : ∀ (x y : A) (a : T.obj x ⟶ T.obj y) (b : M.obj x ⟶ M.obj y),
    R.map a ≫ θ.app y = θ.app x ≫ L.map b → ∃ f : x ⟶ y, T.map f = a ∧ M.map f = b)
  (ess : ∀ (a : B) (b : C) (ω : R.obj a ⟶ L.obj b), ∃ (x : A) (f : T.obj x ⟶ a) (g : M.obj x ⟶ b),
    R.map f ≫ ω = θ.app x ≫ L.map g)

include full ess i in
/-- Every arrow between the images in `A` comes from a compatible pair of arrows. -/
private theorem exists_pair {b b' : B} {c c' : C} (ω : R.obj b ⟶ L.obj c) (ω' : R.obj b' ⟶ L.obj c')
    (g : S.obj b ⟶ S.obj b') :
    ∃ (a : b ⟶ b') (e : c ⟶ c'), R.map a ≫ ω' = ω ≫ L.map e := by
  obtain ⟨x, p, q, h⟩ := ess b c ω
  obtain ⟨y, p', q', h'⟩ := ess b' c' ω'
  let f : x ⟶ y := inv (i.app x) ≫ S.map p ≫ g ≫ S.map (inv p') ≫ i.app y
  refine ⟨inv p ≫ T.map f ≫ p', inv q ≫ M.map f ≫ q', ?_⟩
  have hf := θ.naturality f
  simp only [Functor.comp_map] at hf
  have h₁ : ω = inv (R.map p) ≫ θ.app x ≫ L.map q := (IsIso.eq_inv_comp _).2 h
  rw [h₁]
  simp only [Functor.map_comp, Functor.map_inv, Category.assoc, IsIso.hom_inv_id_assoc]
  rw [h', reassoc_of% hf]

include full ess i in
/-- A compatible pair of arrows is determined by its image in `A`. -/
private theorem pair_ext {b b' : B} {c c' : C} {ω : R.obj b ⟶ L.obj c} {ω' : R.obj b' ⟶ L.obj c'}
    {a a' : b ⟶ b'} {e e' : c ⟶ c'} (h : R.map a ≫ ω' = ω ≫ L.map e)
    (h' : R.map a' ≫ ω' = ω ≫ L.map e') (hS : S.map a = S.map a') : a = a' ∧ e = e' := by
  obtain ⟨x, p, q, hx⟩ := ess b c ω
  obtain ⟨y, p', q', hy⟩ := ess b' c' ω'
  have hω : θ.app y = R.map p' ≫ ω' ≫ inv (L.map q') := by
    rw [reassoc_of% hy, IsIso.hom_inv_id, Category.comp_id]
  have key : ∀ (a : b ⟶ b') (e : c ⟶ c'), R.map a ≫ ω' = ω ≫ L.map e →
      ∃ f : x ⟶ y, T.map f = p ≫ a ≫ inv p' ∧ M.map f = q ≫ e ≫ inv q' := by
    intro a e h
    refine full x y _ _ ?_
    rw [hω]
    simp only [Functor.map_comp, Functor.map_inv, Category.assoc, IsIso.inv_hom_id_assoc]
    rw [reassoc_of% h, reassoc_of% hx]
  obtain ⟨f, hf, hf₂⟩ := key a e h
  obtain ⟨f', hf', hf₂'⟩ := key a' e' h'
  have hff : f = f' := by
    have n := i.naturality f
    have n' := i.naturality f'
    have hS' : S.map (T.map f) = S.map (T.map f') := by
      rw [hf, hf']
      simp only [Functor.map_comp, hS]
    simp only [Functor.comp_map, Functor.id_map] at n n'
    exact (cancel_epi (i.app x)).1 (n.symm.trans ((congrArg (fun k => k ≫ _) hS').trans n'))
  subst hff
  constructor
  · exact (cancel_mono (inv p')).1 ((cancel_epi p).1 (hf.symm.trans hf'))
  · exact (cancel_mono (inv q')).1 ((cancel_epi q).1 (hf₂.symm.trans hf₂'))

include full ess i in
/-- If the points and arrows of `A` are the pairs compatible for `θ`, and `T` has a retraction, then
they are also the pairs compatible for `θ'`. -/
private theorem points_of_retraction :
    (∀ (x y : A) (a : T.obj x ⟶ T.obj y) (b : M.obj x ⟶ M.obj y),
      R.map a ≫ θ'.app y = θ'.app x ≫ L.map b → ∃ f : x ⟶ y, T.map f = a ∧ M.map f = b) ∧
    ∀ (a : B) (b : C) (ω : R.obj a ⟶ L.obj b), ∃ (x : A) (f : T.obj x ⟶ a) (g : M.obj x ⟶ b),
      R.map f ≫ ω = θ'.app x ≫ L.map g := by
  constructor
  · intro x y a b h
    let f : x ⟶ y := inv (i.app x) ≫ S.map a ≫ i.app y
    refine ⟨f, pair_ext i θ full ess (θ'.naturality f) h ?_⟩
    have n := i.naturality f
    simp only [Functor.comp_map, Functor.id_map] at n
    refine (cancel_mono (i.app y)).1 (n.trans ?_)
    exact IsIso.hom_inv_id_assoc _ _
  · intro a b ω
    obtain ⟨f, g, h⟩ := exists_pair i θ full ess (θ'.app (S.obj a)) ω (i.app (S.obj a))
    exact ⟨_, f, g, h⟩

end

variable {A B C D : StackInGroupoids.{u}}
  {top : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
  {left : A.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
  {right : B.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
  {bottom : C.toSchPseudofunctor ⟶ D.toSchPseudofunctor}

/-- If the upper map of a 2-Cartesian square of stacks has a retraction, then the square is 2-Cartesian
for every cell. -/
theorem isTwoCartesianWithCell_of_retraction {s : B.toSchPseudofunctor ⟶ A.toSchPseudofunctor}
    (i : top ≫ s ≅ 𝟙 A.toSchPseudofunctor) {cell cell' : top ≫ right ≅ left ≫ bottom}
    (h : IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) right bottom top left cell) :
    IsTwoCartesianWithCell (F := B) (X := D) (F' := A) (X' := C) right bottom top left cell' := by
  have := A.isGroupoid
  have := B.isGroupoid
  have := C.isGroupoid
  obtain ⟨h₁, h₂, h₃⟩ := isTwoCartesianWithCell_iff_points.mp h
  have key (V : LocallyDiscrete Scheme.{u}ᵒᵖ) := points_of_retraction
    (T := (top.app V).toFunctor) (M := (left.app V).toFunctor) (R := (right.app V).toFunctor)
    (L := (bottom.app V).toFunctor) (S := (s.app V).toFunctor)
    (i.hom.as.app V).toNatTrans (cell.hom.as.app V).toNatTrans (cell'.hom.as.app V).toNatTrans
    (h₂ V) (h₃ V)
  exact isTwoCartesianWithCell_iff_points.mpr ⟨h₁, fun V => (key V).1, fun V => (key V).2⟩

end HodgeAtoms.Stack
