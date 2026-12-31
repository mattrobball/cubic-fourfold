module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.vertical_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.vertical_action
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms

universe u

local notation "M" => Pseudofunctor.CoGrothendieck.map

/-- An arrow over the identity acts by the indicated scalar on a
cartesian bundle. -/
abbrev bigJFixed_scalar_action {A : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule A)
    {z : A.toSchPseudofunctor.CoGrothendieck} (a : z ⟶ z) (ha : a.base = 𝟙 z.base)
    (r : Γ(z.base, ⊤)) : Prop :=
  (bigJFixed_transition L a (𝟙 _) ha).hom =
    (bigJFixed_transition L (𝟙 z) (𝟙 _) rfl).hom ≫ (L.pullback z).obj.globalSectionsSmul r

set_option backward.isDefEq.respectTransparency false in
/-- If vertical arrows of the second projection are uniquely detected
by a standard unit character along a chart, then any line on the product
has a single weight relative to this character along the chart. -/
theorem bigJFixed_quotient_weight {A B C : StackInGroupoids.{u}} {S : Scheme.{u}}
    {p : StackInGroupoids.Hom A B} {q : StackInGroupoids.Hom A C}
    {r : StackInGroupoids.Hom B (schemeStack S)} {s : StackInGroupoids.Hom C (schemeStack S)}
    (h : IsTwoCartesian p q r s)
    {D : Scheme.{u}} [IsLocallyNoetherian D] {X : StackOver D}
    (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack X) [ConnectedSpace (StackPoints X.X)]
    (j : StackInGroupoids.Hom X.X A) (N : StackFiniteLocallyFreeModule C)
    (hN : ∀ z, ∀ t : z.base, (N.pullback z).rank t = 1)
    (L : StackFiniteLocallyFreeModule A)
    (hL : ∀ z, ∀ t : z.base, (L.pullback z).rank t = 1)
    (hu : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
      let z := (M q).obj ((M j).obj x)
      ∀ u : Γ(z.base, ⊤)ˣ, ∃! b : z ⟶ z, ∃ hb : b.base = 𝟙 z.base,
        bigJFixed_scalar_action N b hb u.val) :
    ∃ n : ℤ, ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
      let w := (M j).obj x
      ∀ (a : w ⟶ w) (ha : a.base = 𝟙 w.base), (M p).map a = 𝟙 _ →
        ∀ u : Γ(w.base, ⊤)ˣ, bigJFixed_scalar_action N ((M q).map a) ha u.val →
          bigJFixed_scalar_action L a ha (u ^ n).val := by
  let W := X.X.toSchPseudofunctor.CoGrothendieck
  let w := (M j).obj
  let z := fun x : W => (M q).obj (w x)
  have hb0 (x : W) (u : Γ(x.base, ⊤)ˣ) :
      ∃ (b : z x ⟶ z x) (hb : b.base = 𝟙 (z x).base), bigJFixed_scalar_action N b hb u.val :=
    (hu x u).exists
  choose b hb hs using hb0
  have uniq (x : W) (u : Γ(x.base, ⊤)ˣ) (c : z x ⟶ z x) (hc : c.base = 𝟙 (z x).base)
      (hsc : bigJFixed_scalar_action N c hc u.val) : c = b x u :=
    (hu x u).unique ⟨hc, hsc⟩ ⟨hb x u, hs x u⟩
  have lift (x : W) (u : Γ(x.base, ⊤)ˣ) :=
    (bigJFixed_vertical_lift h (w x) (b x u) (hb x u)).exists
  choose a ha hp hq using lift
  have ho (x : W) : a x 1 = 𝟙 (w x) := by
    apply bigJFixed_joint_faithful h
    · rw [hp, CategoryTheory.Functor.map_id]
    · rw [hq, CategoryTheory.Functor.map_id]
      symm
      apply uniq x 1 _ rfl
      simp [bigJFixed_scalar_action, Scheme.Modules.globalSectionsSmul_one]
      rfl
  have hm (x : W) (u v : Γ(x.base, ⊤)ˣ) : a x (u * v) = a x u ≫ a x v := by
    apply bigJFixed_joint_faithful h
    · rw [CategoryTheory.Functor.map_comp, hp, hp, hp, Category.id_comp]
    · rw [CategoryTheory.Functor.map_comp, hq, hq, hq]
      symm
      have hd : (b x u ≫ b x v).base = 𝟙 (z x).base := by
        change (b x u).base ≫ (b x v).base = _
        rw [hb, hb, Category.id_comp]
      apply uniq x _ _ hd
      have he := (bigJFixed_vertical_baseChange N (b x u) (hb x u) _ (hs x u)
        (y := z x)).2 (b x v) (𝟙 _) (hb x v)
      have hv := hs x v
      unfold bigJFixed_scalar_action at hv
      rw [hv, Category.assoc, ← Scheme.Modules.globalSectionsSmul_mul] at he
      exact he
  have hn {x y : W} (f : y ⟶ x) (u : Γ(x.base, ⊤)ˣ) :
      (M j).map f ≫ a x u = a y (Units.map f.base.appTop.hom.toMonoidHom u) ≫ (M j).map f := by
    apply bigJFixed_joint_faithful h
    · rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hp, hp,
        Category.id_comp, Category.comp_id]
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, hq, hq]
    let k : z y ⟶ z x := (M q).map ((M j).map f)
    let v := Units.map f.base.appTop.hom.toMonoidHom u
    have he : 𝟙 (z y).base ≫ k.base = (k ≫ b x u).base := by
      change _ = k.base ≫ (b x u).base
      rw [hb, Category.id_comp, Category.comp_id]
    obtain ⟨c, hc, hck⟩ := StackBigFlatSite.factor_over _ C.isGroupoid (k ≫ b x u) k _ he
    have hpost := (bigJFixed_vertical_baseChange N (b x u) (hb x u) _ (hs x u)
      (y := z y)).1 k k.base rfl
    obtain ⟨t, ht, -⟩ := bigJFixed_vertical_scalar N (hN (z y)) c hc
    have hpre := (bigJFixed_vertical_baseChange N c hc t ht (y := z x)).2 k k.base rfl
    simp only [hck] at hpre
    have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (z y).base
        (N.pullback (z y)).obj :=
      (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one _).mpr (hN (z y))
    have ht' : t = v.val := (N.pullback (z y)).obj.globalSectionsSmul_injective
      ((cancel_epi (bigJFixed_transition N k k.base rfl).hom).mp (hpre.symm.trans hpost))
    rw [ht'] at ht
    exact hck.symm.trans (congrArg (· ≫ k) (uniq y v c hc ht))
  obtain ⟨n, hact⟩ := bigJFixed_vertical_unit_action hX j L hL a ha ho hm hn
  refine ⟨n, ?_⟩
  intro x _ c hc hpc u huc
  have eq : c = a x u := bigJFixed_joint_faithful h (hpc.trans (hp x u).symm)
    ((uniq x u _ hc huc).trans (hq x u).symm)
  subst c
  exact hact x u

end HodgeAtoms
