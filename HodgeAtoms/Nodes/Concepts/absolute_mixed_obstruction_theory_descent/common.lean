module

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.base_change
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.compare.api
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_smooth_base_change

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.RelativePerfectObstructionTheory

universe u

attribute [local instance] smallEtaleHasDerivedCategory

variable {S : Scheme.{u}} {X Y Z B C D : StackOver S}
    {p : StackOver.Hom X B} {q : StackOver.Hom Y C} {t : StackOver.Hom Z D}
    {hX : IsDeligneMumford X.X} {hY : IsDeligneMumford Y.X}
    {hB : IsAlgebraicStack B.X} {hC : IsAlgebraicStack C.X}
    (E : RelativePerfectObstructionTheory p.left hX hB)
    (F : RelativePerfectObstructionTheory q.left hY hC)
    (hZ : IsDeligneMumford Z.X) (hD : IsAlgebraicStack D.X)
    (g : StackOver.Hom Z X) (i : StackOver.Hom D B)
    (f : StackOver.Hom Z Y) (l : StackOver.Hom D C)
    (e : (g.left ≫ p.left : Z.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      t.left ≫ i.left)
    (d : (f.left ≫ q.left : Z.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor) ≅
      t.left ≫ l.left)

/-- The two arrows agree up to a presented change of source after mapping
both cotangent complexes to a common presentation. -/
def HasPresentedCommonComparison : Prop :=
  ∃ (P : RelativeDmCotangentPresentation t.left)
    (j : (dmStackDerivedPullback f.left hY hZ).obj (DerivedCategory.Q.obj F.resolution) ≅
      (dmStackDerivedPullback g.left hX hZ).obj (DerivedCategory.Q.obj E.resolution)),
    Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism f.left hY hZ)
      (inducedEtaleRingedToposMorphism g.left hX hZ) F.resolution E.resolution j ∧
    j.hom ≫ (dmStackDerivedPullback g.left hX hZ).map E.morphism ≫
      (RelativeDmCotangentDescent hX hZ hB hD p.left t.left g.left i.left e
        E.presentation P).val =
      (dmStackDerivedPullback f.left hY hZ).map F.morphism ≫
        (RelativeDmCotangentDescent hY hZ hC hD q.left t.left f.left l.left d
          F.presentation P).val

/-- A chain comparison of arrows over two flat Cartesian squares produces a
single common obstruction theory with both specified pullback witnesses. -/
theorem exists_commonPresentedPullback
    (left : IsObstructionBaseChangeSquare p t g i e)
    (right : IsObstructionBaseChangeSquare q t f l d)
    (hi : IsRepresentableWith (HoldsViaSome @Flat) i.left)
    (hl : IsRepresentableWith (HoldsViaSome @Flat) l.left)
    (h : HasPresentedCommonComparison (p := p) (q := q) (t := t) E F hZ hD g i f l e d) :
    ∃ (G : RelativePerfectObstructionTheory t.left hZ hD)
      (b : E.Pullback G g.left i.left e) (c : F.Pullback G f.left l.left d),
      (∀ r₁ r₀, E.HasRanks r₁ r₀ → G.HasRanks r₁ r₀) ∧
      Sheaf.IsPresentedCochainPullbackIso (inducedEtaleRingedToposMorphism g.left hX hZ)
        E.resolution G.resolution b.comparison ∧
      Sheaf.IsPresentedCochainPullbackIso (inducedEtaleRingedToposMorphism f.left hY hZ)
        F.resolution G.resolution c.comparison := by
  obtain ⟨P, j, hj, he⟩ := h
  obtain ⟨s, hs, hs₁, hs₂, hs₃⟩ := left
  obtain ⟨u, hu, hu₁, hu₂, hu₃⟩ := right
  obtain ⟨G, b, hP, hr, hb⟩ := E.exists_presentedPullback (hX' := hZ) (hB' := hD)
    g.left i.left e s hs hs₁ hs₂ hs₃ hi P
  subst P
  have hc : (j ≪≫ b.comparison).hom ≫ G.morphism =
      (dmStackDerivedPullback f.left hY hZ).map F.morphism ≫
        (RelativeDmCotangentDescent hY hZ hC hD q.left t.left f.left l.left d
          F.presentation G.presentation).val := by
    exact (Category.assoc j.hom b.comparison.hom G.morphism).trans
      ((congrArg (j.hom ≫ ·) b.commutes).trans he)
  obtain ⟨c⟩ := F.nonempty_pullback_of_flat G f.left l.left d u hu hu₁ hu₂ hu₃ hl
    ⟨j ≪≫ b.comparison, hc⟩
  exact ⟨G, b, ⟨c.cotangentIsIso, j ≪≫ b.comparison, hc⟩, hr, hb,
    Sheaf.IsPresentedPullbackIso.comp_cochain _ _ _ _ _ hj _ _ hb⟩

end HodgeAtoms.Stack.RelativePerfectObstructionTheory
