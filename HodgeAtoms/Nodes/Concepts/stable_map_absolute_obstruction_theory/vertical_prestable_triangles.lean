module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_presentations
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_absolute_bundle
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self

public section

open CategoryTheory Limits Pretriangulated TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Change from the absolute resolution on a scheme base to the theory
relative to prestable curves, allowing the absolute presentation to have
changed during reduction along an equivalence of bases. -/
theorem verticalPrestableTriangles
    {X B S : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom X B) (h : StackInGroupoids.Hom B S)
    (f : StackInGroupoids.Hom X S) (hf : f = g.vcomp h)
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (F : RelativePerfectObstructionTheory g hX hB)
    (P : RelativeDmCotangentPresentation f)
    (T : StackCotangentTransitivityForComposite g h hX hB hS F.presentation (hf ▸ P))
    (A : StableMapAbsoluteObstructionTheory g h f hf hX hB hS F P T)
    (E : RelativePerfectObstructionTheory f hX hS)
    (a : DerivedCategory.Q.obj E.resolution ≅ A.homotopyFiber.fiber) :
    have transport : ∀ {s s' : StackInGroupoids.Hom X S} (eqn : s = s')
        (p : RelativeDmCotangentPresentation s),
        (eqn ▸ p : RelativeDmCotangentPresentation s').cotangentObject hX hS =
          p.cotangentObject hX hS := by
      intro s s' eqn p
      cases eqn
      rfl
    a.hom ≫ A.morphism ≫ eqToHom (transport hf P) =
      E.morphism ≫ (dmCotangentIdentitySquareIso hX hS f E.presentation P).hom →
    ∃ (e : 𝟙 X.toSchPseudofunctor ≫ f ≅ g ≫ h),
      let m := (dmDerivedPullbackIdentityIso X hX).inv.app (E.presentation.cotangentObject hX hS) ≫
        (RelativeDmCotangentDescent hX hX hS hB f g (𝟙 _) h e E.presentation F.presentation).val
      ∃ (u : T.pullback ⟶ DerivedCategory.Q.obj E.resolution)
        (x : DerivedCategory.Q.obj E.resolution ⟶ DerivedCategory.Q.obj F.resolution)
        (δ : F.presentation.cotangentObject hX hB ⟶ T.pullback⟦(1 : ℤ)⟧),
        Triangle.mk u x (F.morphism ≫ δ) ∈ distTriang _ ∧
        Triangle.mk (u ≫ E.morphism) m δ ∈ distTriang _ ∧ x ≫ F.morphism = E.morphism ≫ m := by
  subst f
  intro transport left
  rw [eqToHom_refl, Category.comp_id] at left
  let e := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp h)
  let c := relativeDmCotangentChangeBaseMap h e T.chartComparison hX hB hS
  have cot : Triangle.mk c T.transitivity T.middle ∈ distTriang _ := by
    apply (rotate_distinguished_triangle _).mpr
    have ht := T.distinguished
    rw [T.boundary_eq] at ht
    exact ht
  obtain ⟨i,pot,base⟩ := verticalRotateComparison A.homotopyFiber.distinguished cot A.comm_out
  have right : (Iso.refl _).hom ≫ F.morphism =
      F.morphism ≫ (dmCotangentIdentitySquareIso hX hB g F.presentation F.presentation).hom := by
    rw [dmCotangentIdentitySquareIso_self]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  refine ⟨e, verticalPresentationTriangles hX hS hB (g.vcomp h) g h e E F P F.presentation
    A.morphism F.morphism a (Iso.refl _) left right i A.homotopyFiber.inclusion
    T.transitivity pot ?_ ?_⟩
  · unfold c at base
    rw [relativeDmCotangentChangeBaseMap_eq_descent] at base
    exact base
  · have hsq := A.comm_changeBase
    rw [relativeDmCotangentChangeBaseMap_eq_descent] at hsq
    exact hsq

end HodgeAtoms.Stack
