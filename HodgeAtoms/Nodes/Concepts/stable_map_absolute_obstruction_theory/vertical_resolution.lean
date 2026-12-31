module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_homology
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_differential
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory

public section
open CategoryTheory Pretriangulated TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
set_option quotPrecheck false
local notation "Mod[" X "]" => SheafOfModules.{1}
  (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing St[X]))

set_option backward.isDefEq.respectTransparency false in
/-- Transport the integrated triangle and obstruction square to the two
chosen resolutions. The resulting map uses the cotangent presentations
of the actual obstruction theories and is invertible on degree minus one. -/
theorem verticalPOTResolutionTriangle
    {M B C : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    {p : St[M] ⟶ St[B]} {q : St[M] ⟶ St[C]} (i : St[C] ⟶ St[B])
    (e : 𝟙 St[M] ≫ p ≅ q ≫ i)
    (R : RelativePerfectObstructionTheory p hM hB) (S : RelativePerfectObstructionTheory q hM hC)
    {I : RelativeDmCotangentPresentation p} {J : RelativeDmCotangentPresentation q}
    (hI : R.presentation = I) (hJ : S.presentation = J)
    {E D : DerivedCategory Mod[M]} (φ : E ⟶ I.cotangentObject hM hB)
    (ψ : D ⟶ J.cotangentObject hM hC)
    (x : DerivedCategory.Q.obj R.resolution ≅ E) (y : DerivedCategory.Q.obj S.resolution ≅ D)
    (hx : x.hom ≫ φ = R.morphism ≫ eqToHom (congrArg (fun A => A.cotangentObject hM hB) hI))
    (hy : y.hom ≫ ψ = S.morphism ≫ eqToHom (congrArg (fun A => A.cotangentObject hM hC) hJ))
    {V : Mod[M]} {a : (DerivedCategory.singleFunctor Mod[M] 0).obj V ⟶ E}
    {u : E ⟶ D} {w : D ⟶ ((DerivedCategory.singleFunctor Mod[M] 0).obj V)⟦(1 : ℤ)⟧}
    (rel : Triangle.mk a u w ∈ distTriang _)
    (edge : (DerivedCategory.homologyFunctor _ (-1)).map w = 0)
    (comp : u ≫ ψ = φ ≫ (dmDerivedPullbackIdentityIso M hM).inv.app (I.cotangentObject hM hB) ≫
      (RelativeDmCotangentDescent hM hM hB hC p q (𝟙 _) i e I J).val) :
    let K := (DerivedCategory.singleFunctor Mod[M] 0).obj V
    ∃ (k : K ⟶ DerivedCategory.Q.obj R.resolution)
      (l : DerivedCategory.Q.obj R.resolution ⟶ DerivedCategory.Q.obj S.resolution)
      (d : DerivedCategory.Q.obj S.resolution ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk k l d ∈ distTriang _ ∧
      IsIso ((DerivedCategory.homologyFunctor _ (-1)).map l) ∧
      l ≫ S.morphism = R.morphism ≫
        (dmDerivedPullbackIdentityIso M hM).inv.app (R.presentation.cotangentObject hM hB) ≫
        (RelativeDmCotangentDescent hM hM hB hC p q (𝟙 _) i e R.presentation S.presentation).val := by
  subst I J
  simp only [eqToHom_refl, Category.comp_id] at hx hy
  intro K
  refine ⟨a ≫ x.inv, x.hom ≫ u ≫ y.inv, y.hom ≫ w, ?_, ?_, ?_⟩
  · refine isomorphic_distinguished _ rel _
      (Triangle.isoMk _ _ (Iso.refl _) x y ?_ ?_ ?_)
    · simp
    · simp
    · simp
  · have hu := verticalBundleHomologyIso rel edge
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  · rw [Category.assoc, Category.assoc, ← hy, Iso.inv_hom_id_assoc, comp,
      ← Category.assoc, hx]

set_option backward.isDefEq.respectTransparency false in
/-- Transport the integrated triangle and obstruction square to the two
chosen resolutions. The resulting map uses the cotangent presentations
of the actual obstruction theories and is invertible on degree minus one. -/
theorem verticalPOTResolutionComparison
    {M B C : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    {p : St[M] ⟶ St[B]} {q : St[M] ⟶ St[C]} (i : St[C] ⟶ St[B])
    (e : 𝟙 St[M] ≫ p ≅ q ≫ i)
    (R : RelativePerfectObstructionTheory p hM hB) (S : RelativePerfectObstructionTheory q hM hC)
    {I : RelativeDmCotangentPresentation p} {J : RelativeDmCotangentPresentation q}
    (hI : R.presentation = I) (hJ : S.presentation = J)
    {E D : DerivedCategory Mod[M]} (φ : E ⟶ I.cotangentObject hM hB)
    (ψ : D ⟶ J.cotangentObject hM hC)
    (x : DerivedCategory.Q.obj R.resolution ≅ E) (y : DerivedCategory.Q.obj S.resolution ≅ D)
    (hx : x.hom ≫ φ = R.morphism ≫ eqToHom (congrArg (fun A => A.cotangentObject hM hB) hI))
    (hy : y.hom ≫ ψ = S.morphism ≫ eqToHom (congrArg (fun A => A.cotangentObject hM hC) hJ))
    {V : Mod[M]} {a : (DerivedCategory.singleFunctor Mod[M] 0).obj V ⟶ E}
    {u : E ⟶ D} {w : D ⟶ ((DerivedCategory.singleFunctor Mod[M] 0).obj V)⟦(1 : ℤ)⟧}
    (rel : Triangle.mk a u w ∈ distTriang _)
    (edge : (DerivedCategory.homologyFunctor _ (-1)).map w = 0)
    (comp : u ≫ ψ = φ ≫ (dmDerivedPullbackIdentityIso M hM).inv.app (I.cotangentObject hM hB) ≫
      (RelativeDmCotangentDescent hM hM hB hC p q (𝟙 _) i e I J).val) :
    ∃ l : DerivedCategory.Q.obj R.resolution ⟶ DerivedCategory.Q.obj S.resolution,
      IsIso ((DerivedCategory.homologyFunctor _ (-1)).map l) ∧
      l ≫ S.morphism = R.morphism ≫
        (dmDerivedPullbackIdentityIso M hM).inv.app (R.presentation.cotangentObject hM hB) ≫
        (RelativeDmCotangentDescent hM hM hB hC p q (𝟙 _) i e R.presentation S.presentation).val := by
  obtain ⟨_,l,_,_,hi,hs⟩ := verticalPOTResolutionTriangle hM hB hC i e R S hI hJ φ ψ x y
    hx hy rel edge comp
  exact ⟨l,hi,hs⟩

end HodgeAtoms.Stack
