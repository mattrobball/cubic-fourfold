module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_marked_tensor

import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.to_etale_iso_of_carrier_iso

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open CategoryTheory.Functor.Monoidal
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "Ground" => Spec (CommRingCat.of ℂ)
attribute [local irreducible] modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing
  stackFiniteLocallyFree_toEtale

/-- Express the smoothing module in the chart of a cut by the
two prescribed lines of its surviving markings. -/
theorem bigJFixed_survivor_tensor {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} {B C B₁ C₁ B₂ C₂ D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {q₁ : StackInGroupoids.Hom C₁ B₁} {q₂ : StackInGroupoids.Hom C₂ B₂}
    {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {s₁ : StackInGroupoids.Hom B₁ (schemeStack (Spec (.of ℂ)))}
    {s₂ : StackInGroupoids.Hom B₂ (schemeStack (Spec (.of ℂ)))}
    {m : CurveStackModel k q s} {m₁ : CurveStackModel n₁ q₁ s₁} {m₂ : CurveStackModel n₂ q₂ s₂}
    {γ : StackInGroupoids.Hom D B} {a₁ : StackInGroupoids.Hom D B₁} {a₂ : StackInGroupoids.Hom D B₂}
    (N : OneNodeFamily (pulledCurves γ q) (pulledCurves a₁ q₁) (pulledCurves a₂ q₂))
    (H : OneNodeCurveCutGluing (F := D.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁ m₁.b) (Pseudofunctor.StrongTrans.vcomp a₂ m₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ m.b))
    (gl : N.IsGluingOf (m := m) (m₁ := m₁) (m₂ := m₂) H)
    {U M : StackOver Ground} {π₀ : StackOver.Hom U M}
    (A : GWSmoothingAmbient π₀)
    {P : StackInGroupoids.{0}} (n : St[P] ⟶ St[A.nodes.X]) (p : St[P] ⟶ St[D])
    {h : St[A.total.X] ⟶ St[C]} {g : St[A.base.X] ⟶ St[B]}
    {y : h ≫ q ≅ A.family.left ≫ g}
    (x : p ≫ ((N.s.vcomp N.l).vcomp (TauCeti.Stack.twoFiberProduct.snd.{1,0} γ q)) ≅
      (n ≫ (show St[A.nodes.X] ⟶ St[A.total.X] from A.inc.left)) ≫ h)
    (hy : IsTwoCartesianWithCell (F := C) (X := B) (F' := A.total.X)
      (X' := A.base.X) q g h A.family.left y)
    (E : RelativeDmCotangentPresentation (A.inc.left.vcomp A.family.left))
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q) (z : StackInGroupoids.Hom Q P)
    {hG : IsGroupoidValued (markedCurveStack.{0} n₁)}
    {hS : (markedCurveStack.{0} n₁).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} n₂)}
    {hS' : (markedCurveStack.{0} n₂).IsStack Scheme.fppfTopology}
    {L₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₁,hG,hS⟩}
    {M₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₂,hG',hS'⟩}
    (hL : IsPrestableMarkedCotangentRepresentation i₁ hG hS L₀)
    (hM : IsPrestableMarkedCotangentRepresentation i₂ hG' hS' M₀)
    {p' : St[Q] ⟶ St[D]} {x₁ : St[Q] ⟶ St[B₁]} {x₂ : St[Q] ⟶ St[B₂]}
    (hz : z ≫ p ≅ p') (d₁ : x₁ ≅ p' ≫ a₁) (d₂ : x₂ ≅ p' ≫ a₂)
    {A₁ A₂ : StackFiniteLocallyFreeModule Q}
    (e₁ : A₁.carrier ≅ (stackFiniteLocallyFree_pullback (Z := Q) (x₁ ≫ m₁.b) L₀).carrier)
    (e₂ : A₂.carrier ≅ (stackFiniteLocallyFree_pullback (Z := Q) (x₂ ≫ m₂.b) M₀).carrier) :
    let L := (DerivedCategory.homologyFunctor _ (-1)).obj
      (E.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack)
    let V := fun (M : StackFiniteLocallyFreeModule Q) =>
      (SheafOfModules.restrictScalars (structureSheafComparison Q).hom).obj
        (stackFiniteLocallyFree_toEtale M)
    Nonempty ((dmModulePullback (z.vcomp n) A.nodesDM.1 hQ).obj L ≅ V A₁ ⊗ V A₂) := by
  have paste {A B C D : SchPseudofunctor.{0}} (r q : A ⟶ B) (a : B ⟶ C)
      (b : C ⟶ D) (x : A ⟶ C) (f : r ≅ q) (u : x ≅ q ≫ a) :
      r ≫ (a ≫ b) ≅ x ≫ b :=
    Bicategory.whiskerRightIso f (a ≫ b) ≪≫ (α_ q a b).symm ≪≫
      Bicategory.whiskerRightIso u.symm b
  obtain ⟨u⟩ := bigJFixed_cut_marked_tensor (m := m) (m₁ := m₁) (m₂ := m₂)
    N H gl A n p x hy E hQ z hL hM
    (r₁ := x₁ ≫ m₁.b) (r₂ := x₂ ≫ m₂.b)
    (paste (z.vcomp p) p' a₁ m₁.b x₁ hz d₁)
    (paste (z.vcomp p) p' a₂ m₂.b x₂ hz d₂)
  let F := SheafOfModules.restrictScalars.{1} (structureSheafComparison Q).hom
  exact ⟨u ≪≫ ((F.mapIso (stackFiniteLocallyFree_toEtaleIso_of_carrierIso e₁.symm)) ⊗ᵢ
    (F.mapIso (stackFiniteLocallyFree_toEtaleIso_of_carrierIso e₂.symm)))⟩

end HodgeAtoms.Stack
