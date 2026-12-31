module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glued_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_frames

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open CategoryTheory.Functor.Monoidal
namespace HodgeAtoms
open Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "Ground" => Spec (CommRingCat.of ℂ)
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing
  modulePullbackMonoidal stackFiniteLocallyFree_toEtale
unseal dmModulePullback in
/-- The pulled back smoothing conormal is the tensor product of the two marked cotangent lines. -/
theorem bigJFixed_smoothing_marked {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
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
    :
    let L := (DerivedCategory.homologyFunctor _ (-1)).obj
      (E.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack)
    let V := fun (M : StackFiniteLocallyFreeModule Q) =>
      (SheafOfModules.restrictScalars (structureSheafComparison Q).hom).obj
        (stackFiniteLocallyFree_toEtale M)
    let L₁ := stackFiniteLocallyFree_pullback (Y := ⟨markedCurveStack n₁,hG,hS⟩)
      ((z.vcomp p).vcomp (a₁.vcomp m₁.b)) L₀
    let L₂ := stackFiniteLocallyFree_pullback (Y := ⟨markedCurveStack n₂,hG',hS'⟩)
      ((z.vcomp p).vcomp (a₂.vcomp m₂.b)) M₀
    Nonempty ((dmModulePullback (z.vcomp n) A.nodesDM.1 hQ).obj L ≅ V L₁ ⊗ V L₂) := by
  intro L V L₁ L₂
  have frames := bigJFixed_smoothing_frames A E hQ (z.vcomp n)
  refine frames.elim fun I hI => hI.elim fun R hR => hR.elim fun t ht =>
    ht.elim fun he hcov => hcov.2.elim fun W hW => hW.elim fun e he' => ?_
  obtain ⟨b,C₀,⟨K⟩⟩ := bigJFixed_glued_cells N H gl A n p x hy z hL hM R t W
  have H' := bigJFixed_smoothing_compare m γ H y b hL hM hQ
    ((dmModulePullback (z.vcomp n) A.nodesDM.1 hQ).obj L)
    R t he hcov.1 W e C₀ K he'
  exact H'.map (fun i => i ≪≫ TauCeti.SheafOfModules.tensorProductIso
    (structureSheafCommRing Q.toSchPseudofunctor) (V L₁) (V L₂) ≪≫
    (SheafOfModules.tensorUnderlyingIso (V L₁) (V L₂)).symm)
end HodgeAtoms
