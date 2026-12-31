module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare.cotangentPullbackToDm_sourceModel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

/-- The Čech source model of a presentation map between Deligne–Mumford source
stacks depends only on the 2-commutative square and the two presentations: both
Čech source models are identified with the derived pullback of the source cotangent
object by `cotangentPullbackToDm_sourceModel`, and the two cotangent maps agree
by the uniqueness in `relativeDmCotangent_pasting`. -/
theorem RelativeDmCotangentPresentationMap.cotangentPullbackToDm_unique_dm
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))]
    (P₁ P₂ : RelativeDmCotangentPresentationMap A A' g h e) :
    ∃ iso : (P₁.cotangentPullbackToDm hX.isAlgebraicStack hX' hS hS').1 ≅
        (P₂.cotangentPullbackToDm hX.isAlgebraicStack hX' hS hS').1,
      iso.hom ≫ (P₂.cotangentPullbackToDm hX.isAlgebraicStack hX' hS hS').2 =
        (P₁.cotangentPullbackToDm hX.isAlgebraicStack hX' hS hS').2 := by
  obtain ⟨e₁, he₁⟩ := P₁.cotangentPullbackToDm_sourceModel hX hX' hS hS'
  obtain ⟨e₂, he₂⟩ := P₂.cotangentPullbackToDm_sourceModel hX hX' hS hS'
  have hP₁ := (relativeDmCotangent_pasting hX hX' hX' hS hS' hS' g h (𝟙 _) (𝟙 _)
    e ((Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').trans
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').symm)
    A A' A').2.2 P₁
  have hP₂ := (relativeDmCotangent_pasting hX hX' hX' hS hS' hS' g h (𝟙 _) (𝟙 _)
    e ((Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').trans
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').symm)
    A A' A').2.2 P₂
  have hmap : P₁.cotangentMap hX hX' hS hS' = P₂.cotangentMap hX hX' hS hS' :=
    hP₁.symm.trans hP₂
  refine ⟨e₁.symm ≪≫ e₂, ?_⟩
  have hstep : (e₁.symm ≪≫ e₂).hom ≫
        (P₂.cotangentPullbackToDm hX.isAlgebraicStack hX' hS hS').2 =
      e₁.inv ≫ P₂.cotangentMap hX hX' hS hS' := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, he₂]
  rw [hstep, ← hmap, ← he₁]
  simp

end HodgeAtoms.Stack
