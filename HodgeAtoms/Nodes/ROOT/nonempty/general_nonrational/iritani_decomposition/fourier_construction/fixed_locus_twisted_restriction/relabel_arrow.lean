module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relabel_descent
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso
public section
open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- After relabelling the base of the second obstruction theory, the
comparison of obstruction arrows lies over the identity on the common base. -/
theorem bigJFixed_relabel_arrow {M X B C : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hX : IsDeligneMumford X)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (g : St M ⟶ St C) (p : St X ⟶ St B) (q : St X ⟶ St C)
    (τ : St X ⟶ St M) (w : StackInGroupoids.Hom B C) (hw : w.IsFiberwiseEquiv)
    (b : τ ≫ g ≅ p ≫ w) (c : 𝟙 (St X) ≫ q ≅ p ≫ w)
    (A : RelativePerfectObstructionTheory g hM hC)
    (E : RelativePerfectObstructionTheory p hX hB)
    (E' : RelativePerfectObstructionTheory q hX hC)
    (e : DerivedCategory.Q.obj E'.resolution ≅ DerivedCategory.Q.obj E.resolution)
    (he : e.hom ≫ E.morphism = E'.morphism ≫
      (dmDerivedPullbackIdentityIso X hX).inv.app (E'.presentation.cotangentObject hX hC) ≫
      (RelativeDmCotangentDescent hX hX hC hB q p (𝟙 (St X)) w c E'.presentation E.presentation).val)
    (r : (dmStackDerivedPullback τ hM hX).obj (DerivedCategory.Q.obj A.resolution) ⟶
      DerivedCategory.Q.obj E.resolution)
    (hr : (dmStackDerivedPullback τ hM hX).map A.morphism ≫
      (RelativeDmCotangentDescent hM hX hC hB g p τ w b A.presentation E.presentation).val =
      r ≫ E.morphism) :
    ∃ c' : τ ≫ g ≅ q ≫ 𝟙 (St C),
      (dmStackDerivedPullback τ hM hX).map A.morphism ≫
        (RelativeDmCotangentDescent hM hX hC hC g q τ (𝟙 (St C)) c' A.presentation E'.presentation).val =
      r ≫ e.inv ≫ E'.morphism := by
  let d := (RelativeDmCotangentDescent hX hX hC hB q p (𝟙 (St X)) w c E'.presentation E.presentation).val
  have hd : IsIso d := isIso_relativeDmCotangentDescent_of_equiv hX hX hC hB q p
    (𝟙 (St X)) (StackInGroupoids.Hom.isFiberwiseEquiv_id X) w hw c E'.presentation E.presentation
  refine ⟨b ≪≫ c.symm ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q).symm, ?_⟩
  apply (cancel_mono ((dmDerivedPullbackIdentityIso X hX).inv.app
    (E'.presentation.cotangentObject hX hC) ≫ d)).mp
  dsimp only [d]
  rw [Category.assoc, bigJFixed_relabel_descent hM hX hC hB g p q τ w b c
    A.presentation E'.presentation E.presentation, hr, Category.assoc, Category.assoc,
    ← he, Iso.inv_hom_id_assoc]

end HodgeAtoms.Stack
