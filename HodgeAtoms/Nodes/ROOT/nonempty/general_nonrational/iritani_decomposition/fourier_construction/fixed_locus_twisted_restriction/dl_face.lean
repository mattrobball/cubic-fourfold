module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_expand
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste

public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Restrict a descended cotangent comparison to a point square. -/
theorem bigJFixed_dl_face {M B U V Q : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hQ : IsDeligneMumford Q)
    (hB : IsAlgebraicStack B) (hV : IsAlgebraicStack V)
    {g : St M ⟶ St B} {r : St U ⟶ St V} {f : St Q ⟶ St B}
    {p : St U ⟶ St M} {P : St V ⟶ St B} {j : St Q ⟶ St U}
    {i : St B ⟶ St V} {τ : St Q ⟶ St M}
    (cp : p ≫ g ≅ r ≫ P) (b : j ≫ r ≅ f ≫ i) (ep : j ≫ p ≅ τ)
    (β : i ≫ P ≅ 𝟙 _) (c : τ ≫ g ≅ f ≫ 𝟙 _)
    (hb : ∀ T x, cellAt cp.hom T ((j.app T).toFunctor.obj x) ≫
      (P.app T).toFunctor.map (cellAt b.hom T x) ≫ cellAt β.hom T ((f.app T).toFunctor.obj x) =
      (g.app T).toFunctor.map (cellAt ep.hom T x) ≫ cellAt c.hom T x)
    (A : RelativeDmCotangentPresentation g) (R : RelativeDmCotangentPresentation r)
    (F : RelativeDmCotangentPresentation f) :
    (dmStackDerivedPullback j hU hQ).map
        (RelativeDmCotangentDescent hM hU hB hV g r p P cp A R).val ≫
      (RelativeDmCotangentDescent hU hQ hV hB r f j i b R F).val =
    (dmEtaleDerivedTriangleComparison p j τ ep hU hM hQ).hom.app (A.cotangentObject hM hB) ≫
      (RelativeDmCotangentDescent hM hQ hB hB g f τ (𝟙 _) c A F).val := by
  rw [dmEtaleDerivedTriangleComparison_eq]
  simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  apply (cancel_epi ((dmDerivedPullbackCompIso p j hM hU hQ).hom.app
    (A.cotangentObject hM hB))).mp
  rw [Category.assoc _ _ (RelativeDmCotangentDescent hM hQ hB hB g f τ (𝟙 _) c A F).val,
    Iso.hom_inv_id_app_assoc, ← relativeDmCotangentDescent_comp hM hU hQ hB hV hB
      (e := cp) (e' := b) A R F]
  symm
  apply (Iso.eq_inv_comp ((dmEtaleDerivedTwoMorphism hM hQ ep).app _)).mp
  refine relativeDmCotangentDescent_val_transport hM hQ hB hB ep β ?_
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro T
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  change _ ≫ _ = (𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ 𝟙 _) ≫ _
  erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.assoc]
  exact (hb T x).symm

end HodgeAtoms.Stack
