module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_face


public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Acting on the target presentation by a loop inserts the loop in the descent cell. -/
theorem bigJFixed_dl_loop {M B Q : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hQ : IsDeligneMumford Q) (hB : IsAlgebraicStack B)
    {g : St M ⟶ St B} {f : St Q ⟶ St B} {τ : St Q ⟶ St M}
    (c : τ ≫ g ≅ f ≫ 𝟙 _) (η : f ≅ f)
    (A : RelativeDmCotangentPresentation g) (F : RelativeDmCotangentPresentation f) :
    (RelativeDmCotangentDescent hM hQ hB hB g f τ (𝟙 _) c A F).val ≫
      (dmDerivedPullbackIdentityIso Q hQ).inv.app (F.cotangentObject hQ hB) ≫
      (RelativeDmCotangentDescent hQ hQ hB hB f f (𝟙 _) (𝟙 _)
        ((λ_ f) ≪≫ η ≪≫ (ρ_ f).symm) F F).val =
    (RelativeDmCotangentDescent hM hQ hB hB g f τ (𝟙 _)
      (c ≪≫ whiskerRightIso η (𝟙 _)) A F).val := by
  refine (relativeDmCotangentDescent_comp_rightId hM hQ hB hB hB).trans
    (relativeDmCotangentDescent_val_transport hM hQ hB hB (λ_ τ) (λ_ (𝟙 (St B))) ?_).symm
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

end HodgeAtoms.Stack
