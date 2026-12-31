module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_face


public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- A translation followed by restriction and the compensating loop
pastes to the original restriction cell on the common refinement. -/
theorem bigJFixed_loop_paste {M Q B : StackInGroupoids.{0}}
    {g : St M ⟶ St B} {q : St Q ⟶ St B}
    {k : St M ⟶ St M} {τ : St Q ⟶ St M}
    (u : k ≫ g ≅ g ≫ 𝟙 _) (c : τ ≫ g ≅ q ≫ 𝟙 _) (b : τ ≫ k ≅ τ) (η : q ≅ q)
    (h : ∀ T x, cellAt u.hom T ((τ.app T).toFunctor.obj x) ≫ cellAt c.hom T x ≫
        cellAt η.hom T x = (g.app T).toFunctor.map (cellAt b.hom T x) ≫ cellAt c.hom T x) :
    let I := 𝟙 (St B)
    let J := 𝟙 (St Q)
    let e := (α_ τ k g) ≪≫ whiskerLeftIso τ u ≪≫ (α_ τ g I).symm ≪≫
      whiskerRightIso c I ≪≫ (α_ q I I)
    let t := (λ_ q) ≪≫ η ≪≫ (ρ_ q).symm
    let w := (α_ J (τ ≫ k) g) ≪≫ whiskerLeftIso J e ≪≫ (α_ J q (I ≫ I)).symm ≪≫
      whiskerRightIso t (I ≫ I) ≪≫ (α_ q I (I ≫ I))
    let α := whiskerLeftIso J b ≪≫ (λ_ τ)
    let β := (λ_ (I ≫ I)) ≪≫ (λ_ I)
    whiskerRightIso α g ≪≫ c = w ≪≫ whiskerLeftIso q β := by
  intro I J e t w α β
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro T
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  change (g.app T).toFunctor.map (cellAt b.hom T x ≫ 𝟙 _) ≫ cellAt c.hom T x =
    (𝟙 _ ≫ (𝟙 _ ≫ cellAt u.hom T ((τ.app T).toFunctor.obj x) ≫ 𝟙 _ ≫
      cellAt c.hom T x ≫ 𝟙 _) ≫ 𝟙 _ ≫ (𝟙 _ ≫ cellAt η.hom T x ≫ 𝟙 _) ≫ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _)
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  erw [Category.comp_id, Category.comp_id]
  exact (h T x).symm

end HodgeAtoms.Stack
