module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_face


public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Transfer the compensating loop from the action product to a section
through the same point, retaining the prescribed fixing cell. -/
theorem bigJFixed_dl_lift {M U Q B : StackInGroupoids.{0}}
    {g : St M ⟶ St B} {q : St Q ⟶ St B}
    {σ : St M ⟶ St U} {τ : St Q ⟶ St M} {j : St Q ⟶ St U}
    {p a : St U ⟶ St M}
    (u : p ≫ g ≅ a ≫ g) (c : τ ≫ g ≅ q ≫ 𝟙 _) (η : q ≅ q)
    (ep : σ ≫ p ≅ 𝟙 _) (α : j ≅ τ ≫ σ) (b : τ ≫ (σ ≫ a) ≅ τ)
    (jp : j ≫ p ≅ τ) (ja : j ≫ a ≅ τ)
    (hp : jp = whiskerRightIso α p ≪≫ (α_ τ σ p) ≪≫ whiskerLeftIso τ ep ≪≫ (ρ_ τ))
    (ha : ja = whiskerRightIso α a ≪≫ (α_ τ σ a) ≪≫ whiskerLeftIso τ (Iso.refl (σ ≫ a)) ≪≫ b)
    (hη : ∀ T x, (g.app T).toFunctor.map (cellAt jp.hom T x) ≫ cellAt c.hom T x ≫ cellAt η.hom T x =
      cellAt u.hom T ((j.app T).toFunctor.obj x) ≫
        (g.app T).toFunctor.map (cellAt ja.hom T x) ≫ cellAt c.hom T x) :
    let w := (α_ σ a g) ≪≫ whiskerLeftIso σ u.symm ≪≫ (α_ σ p g).symm ≪≫
      whiskerRightIso ep g ≪≫ (λ_ g) ≪≫ (ρ_ g).symm
    ∀ T x, cellAt w.hom T ((τ.app T).toFunctor.obj x) ≫ cellAt c.hom T x ≫
        cellAt η.hom T x = (g.app T).toFunctor.map (cellAt b.hom T x) ≫ cellAt c.hom T x := by
  intro w T x
  subst jp ja
  let y := (τ.app T).toFunctor.obj x
  let z := (σ.app T).toFunctor.obj y
  let l := cellAt α.hom T x
  have h := hη T x
  change (g.app T).toFunctor.map ((p.app T).toFunctor.map l ≫ 𝟙 _ ≫ cellAt ep.hom T y ≫ 𝟙 _) ≫
    _ = _ ≫ (g.app T).toFunctor.map ((a.app T).toFunctor.map l ≫ 𝟙 _ ≫ 𝟙 _ ≫ cellAt b.hom T x) ≫ _ at h
  change (𝟙 _ ≫ cellAt u.inv T z ≫ 𝟙 _ ≫ (g.app T).toFunctor.map (cellAt ep.hom T y) ≫
    𝟙 _ ≫ 𝟙 _) ≫ _ = _
  simp only [Category.id_comp, Category.comp_id, Functor.map_comp] at h ⊢
  erw [Category.comp_id, Category.assoc]
  erw [Category.comp_id, Category.id_comp, Category.assoc, Category.assoc] at h
  have hn := (u.hom.as.app T).toNatTrans.naturality l
  have hc : cellAt u.hom T z ≫ cellAt u.inv T z = 𝟙 _ :=
    congrArg (fun m => cellAt m T z) u.hom_inv_id
  apply (cancel_epi ((u.hom.as.app T).toNatTrans.app z)).mp
  erw [← Category.assoc, hc, Category.id_comp]
  apply (cancel_epi ((g.app T).toFunctor.map ((p.app T).toFunctor.map l))).mp
  erw [← Category.assoc _ (cellAt u.hom T z), hn, Category.assoc]
  exact h

end HodgeAtoms.Stack
