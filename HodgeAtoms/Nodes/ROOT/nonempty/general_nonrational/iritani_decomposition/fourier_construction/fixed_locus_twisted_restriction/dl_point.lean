module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_loop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_twist


public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- At a fixed point, the cotangent linearization induces the loop on the base. -/
theorem bigJFixed_dl_point {M B U V Q : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hQ : IsDeligneMumford Q)
    (hB : IsAlgebraicStack B) (hV : IsAlgebraicStack V)
    {g : St M ⟶ St B} {r : St U ⟶ St V} {f : St Q ⟶ St B}
    {p a : St U ⟶ St M} {P : St V ⟶ St B} {j : St Q ⟶ St U}
    {i : St B ⟶ St V} {τ : St Q ⟶ St M}
    (cp : p ≫ g ≅ r ≫ P) (ca : a ≫ g ≅ r ≫ P) (b : j ≫ r ≅ f ≫ i) (ep : j ≫ p ≅ τ)
    (ea : j ≫ a ≅ τ) (β : i ≫ P ≅ 𝟙 _) (c : τ ≫ g ≅ f ≫ 𝟙 _)
    (η : f ≅ f)
    (hb : ∀ T x, cellAt cp.hom T ((j.app T).toFunctor.obj x) ≫
      (P.app T).toFunctor.map (cellAt b.hom T x) ≫ cellAt β.hom T ((f.app T).toFunctor.obj x) =
      (g.app T).toFunctor.map (cellAt ep.hom T x) ≫ cellAt c.hom T x)
    (hη : ∀ T x, (g.app T).toFunctor.map (cellAt ep.hom T x) ≫ cellAt c.hom T x ≫ cellAt η.hom T x =
      cellAt cp.hom T ((j.app T).toFunctor.obj x) ≫ cellAt ca.inv T ((j.app T).toFunctor.obj x) ≫
        (g.app T).toFunctor.map (cellAt ea.hom T x) ≫ cellAt c.hom T x)
    (A : RelativeDmCotangentPresentation g) (R : RelativeDmCotangentPresentation r)
    (F : RelativeDmCotangentPresentation f)
    (dL : (dmStackDerivedPullback p hM hU).obj (A.cotangentObject hM hB) ⟶
      (dmStackDerivedPullback a hM hU).obj (A.cotangentObject hM hB))
    (hm : dL ≫ (RelativeDmCotangentDescent hM hU hB hV g r a P ca A R).val =
      (RelativeDmCotangentDescent hM hU hB hV g r p P cp A R).val) :
    let K := A.cotangentObject hM hB
    let d := (RelativeDmCotangentDescent hM hQ hB hB g f τ (𝟙 _) c A F).val
    let u := (dmDerivedPullbackIdentityIso Q hQ).inv.app (F.cotangentObject hQ hB) ≫
      (RelativeDmCotangentDescent hQ hQ hB hB f f (𝟙 _) (𝟙 _)
        ((λ_ f) ≪≫ η ≪≫ (ρ_ f).symm) F F).val
    ((dmEtaleDerivedTriangleComparison p j τ ep hU hM hQ).inv.app K ≫
      (dmStackDerivedPullback j hU hQ).map dL ≫
      (dmEtaleDerivedTriangleComparison a j τ ea hU hM hQ).hom.app K) ≫ d = d ≫ u := by
  intro K d u
  obtain ⟨hp,ha⟩ := bigJFixed_dl_twist cp ca b ep ea β c η hb hη
  let w := b ≪≫ whiskerRightIso η i
  have hp' := bigJFixed_dl_face hM hU hQ hB hV cp w ep β
    (c ≪≫ whiskerRightIso η (𝟙 (St B))) hp A R F
  have ha' := bigJFixed_dl_face hM hU hQ hB hV ca w ea β c ha A R F
  unfold K d u
  rw [bigJFixed_dl_loop, Category.assoc, Category.assoc, ← ha',
    ← Category.assoc ((dmStackDerivedPullback j hU hQ).map dL), ← Functor.map_comp, hm,
    hp', Iso.inv_hom_id_app_assoc]

end HodgeAtoms.Stack
