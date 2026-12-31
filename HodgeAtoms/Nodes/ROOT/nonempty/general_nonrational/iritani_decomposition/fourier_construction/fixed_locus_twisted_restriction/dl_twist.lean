module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_face


public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Twisting the point square by the loop gives compatible squares for both faces. -/
theorem bigJFixed_dl_twist {M B U V Q : StackInGroupoids.{0}}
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
        (g.app T).toFunctor.map (cellAt ea.hom T x) ≫ cellAt c.hom T x) :
    let w := b ≪≫ whiskerRightIso η i
    (∀ T x, cellAt cp.hom T ((j.app T).toFunctor.obj x) ≫
      (P.app T).toFunctor.map (cellAt w.hom T x) ≫ cellAt β.hom T ((f.app T).toFunctor.obj x) =
      (g.app T).toFunctor.map (cellAt ep.hom T x) ≫
        cellAt (c ≪≫ whiskerRightIso η (𝟙 (St B))).hom T x) ∧
    (∀ T x, cellAt ca.hom T ((j.app T).toFunctor.obj x) ≫
      (P.app T).toFunctor.map (cellAt w.hom T x) ≫ cellAt β.hom T ((f.app T).toFunctor.obj x) =
      (g.app T).toFunctor.map (cellAt ea.hom T x) ≫ cellAt c.hom T x) := by
  intro w
  have hw (T) (x : (St Q).obj T) :
      cellAt cp.hom T ((j.app T).toFunctor.obj x) ≫
      (P.app T).toFunctor.map (cellAt w.hom T x) ≫ cellAt β.hom T ((f.app T).toFunctor.obj x) =
      (g.app T).toFunctor.map (cellAt ep.hom T x) ≫ cellAt c.hom T x ≫ cellAt η.hom T x := by
    have he : cellAt w.hom T x = cellAt b.hom T x ≫ (i.app T).toFunctor.map (cellAt η.hom T x) := rfl
    erw [he, Functor.map_comp, Category.assoc]
    erw [(β.hom.as.app T).toNatTrans.naturality (cellAt η.hom T x)]
    have eq := congrArg (fun m => m ≫ cellAt η.hom T x) (hb T x)
    erw [Category.assoc, Category.assoc, Category.assoc] at eq
    exact eq
  refine ⟨fun T x => hw T x, ?_⟩
  intro T x
  have hh := (hw T x).trans (hη T x)
  let e := (cp.hom.as.app T).toNatTrans.app ((j.app T).toFunctor.obj x)
  have h' := (cancel_epi e).mp hh
  rw [h']
  have hc : cellAt ca.hom T ((j.app T).toFunctor.obj x) ≫
      cellAt ca.inv T ((j.app T).toFunctor.obj x) = 𝟙 _ :=
    congrArg (fun m => cellAt m T ((j.app T).toFunctor.obj x)) ca.hom_inv_id
  erw [← Category.assoc, hc, Category.id_comp]; rfl

end HodgeAtoms.Stack
