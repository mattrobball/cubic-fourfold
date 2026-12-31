module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_loop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_fix
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso


public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Lift the test point to the group product of the domain stack.
The projection of the lift is prescribed, including its two-cell. -/
theorem bigJFixed_dl_preimage {S : Scheme.{0}} {G : Over S}
    (B : StackOver S) (t : Over.mk (𝟙 S) ⟶ G)
    {M U Q : StackInGroupoids.{0}}
    {g : St M ⟶ St B.X} {r : St U ⟶ St (groupSchemeActionProduct G B).X}
    {f : St Q ⟶ St B.X} {p : St U ⟶ St M} {j : St Q ⟶ St U} {τ : St Q ⟶ St M}
    (hf : (j.vcomp r).vcomp (actFst (G := G) B.toBase) =
      τ.vcomp (g.vcomp (B.toBase.vcomp (schemeStackMap t.left))))
    (ep : j ≫ p ≅ τ) (c : τ ≫ g ≅ f ≫ 𝟙 _) :
    let P : St (groupSchemeActionProduct G B).X ⟶ St B.X := groupSchemeActionProjectionPseudofunctor G B
    ∀ cp : p ≫ g ≅ r ≫ P, ∃ (i : St B.X ⟶ St (groupSchemeActionProduct G B).X)
      (β : i ≫ P ≅ 𝟙 _) (b : j ≫ r ≅ f ≫ i),
      ∀ T x, cellAt cp.hom T ((j.app T).toFunctor.obj x) ≫
        (P.app T).toFunctor.map (cellAt b.hom T x) ≫ cellAt β.hom T ((f.app T).toFunctor.obj x) =
        (g.app T).toFunctor.map (cellAt ep.hom T x) ≫ cellAt c.hom T x := by
  intro P cp
  obtain ⟨i,hi,hi'⟩ := bigJFixed_point_section B G t
  let β : i ≫ P ≅ 𝟙 (St B.X) := eqToIso hi
  let L : St B.X ⟶ St (schemeStack G.left) := B.toBase.vcomp (schemeStackMap t.left)
  have he := hom_schemeStack_eq_of_iso (X := Q) (S := G.left)
    ((α_ τ g L).symm ≪≫ whiskerRightIso (c ≪≫ (ρ_ f)) L)
  have hg := hf.trans (he.trans ((congrArg (fun k => f.vcomp k) hi'.symm).trans
    (Category.assoc (obj := StackInGroupoids.{0}) f i (actFst (G := G) B.toBase)).symm))
  let v := (α_ j r P) ≪≫ whiskerLeftIso j cp.symm ≪≫ (α_ j p g).symm ≪≫
    whiskerRightIso ep g ≪≫ c ≪≫ whiskerLeftIso f β.symm ≪≫ (α_ f i P).symm
  obtain ⟨b,hb⟩ := exists_actionProductCell G B (j.vcomp r) (f.vcomp i) hg v
  refine ⟨i,β,b,?_⟩
  intro T x
  let y := (j.app T).toFunctor.obj x
  let z := (f.app T).toFunctor.obj x
  have h := congrArg (fun e => cellAt e.hom T x) hb
  change (P.app T).toFunctor.map (cellAt b.hom T x) =
    𝟙 _ ≫ cellAt cp.inv T y ≫ 𝟙 _ ≫ (g.app T).toFunctor.map (cellAt ep.hom T x) ≫
      cellAt c.hom T x ≫ cellAt β.inv T z ≫ 𝟙 _ at h
  have hc : cellAt cp.hom T y ≫ cellAt cp.inv T y = 𝟙 _ :=
    congrArg (fun m => cellAt m T y) cp.hom_inv_id
  have hd : cellAt β.inv T z ≫ cellAt β.hom T z = 𝟙 _ :=
    congrArg (fun m => cellAt m T z) β.inv_hom_id
  erw [h, Category.id_comp, Category.id_comp, Category.comp_id, Category.assoc,
    Category.assoc, Category.assoc, hd, Category.comp_id, ← Category.assoc, hc, Category.id_comp]
  rfl

end HodgeAtoms.Stack
