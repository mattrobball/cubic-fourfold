module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_arm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_fix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_lift
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "St" => StackInGroupoids.toSchPseudofunctor
set_option quotPrecheck false in
local notation "Base" S:arg => (⟨schemeStack S, 𝟙 (St (schemeStack S))⟩ : StackOver S)

attribute [local instance] smallEtaleHasDerivedCategory

set_option cleanup.letToHave false in
/-- Use a single fixing cell for the inverse absolute cotangent action
and for the loop on the domain. -/
theorem bigJFixed_dl_fixed {S : Scheme.{0}} {G : Over S} [GrpObj G]
    (M : StackOver S) {act : DmStackGroupAction (G := G) M.X M.toBase}
    {actS : DmStackGroupAction (G := G) (Base S).X (Base S).toBase}
    (m : EquivariantDmStackMorphism M.X (Base S).X M.toBase (Base S).toBase M.toBase act actS)
    (t : Over.mk (𝟙 S) ⟶ G)
    (σ : St M.X ⟶ St (groupSchemeActionProduct G M).X)
    (ep : σ ≫ groupSchemeActionProjectionPseudofunctor G M ≅ 𝟙 _)
    (ht : σ.vcomp (actFst (G := G) M.toBase) = M.toBase.vcomp (schemeStackMap t.left))
    (hM : IsDeligneMumford M.X) (hS : IsAlgebraicStack (schemeStack S))
    (hU : IsDeligneMumford (groupSchemeActionProduct G M).X)
    (hV : IsAlgebraicStack (groupSchemeActionProduct G (Base S)).X)
    (hFlat : Flat G.hom) (hTriple : IsDeligneMumford (tripDom (G := G) M.toBase))
    (hs : actS.smul = groupSchemeActionProjectionPseudofunctor G (Base S))
    (A : RelativeDmCotangentPresentation M.toBase) (B : RelativeDmCotangentPresentation m.onProduct)
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (r : St Q ⟶ St M.X) (j : St Q ⟶ St (groupSchemeActionProduct G M).X)
    (hf : j.vcomp (actFst (G := G) M.toBase) = r.vcomp (M.toBase.vcomp (schemeStackMap t.left)))
    (jp : j ≫ groupSchemeActionProjectionPseudofunctor G M ≅ r)
    (ja : j ≫ act.smul ≅ r)
    {D : StackInGroupoids.{0}} {g : St M.X ⟶ St D} {q : St Q ⟶ St D}
    (u : groupSchemeActionProjectionPseudofunctor G M ≫ g ≅ act.smul ≫ g)
    (c : r ≫ g ≅ q ≫ 𝟙 _) (η : q ≅ q)
    (hη : ∀ T x, (g.app T).toFunctor.map (cellAt jp.hom T x) ≫ cellAt c.hom T x ≫ cellAt η.hom T x =
      cellAt u.hom T ((j.app T).toFunctor.obj x) ≫
        (g.app T).toFunctor.map (cellAt ja.hom T x) ≫ cellAt c.hom T x) :
    let k : St M.X ⟶ St M.X := σ ≫ act.smul
    let p : St (groupSchemeActionProduct G M).X ⟶ St M.X := groupSchemeActionProjectionPseudofunctor G M
    let K := A.cotangentObject hM hS
    let δ : (dmStackDerivedPullback p hM hU).obj K ≅ (dmStackDerivedPullback act.smul hM hU).obj K :=
      (dmCotangentActionDescent (X := M) (Y := Base S) (actX := act) (actY := actS)
        (f := M.toBase) m hM hS hU hV A B hFlat hTriple).descentIso
    ∃ (b : r ≫ k ≅ r) (w : k ≫ g ≅ g ≫ 𝟙 _),
      (∀ T x, cellAt w.hom T ((r.app T).toFunctor.obj x) ≫ cellAt c.hom T x ≫
        cellAt η.hom T x = (g.app T).toFunctor.map (cellAt b.hom T x) ≫ cellAt c.hom T x) ∧
      ∀ ck : (k ≫ M.toBase : St M.X ⟶ St (schemeStack S)) ≅ M.toBase ≫ 𝟙 (St (schemeStack S)),
      (dmEtaleDerivedTriangleComparison k r r b hM hM hQ).inv.app K ≫
        (dmStackDerivedPullback r hM hQ).map
          (RelativeDmCotangentDescent hM hM hS hS M.toBase M.toBase k (𝟙 _) ck A A).val =
      (dmEtaleDerivedTriangleComparison act.smul j r ja hU hM hQ).inv.app K ≫
        (dmStackDerivedPullback j hU hQ).map δ.inv ≫
        (dmEtaleDerivedTriangleComparison p j r jp hU hM hQ).hom.app K := by
  intro k p K δ
  have hf' := hf.trans ((congrArg (fun u => r.vcomp u) ht.symm).trans
    (Category.assoc (obj := StackInGroupoids.{0}) r σ (actFst (G := G) M.toBase)).symm)
  have lift := bigJFixed_point_fix (Q := Q) G M act.smul σ r j hf' ep jp ja
  let α : j ≅ r ≫ σ := lift.choose
  let b := lift.choose_spec.choose
  have h := lift.choose_spec.choose_spec
  refine ⟨b, _, bigJFixed_dl_lift u c η ep α b jp ja h.1 h.2 hη, fun ck => ?_⟩
  have sec := bigJFixed_dl_section (G := G) (act := act) (actS := actS) M m t σ ep ht
  have ds := bigJFixed_dl_descent (G := G) (f := M.toBase) (actX := act) (actY := actS) (X := M) (Y := Base S) m hM hS hU hV A B hFlat hTriple hs
  exact bigJFixed_dl_arm hM hU hQ hS hV
    (g := M.toBase) (f := m.onProduct) (p := p) (a := act.smul)
    (P := groupSchemeActionProjectionPseudofunctor G (Base S))
    (σ := σ) (i := sec.choose) (k := k) (r := r) (j := j) ds.choose ds.choose_spec.choose
    (Classical.choice sec.choose_spec.2) ep (Iso.refl _) (Classical.choice sec.choose_spec.1) ck b α jp ja h.1 h.2
    A B δ ds.choose_spec.choose_spec
end HodgeAtoms.Stack
