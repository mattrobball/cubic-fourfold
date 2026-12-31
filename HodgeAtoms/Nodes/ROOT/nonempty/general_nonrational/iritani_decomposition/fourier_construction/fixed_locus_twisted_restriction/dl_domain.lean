module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_preimage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_twist


public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

attribute [local irreducible] instCategoryDerivedCategory
local notation "pr[" G "," X "]" => groupSchemeActionProjectionPseudofunctor G X

set_option cleanup.letToHave false in
/-- Compute the relative cotangent action from the two equivariant
faces and the marked loop, with no choice of section on the domain. -/
theorem bigJFixed_dl_domain {S : Scheme.{0}} {G : Over S}
    (M B : StackOver S) (t : Over.mk (𝟙 S) ⟶ G)
    {Q : StackInGroupoids.{0}} (hM : IsDeligneMumford M.X)
    (hU : IsDeligneMumford (groupSchemeActionProduct G M).X) (hQ : IsDeligneMumford Q)
    (hB : IsAlgebraicStack B.X) (hV : IsAlgebraicStack (groupSchemeActionProduct G B).X)
    {g p : St M.X ⟶ St B.X} {f : St Q ⟶ St B.X}
    {a : St (groupSchemeActionProduct G M).X ⟶ St M.X}
    {r : St (groupSchemeActionProduct G M).X ⟶ St (groupSchemeActionProduct G B).X}
    {j : St Q ⟶ St (groupSchemeActionProduct G M).X} {τ : St Q ⟶ St M.X}
    (ψ : g ≅ p) (hi : a.vcomp p = (pr[G,M]).vcomp p)
    (hr : r.vcomp (actFst (G := G) B.toBase) = actFst (G := G) M.toBase)
    (hs : r.vcomp pr[G,B] = (pr[G,M]).vcomp p)
    (hg : M.toBase = g.vcomp B.toBase)
    (hf : j.vcomp (actFst (G := G) M.toBase) = τ.vcomp (M.toBase.vcomp (schemeStackMap t.left)))
    (ep : j ≫ pr[G,M] ≅ τ) (ea : j ≫ a ≅ τ) (c : τ ≫ g ≅ f ≫ 𝟙 _) (η : f ≅ f)
    (A : RelativeDmCotangentPresentation g) (R : RelativeDmCotangentPresentation r)
    (F : RelativeDmCotangentPresentation f) :
    let p₀ : St (groupSchemeActionProduct G M).X ⟶ St M.X := pr[G,M]
    let P : St (groupSchemeActionProduct G B).X ⟶ St B.X := pr[G,B]
    let cp : p₀ ≫ g ≅ r ≫ P := whiskerLeftIso p₀ ψ ≪≫ eqToIso hs.symm
    let ca : a ≫ g ≅ r ≫ P := whiskerLeftIso a ψ ≪≫ eqToIso (hi.trans hs.symm)
    let w : p₀ ≫ g ≅ a ≫ g := whiskerLeftIso p₀ ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso a ψ.symm
    ∀ (dL : (dmStackDerivedPullback p₀ hM hU).obj (A.cotangentObject hM hB) ⟶
      (dmStackDerivedPullback a hM hU).obj (A.cotangentObject hM hB)),
    (∀ T x, (g.app T).toFunctor.map (cellAt ep.hom T x) ≫ cellAt c.hom T x ≫ cellAt η.hom T x =
      cellAt w.hom T ((j.app T).toFunctor.obj x) ≫
        (g.app T).toFunctor.map (cellAt ea.hom T x) ≫ cellAt c.hom T x) →
    dL ≫ (RelativeDmCotangentDescent hM hU hB hV g r a P ca A R).val =
      (RelativeDmCotangentDescent hM hU hB hV g r p₀ P cp A R).val →
    let K := A.cotangentObject hM hB
    let d := (RelativeDmCotangentDescent hM hQ hB hB g f τ (𝟙 _) c A F).val
    let u := (dmDerivedPullbackIdentityIso Q hQ).inv.app (F.cotangentObject hQ hB) ≫
      (RelativeDmCotangentDescent hQ hQ hB hB f f (𝟙 _) (𝟙 _)
        ((λ_ f) ≪≫ η ≪≫ (ρ_ f).symm) F F).val
    ((dmEtaleDerivedTriangleComparison p₀ j τ ep hU hM hQ).inv.app K ≫
      (dmStackDerivedPullback j hU hQ).map dL ≫
      (dmEtaleDerivedTriangleComparison a j τ ea hU hM hQ).hom.app K) ≫ d = d ≫ u := by
  intro p₀ P cp ca w dL hη hm
  have he : (j.vcomp r).vcomp (actFst (G := G) B.toBase) =
      τ.vcomp (g.vcomp (B.toBase.vcomp (schemeStackMap t.left))) := by
    refine (Category.assoc (obj := StackInGroupoids.{0}) j r _).trans ?_
    refine (congrArg (fun k => j.vcomp k) hr).trans (hf.trans ?_)
    rw [hg]
    exact congrArg (fun k => τ.vcomp k) (Category.assoc (obj := StackInGroupoids.{0}) g B.toBase _)
  obtain ⟨i,β,b,hb⟩ := bigJFixed_dl_preimage B t he ep c cp
  refine bigJFixed_dl_point hM hU hQ hB hV cp ca b ep ea β c η hb ?_ A R F dL hm
  have hw : w = cp ≪≫ ca.symm := by
    apply Iso.ext
    simp [w, cp, ca]
    erw [eqToIso.hom, eqToIso.hom, eqToHom_trans_assoc]
  intro T x
  have h := hη T x
  rw [hw] at h
  exact h.trans (Category.assoc _ _ _)

end HodgeAtoms.Stack
