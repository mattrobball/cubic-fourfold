module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translate_conjugate
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Restricting the ambient operator on an ordering agrees with first evaluating
the restricted descent on the section and then pulling it to the ordering. -/
theorem bigJFixed_section_transport {X F TX TF U : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF) (hU : IsDeligneMumford U)
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (r : StackInGroupoids.Hom TF F)
    (s : StackInGroupoids.Hom F TF) (u : Cell(F,F;s.vcomp r,𝟙 F.toSchPseudofunctor))
    (b : Cell(TF,X;r.vcomp i,h.vcomp p)) (z : Cell(TF,X;r.vcomp i,h.vcomp a))
    (q : StackInGroupoids.Hom U F) (K : D[X])
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K) :
    let v := (Bicategory.associator (B := SchPseudofunctor.{0}) s r i).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) u i ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) i
    let l := s.vcomp h
    let ep := Bicategory.associator (B := SchPseudofunctor.{0}) s h p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s b.symm ≪≫ v
    let ea := Bicategory.associator (B := SchPseudofunctor.{0}) s h a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s z.symm ≪≫ v
    let j := q.vcomp l
    let jp := Bicategory.associator (B := SchPseudofunctor.{0}) q l p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q ep ≪≫ @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory (F := U.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (q.vcomp i)
    let ja := Bicategory.associator (B := SchPseudofunctor.{0}) q l a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q ea ≪≫ @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory (F := U.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (q.vcomp i)
    let θ := dmEtaleDerivedTriangleComparison p j (q.vcomp i) jp hTX hX hU
    let θ₂ := dmEtaleDerivedTriangleComparison a j (q.vcomp i) ja hTX hX hU
    let cmp := (dmDerivedPullbackCompIso i q hX hF hU).app K
    let c := (dmEtaleDerivedTriangleComparison r s (𝟙 F.toSchPseudofunctor) u hTF hF hF ≪≫
      dmDerivedPullbackIdentityIso F hF).app ((dmStackDerivedPullback i hX hF).obj K)
    let B := dmDerivedPullbackSquareOfTwoCell i r p h b hX hF hTX hTF
    let A := dmDerivedPullbackSquareOfTwoCell i r a h z hX hF hTX hTF
    θ.inv.app K ≫ (dmStackDerivedPullback j hTX hU).map δ.hom ≫ θ₂.hom.app K =
      cmp.hom ≫ (dmStackDerivedPullback q hF hU).map
        (c.inv ≫ (dmStackDerivedPullback s hTF hF).map
          (B.hom.app K ≫ (dmStackDerivedPullback h hTX hTF).map δ.hom ≫ A.inv.app K) ≫ c.hom) ≫
        cmp.inv := by
  intro v l ep ea j jp ja θ θ₂ cmp c B A
  let P := dmEtaleDerivedTriangleComparison p l i ep hTX hX hF
  let R := dmEtaleDerivedTriangleComparison a l i ea hTX hX hF
  let C := dmDerivedPullbackCompIso h s hTX hTF hF
  let D₁ := dmDerivedPullbackCompIso l q hTX hF hU
  have he := bigJFixed_translate_conjugate (dmStackDerivedPullback s hTF hF)
    ((dmStackDerivedPullback l hTX hF).mapIso δ) ((dmStackDerivedPullback h hTX hTF).mapIso δ)
    (C.app _) (C.app _) c.symm (B.app K).symm (A.app K).symm (P.app K) (R.app K)
    (bigJFixed_section_face hX hF hTX hTF i h p r s u b K)
    (bigJFixed_section_face hX hF hTX hTF i h a r s u z K)
    (C.hom.naturality δ.hom)
  have hi : (dmEtaleDerivedTriangleComparison i q (q.vcomp i) (Iso.refl _) hF hX hU).hom.app K =
      cmp.inv := by
    rw [dmEtaleDerivedTriangleComparison_eq]
    simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2,
      Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, dmEtaleDerivedTwoMorphism_refl_app,
      Category.comp_id, cmp, Iso.app_inv]
  refine (bigJFixed_translate_conjugate (dmStackDerivedPullback q hF hU)
    ((dmStackDerivedPullback j hTX hU).mapIso δ) ((dmStackDerivedPullback l hTX hF).mapIso δ)
    (D₁.app _) (D₁.app _) cmp (P.app K) (R.app K) (θ.app K) (θ₂.app K)
    ?_ ?_ (D₁.hom.naturality δ.hom)).trans ?_
  · exact (bigJFixed_triangle_expand hX hTX hF hU p l q i _ ep (Iso.refl _) K).trans
      (by rw [hi]; rfl)
  · exact (bigJFixed_triangle_expand hX hTX hF hU a l q i _ ea (Iso.refl _) K).trans
      (by rw [hi]; rfl)
  · exact congrArg (fun x => cmp.hom ≫ (dmStackDerivedPullback q hF hU).map x ≫ cmp.inv) he
end HodgeAtoms.Stack
