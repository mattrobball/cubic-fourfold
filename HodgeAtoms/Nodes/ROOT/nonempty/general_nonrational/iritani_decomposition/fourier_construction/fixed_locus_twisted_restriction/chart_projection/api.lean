module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_projection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_projection

public section
open AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding equation for the comparison cell on one projection of a product chart. -/
theorem bigJFixed_chart_projection_def {S : Scheme.{0}} {W X A D : StackOver S}
    (x : StackOver.Hom W X) (u : StackOver.Hom D A)
    (p : StackOver.Hom X A) (k : StackOver.Hom W D)
    (e : (x.left ≫ p.left : St W.X ⟶ St A.X) ≅ k.left ≫ u.left)
    (C : RelativeConeEmbeddingChart p.left) {U P : Scheme.{0}}
    (i : U ⟶ P) (l : U ⟶ C.U) (r : P ⟶ C.P) (w : i ≫ r = l ≫ C.i)
    (m : St (schemeStack U) ⟶ St W.X) (n : St (schemeStack P) ⟶ St D.X)
    (s : m ≫ x.left ≅ schemeStackMap l ≫ C.toSource)
    (t : n ≫ u.left ≅ schemeStackMap r ≫ C.toTarget) :
    bigJFixed_chart_projection x u p k e C i l r w m n s t =
      let ii : St (schemeStack U) ⟶ St (schemeStack P) := schemeStackMap i
      let rr : St (schemeStack P) ⟶ St (schemeStack C.P) := schemeStackMap r
      let ll : St (schemeStack U) ⟶ St (schemeStack C.U) := schemeStackMap l
      let ci : St (schemeStack C.U) ⟶ St (schemeStack C.P) := schemeStackMap C.i
      let cs : St (schemeStack C.U) ⟶ St X.X := C.toSource
      let ct : St (schemeStack C.P) ⟶ St A.X := C.toTarget
      let xx : St W.X ⟶ St X.X := x.left
      let uu : St D.X ⟶ St A.X := u.left
      let pp : St X.X ⟶ St A.X := p.left
      let kk : St W.X ⟶ St D.X := k.left
      (α_ ii n uu) ≪≫ Bicategory.whiskerLeftIso ii t ≪≫
      (α_ ii rr ct).symm ≪≫
      Bicategory.whiskerRightIso (eqToIso (schemeStackMap_comp_eq i r).symm ≪≫
        eqToIso (congrArg schemeStackMap w) ≪≫ eqToIso (schemeStackMap_comp_eq l C.i)) ct ≪≫
      (α_ ll ci ct) ≪≫ Bicategory.whiskerLeftIso ll
        (Bicategory.whiskerRightIso (eqToIso (schemeStackMap_def C.i)) ct ≪≫ C.overTarget) ≪≫
      (α_ ll cs pp).symm ≪≫ Bicategory.whiskerRightIso s.symm pp ≪≫
      (α_ m xx pp) ≪≫ Bicategory.whiskerLeftIso m e ≪≫ (α_ m kk uu).symm := by
  rfl

end HodgeAtoms
