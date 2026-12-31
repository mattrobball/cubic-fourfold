module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.linearization_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.linearization_calculation

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X Y : StackOver S}
variable {f : StackInGroupoids.Hom X.X Y.X}
variable {actX : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
variable {actY : DmStackGroupAction (S := S) (G := G) Y.X Y.toBase}
variable (m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY)
variable (hX : IsDeligneMumford X.X) (hY : IsAlgebraicStack Y.X)
variable (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
variable (hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X)
variable (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation m.onProduct)

attribute [local irreducible] dmCotangentTorusLinearization RelativeDmCotangentDescent dmStackDerivedPullback
set_option cleanup.letToHave false in
/-- Transport to a fixed model of the cotangent complex gives the same
linearization for every marked chart. Use the identity-square comparison
from the fixed presentation when choosing the new model isomorphism. -/
theorem bigJFixed_linearization_common
    {actY' : DmStackGroupAction (S := S) (G := G) Y.X Y.toBase}
    (m' : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY')
    (A' : RelativeDmCotangentPresentation f) (B' : RelativeDmCotangentPresentation m'.onProduct)
    (hb : actY.smul = actY'.smul) (hg : m.onProduct = m'.onProduct)
    (hFlat : Flat G.hom)
    {K : DerivedCategory.{u+1} (SheafOfModules.{u+1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))}
    (φ : K ≅ A.cotangentObject hX hY) :
    let φ' := φ ≪≫ dmCotangentIdentitySquareIso hX hY f A A'
    let P := dmStackDerivedPullback (groupSchemeActionProjectionPseudofunctor G X) hX hGX
    let D := dmStackDerivedPullback actX.smul hX hGX
    P.mapIso φ ≪≫ dmCotangentTorusLinearization (X := X) (Y := Y) m hX hY hGX hGY A B hFlat ≪≫ D.mapIso φ.symm =
    P.mapIso φ' ≪≫ dmCotangentTorusLinearization (X := X) (Y := Y) m' hX hY hGX hGY A' B' hFlat ≪≫ D.mapIso φ'.symm := by
  intro φ' P D
  have hc := bigJFixed_linearization_calculation hX hY hGX hGY f
    (groupSchemeActionProjectionPseudofunctor G X) actX.smul (groupSchemeActionProjectionPseudofunctor G Y)
    actY.smul actY'.smul m.onProduct m'.onProduct hb hg m.onProduct_snd m.smul_hom
    m'.onProduct_snd m'.smul_hom A' B B' _ _
    (dmCotangentTorusLinearization_hom_comp (X := X) (Y := Y) m hX hY hGX hGY A' B hFlat)
    (dmCotangentTorusLinearization_hom_comp (X := X) (Y := Y) m' hX hY hGX hGY A' B' hFlat)
    (dmCotangentActionSquareIsos (X := X) (Y := Y) m' hX hY hGX hGY A' B' hFlat).2
  have hj := bigJFixed_linearization_source (X := X) (Y := Y) m hX hY hGX hGY A B A' hFlat
  apply Iso.ext
  simp only [φ', Iso.trans_hom,Iso.symm_hom,Iso.trans_inv,Functor.mapIso_hom,
    CategoryTheory.Functor.map_comp,Category.assoc]
  rw [← hc, ← Category.assoc (P.map (dmCotangentIdentitySquareIso hX hY f A A').hom), ← hj]
  simp only [Category.assoc]
  rw [← D.map_comp_assoc (dmCotangentIdentitySquareIso hX hY f A A').hom,
    Iso.hom_inv_id, D.map_id, Category.id_comp]

end HodgeAtoms.Stack
