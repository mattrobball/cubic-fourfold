module
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent.api
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Over a trivial target action the two cotangent descent faces have
the same base projection. -/
theorem bigJFixed_dl_descent {S : Scheme.{0}} {G : Over S} [GrpObj G] {X Y : StackOver S}
    {f : StackInGroupoids.Hom X.X Y.X}
    {actX : DmStackGroupAction (G := G) X.X X.toBase}
    {actY : DmStackGroupAction (G := G) Y.X Y.toBase}
    (m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY)
    (hX : IsDeligneMumford X.X) (hY : IsAlgebraicStack Y.X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X)
    (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation m.onProduct)
    (hFlat : Flat G.hom) (hTriple : IsDeligneMumford (tripDom (G := G) X.toBase))
    (h : actY.smul = groupSchemeActionProjectionPseudofunctor G Y) :
    let p := groupSchemeActionProjectionPseudofunctor G X
    let P := groupSchemeActionProjectionPseudofunctor G Y
    let δ := (dmCotangentActionDescent (X := X) (Y := Y) m hX hY hGX hGY A B hFlat hTriple).descentIso
    ∃ (cp : (p ≫ f : St (groupSchemeActionProduct G X).X ⟶ St Y.X) ≅ m.onProduct ≫ P)
      (ca : (actX.smul ≫ f : St (groupSchemeActionProduct G X).X ⟶ St Y.X) ≅ m.onProduct ≫ P),
      δ.hom ≫ (RelativeDmCotangentDescent hX hGX hY hGY f m.onProduct actX.smul P ca A B).val =
        (RelativeDmCotangentDescent hX hGX hY hGY f m.onProduct p P cp A B).val := by
  intro p P δ
  have hm := dmCotangentTorusLinearization_hom_comp (X := X) (Y := Y) m hX hY hGX hGY A B hFlat
  have he : δ = _ := dmCotangentActionDescent_descentIso (X := X) (Y := Y)
    m hX hY hGX hGY A B hFlat hTriple
  rw [← he] at hm
  have aux (u v : St (groupSchemeActionProduct G Y).X ⟶ St Y.X) (hu : u = v)
      (ca : (actX.smul ≫ f : St (groupSchemeActionProduct G X).X ⟶ St Y.X) ≅ m.onProduct ≫ u) :
      ∃ ca', (RelativeDmCotangentDescent hX hGX hY hGY f m.onProduct actX.smul v ca' A B).val =
        (RelativeDmCotangentDescent hX hGX hY hGY f m.onProduct actX.smul u ca A B).val := by
    subst u
    exact ⟨ca,rfl⟩
  have r := aux actY.smul P h (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
    (F := St (groupSchemeActionProduct G X).X) (G := St Y.X)) _ _ m.smul_hom)
  refine ⟨@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
    (F := St (groupSchemeActionProduct G X).X) (G := St Y.X)) _ _ m.onProduct_snd.symm, r.choose, ?_⟩
  rw [r.choose_spec]
  exact hm
end HodgeAtoms.Stack
