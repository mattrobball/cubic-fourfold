module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cotangent_product
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent.api
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false in
local notation "Pt(" S ")" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

/-- For an equivariant tower over a scheme the normalized comparison
of its two relative cotangent objects intertwines action descent. -/
theorem equivariantCotangentTower {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X B : StackOver S} {p : StackInGroupoids.Hom X.X B.X}
    {a : DmStackGroupAction (G := G) X.X X.toBase}
    {b : DmStackGroupAction (G := G) B.X B.toBase}
    {s : DmStackGroupAction (G := G) Pt(S).X Pt(S).toBase}
    (m : EquivariantDmStackMorphism X.X Pt(S).X X.toBase Pt(S).toBase X.toBase a s)
    (r : EquivariantDmStackMorphism X.X B.X X.toBase B.toBase p a b)
    (k : EquivariantDmStackMorphism B.X Pt(S).X B.toBase Pt(S).toBase B.toBase b s)
    (hX : IsDeligneMumford X.X) (hB : IsAlgebraicStack B.X) (hS : IsAlgebraicStack Pt(S).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hGB : IsAlgebraicStack (groupSchemeActionProduct G B).X)
    (hGS : IsAlgebraicStack (groupSchemeActionProduct G Pt(S)).X)
    (hf : Flat G.hom) (ht : IsDeligneMumford (tripDom (G := G) X.toBase))
    (e : 𝟙 X.X.toSchPseudofunctor ≫ X.toBase ≅ p ≫ B.toBase)
    (e' : 𝟙 (groupSchemeActionProduct G X).X.toSchPseudofunctor ≫ m.onProduct ≅
      r.onProduct ≫ k.onProduct)
    (F : RelativeDmCotangentPresentation X.toBase) (P : RelativeDmCotangentPresentation p)
    (F' : RelativeDmCotangentPresentation m.onProduct)
    (P' : RelativeDmCotangentPresentation r.onProduct) :
    IsEquivariantDerivedHom hX a
      (dmCotangentActionDescent (X := X) (Y := Pt(S)) m hX hS hGX hGS F F' hf ht)
      (dmCotangentActionDescent (X := X) (Y := B) r hX hB hGX hGB P P' hf ht)
      ((dmDerivedPullbackIdentityIso X.X hX).inv.app (F.cotangentObject hX hS) ≫
       (RelativeDmCotangentDescent hX hX hS hB X.toBase p (𝟙 X.X.toSchPseudofunctor) B.toBase e F P).val) := by
  have hpr := relativeDmCotangentChangeBaseMap_product hX hGX hB hGB hS hGS
    X.toBase m.onProduct p r.onProduct B.toBase k.onProduct e e'
    (groupSchemeActionProjectionPseudofunctor G X)
    (groupSchemeActionProjectionPseudofunctor G B)
    (groupSchemeActionProjectionPseudofunctor G Pt(S))
    (eqToIso k.onProduct_snd.symm) (eqToIso r.onProduct_snd.symm)
    (eqToIso m.onProduct_snd.symm) F F' P P'
  have hac := relativeDmCotangentChangeBaseMap_product hX hGX hB hGB hS hGS
    X.toBase m.onProduct p r.onProduct B.toBase k.onProduct e e'
    a.smul b.smul s.smul (eqToIso k.smul_hom) (eqToIso r.smul_hom)
    (eqToIso m.smul_hom) F F' P P'
  have hi := (dmCotangentActionSquareIsos (X := X) (Y := B) r hX hB hGX hGB P P' hf).2
  have hr := dmCotangentTorusLinearization_hom_comp (X := X) (Y := B) r hX hB hGX hGB P P' hf
  have hm := dmCotangentTorusLinearization_hom_comp (X := X) (Y := Pt(S)) m hX hS hGX hGS F F' hf
  rw [isEquivariantDerivedHom_iff, dmCotangentActionDescent_descentIso,
    dmCotangentActionDescent_descentIso]
  apply (cancel_mono (RelativeDmCotangentDescent hX hGX hB hGB p r.onProduct
    a.smul b.smul (eqToIso r.smul_hom) P P').val).mp
  rw [Category.assoc, hr, hpr, Category.assoc, hac,
    ← Category.assoc (dmCotangentTorusLinearization (X := X) (Y := Pt(S)) m hX hS hGX hGS F F' hf).hom, hm]

end HodgeAtoms
