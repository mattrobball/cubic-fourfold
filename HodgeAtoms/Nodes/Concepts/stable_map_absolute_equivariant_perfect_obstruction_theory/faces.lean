module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent.api
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.whisker

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {X B : StackOver S}
    {p : StackInGroupoids.Hom X.X B.X}
    {a : DmStackGroupAction (G := G) X.X X.toBase}
    {b : DmStackGroupAction (G := G) B.X B.toBase}
    (r : EquivariantDmStackMorphism X.X B.X X.toBase B.toBase p a b)
    (hX : IsDeligneMumford X.X) (hB : IsAlgebraicStack B.X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hGB : IsAlgebraicStack (groupSchemeActionProduct G B).X)
    (P : RelativeDmCotangentPresentation p) (P' : RelativeDmCotangentPresentation r.onProduct)
    (hf : Flat G.hom)
    (hb : b.smul = groupSchemeActionProjectionPseudofunctor G B)
    (hi : a.smul.vcomp p = (groupSchemeActionProjectionPseudofunctor G X).vcomp p)

local notation "prX" => groupSchemeActionProjectionPseudofunctor G X
local notation "prB" => groupSchemeActionProjectionPseudofunctor G B

include hb in
theorem cotangentTrivialFaces :
    let c := (RelativeDmCotangentDescent hX hGX hB hGB p r.onProduct
      a.smul prB (eqToIso (hi.trans r.onProduct_snd.symm)) P P').val
    IsIso c ∧ (dmCotangentTorusLinearization r hX hB hGX hGB P P' hf).hom ≫ c =
      (RelativeDmCotangentDescent hX hGX hB hGB p r.onProduct prX prB
        (eqToIso r.onProduct_snd.symm) P P').val := by
  have h : ∀ (j : StackInGroupoids.Hom (groupSchemeActionProduct G B).X B.X)
      (_ : j = prB) (e : a.smul.vcomp p = r.onProduct.vcomp j),
      (RelativeDmCotangentDescent hX hGX hB hGB p r.onProduct a.smul j (eqToIso e) P P').val =
      (RelativeDmCotangentDescent hX hGX hB hGB p r.onProduct a.smul prB
        (eqToIso (hi.trans r.onProduct_snd.symm)) P P').val := by
    intro j hj e
    subst j
    rfl
  dsimp only
  rw [← h b.smul hb r.smul_hom]
  exact ⟨(dmCotangentActionSquareIsos r hX hB hGX hGB P P' hf).2,
    dmCotangentTorusLinearization_hom_comp r hX hB hGX hGB P P' hf⟩

include hb in
theorem cotangentInvariantFaces
    (ht : IsDeligneMumford (tripDom (G := G) X.toBase))
    {g : StackInGroupoids.Hom X.X B.X}
    (ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := X.X.toSchPseudofunctor)
      (G := B.X.toSchPseudofunctor)) g p)
    (L : RelativeDmCotangentPresentation g)
    (d : EquivariantActionGroupoidDescent S G hX a (L.cotangentObject hX hB)
      hGX (smallEtaleHasDerivedCategory _) ht (smallEtaleHasDerivedCategory _))
    (he : IsEquivariantDerivedHom hX a d
      (dmCotangentActionDescent (X := X) (Y := B) r hX hB hGX hGB P P' hf ht)
      ((dmDerivedPullbackIdentityIso X.X hX).inv.app (L.cotangentObject hX hB) ≫
        (RelativeDmCotangentDescent hX hX hB hB g p (𝟙 _) (𝟙 _)
          (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g ≪≫ ψ ≪≫
            (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm) L P).val)) :
    d.descentIso.hom ≫ (RelativeDmCotangentDescent hX hGX hB hGB g r.onProduct a.smul prB
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a.smul ψ ≪≫ eqToIso (hi.trans r.onProduct_snd.symm)) L P').val =
    (RelativeDmCotangentDescent hX hGX hB hGB g r.onProduct prX prB
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) prX ψ ≪≫ eqToIso r.onProduct_snd.symm) L P').val := by
  have hc := (cotangentTrivialFaces r hX hB hGX hGB P P' hf hb hi).2
  rw [isEquivariantDerivedHom_iff, dmCotangentActionDescent_descentIso] at he
  rw [← relativeDmCotangentDescent_whisker hX hGX hB hGB ψ a.smul prB _ L P P',
      ← relativeDmCotangentDescent_whisker hX hGX hB hGB ψ prX prB _ L P P',
      ← Category.assoc, ← he, Category.assoc, hc]

end HodgeAtoms
