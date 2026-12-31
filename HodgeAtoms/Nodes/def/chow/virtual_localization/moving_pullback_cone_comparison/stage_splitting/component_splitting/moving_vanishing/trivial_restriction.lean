module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.trivial_descent
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.trivial_descent.api
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.linearization_squares
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.cotangent_equivariant
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws.linearization_triangle
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {S : Scheme.{u}} {G H : Over S} [GrpObj G] [GrpObj H] {F X : StackOver S}

local notation "Bs" => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)
local notation "prF" => groupSchemeActionProjectionPseudofunctor H F
local notation "prX" => groupSchemeActionProjectionPseudofunctor G X

/-- Let a stack `F` with the trivial action of a flat group scheme `H` map to a stack `X` with the
action of a flat group scheme `G`, along a homomorphism `H ⟶ G`. The cotangent comparison of
`F ⟶ X` carries the restricted cotangent linearization of `X` to a linearization on `F` which is the
identity after the action is identified with the projection. -/
theorem exists_trivial_cotangent_restriction
    {actX : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
    {actB : DmStackGroupAction (S := S) (G := G) (Bs).X (Bs).toBase}
    {actF : DmStackGroupAction (S := S) (G := H) F.X F.toBase}
    {actB' : DmStackGroupAction (S := S) (G := H) (Bs).X (Bs).toBase}
    (m : EquivariantDmStackMorphism X.X (Bs).X X.toBase (Bs).toBase X.toBase actX actB)
    (n : EquivariantDmStackMorphism F.X (Bs).X F.toBase (Bs).toBase F.toBase actF actB')
    (hb : actB.smul = groupSchemeActionProjectionPseudofunctor G Bs)
    (hb' : actB'.smul = groupSchemeActionProjectionPseudofunctor H Bs)
    (ha : actF.smul = prF)
    (hF : IsDeligneMumford F.X) (hX : IsDeligneMumford X.X)
    (hTF : IsDeligneMumford (groupSchemeActionProduct H F).X)
    (hTX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hS : IsAlgebraicStack (schemeStack S))
    (hTB : IsAlgebraicStack (groupSchemeActionProduct G Bs).X)
    (hTB' : IsAlgebraicStack (groupSchemeActionProduct H Bs).X)
    (A : RelativeDmCotangentPresentation X.toBase) (B : RelativeDmCotangentPresentation m.onProduct)
    (C : RelativeDmCotangentPresentation F.toBase) (E : RelativeDmCotangentPresentation n.onProduct)
    (hG : Flat G.hom) (hH : Flat H.hom)
    (ρ : H ⟶ G) (i : StackInGroupoids.Hom F.X X.X)
    (cell : (i ≫ X.toBase : F.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      F.toBase ≫ 𝟙 (schemeStack S).toSchPseudofunctor)
    (h : StackInGroupoids.Hom (groupSchemeActionProduct H F).X (groupSchemeActionProduct G X).X)
    (hh : h.vcomp (actFst (G := G) X.toBase) =
      (actFst (G := H) F.toBase).vcomp (schemeStackMap ρ.left))
    (before : (prF ≫ i : (groupSchemeActionProduct H F).X.toSchPseudofunctor ⟶
      X.X.toSchPseudofunctor) ≅ h ≫ prX)
    (after : (actF.smul ≫ i : (groupSchemeActionProduct H F).X.toSchPseudofunctor ⟶
      X.X.toSchPseudofunctor) ≅ h ≫ actX.smul) :
    ∃ v : (dmStackDerivedPullback (X := F.X) (X' := (groupSchemeActionProduct H F).X)
          prF hF hTF).obj (C.cotangentObject hF hS) ≅
        (dmStackDerivedPullback (X := F.X) (X' := (groupSchemeActionProduct H F).X)
          actF.smul hF hTF).obj (C.cotangentObject hF hS),
      (fixedObstructionDescentIso (F := F.X) (X := X.X)
          (TF := (groupSchemeActionProduct H F).X) (TX := (groupSchemeActionProduct G X).X) i h prX actX.smul prF actF.smul before after hX hF hTX hTF _
          (dmCotangentTorusLinearization m hX hS hTX hTB A B hG)).hom ≫
        (dmStackDerivedPullback (X := F.X) (X' := (groupSchemeActionProduct H F).X)
          actF.smul hF hTF).map
          (RelativeDmCotangentDescent hX hF hS hS X.toBase F.toBase i
            (𝟙 (schemeStack S).toSchPseudofunctor) cell A C).val =
      (dmStackDerivedPullback (X := F.X) (X' := (groupSchemeActionProduct H F).X)
          prF hF hTF).map
          (RelativeDmCotangentDescent hX hF hS hS X.toBase F.toBase i
            (𝟙 (schemeStack S).toSchPseudofunctor) cell A C).val ≫ v.hom ∧
      v ≪≫ dmStackDerivedPullbackEqualityAppIso (Y := (groupSchemeActionProduct H F).X)
        (Z := F.X) actF.smul prF ha hF hTF _ = Iso.refl _ := by
  obtain ⟨ec⟩ := actionProduct_changeGroup_baseCell ρ h m.onProduct n.onProduct
    (actFst (G := G) X.toBase) (actFst (G := H) F.toBase) m.onProduct_fst n.onProduct_fst hh
  have bp := groupSchemeActionProductChangeGroup_snd ρ Bs
  have ba : (groupSchemeActionProductChangeGroup ρ Bs).vcomp actB.smul = actB'.smul := by
    rw [hb, hb']
    exact bp
  have hg := dmCotangentTorusLinearization_hom_comp (X := X) (Y := Bs) m hX hS hTX hTB A B hG
  have hk := dmCotangentTorusLinearization_hom_comp (X := F) (Y := Bs) n hF hS hTF hTB' C E hH
  have hi := (dmCotangentActionSquareIsos (X := F) (Y := Bs) n hF hS hTF hTB' C E hH).2
  refine ⟨dmCotangentTorusLinearization (X := F) (Y := Bs) n hF hS hTF hTB' C E hH, ?_, ?_⟩
  · apply cotangent_linearization_of_squares (S := S) hF hX hTF hTX hS hTB hTB'
    · exact ec
    · exact Pseudofunctor.StrongTrans.rightUnitor
        (groupSchemeActionProjectionPseudofunctor H Bs) ≪≫ eqToIso bp.symm
    · exact Pseudofunctor.StrongTrans.rightUnitor actB'.smul ≪≫ eqToIso ba.symm
    · exact hg
    · exact hk
    · exact hi
  · exact dmCotangentTorusLinearization_trivial (X := F) (Y := Bs) n hF hS hTF hTB' C E hH ha hb'

end HodgeAtoms
