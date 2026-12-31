module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum
public import Mathlib.AlgebraicGeometry.Artinian

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Over a separated, quasi-compact, locally Noetherian scheme, the factorization diagram of the
composite through `V`. -/
@[blueprint "support_in_image_factorization_iso"]
theorem supportInImageFactorizationIso {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] {X Y : StackOver B}
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (ν0 : normalizationDatum X W)
    (p : StackOver.Hom X Y)
    (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (hcomm : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          factor.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.W.inclusionOver Y).left)) ≅
        (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left)))
    (D : IntegralClosedSubstack ν0.source) :
    Nonempty (((show D.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          ((show (D.W.toStackOver ν0.source).toOver ⟶ (W.W.toStackOver X).toOver from
            (ClosedSubstack.inclusionOver ν0.source D.W) ≫ ν0.nu) ≫ factor).left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.W.inclusionOver Y).left)) ≅
        (show D.W.toStack.toSchPseudofunctor ⟶ ν0.source.X.toSchPseudofunctor from
          (D.W.inclusionOver ν0.source).left) ≫
          (show ν0.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            ((show ν0.source.toOver ⟶ Y.toOver from
              (show ν0.source.toOver ⟶ X.toOver from ν0.nu ≫
                ClosedSubstack.inclusionOver X W.W) ≫ p)).left)) := by
  obtain ⟨e⟩ := hcomm
  let iD : D.W.toStack.toSchPseudofunctor ⟶ ν0.source.X.toSchPseudofunctor :=
    (D.W.inclusionOver ν0.source).left
  let nu : ν0.source.X.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor := ν0.nu.left
  let f : W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor := factor.left
  let iV : V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := (V.W.inclusionOver Y).left
  let iW : W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor := (W.W.inclusionOver X).left
  let pm : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := p.left
  exact ⟨(α_ (iD ≫ nu) f iV) ≪≫
    Bicategory.whiskerLeftIso (iD ≫ nu) e ≪≫
    (α_ iD nu (iW ≫ pm)) ≪≫
    Bicategory.whiskerLeftIso iD (α_ nu iW pm).symm⟩

end HodgeAtoms.Stack
