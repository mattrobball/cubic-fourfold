module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo

import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.classifying_change

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The mixed maps formed along isomorphic classifying morphisms agree up to equivalences of their
sources and targets. -/
theorem exists_equiv_stackActionMixedQuotientMapAlong {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {C : StackOver S}
    (c c' : StackOver.Hom C (quotientStackOver G.X (Over.mk (𝟙 S))))
    (κ : (show C.X.toSchPseudofunctor ⟶
          (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor from c'.left) ≅
        (show C.X.toSchPseudofunctor ⟶
          (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor from c.left))
    (Y : FppfSliceStack S) (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    let qX := stackActionQuotientForget G X A
    let qY := stackActionQuotientForget G Y D
    ∃ (d : StackInGroupoids.Hom (StackOver.twoFibreProduct qX c').X
          (StackOver.twoFibreProduct qX c).X)
      (e : StackOver.Hom (StackOver.twoFibreProduct qY c') (StackOver.twoFibreProduct qY c)),
      d.IsFiberwiseEquiv ∧ e.left.IsFiberwiseEquiv ∧
      ∃ i : Pseudofunctor.StrongTrans.Modification
          (d.vcomp (stackActionMixedQuotientMapAlong G X A c Y D f).left)
          (Pseudofunctor.StrongTrans.vcomp
            (stackActionMixedQuotientMapAlong G X A c' Y D f).left e.left),
        ∀ U, IsIso (i.app U) := by
  intro qX qY
  obtain ⟨e, he, ⟨θ⟩⟩ := StackOver.exists_twoFibreProduct_equiv_of_iso_right qY c' c κ
  have h := stackActionMixedQuotientMapAlong_isTwoCartesian G X A c Y D f
  have h' := stackActionMixedQuotientMapAlong_isTwoCartesian G X A c' Y D f
  obtain ⟨d, hd, i, hi⟩ := exists_equiv_of_isTwoCartesian_over h h' e.left he θ.hom.as
    (fun U => ⟨θ.inv.as.app U, congrArg (fun x => x.as.app U) θ.hom_inv_id,
      congrArg (fun x => x.as.app U) θ.inv_hom_id⟩)
  exact ⟨d, e, hd, he, i, hi⟩

end HodgeAtoms.Stack
