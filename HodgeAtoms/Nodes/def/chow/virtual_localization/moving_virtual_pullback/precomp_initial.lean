module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.coherentEquivariantMapsPrecomp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.initial_translation

public noncomputable section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

open CategoryTheory.Limits AlgebraicGeometry
open scoped MonObj Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Compare the two precompositions at an initial label after applying any functor. -/
theorem precomp_comm_at_initial
    {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) F) (Q : Mod (Over S) G.X)
    (x y : Q ⟶ Q) (o : SchemeActionLabels G Q) (ho : IsInitial o)
    {D : Type*} [Category* D] (L : B.action.Grothendieck ⥤ D)
    (V : CoherentEquivariantMaps G B Q) :
    let T := coherentEquivariantMapsPrecomp G B x
    let A := coherentEquivariantMapsPrecomp G B y
    let P := schemeActionLabelsMap G x
    let R := schemeActionLabelsMap G y
    ∀ (t : V ⟶ T.obj V) (a : V ⟶ A.obj V)
      (e : T.obj (A.obj V) = A.obj (T.obj V)),
      IsInitial (R.obj o) → R.obj (P.obj o) = P.obj (R.obj o) →
      L.map (t.val.app o) = L.map (V.val.map (ho.to (P.obj o))) →
      L.map (((t ≫ T.map a) ≫ eqToHom e).val.app o) =
        L.map ((a ≫ A.map t).val.app o) := by
  intro T A P R t a e hr he ht
  let E : CoherentEquivariantMaps G B Q ⥤ B.action.Grothendieck :=
    Functor.Fiber.fiberInclusion ⋙ (evaluation _ _).obj o
  have hcast : L.map ((eqToHom e).val.app o) = eqToHom (congrArg (V.val ⋙ L).obj he) :=
    eqToHom_map (E ⋙ L) e
  change L.map ((t.val.app o ≫ a.val.app (P.obj o)) ≫ (eqToHom e).val.app o) =
    L.map (a.val.app o ≫ t.val.app (R.obj o))
  rw [L.map_comp, L.map_comp, L.map_comp, hcast]
  exact initialTranslation_comm_app ho P R hr (V.val ⋙ L)
    (Functor.whiskerRight t.val L) (Functor.whiskerRight a.val L) ht he

end HodgeAtoms.Stack
