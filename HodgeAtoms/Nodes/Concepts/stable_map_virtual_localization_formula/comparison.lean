module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward
public import Mathlib.Data.Fintype.BigOperators
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped BigOperators MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A composition isomorphism between equivariant morphisms for a group scheme on
fppf slice stacks induces a composition isomorphism on underlying stack morphisms. -/
theorem coherentActionUnderlyingMap_comp_iso
    {B : Scheme.{u}} (G : Grp (Over B)) (W X Y : FppfSliceStack B)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) W.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (E : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) (g : D.action ⟶ E.action) (h : A.action ⟶ E.action)
    (e : f ≫ g ≅ h) :
    let i := coherentActionUnderlyingMap G W A X D f
    let p := coherentActionUnderlyingMap G X D Y E g
    let q := coherentActionUnderlyingMap G W A Y E h
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (StackOver.ofSlice W.val W.property.1 W.property.2).X.toSchPseudofunctor)
      (G := (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor))
      (i.left.vcomp p.left) q.left) := by
  rcases W with ⟨U, hU, sU⟩
  rcases X with ⟨V, hV, sV⟩
  rcases Y with ⟨Z, hZ, sZ⟩
  rcases A with ⟨a, ra⟩
  rcases D with ⟨b, rb⟩
  rcases E with ⟨c, rc⟩
  dsimp only at ra rb rc
  subst U V Z
  let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
  dsimp only
  rw [coherentActionUnderlyingMap_eq, coherentActionUnderlyingMap_eq,
    coherentActionUnderlyingMap_eq]
  dsimp only
  let e₁ := StackOver.ofSliceMapComp hU hV hZ sU sV sZ
    (J.whiskerLeft f) (J.whiskerLeft g) (J.whiskerLeft f ≫ J.whiskerLeft g)
    (Pseudofunctor.CoGrothendieck.mapCompIso (J.whiskerLeft f) (J.whiskerLeft g)).symm
    (fun _ => rfl)
  have ew : J.whiskerLeft f ≫ J.whiskerLeft g ≅ J.whiskerLeft h :=
    (Pseudofunctor.whiskerLeftComp J f g).symm ≪≫
      Pseudofunctor.StrongTrans.isoMk
        (fun u => Iso.mk (e.hom.as.app (J.obj u)) (e.inv.as.app (J.obj u))
          (congrArg (fun m => m.as.app (J.obj u)) e.hom_inv_id)
          (congrArg (fun m => m.as.app (J.obj u)) e.inv_hom_id))
        (fun u => e.hom.as.naturality (J.map u))
  obtain ⟨e₂⟩ := StackOver.ofSliceMap_iso_of_iso hU hZ sU sZ ew
  exact ⟨e₁ ≪≫ e₂⟩

end HodgeAtoms
