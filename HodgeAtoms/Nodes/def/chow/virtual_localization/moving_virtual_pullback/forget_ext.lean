module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.trivial_action_eval_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.cell_uniqueness
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.precomp_ext

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Section evaluation remains faithful after forgetting the group label. -/
theorem coherentEquivariantMaps_hom_ext_forget
    {S : Scheme.{u}} (G : Grp (Over S)) (F : FppfSliceStack S)
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U)
    (V W : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F.val)
      (letI := q.act; (⟨q.E⟩ : Mod (Over S) G.X)))
    (φ ψ : V ⟶ W)
    (h : letI := q.act
         let Q : Mod (Over S) G.X := ⟨q.E⟩
         let o : SchemeActionLabels G Q :=
           ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U), ⟨⟨s⟩⟩⟩
         let L := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F.val
         L.map (φ.val.app o) = L.map (ψ.val.app o)) : φ = ψ := by
  let := q.act
  let Q : Mod (Over S) G.X := ⟨q.E⟩
  let o : SchemeActionLabels G Q :=
    ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U), ⟨⟨s⟩⟩⟩
  let A := trivialCoherentAction (yonedaGrp.obj G) F.val
  let K := (Functor.whiskeringRight (SchemeActionLabels G Q) _ _).obj
    (Pseudofunctor.Grothendieck.forget A.action)
  let b := Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u,u})
  have hφ : K.IsHomLift (𝟙 b) φ.val := φ.property
  have hψ : K.IsHomLift (𝟙 b) ψ.val := ψ.property
  have hp := (IsHomLift.fac' K (𝟙 b) φ.val).trans (IsHomLift.fac' K (𝟙 b) ψ.val).symm
  have hb : (φ.val.app o).base = (ψ.val.app o).base :=
    congrArg (fun t => NatTrans.app t o) hp
  apply coherentEquivariantMaps_hom_ext_of_component G F q s hs V W φ ψ
  exact grothendieckPrecomp_hom_ext (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G)))
    F.val (φ.val.app o) (ψ.val.app o) hb h

end HodgeAtoms.Stack
