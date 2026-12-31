module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.grothendieck_diagram_from_cone_point
public import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Extend a fibre object along the actual group labels from a chosen
torsor section. At the mark the comparison is the action unitor. -/
@[blueprint "pointed_torsor_equivariant_object_reconstruction"]
def pointedTorsorEquivariantObjectReconstruction {S : Scheme.{u}} (G : Grp (Over S))
    (Q : Mod (Over S) G.X) {B : Over S} (π : Q.X ⟶ B) [IsFppfGTorsor (G := G.X) π]
    (s : B ⟶ Q.X) (hs : s ≫ π = 𝟙 B)
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) (v : F.obj ⟨op B⟩) :
    let b := Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u,u})
    let o : SchemeActionLabels G Q := ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op B), ⟨⟨s⟩⟩⟩
    let h₀ := torsorSectionIsInitialLabelledPoint G Q π s hs
    let e : A.action.obj ⟨b.obj o⟩ = F.obj ⟨op B⟩ :=
      congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}) => K.obj ⟨op B⟩) A.restrict
    {p : (Σ V : CoherentEquivariantMaps G A Q, coherentEquivariantMap_at G A Q B s V ≅ v) //
      ∀ y, p.1.val.obj y = ⟨b.obj y,
        (A.action.map (b.map (h₀.to y)).toLoc).toFunctor.obj ((eqToHom e.symm).toFunctor.obj v)⟩} := by
  obtain ⟨A,rfl⟩ := A
  intro b o h₀ e
  let legs : (Functor.const (SchemeActionLabels G Q)).obj (b.obj o) ⟶ b :=
    { app := fun y => b.map (h₀.to y)
      naturality := fun {x y} f => by
        change 𝟙 _ ≫ b.map (h₀.to y) = b.map (h₀.to x) ≫ b.map f
        rw [Category.id_comp, ← b.map_comp]
        exact congrArg b.map (h₀.hom_ext _ _) }
  let L := grothendieckDiagramFromConePoint A b legs v
  let V : CoherentEquivariantMaps G ⟨A,rfl⟩ Q := ⟨L.val.val, L.val.property.1⟩
  refine ⟨⟨V,?_⟩,fun y => L.val.property.2 y⟩
  have he : legs.app o = 𝟙 (b.obj o) :=
    (congrArg b.map (h₀.hom_ext (h₀.to o) (𝟙 o))).trans (b.map_id o)
  change (A.map (legs.app o).toLoc).toFunctor.obj v ≅ v
  exact eqToIso (congrArg (fun f : b.obj o ⟶ b.obj o => (A.map f.toLoc).toFunctor.obj v) he) ≪≫
    (Cat.Hom.toNatIso (A.mapId ⟨b.obj o⟩)).app v

end HodgeAtoms.Stack
