module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_data
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A geometric point of an algebraic stack lifts to every level of the Cech nerve of a smooth
atlas. -/
theorem exists_point_representedSmoothCech {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X)
    (a : SmoothAtlas X.toSchPseudofunctor) (x : GeometricPoint X) (n : SemiSimplexCategoryᵒᵖ) :
    Nonempty (AlgSpace.ofScheme.obj (Spec (CommRingCat.of x.K)) ⟶
      (representedSmoothCech X hX a).obj n) := by
  let S : Scheme.{u} := Spec (CommRingCat.of x.K)
  let x0 : X.toSchPseudofunctor.obj ⟨op S⟩ :=
    (x.point.app ⟨op S⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)
  obtain ⟨ℓ, ⟨hℓ⟩⟩ := SmoothAtlas.lift_geometricPoint a x.K x0
  let y0 : (schemeStack a.U).toSchPseudofunctor.obj ⟨op S⟩ :=
    show ULift.{u + 1} (Discrete (S ⟶ a.U)) from ⟨⟨ℓ⟩⟩
  let I : Type := Fin (n.unop.len + 1)
  let z : ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
      (𝟙 X.toSchPseudofunctor) a.map).obj ⟨n⟩).obj ⟨op S⟩ :=
    { fst := x0
      snd := fun _ : I => y0
      iso :=
        { hom := fun _ : I => hℓ.inv
          inv := fun _ : I => hℓ.hom
          hom_inv_id := funext fun _ => hℓ.inv_hom_id
          inv_hom_id := funext fun _ => hℓ.hom_inv_id } }
  let A : AlgSpace.{u} := (representedSmoothCech X hX a).obj n
  let models := relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) a
  let e := (models n).1.2
  let w := (e.hom.app ⟨op S⟩).toFunctor.obj z
  let elem : A.obj.obj (op S) := pt (AlgSpace.toPresheaf.obj A) w
  exact ⟨(AlgSpace.homFromSchemeEquiv S A).symm elem⟩

end HodgeAtoms.Stack
