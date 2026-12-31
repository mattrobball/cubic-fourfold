module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.atlas
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_vertical

/-! # The atlas of a trivial quotient is a section of the projection -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

set_option backward.isDefEq.respectTransparency false in
/-- The map of stacks underlying the identity of a group action is isomorphic to the identity. -/
theorem coherentActionUnderlyingMap_id_iso {S : Scheme.{u}} (G : Grp (Over S))
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    Nonempty ((show (OnBase X).X.toSchPseudofunctor ⟶ (OnBase X).X.toSchPseudofunctor from
      (coherentActionUnderlyingMap G X A X A (𝟙 A.action)).left) ≅
        Pseudofunctor.StrongTrans.id (OnBase X).X.toSchPseudofunctor) := by
  let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
  have h₁ : ∀ {C₁ C₂ D₁ D₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
      (a : C₁ = C₂) (b : D₁ = D₂) (x : C₁ ⟶ D₁), HEq (show C₂ ⟶ D₂ from a ▸ b ▸ x) x := by
    intro C₁ C₂ D₁ D₂ a b x
    cases a; cases b; rfl
  have h₂ : ∀ (Y : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) (_ : J.comp A.action = Y),
      HEq (J.whiskerLeft (𝟙 A.action)) (Pseudofunctor.StrongTrans.id Y) := by
    intro Y h
    cases h
    rfl
  rw [coherentActionUnderlyingMap_eq]
  exact (congrArg (fun f : X.val ⟶ X.val => Nonempty
    ((show (OnBase X).X.toSchPseudofunctor ⟶ (OnBase X).X.toSchPseudofunctor from
      (StackOver.ofSliceMap X.property.1 X.property.1 X.property.2 X.property.2 f).left) ≅
        Pseudofunctor.StrongTrans.id (OnBase X).X.toSchPseudofunctor))
    (eq_of_heq ((h₁ A.restrict A.restrict (J.whiskerLeft (𝟙 A.action))).trans
      (h₂ X.val A.restrict)))).mpr
    (StackOver.ofSliceMap_id_iso X.property.1 X.property.2)

set_option backward.isDefEq.respectTransparency false in
/-- For a trivial action, the atlas of the quotient followed by the projection is isomorphic to
the identity, and the atlas followed by the classifying map factors through the base. -/
theorem exists_trivialQuotient_atlas_isos {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S)
    (desc : (stackActionQuotientSlicePresentation G F
      ((trivialCoherentAction (yonedaGrp.obj G) F.val).restrictGroup (yonedaGrp.map (𝟙 G)))).1 ⟶
        F.val)
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F
      (trivialCoherentAction (yonedaGrp.obj G) F.val) (𝟙 _) desc) :
    let A := trivialCoherentAction (yonedaGrp.obj G) F.val
    let t : StackInGroupoids.Hom (OnBase F).X (stackActionQuotient G F A).X :=
      (stackActionQuotientAtlasMap G F A).left
    let p : StackInGroupoids.Hom (stackActionQuotient G F A).X (OnBase F).X :=
      (trivialActionQuotientProjection G F desc hd).left
    let q : StackInGroupoids.Hom (stackActionQuotient G F A).X
        (quotientStackOver G.X (Over.mk (𝟙 S))).X := (stackActionQuotientForget G F A).left
    ∃ z : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X,
      Nonempty ((show (OnBase F).X.toSchPseudofunctor ⟶ (OnBase F).X.toSchPseudofunctor from
        t.vcomp p) ≅ Pseudofunctor.StrongTrans.id _) ∧
      Nonempty ((show (OnBase F).X.toSchPseudofunctor ⟶
          (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor from t.vcomp q) ≅
        (OnBase F).toBase.vcomp z) := by
  intro A t p q
  obtain ⟨z, hz, _⟩ := stackActionQuotientAtlasMap_cartesian G F A
  obtain ⟨θ, _⟩ := exists_twoCartesianCell hz
  obtain ⟨d, hd', hp⟩ := bigJFixed_label_projection G F hd
  obtain ⟨i⟩ := quotientEvaluation_atlas_comp G F (𝟙 A.action) d hd'
  obtain ⟨j⟩ := coherentActionUnderlyingMap_id_iso G F A
  refine ⟨z, ?_, ⟨θ⟩⟩
  dsimp only [p]
  rw [hp]
  let PA := stackActionQuotientSlicePresentation G F A
  let hPA := stackActionQuotient_isStack G F A PA.1 PA.2.val PA.2.property
  rw [← StackOver.ofSliceMap_left hPA.1 F.property.1 hPA.2 F.property.2 d]
  exact ⟨i ≪≫ j⟩

end HodgeAtoms.Stack
