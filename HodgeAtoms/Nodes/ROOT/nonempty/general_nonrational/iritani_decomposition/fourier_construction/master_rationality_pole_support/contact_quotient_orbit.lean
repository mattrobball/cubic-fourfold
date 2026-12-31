module

import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.section_evaluation_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation.marked.api
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid
import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe u

namespace HodgeAtoms.Stack

/-- A lift to the quotient unit compares the original object with evaluation
at any section of the receiving torsor, by an arrow in the action category. -/
abbrev ContactAtlasLift {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
        (stackActionQuotient G X A).X) : Prop :=
  let P := stackActionQuotientSlicePresentation G X A
  let B := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  let J := sliceExtensionTotalComparison X.val
  let R := actionSectionFunctor A X.property.1
  ∀ (T : Scheme.{u}) (x : (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor.obj ⟨op T⟩)
    (y : StackActionQuotientTotal G A),
    (B.obj ⟨T, (k.app ⟨op T⟩).toFunctor.obj x⟩ ⟶ y) →
    ∀ s : y.base.base ⟶ ((torsorTotalSpace G).obj y.base).X,
    s ≫ y.base.fiber.π = 𝟙 _ →
    Nonempty ((Functor.Fiber.fiberInclusion.obj y.fiber).obj (unitLabel s) ⟶
      R.obj (op (J.obj ⟨T, x⟩)))

set_option backward.isDefEq.respectTransparency false in
/-- Retain the action comparison at each section of a receiving torsor. -/
theorem stackActionQuotient_unit_chart {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    ∃ (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
        (stackActionQuotient G X A).X)
      (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X),
      IsTwoCartesian k (StackOver.ofSlice X.val X.property.1 X.property.2).toBase
        (stackActionQuotientForget G X A).left t ∧
      (∀ (T : Scheme.{u}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
              ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) ∧
      ContactAtlasLift G X A k ∧
        ∀ (T : Scheme.{u}) (x y :
          (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor.obj ⟨op T⟩),
        ((k.app ⟨op T⟩).toFunctor.obj x ≅ (k.app ⟨op T⟩).toFunctor.obj y) →
        let J := sliceExtensionTotalComparison X.val
        let R := actionSectionFunctor A X.property.1
        Nonempty (R.obj (op (J.obj ⟨T, y⟩)) ⟶ R.obj (op (J.obj ⟨T, x⟩))) := by
  let hF := X.property.1
  obtain ⟨N, mk', _, _, full, ess⟩ := StrictEvaluation.exists_strictLiftData_cartesian
    (unitFunctor_sectionEvaluation A hF) (fun _ => coherentEquivariantMapFibreGroupoid G A hF _)
  obtain ⟨k, t, sq, ht, hk⟩ := stackActionQuotient_unit_isTwoCartesian_of_unitFunctor
    G X A N.functor N.functor_forget full ess
  refine ⟨k, t, sq, ht, ?_, ?_⟩
  · unfold ContactAtlasLift
    intro P B J R T x y f u hu
    obtain ⟨ex, _⟩ := hk T x
    have n : N.functor.obj (J.obj ⟨T, x⟩) ⟶ y := ex.inv ≫ f
    generalize J.obj ⟨T, x⟩ = z at n ⊢
    rw [N.functor_obj] at n
    let s := trivialTorsorPointedFamily G
    let mk : (Functor.Fiber.fiberInclusion.obj
        (show CoherentEquivariantMaps G A
          ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj z.base)) from N.pt z)).obj
        (unitLabel (s.sec z.base)) ≅ R.obj (op z) :=
      eqToIso (s.evaluation_ev_obj A hF z.base (N.pt z)).symm ≪≫ mk' z
    let : @IsFppfGTorsor S G.X y.base.base ((torsorTotalSpace G).obj y.base).X _
        ((torsorTotalSpace G).obj y.base).mod y.base.fiber.π := y.base.fiber.isTorsor
    let ini := torsorSectionIsInitialLabelledPoint G ((torsorTotalSpace G).obj y.base)
      y.base.fiber.π u hu
    let b := ini.to ((schemeActionLabelsMap G ((torsorTotalSpace G).map n.base)).obj
      (unitLabel (s.sec z.base)))
    let τ : (show CoherentEquivariantMaps G A
        ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj z.base)) from N.pt z) ⟶
        (coherentEquivariantMapsPrecomp G A ((torsorTotalSpace G).map n.base)).obj y.fiber :=
      n.fiber
    have := (coherentEquivariantMapFibreGroupoid G A hF _).all_isIso τ
    exact ⟨(Functor.Fiber.fiberInclusion.obj y.fiber).map b ≫
      (Functor.Fiber.fiberInclusion.map (inv τ)).app (unitLabel (s.sec z.base)) ≫ mk.hom⟩
  intro T x y e J R
  obtain ⟨ex, _⟩ := hk T x
  obtain ⟨ey, _⟩ := hk T y
  let P := stackActionQuotientSlicePresentation G X A
  let B := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  let Q := (stackActionQuotient G X A).X
  have n : N.functor.obj (J.obj ⟨T, x⟩) ⟶ N.functor.obj (J.obj ⟨T, y⟩) :=
    ex.inv ≫ B.map ((Pseudofunctor.CoGrothendieck.ι Q.toSchPseudofunctor T).map e.hom) ≫ ey.hom
  generalize J.obj ⟨T, x⟩ = z at n ⊢
  generalize J.obj ⟨T, y⟩ = w at n ⊢
  obtain ⟨m, ξ, _, _⟩ := N.exists_map_eq_iff n
  let s := trivialTorsorPointedFamily G
  let mk : ∀ v : X.val.CoGrothendieck,
      (Functor.Fiber.fiberInclusion.obj
        (show CoherentEquivariantMaps G A
          ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj v.base)) from N.pt v)).obj
        (unitLabel (s.sec v.base)) ≅ R.obj (op v) := fun v =>
    eqToIso (s.evaluation_ev_obj A hF v.base (N.pt v)).symm ≪≫ mk' v
  let u := (trivialTorsorFunctor G).obj w.base
  let : @IsFppfGTorsor S G.X u.base ((torsorTotalSpace G).obj u).X _
      ((torsorTotalSpace G).obj u).mod u.fiber.π := u.fiber.isTorsor
  let ini := torsorSectionIsInitialLabelledPoint G ((torsorTotalSpace G).obj u)
    u.fiber.π (s.sec w.base) (s.sec_π w.base)
  let a := ini.to ((schemeActionLabelsMap G ((torsorTotalSpace G).map m)).obj
    (unitLabel (s.sec z.base)))
  let τ : (show CoherentEquivariantMaps G A
      ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj z.base)) from N.pt z) ⟶
      (coherentEquivariantMapsPrecomp G A ((torsorTotalSpace G).map m)).obj (N.pt w) := ξ
  have := (coherentEquivariantMapFibreGroupoid G A hF _).all_isIso τ
  exact ⟨(mk w).inv ≫ (Functor.Fiber.fiberInclusion.obj
    (show CoherentEquivariantMaps G A ((torsorTotalSpace G).obj u) from N.pt w)).map a ≫
      (Functor.Fiber.fiberInclusion.map (inv τ)).app (unitLabel (s.sec z.base)) ≫ (mk z).hom⟩

set_option backward.isDefEq.respectTransparency false in
/-- Choose the quotient unit so that isomorphic images of objects are related by an
arrow of the action category, retaining the Cartesian square over the trivial torsor. -/
theorem stackActionQuotient_unit_orbit {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    ∃ (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
        (stackActionQuotient G X A).X)
      (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X),
      IsTwoCartesian k (StackOver.ofSlice X.val X.property.1 X.property.2).toBase
        (stackActionQuotientForget G X A).left t ∧
      (∀ (T : Scheme.{u}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
              ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) ∧
        ∀ (T : Scheme.{u}) (x y :
          (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor.obj ⟨op T⟩),
        ((k.app ⟨op T⟩).toFunctor.obj x ≅ (k.app ⟨op T⟩).toFunctor.obj y) →
        let J := sliceExtensionTotalComparison X.val
        let R := actionSectionFunctor A X.property.1
        Nonempty (R.obj (op (J.obj ⟨T, y⟩)) ⟶ R.obj (op (J.obj ⟨T, x⟩))) := by
  obtain ⟨k, t, sq, ht, _, h⟩ := stackActionQuotient_unit_chart G X A
  exact ⟨k, t, sq, ht, h⟩

end HodgeAtoms.Stack
