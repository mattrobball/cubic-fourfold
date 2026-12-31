module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs

public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_slice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local irreducible] stackActionQuotientSlicePresentation
set_option cleanup.letToHave false

theorem torsorComparison_marked {S : Scheme.{0}} {G H : Grp (Over S)}
    (ρ : H ⟶ G) (X : FppfSliceStack S)
    (R : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {E : Type*} [Category E] (F : E ⥤ StackActionQuotientTotal H R)
    (W : E ⥤ StackActionQuotientTotal G A)
    (h : HasTorsorComparison ρ (X := X) R A F W)
    (B : E → Scheme.{0})
    (bH : ∀ x, (F.obj x).base.base.left ⟶ B x) (hbH : ∀ x, ∃ h, bH x = eqToHom h)
    (bG : ∀ x, (W.obj x).base.base.left ⟶ B x) (hbG : ∀ x, ∃ h, bG x = eqToHom h) :
    let EH := fun x => (torsorTotalSpace H).obj (F.obj x).base
    let EG := fun x => (torsorTotalSpace G).obj (W.obj x).base
    ∃ m : ∀ x, (EH x).X ⟶ (EG x).X,
      (∀ x, (m x).left ≫ (W.obj x).base.fiber.π.left ≫ bG x =
        (F.obj x).base.fiber.π.left ≫ bH x) ∧
      (∀ x, (ρ.hom.hom ⊗ₘ m x) ≫ (EG x).mod.smul = (EH x).mod.smul ≫ m x) ∧
      (∀ {x y} (f : x ⟶ y), ((torsorTotalSpace H).map (F.map f).base).hom ≫ m y =
        m x ≫ ((torsorTotalSpace G).map (W.map f).base).hom) ∧
      (∀ x (V : Over S) (s : V ⟶ (EH x).X),
        Nonempty (coherentEquivariantMap_at H R (EH x) V s (F.obj x).fiber ≅
          coherentEquivariantMap_at G A (EG x) V (s ≫ m x) (W.obj x).fiber)) := by
  obtain ⟨φ, hp, he, hn, hv⟩ := h.maps
  refine ⟨φ, ?_, ?_, hn, hv⟩
  · intro x
    obtain ⟨h0, h0eq⟩ := hp x
    obtain ⟨hH, hbH'⟩ := hbH x
    obtain ⟨hG, hbG'⟩ := hbG x
    have h1 : (φ x).left ≫ (W.obj x).base.fiber.π.left =
        (F.obj x).base.fiber.π.left ≫ (eqToHom h0).left :=
      congrArg (fun f => f.left) h0eq
    have step1 : (φ x).left ≫ (W.obj x).base.fiber.π.left ≫ bG x =
        ((φ x).left ≫ (W.obj x).base.fiber.π.left) ≫ bG x := (Category.assoc _ _ _).symm
    have step2 : ((φ x).left ≫ (W.obj x).base.fiber.π.left) ≫ bG x =
        ((F.obj x).base.fiber.π.left ≫ (eqToHom h0).left) ≫ bG x := congrArg (· ≫ bG x) h1
    have step3 : ((F.obj x).base.fiber.π.left ≫ (eqToHom h0).left) ≫ bG x =
        (F.obj x).base.fiber.π.left ≫ ((eqToHom h0).left ≫ bG x) := Category.assoc _ _ _
    have step4 : (F.obj x).base.fiber.π.left ≫ ((eqToHom h0).left ≫ bG x) =
        (F.obj x).base.fiber.π.left ≫ bH x := by
      simp only [Over.eqToHom_left, hbG', hbH', eqToHom_trans]
    exact step1.trans (step2.trans (step3.trans step4))
  · intro x
    have h1 := he x (SemiCartesianMonoidalCategory.fst H.X _) (SemiCartesianMonoidalCategory.snd H.X _)
    simp only [Hom.smul_def, ← CartesianMonoidalCategory.lift_map,
      CartesianMonoidalCategory.lift_fst_snd, Category.id_comp] at h1
    exact h1.symm


end HodgeAtoms.Stack
