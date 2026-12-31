module
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.vertical_piece_psi.cocone.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPostcompGeneric
public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u


attribute [local irreducible] stackActionQuotientSlicePresentation
set_option cleanup.letToHave false


/-- Reverse a comparison with a diagram in the Grothendieck category to get a
comparison in the contravariant total category over the specified base equality. -/
theorem verticalReverseComparison {S : Scheme.{u}} {Z : FppfSliceStack S}
    {D : Type*} [Category* D] (J : D ⥤ Z.val.CoGrothendieck)
    (R : D → Z.val.CoGrothendieck) (w : ∀ {x y}, (x ⟶ y) → (R x ⟶ R y))
    (b : ∀ x, (R x).base = (J.obj x).base)
    (χ : ∀ x, (⟨op (J.obj x).base, (J.obj x).fiber⟩ : Z.val.Grothendieck) ⟶
      (⟨op (R x).base, (R x).fiber⟩ : Z.val.Grothendieck))
    (hb : ∀ x, HEq (χ x).base (eqToHom (b x)).op)
    (hn : ∀ {x y} (g : x ⟶ y), coGrothRevHom Z.property.1 (J.map g) ≫ χ x =
      χ y ≫ coGrothRevHom Z.property.1 (w g)) :
    ∃ i : ∀ x, R x ≅ J.obj x, (∀ x, (i x).hom.base = eqToHom (b x)) ∧
      ∀ {x y} (g : x ⟶ y), w g ≫ (i y).hom = (i x).hom ≫ J.map g := by
  let k (x : D) : R x ⟶ J.obj x := coGrothUnrevHom Z.property.1 (χ x)
  have hk (x : D) : (k x).base = eqToHom (b x) :=
    (coGrothUnrevHom_base Z.property.1 (χ x)).trans
      (congrArg Quiver.Hom.unop (eq_of_heq (hb x)))
  have hiso (x : D) : IsIso (k x) := by
    apply Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber
    · rw [hk]; infer_instance
    · exact (Z.property.1 _).all_isIso _
  refine ⟨fun x => asIso (k x), hk, ?_⟩
  intro x y g
  change w g ≫ k y = k x ≫ J.map g
  apply coGrothRevHom_injective Z.property.1
  dsimp only [k]
  rw [coGrothRevHom_comp, coGrothRevHom_comp, coGrothRevHom_unrev, coGrothRevHom_unrev]
  exact (hn g).symm

/-- Specialize descent to chosen sections, allowing the evaluated objects
to be given by equal representatives on the labelled diagram. -/
theorem verticalSectionComparison {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {X Z : FppfSliceStack S} {A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val}
    (c : A.action ⟶ (HodgeAtoms.trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation G X A).1 ⟶ Z.val)
    (hd : IsTorsorQuotientCoconeEvaluationId G X Z A c d) :
    let P := stackActionQuotientSlicePresentation G X A
    let V := P.2.val.functor
    let F := grothendieckPrecomp
      (CategoryTheory.Grothendieck.forget (HodgeAtoms.deloopedPresheaf (yonedaGrp.obj G))) Z.val
    let L := Pseudofunctor.Grothendieck.map c ⋙ F
    let J := Pseudofunctor.CoGrothendieck.map d
    ∀ {D : Type*} [Category* D] (I : D ⥤ P.1.CoGrothendieck),
    let Y := I ⋙ V
    ∀ (s : ∀ x, (Y.obj x).base.base ⟶ ((torsorTotalSpace G).obj (Y.obj x).base).X)
      (_hs : ∀ x, s x ≫ (Y.obj x).base.fiber.π = 𝟙 _)
      (r : D → A.action.Grothendieck)
      (w : ∀ {x y : D}, (x ⟶ y) → (r y ⟶ r x))
      (e : ∀ x, r x = (Y.obj x).fiber.val.obj (unitLabel (s x)))
      (_h : ∀ {x y} (f : x ⟶ y), let k := Y.map f
        ∃ δ : unitLabel (s y) ⟶
            (schemeActionLabelsMap G ((torsorTotalSpace G).map k.base)).obj (unitLabel (s x)),
          w f ≫ eqToHom (e x) ≫ (Functor.Fiber.fiberInclusion.map k.fiber).app
            (unitLabel (s x)) = eqToHom (e y) ≫ (Y.obj y).fiber.val.map δ),
    ∃ χ : ∀ x, (⟨op (I.obj x).base, (J.obj (I.obj x)).fiber⟩ : Z.val.Grothendieck) ⟶ L.obj (r x),
      (∀ x, HEq (χ x).base (eqToHom (Functor.congr_obj P.2.property (I.obj x))).op) ∧
      ∀ {x y} (f : x ⟶ y), coGrothRevHom Z.property.1 (J.map (I.map f)) ≫ χ x =
        χ y ≫ L.map (w f) := by
  intro P V F L J D _ I Y s hs r w e h
  obtain ⟨χ, hb, hn⟩ := verticalEvaluationNaturality G c d hd
  let a (x : D) := χ (I.obj x) (unitLabel (s x))
  refine ⟨fun x => a x ≫ eqToHom (congrArg L.obj (e x).symm), ?_, ?_⟩
  · intro x
    apply (groth_comp_eqToHom_base_heq (a x) _).trans
    have hx : HEq (a x).base
        (s x ≫ (Y.obj x).base.fiber.π ≫ eqToHom (Functor.congr_obj P.2.property (I.obj x))).op :=
      hb (I.obj x) (unitLabel (s x))
    rwa [← Category.assoc, hs, Category.id_comp] at hx
  intro x y f
  obtain ⟨δ, hδ⟩ := h f
  let k := eqToHom (e y).symm ≫ w f ≫ eqToHom (e x)
  have hk : k ≫ (Functor.Fiber.fiberInclusion.map (Y.map f).fiber).app (unitLabel (s x)) =
      (Y.obj y).fiber.val.map δ := by
    dsimp only [k]
    rw [Category.assoc, Category.assoc, hδ, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hnat := hn (I.map f) (unitLabel (s x)) (unitLabel (s y)) k δ hk
  dsimp only [a, k] at *
  rw [← Category.assoc, hnat, Category.assoc, Functor.map_comp, Functor.map_comp,
    eqToHom_map, eqToHom_map, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, Category.assoc]

end HodgeAtoms.Stack
