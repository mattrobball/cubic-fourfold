module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_marked
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.quotient_spans
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme_total
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Evaluate a quotient test at a section with prescribed image in a second torsor. -/
theorem quotientSectionRealization {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F.val)
    (t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck)
    (V : Over S) (u : V ⟶ t.fiber.E) (v : F.val.obj ⟨op V⟩) :
    let P := stackActionQuotientSlicePresentation G F A
    let W := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let χ := (actionQuotientUnderlyingTestMarking G F A).val
    ∃ x : (sliceExtension P.1).obj ⟨op V.left⟩,
      let y := W.obj ⟨V.left,x⟩
      let b := χ.hom.app ⟨V.left,x⟩
      ∃ (m : y.base ⟶ t) (s : y.base.base ⟶ y.base.fiber.E),
        (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).IsHomLift
          (u.left ≫ t.fiber.π.left) m ∧
        s ≫ y.base.fiber.π = 𝟙 _ ∧
        (s ≫ ((torsorTotalSpace G).map m).hom).left = b ≫ u.left ∧
        ∃ e : (⟨y.base.base, coherentEquivariantMap_at G A
          ((torsorTotalSpace G).obj y.base) y.base.base s y.fiber⟩ : F.val.CoGrothendieck) ≅
            ⟨V,v⟩, e.hom.base.left = b := by
  intro P W χ
  have aux (U : Over S) (h : U = V) (z : F.val.obj ⟨op U⟩)
      (i : (eqToHom (congrArg (fun B => F.val.obj ⟨op B⟩) h)).toFunctor.obj z ≅ v) :
      ∃ e : (⟨U,z⟩ : F.val.CoGrothendieck) ≅ ⟨V,v⟩, e.hom.base = eqToHom h := by
    subst U
    exact ⟨(Pseudofunctor.CoGrothendieck.ι F.val V).mapIso i,rfl⟩
  obtain ⟨j,hj,_⟩ := stackActionQuotient_unit_marked_exists G F A
  let c : P.1.CoGrothendieck := ⟨V,(j.app ⟨op V⟩).toFunctor.obj v⟩
  let x : (sliceExtension P.1).obj ⟨op V.left⟩ := ⟨c,rfl⟩
  let y := P.2.val.functor.obj c
  have h : y.base.base = V := Functor.congr_obj P.2.property c
  have hb : (eqToHom h).left = χ.hom.app ⟨V.left,x⟩ := by
    rw [(actionQuotientUnderlyingTestMarking G F A).property]
    exact eqToHom_map (Over.forget S) h
  obtain ⟨s,hs,⟨i⟩⟩ := hj V v
  obtain ⟨m,⟨hm,hm'⟩,_⟩ := quotientSlice_existsUnique_arrow_of_section y.base t s hs
    ((eqToHom h ≫ u) ≫ t.fiber.π) (eqToHom h ≫ u) rfl (Over.mkIdTerminal.hom_ext _ _)
  refine ⟨x,m,s,?_,hs,?_,?_⟩
  · refine IsHomLift.of_fac' _ _ m (congrArg Over.left h) rfl ?_
    change m.base.left = _
    rw [hm, Over.comp_left, Over.comp_left, Category.assoc, eqToHom_refl, Category.comp_id]
    exact congrArg (· ≫ u.left ≫ t.fiber.π.left) (eqToHom_map (Over.forget S) h)
  · exact (congrArg Over.Hom.left hm').trans (congrArg (· ≫ u.left) hb)
  · obtain ⟨e,he⟩ := aux _ h _ i
    exact ⟨e,(congrArg Over.Hom.left he).trans hb⟩

end HodgeAtoms.Stack
