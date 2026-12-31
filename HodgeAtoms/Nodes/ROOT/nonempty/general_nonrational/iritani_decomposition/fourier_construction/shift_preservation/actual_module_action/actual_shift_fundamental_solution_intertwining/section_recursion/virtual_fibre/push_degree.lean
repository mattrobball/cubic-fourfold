module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.closed_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family_iso
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_degree_arrow

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open AlgebraicTopology.Singular
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed

theorem degreeEqOfMarkedCurveIso (V : SmoothProjectiveComplexVariety) (n : ℕ) (m : Fin n)
    {β γ : IntegralSingularHomology 2 (ComplexPoint V.over)}
    (x : (degreeStableMapProperty V n β).fullsubcategory.CoGrothendieck)
    (y : (degreeStableMapProperty V n γ).fullsubcategory.CoGrothendieck)
    (t : x.base.left) (a : x.base.left = y.base.left)
    (e : x.fiber.obj.of.obj.curve.total ≅ y.fiber.obj.of.obj.curve.total)
    (hb : e.hom ≫ y.fiber.obj.of.obj.curve.toBase =
      x.fiber.obj.of.obj.curve.toBase ≫ eqToHom a)
    (hs : ∀ i, x.fiber.obj.of.obj.curve.marking i ≫ e.hom =
      eqToHom a ≫ y.fiber.obj.of.obj.curve.marking i)
    (hf : x.fiber.obj.of.obj.map ≫ pullback.fst V.structureMap x.base.hom =
      e.hom ≫ y.fiber.obj.of.obj.map ≫ pullback.fst V.structureMap y.base.hom) : β = γ := by
  let P := stableMapObjectProperty V.structureMap n
  let X : P.fullsubcategory.CoGrothendieck :=
    ⟨x.base,⟨x.fiber.obj,degreeStableMapProperty_stable x.fiber.property⟩⟩
  let Y : P.fullsubcategory.CoGrothendieck :=
    ⟨y.base,⟨y.fiber.obj,degreeStableMapProperty_stable y.fiber.property⟩⟩
  have ha := markedCurveIsoBase P m (x := X) (y := Y) a e hb
    (by rw [Category.comp_id]; exact hf)
  obtain ⟨i,_,_⟩ := markedMapTotalCurveMap_lift P (x := X) (y := Y) ha e
    (by rw [Over.eqToHom_left]; exact hb) (by rw [Over.eqToHom_left]; exact hs) hf.symm
  exact stableMapDegree_of_arrow V n P i.hom t x.fiber.property y.fiber.property

/-- The absolute degree of a marked family compared through a closed inclusion
is the pushforward of the degree of the smaller family. -/
@[blueprint "HodgeAtoms.Stack.degreeOfMarkedFamilyComparison"]
theorem degreeOfMarkedFamilyComparison (V V' : SmoothProjectiveComplexVariety)
    (j : V'.over ⟶ V.over) [AlgebraicGeometry.IsClosedImmersion j.left] (n : ℕ) (m : Fin n)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    {X : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (F : X ⟶ sliceExtension (degreeStableMapProperty V n β).fullsubcategory)
    (L : X ⟶ sliceExtension (stableMapSlicePseudofunctor V'.structureMap n))
    (h : MarkedFamilyComparison (degreeStableMapProperty V n β)
      (stableMapObjectProperty V'.structureMap n) F L j.left)
    (T : Scheme.{0}) (t : T) (x : X.obj ⟨op T⟩)
    (γ : IntegralSingularHomology 2 (ComplexPoint V'.over))
    (hγ : let z := (L.app ⟨op T⟩).toFunctor.obj x
          (degreeStableMapProperty V' n γ).prop ⟨op z.val.base⟩ z.val.fiber.obj) :
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) γ = β := by
  obtain ⟨d,_,hd⟩ := h.exists_curve
  let w : X.CoGrothendieck := ⟨T,x⟩
  let z := (L.app ⟨op T⟩).toFunctor.obj x
  let y : (degreeStableMapProperty V' n γ).fullsubcategory.CoGrothendieck :=
    ⟨z.val.base,⟨z.val.fiber.obj,hγ⟩⟩
  let a := ((F.app ⟨op T⟩).toFunctor.obj x).val
  obtain ⟨G,_,_,b,_,e,_,he⟩ := stableMapClosedTargetTotal V V' j n _ γ rfl
  obtain ⟨r,hb,hs,hf⟩ := hd w
  obtain ⟨k,l,u⟩ := he y
  rw [Over.eqToHom_left] at k l
  let s : (G.obj y).base.left = y.base.left := congrArg Over.left (b y)
  let t' : (G.obj y).base.left = T := s.trans z.property
  apply degreeEqOfMarkedCurveIso V n m (G.obj y) a (t'.symm ▸ t) (s.trans r.symm)
    (e y ≪≫ (d w).symm)
  · apply (cancel_mono (eqToHom r)).mp
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    erw [Category.assoc, Category.assoc, ← hb, Iso.inv_hom_id_assoc, k,
      Category.assoc, eqToHom_trans]
  · intro i
    apply (cancel_mono (d w).hom).mp
    dsimp only [Iso.trans_hom, Iso.symm_hom]
    erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, l,
      Category.assoc, hs, ← Category.assoc, eqToHom_trans]
    rfl
  · dsimp only [Iso.trans_hom, Iso.symm_hom]
    erw [u, Category.assoc, hf, Iso.inv_hom_id_assoc]
    rfl

end HodgeAtoms.Stack
