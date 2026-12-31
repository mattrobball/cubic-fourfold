module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family_iso
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.coordinate
import HodgeAtoms.Nodes.def.stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torsor_translation_twist

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

variable {X : SchPseudofunctor.{0}} {n : ℕ}
  {B C Y Z : Scheme.{0}} {p : Y ⟶ B} {q : Z ⟶ C}
  {P : (markedMapSlicePseudofunctor p n).ObjectProperty} [P.IsClosedUnderMapObj]
  {Q : (markedMapSlicePseudofunctor q n).ObjectProperty} [Q.IsClosedUnderMapObj]
  {u : Z ⟶ Y}

theorem MarkedFamilyComparison.pull {F : sliceExtension Q.fullsubcategory ⟶
    sliceExtension P.fullsubcategory} (h : MarkedFamilyComparison P Q F (𝟙 _) u)
    (m : Fin n) (a : X ⟶ sliceExtension Q.fullsubcategory) :
    MarkedFamilyComparison P Q (a ≫ F) a u :=
  (h.precomp a).comp ((MarkedFamilyComparison.iso_iff Q m _ _).mpr ⟨ρ_ a⟩) (Category.id_comp _)

theorem MarkedFamilyComparison.swap
    {r : Y ⟶ C} {R : (markedMapSlicePseudofunctor r n).ObjectProperty}
    [R.IsClosedUnderMapObj]
    {F : X ⟶ sliceExtension P.fullsubcategory} {G : X ⟶ sliceExtension R.fullsubcategory}
    (h : MarkedFamilyComparison P R F G (𝟙 Y)) (m : Fin n) :
    MarkedFamilyComparison R P G F (𝟙 Y) :=
  h.cancel ((MarkedFamilyComparison.iso_iff P m F F).mpr ⟨Iso.refl _⟩) (Category.id_comp _)

/-- Reading a relative base coordinate at a marking gives its lift along the
base map whenever the target map comes from the smaller target. -/
@[blueprint "HodgeAtoms.Stack.markedFamilyBaseFactor"]
theorem markedFamilyBaseFactor {B' : Scheme.{0}} (i : B' ⟶ B) (p' : Z ⟶ B')
    (hu : u ≫ p = p' ≫ i) (m : Fin n)
    {F : X ⟶ sliceExtension P.fullsubcategory} {G : X ⟶ sliceExtension Q.fullsubcategory}
    (h : MarkedFamilyComparison P Q F G u) (t : X ⟶ (schemeStack B).toSchPseudofunctor)
    (e : F ≫ sliceToBase P.fullsubcategory ≅ t)
    (T : Scheme.{0}) (x : X.obj ⟨op T⟩) :
    ((schemeStackMap i).app ⟨op T⟩).toFunctor.essImage ((t.app ⟨op T⟩).toFunctor.obj x) := by
  obtain ⟨d,_,hd⟩ := h.exists_curve
  let a : X.CoGrothendieck := ⟨T,x⟩
  let z := (F.app ⟨op T⟩).toFunctor.obj x
  let w := (G.app ⟨op T⟩).toFunctor.obj x
  obtain ⟨_,_,_,hf⟩ := hd a
  let l := z.val.fiber.obj.of.obj.curve.marking m ≫ (d a).hom ≫
    w.val.fiber.obj.of.obj.map ≫ pullback.fst q w.val.base.hom ≫ p'
  have hl : l ≫ i = z.val.base.hom := by
    have k : z.val.fiber.obj.of.obj.map ≫ pullback.fst p z.val.base.hom =
        (d a).hom ≫ w.val.fiber.obj.of.obj.map ≫ pullback.fst q w.val.base.hom ≫ u := hf
    have b := congrArg (fun g => z.val.fiber.obj.of.obj.curve.marking m ≫ g ≫ p) k
    dsimp only at b
    rw [Category.assoc, pullback.condition, ← Category.assoc z.val.fiber.obj.of.obj.map,
      z.val.fiber.obj.of.obj.w, ← Category.assoc, z.val.fiber.obj.of.obj.curve.marking_comp_toBase,
      Category.id_comp] at b
    simpa only [l, Category.assoc, hu] using b.symm
  let y : T ⟶ B' := eqToHom z.property.symm ≫ l
  have hy : y ≫ i = SliceExtension.g (F := P.fullsubcategory) z := by
    apply (cancel_epi (eqToHom z.property)).mp
    dsimp only [y]
    rw [eqToHom_comp_sliceExtension_g, Category.assoc, hl, ← Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.id_comp]
  refine ⟨⟨⟨y⟩⟩, ⟨eqToIso ?_⟩⟩
  refine Eq.trans ?_ (eq_of_hom_schemeFibre ((e.hom.as.app ⟨op T⟩).toNatTrans.app x))
  apply ULift.ext
  exact Discrete.ext hy

end HodgeAtoms.Stack
