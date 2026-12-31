module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_cotangent_transition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_cotangent_transition
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.square_calculus

public section
open AlgebraicGeometry CategoryTheory Scheme.Modules
namespace HodgeAtoms
variable {A B C D E Z : Scheme.{0}} {x : A ⟶ B} {y : A ⟶ C} {z : A ⟶ Z}
  {M : B.Modules} {N : C.Modules} {L : Z.Modules}
  (e : (pullback x).obj M ≅ (pullback y).obj N)
  (u : D ⟶ A) {b : D ⟶ B} {c : D ⟶ C} (hb : u ≫ x = b) (hc : u ≫ y = c)

/-- The value of a frame is characterized by the pullback comparison square. -/
theorem pointedFrameValue_hom :
    ((pullbackComp u x ≪≫ pullbackCongr hb).app M).hom ≫ (pointedFrameValue e u hb hc).hom =
      (pullback u).map e.hom ≫ ((pullbackComp u y ≪≫ pullbackCongr hc).app N).hom := by
  unfold pointedFrameValue
  rw [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  rfl

/-- Frame evaluation respects composition. -/
theorem pointedFrameValue_trans (l : (pullback y).obj N ≅ (pullback z).obj L)
    {d : D ⟶ Z} (hd : u ≫ z = d) :
    pointedFrameValue (e ≪≫ l) u hb hd =
      pointedFrameValue e u hb hc ≪≫ pointedFrameValue l u hc hd := by
  apply Iso.ext
  simp [pointedFrameValue]

/-- Frame evaluation respects inversion. -/
theorem pointedFrameValue_symm :
    pointedFrameValue e.symm u hc hb = (pointedFrameValue e u hb hc).symm := by
  apply Iso.ext
  simp [pointedFrameValue]

/-- Evaluation at a point of a test scheme agrees with evaluation at
the composite point. -/
theorem pointedFrameValue_restrict (t : E ⟶ D) (v : E ⟶ A) (hv : t ≫ u = v)
    {b' : E ⟶ B} {c' : E ⟶ C} (hb' : t ≫ b = b') (hc' : t ≫ c = c')
    (hx : v ≫ x = b') (hy : v ≫ y = c') :
    (pullback t).map (pointedFrameValue e u hb hc).hom ≫
        ((pullbackComp t c ≪≫ pullbackCongr hc').app N).hom =
      ((pullbackComp t b ≪≫ pullbackCongr hb').app M).hom ≫ (pointedFrameValue e v hx hy).hom := by
  have ex := Stack.pullbackComp_assoc_of_eq hb hv hb' hx M
  have ey := Stack.pullbackComp_assoc_of_eq hc hv hc' hy N
  let k := pullbackComp t u ≪≫ pullbackCongr hv
  let i := (pullbackComp u x ≪≫ pullbackCongr hb).app M
  let j := (pullbackComp u y ≪≫ pullbackCongr hc).app N
  let m := (pullbackComp t b ≪≫ pullbackCongr hb').app M
  let n := (pullbackComp t c ≪≫ pullbackCongr hc').app N
  change (pullback t).map i.hom ≫ m.hom = k.hom.app _ ≫ ((pullbackComp v x ≪≫ pullbackCongr hx).app M).hom at ex
  change (pullback t).map j.hom ≫ n.hom = k.hom.app _ ≫ ((pullbackComp v y ≪≫ pullbackCongr hy).app N).hom at ey
  apply (cancel_epi ((pullback t).map i.hom)).mp
  rw [← Category.assoc, ← Functor.map_comp, pointedFrameValue_hom, Functor.map_comp,
    Category.assoc, ey, ← Category.assoc _ m.hom, ex, Category.assoc, pointedFrameValue_hom]
  exact k.hom.naturality_assoc e.hom _

end HodgeAtoms
