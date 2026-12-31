module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_arrow

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections

/-- Transport a pointed chart through a vertical comparison in the stack
of marked curves. The map of total spaces preserves base and markings. -/
theorem bigJFixed_cap_vertical {n : ℕ} {T : Scheme.{0}}
    {x y : (markedCurveStack.{0} n).obj ⟨op T⟩}
    (d : (⟨T,x⟩ : (markedCurveStack n).CoGrothendieck) ≅ ⟨T,y⟩)
    (hd : d.hom.base = 𝟙 T)
    (P : PointedPrestableFamily T n)
    (e : MarkedCurveFamily.ofPointed P ≅ familyOf (T := T) y) :
    ∃ w : (familyOf (T := T) x).space.left.obj ≅ yoneda.obj P.total,
      w.hom = Stack.markedCurveTotalMap d.hom ≫ e.inv.1.left.hom ∧
      w.hom ≫ yoneda.map P.toBase = (familyOf (T := T) x).space.hom.hom ∧
      ∀ i, ((familyOf (T := T) x).marking i).hom ≫ w.hom = yoneda.map (P.marking i) := by
  let r : (familyOf (T := T) x).space.left.obj ≅ (familyOf (T := T) y).space.left.obj :=
    { hom := Stack.markedCurveTotalMap d.hom
      inv := Stack.markedCurveTotalMap d.inv
      hom_inv_id := by rw [← Stack.markedCurveTotalMap_comp, d.hom_inv_id, Stack.markedCurveTotalMap_id]
      inv_hom_id := by rw [← Stack.markedCurveTotalMap_comp, d.inv_hom_id, Stack.markedCurveTotalMap_id] }
  let l : (familyOf (T := T) y).space.left.obj ≅ yoneda.obj P.total :=
    { hom := e.inv.1.left.hom
      inv := e.hom.1.left.hom
      hom_inv_id := congrArg (fun k => k.1.left.hom) e.inv_hom_id
      inv_hom_id := congrArg (fun k => k.1.left.hom) e.hom_inv_id }
  refine ⟨r ≪≫ l,rfl,?_,?_⟩
  · have he : l.hom ≫ yoneda.map P.toBase = (familyOf (T := T) y).space.hom.hom :=
      congrArg (fun k => k.hom) (Over.w e.inv.1)
    have h := Stack.markedCurveTotalMap_over d.hom
    erw [hd, yoneda.map_id, Category.comp_id] at h
    rw [Iso.trans_hom, Category.assoc, he]
    exact h
  · intro i
    have h := Stack.markedCurveTotalMap_marking d.hom i
    erw [hd, yoneda.map_id, Category.id_comp] at h
    rw [Iso.trans_hom, ← Category.assoc]
    exact (congrArg (· ≫ l.hom) h).trans (congrArg (fun k => k.hom) (e.inv.2 i))
end HodgeAtoms
