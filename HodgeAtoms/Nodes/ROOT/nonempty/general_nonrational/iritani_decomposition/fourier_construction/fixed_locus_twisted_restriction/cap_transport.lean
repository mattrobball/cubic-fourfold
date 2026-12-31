module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_vertical

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
local notation "C" => Stack.markedCurveTotalMap

/-- Compare the actual map of quotient curves with the marked-map arrow
in the simultaneous pointed charts. -/
theorem bigJFixed_cap_transport {n : ℕ} {T U : Scheme.{0}}
    {x y : (markedCurveStack.{0} n).obj ⟨op T⟩}
    {z w : (markedCurveStack.{0} n).obj ⟨op U⟩}
    (d : (⟨T,x⟩ : (markedCurveStack n).CoGrothendieck) ≅ (⟨T,y⟩ : (markedCurveStack n).CoGrothendieck)) (d' : (⟨U,z⟩ : (markedCurveStack n).CoGrothendieck) ≅ (⟨U,w⟩ : (markedCurveStack n).CoGrothendieck))
    (P : PointedPrestableFamily T n) (Q : PointedPrestableFamily U n)
    (e : MarkedCurveFamily.ofPointed P ≅ familyOf (T := T) y)
    (e' : MarkedCurveFamily.ofPointed Q ≅ familyOf (T := U) w)
    (a : (familyOf (T := T) x).space.left.obj ≅ yoneda.obj P.total)
    (b : (familyOf (T := U) z).space.left.obj ≅ yoneda.obj Q.total)
    (ha : a.hom = C d.hom ≫ e.inv.1.left.hom)
    (hb : b.hom = C d'.hom ≫ e'.inv.1.left.hom)
    (f : (⟨T,x⟩ : (markedCurveStack n).CoGrothendieck) ⟶ (⟨U,z⟩ : (markedCurveStack n).CoGrothendieck)) (g : (⟨T,y⟩ : (markedCurveStack n).CoGrothendieck) ⟶ (⟨U,w⟩ : (markedCurveStack n).CoGrothendieck))
    (sq : f ≫ d'.hom = d.hom ≫ g)
    (k : P.total ⟶ Q.total)
    (hk : e.hom.1.left.hom ≫ C g ≫ e'.inv.1.left.hom = yoneda.map k) :
    C f ≫ b.hom = a.hom ≫ yoneda.map k := by
  have id : e.inv.1.left.hom ≫ e.hom.1.left.hom = 𝟙 _ :=
    congrArg (fun t => t.1.left.hom) e.inv_hom_id
  erw [ha, hb, ← Category.assoc, ← Stack.markedCurveTotalMap_comp, sq,
    Stack.markedCurveTotalMap_comp, Category.assoc, Category.assoc, ← hk,
    ← Category.assoc e.inv.1.left.hom, id, Category.id_comp]
  rfl
end HodgeAtoms
