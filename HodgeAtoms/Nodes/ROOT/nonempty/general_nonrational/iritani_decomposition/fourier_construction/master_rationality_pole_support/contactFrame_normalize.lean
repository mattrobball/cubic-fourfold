module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_eval
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

theorem contactFrame_normalize {S U : Scheme.{0}} {Y V W : Over S}
    {n : ℕ} (k : Fin n) (z : MarkedMapObject Y.hom V.hom n)
    (a : V.left ≅ U) {h : V.left = U} (ha : a.hom = eqToHom h)
    (b : U ⟶ W.left) (j : W ⟶ V) (hj : b ≫ j.left = a.inv)
    (m : W ⟶ Y) (hm : m = j ≫ markedMapMark n k z)
    (P : PointedPrestableFamily U n) (f : P.total ⟶ Y.left)
    (hP : HEq P z.of.obj.curve)
    (hf : HEq f (z.of.obj.map ≫ Limits.pullback.fst Y.hom V.hom))
    (Ω : P.total.Opens) (s : U ⟶ Ω.toScheme) (hs : s ≫ Ω.ι = P.marking k) :
    b ≫ m.left = s ≫ Ω.ι ≫ f := by
  have he : a = eqToIso h := Iso.ext ha
  rw [hm, Over.comp_left, ← Category.assoc, hj, markedMapMark_left, he, eqToIso.inv]
  exact contactFrame_marking k h.symm P z.of.obj.curve f
    (z.of.obj.map ≫ Limits.pullback.fst Y.hom V.hom) hP hf Ω s hs

end HodgeAtoms
