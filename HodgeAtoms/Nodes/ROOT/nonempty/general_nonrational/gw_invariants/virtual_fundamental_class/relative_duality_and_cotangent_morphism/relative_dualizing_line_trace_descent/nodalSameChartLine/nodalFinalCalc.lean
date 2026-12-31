module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.FullyFaithful

public section
open CategoryTheory
namespace HodgeAtoms

theorem nodalFinalCalc.{uA, uB, vA, vB} {A : Type uA} [Category.{vA} A] {B : Type uB} [Category.{vB} B]
    {F : A ⥤ B} [CategoryTheory.Functor.Faithful F] {Y1 Y2 S2 : B} {Q1 Q2 Q3 : A}
    {t : Y1 ≅ Y2} {rtcA : Y1 ⟶ F.obj Q1} {rtcB : Y2 ⟶ F.obj Q2}
    {s : S2 ⟶ F.obj Q3} {v : Y2 ≅ S2} {w : Y1 ≅ S2}
    {e : Q1 ⟶ Q2} {b : Q2 ⟶ Q3} {a : Q1 ⟶ Q3} [IsIso a] (hs : IsIso s)
    (hNT : t.hom ≫ rtcB = rtcA ≫ F.map e) (hNV : v.hom ≫ s = rtcB ≫ F.map b)
    (hS1' : v.hom = t.inv ≫ w.hom) (hNU : w.hom ≫ s = rtcA ≫ F.map a) :
    e ≫ b = a := by
  haveI : IsIso (rtcA ≫ F.map a) := hNU ▸ (inferInstance : IsIso (w.hom ≫ s))
  haveI := IsIso.of_isIso_comp_right rtcA (F.map a)
  apply Functor.map_injective F
  apply (cancel_epi rtcA).mp
  rw [Functor.map_comp, ← Category.assoc, ← hNT, Category.assoc, ← hNV,
    hS1', Category.assoc, Iso.hom_inv_id_assoc, hNU]

end HodgeAtoms
