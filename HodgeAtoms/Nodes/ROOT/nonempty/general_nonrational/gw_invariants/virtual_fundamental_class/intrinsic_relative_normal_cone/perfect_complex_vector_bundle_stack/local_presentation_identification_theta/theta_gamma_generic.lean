module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_sheaf_dual
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.Algebra.Homology.Double
import Mathlib.CategoryTheory.Adjunction.Unique

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

/-- Naturality of an object equality coming from an equality of functors. -/
theorem eqToHom_comp_map_of_eq_comp {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {G : A ⥤ C} {P : A ⥤ B} {Q : B ⥤ C} (h : G = P ⋙ Q) {X Y : A} (f : X ⟶ Y)
    (hX : G.obj X = Q.obj (P.obj X)) (hY : G.obj Y = Q.obj (P.obj Y)) :
    eqToHom hX ≫ Q.map (P.map f) = G.map f ≫ eqToHom hY := by
  subst h
  simp

/-- An isomorphism of arrows from a commutative square with two invertible sides. -/
def arrowIsoOfIsoSquare {C : Type*} [Category* C] {X X' Y Y' : C}
    (u : X ⟶ X') (w : Y ⟶ Y') (a : X ≅ Y) (b : X' ≅ Y')
    (h : u ≫ b.hom = a.hom ≫ w) : Arrow.mk w ≅ Arrow.mk u :=
  (Arrow.isoMk (f := Arrow.mk u) (g := Arrow.mk w) a b (by simpa using h.symm)).symm

/-- If `G` is `P` followed by `Q` and the counit of `L` against `Q` is invertible on the two
terms of `P a`, then applying `G` and then `L` to the arrow `a` gives back `P a`. -/
def arrowIsoOfCounit {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {G : A ⥤ C} {P : A ⥤ B} {Q : B ⥤ C} {L : C ⥤ B} (h : G = P ⋙ Q) (ε : Q ⋙ L ⟶ 𝟭 B)
    (a : Arrow A) (hl : IsIso (ε.app (P.obj a.left))) (hr : IsIso (ε.app (P.obj a.right))) :
    L.mapArrow.obj (G.mapArrow.obj a) ≅ P.mapArrow.obj a := by
  subst h
  exact Arrow.isoMk (@asIso _ _ _ _ (ε.app (P.obj a.left)) hl)
    (@asIso _ _ _ _ (ε.app (P.obj a.right)) hr) (ε.naturality (P.map a.hom)).symm

/-- Transposing the differential of a two-term complex, for any contravariant functor. -/
def transposeDoubleArrowIso {A B : Type*} [Category* A] [Category* B] [HasZeroMorphisms A]
    [HasZeroObject A] (D : Aᵒᵖ ⥤ B) (a : Arrow A) :
    Arrow.mk (D.map (((cochainDoubleFunctor A (-1)).obj a).d (-1) 0).op) ≅
      Arrow.mk (D.map a.hom.op) :=
  let h : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  Arrow.isoMk
    (D.mapIso (HomologicalComplex.doubleXIso₁ a.hom h (by decide)).symm.op)
    (D.mapIso (HomologicalComplex.doubleXIso₀ a.hom h).symm.op)
    (by
      change D.map (HomologicalComplex.doubleXIso₁ a.hom h (by decide)).inv.op ≫ D.map a.hom.op =
        D.map ((HomologicalComplex.double a.hom h).d (-1) 0).op ≫
          D.map (HomologicalComplex.doubleXIso₀ a.hom h).inv.op
      rw [HomologicalComplex.double_d a.hom h (by decide), ← D.map_comp, ← D.map_comp,
        ← op_comp, ← op_comp]
      simp)

/-- Two maps between evaluation pairings commute with a change of pairing when both
commute with precomposition by the same morphism. -/
theorem bridge_abs {C : Type*} [Category* C] [MonoidalCategory C]
    {X Y W H1X H1Y H2X H2Y : C} (g : Y ⟶ X)
    (ev1X : X ⊗ H1X ⟶ W) (ev1Y : Y ⊗ H1Y ⟶ W) (ev2X : X ⊗ H2X ⟶ W) (ev2Y : Y ⊗ H2Y ⟶ W)
    (p1 : H1X ⟶ H1Y) (p2 : H2X ⟶ H2Y) (eX : H1X ⟶ H2X) (eY : H1Y ⟶ H2Y)
    (hinj : ∀ u v : H1X ⟶ H2Y, Y ◁ u ≫ ev2Y = Y ◁ v ≫ ev2Y → u = v)
    (h1 : Y ◁ p1 ≫ ev1Y = g ▷ H1X ≫ ev1X) (h2 : Y ◁ p2 ≫ ev2Y = g ▷ H2X ≫ ev2X)
    (hX : X ◁ eX ≫ ev2X = ev1X) (hY : Y ◁ eY ≫ ev2Y = ev1Y) :
    p1 ≫ eY = eX ≫ p2 := by
  apply hinj
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, hY, h1, h2, whisker_exchange_assoc, hX]

/-- Maps into an internal hom agree when they agree after evaluation. -/
theorem ihom_ext {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalClosed C]
    {A W T : C} (u v : T ⟶ (ihom A).obj W)
    (h : A ◁ u ≫ (ihom.ev A).app W = A ◁ v ≫ (ihom.ev A).app W) : u = v := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, h]

universe u in
set_option backward.isDefEq.respectTransparency false in
/-- The signed sheaf dual of the two-term complex of an arrow `a` is the two-term complex of
precomposition with `a` into the structure sheaf. -/
def sheafCochainDualArrowIso
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (a : Arrow (SheafOfModules.{u} (ringCatSheaf R)))
    (hP : ∀ i : ℤ, i ≠ -1 → i ≠ 0 →
      IsZero (((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a).X i)) :
    (sheafCochainDual R).obj
        (op ((cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) (-1)).obj a)) ≅
      (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).obj
        (Arrow.mk ((pre a.hom).app (SheafOfModules.unit (ringCatSheaf R)))) :=
  sheafCochainDualTwoTermIso R _ hP ≪≫
    (cochainDoubleFunctor (SheafOfModules.{u} (ringCatSheaf R)) 0).mapIso
      (transposeDoubleArrowIso
        ((MonoidalClosed.internalHom.flip).obj (SheafOfModules.unit (ringCatSheaf R))) a)

end HodgeAtoms
