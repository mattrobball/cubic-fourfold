module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The universal curve, as a stack over the complex numbers. -/
local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver S₀)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The point of the universal curve is a node that separates the first mark from the next two marks. -/
local notation "Sep(" Y "," s "," e "," β "," V "," k "," ν ")" =>
  ∃ (I : Finset (Fin s)) (δ₁ δ₂ : H₂(Y))
    (x : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(I.card + 2),δ₁))
    (y : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(Iᶜ.card + 3),δ₂))
    (g : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(s + 3),β))
    (G : OneNodeCutGluing Y (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) (e I) x y g),
    G.IsNode V ν

/-- **A map of universal curves given by an embedding of the targets.** The map `b` from the universal curve over
the stable maps to `Y` to the universal curve over the stable maps to `A` sends a point `s` of the curve of a stable
map to `Y` to the same point of the same curve, whose map to `A` is the composite with `j`. -/
def IsCurvePostcomp {Y A : SmoothProjectiveComplexVariety} (j : Y.over ⟶ A.over) {n : ℕ} {β : H₂(Y)} {d : H₂(A)}
    {hY : IsDeligneMumford M(Y,n,β).X} {hA : IsDeligneMumford M(A,n,d).X}
    (V : StableMapMarkedCotangentPresentation Y n β hY) (W : StableMapMarkedCotangentPresentation A n d hA)
    (b : StackInGroupoids.Hom V.U W.U) : Prop :=
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed A n d
  ∀ (T : Over S₀) (z : V.U.toSchPseudofunctor.obj ⟨op T.left⟩)
    (ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op T⟩)
    (s : T.left ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T.left),
    Nonempty ((ULiftHom.objUp.{1, 1} z : (V.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T.left⟩) ≅
      (V.eU.app ⟨op T.left⟩).toFunctor.obj (SliceExtension.mk (F := (tautologicalCurve Y n β).1) T.hom
        (tautologicalCurvePoint Y n β T (ULiftHom.objUp.{1, 1} ξ) s hs))) →
    ∃ (ξ' : (degreeStableMapProperty A n d).fullsubcategory.obj ⟨op T⟩)
      (c : ξ.obj.of.obj.curve.total ≅ ξ'.obj.of.obj.curve.total)
      (hc : c.hom ≫ ξ'.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase),
      (∀ i, ξ.obj.of.obj.curve.marking i ≫ c.hom = ξ'.obj.of.obj.curve.marking i) ∧
      c.hom ≫ ξ'.obj.of.obj.map ≫ pullback.fst A.structureMap T.hom =
        ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom ≫ j.left ∧
      Nonempty ((ULiftHom.objUp.{1, 1} ((b.app ⟨op T.left⟩).toFunctor.obj z) :
          (W.U.toSchPseudofunctor.comp catULift.{1}).obj ⟨op T.left⟩) ≅
        (W.eU.app ⟨op T.left⟩).toFunctor.obj (SliceExtension.mk (F := (tautologicalCurve A n d).1) T.hom
          (tautologicalCurvePoint A n d T (ULiftHom.objUp.{1, 1} ξ') (s ≫ c.hom)
            ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hc).trans hs)))))

end HodgeAtoms
