module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

variable (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
  [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
  {r : ℕ} (ρ : GTor(r) ⟶ T) {v d : ℤ} (a c : EdidinGrahamStablePair (K := ℂ) r v d)
  (O : StablePairOverlap a c)
  (Ya : Over a.pair.quotient.left) (Yc : Over c.pair.quotient.left)


/-- The comparison of two associated bundles after pullback to the overlap: it takes the value of
a point of the common comparison space in the first bundle to its value in the second one. -/
@[blueprint "is_overlap_bundle_transfer"]
def IsOverlapBundleTransfer
    (yra : StackOver.Hom (a.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)) (Rep ((Over.map a.pair.quotient.hom).obj Ya)))
    (yrc : StackOver.Hom (c.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)) (Rep ((Over.map c.pair.quotient.hom).obj Yc)))
    (ψ : pullback Ya.hom O.fst.left ≅ pullback Yc.hom O.snd.left) : Prop :=
  ψ.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
  ∀ (V : Scheme.{0}) (y : (a.common c (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).X.toSchPseudofunctor.obj ⟨op V⟩)
    (p : V ⟶ pullback Ya.hom O.fst.left),
    p ≫ pullback.fst _ _ =
        ((((a.commonFst c (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).left.vcomp yra.left).app ⟨op V⟩).toFunctor.obj y).down.as →
    p ≫ pullback.snd _ _ =
        ((((a.commonToOverlap c (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).left.vcomp O.chart.left).app ⟨op V⟩).toFunctor.obj y).down.as →
    p ≫ ψ.hom ≫ pullback.fst _ _ =
        ((((a.commonSnd c (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).left.vcomp yrc.left).app ⟨op V⟩).toFunctor.obj y).down.as

variable {X T ρ a c O Ya Yc}

/-- The defining conditions of a transfer of associated bundles over the overlap. -/
theorem isOverlapBundleTransfer_iff
    {yra : StackOver.Hom (a.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)) (Rep ((Over.map a.pair.quotient.hom).obj Ya))}
    {yrc : StackOver.Hom (c.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)) (Rep ((Over.map c.pair.quotient.hom).obj Yc))}
    {ψ : pullback Ya.hom O.fst.left ≅ pullback Yc.hom O.snd.left} :
    IsOverlapBundleTransfer X T ρ a c O Ya Yc yra yrc ψ ↔
      ψ.hom ≫ pullback.snd _ _ = pullback.snd _ _ ∧
      ∀ (V : Scheme.{0}) (y : (a.common c (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).X.toSchPseudofunctor.obj ⟨op V⟩)
        (p : V ⟶ pullback Ya.hom O.fst.left),
        p ≫ pullback.fst _ _ =
            ((((a.commonFst c (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).left.vcomp yra.left).app ⟨op V⟩).toFunctor.obj y).down.as →
        p ≫ pullback.snd _ _ =
            ((((a.commonToOverlap c (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).left.vcomp O.chart.left).app ⟨op V⟩).toFunctor.obj y).down.as →
        p ≫ ψ.hom ≫ pullback.fst _ _ =
            ((((a.commonSnd c (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)).left.vcomp yrc.left).app ⟨op V⟩).toFunctor.obj y).down.as :=
  Iff.rfl

end HodgeAtoms.Stack
