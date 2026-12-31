module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_eval_comparison
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.adjusted
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.gauge_translation
import HodgeAtoms.Nodes.def.stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.test_scheme_torsor
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)
/-- All torsor identifications of the represented target are vertical
translates of its canonical identification. -/
theorem mixedChartTorsor_translation
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y₁ : Over a.pair.quotient.left)
    (yr₁ : StackOver.Hom
      (a.mixed (stackActionQuotientForget _ (schemeActionEquivariantChowStack T X.over ρ).stack
        (schemeActionEquivariantChowStack T X.over ρ).action))
      (Rep ((Over.map a.pair.quotient.hom).obj Y₁)))
    (hyr₁Equiv : ∀ V, ((yr₁.left.app V).toFunctor).IsEquivalence)
    (P₁ : Over S) [AlgebraicGeometry.IsIntegral P₁.left] [IsProper P₁.hom]
    (πP : P₁ ⟶ (Over.map a.pair.quotient.hom).obj Y₁)
    (ΔP : (Over.map a.pair.quotient.hom).obj Y₁ ⟶ P₁)
    (hret : ΔP ≫ πP = 𝟙 _) :
  let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
  let Z := schemeActionEquivariantChowStack T X.over ρ
  let q := stackActionQuotientForget G Z.stack Z.action
  let B := a.pair.quotient
  let P := stackActionQuotientSlicePresentation G Z.stack Z.action
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  let cF := map (a.toQuotient q).left
  let W := cF ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
  let t : H.CoGrothendieck := ⟨B, a.pair.torsorObject⟩
  ∀ (ρ₁ : R ⟶ (Functor.const _).obj t),
    (∀ x, (totalProj H).IsHomLift (show x.base ⟶ B.left from x.fiber.snd.down.as) (ρ₁.app x)) →
    ∃ δ : t ⟶ t, δ.base = 𝟙 t.base ∧ ∀ y,
      (mixedCanonicalTorsorMap a Z.stack Z.action).app y ≫ δ = ρ₁.app y := by
  intro G Z q B P H cF W R t ρ₁ hlift₁
  obtain ⟨hb, c, hg⟩ := mixedTorsorGauge_constant X T ρ a Y₁ yr₁ hyr₁Equiv P₁ πP ΔP hret
    ρ₁ (mixedCanonicalTorsorMap a Z.stack Z.action) hlift₁
    (fun x => mixedCanonicalTorsorMap_isHomLift a Z.stack Z.action x)
  have : IsCommMonObj G.X := splitTorus_groupScheme_isCommMonObj (R := ℂ) r
  obtain ⟨δ, hd, he⟩ := mixedTorsorGauge_translation G t c
  exact ⟨δ, hd, fun y => he _ _ _ (hb y) (hg y)⟩

end HodgeAtoms.Stack
