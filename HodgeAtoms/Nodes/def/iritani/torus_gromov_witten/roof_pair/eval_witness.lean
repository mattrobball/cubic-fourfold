module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_eval_comparison
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.adjusted
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.gauge_translation
import HodgeAtoms.Nodes.def.stack_layer.equivariant_unit_functor
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.chart_translation
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.adjusted_vertical
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.aligned_total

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
/-- One torsor witness on the source works simultaneously for every
equivariant morphism to the given scheme chart. -/
theorem mixedAlignedEvaluationWitness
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
    ∀ (F : FppfSliceStack S)
      (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F.val),
      let qF := stackActionQuotientForget G F A
      let PF := stackActionQuotientSlicePresentation G F A
      let WF := map (a.toQuotient qF).left ⋙ sliceExtensionTotalComparison PF.1 ⋙ PF.2.val.functor
      ∃ σ : WF ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t,
        (∀ x, (totalProj H).IsHomLift
          (show x.base ⟶ B.left from x.fiber.snd.down.as) (σ.app x)) ∧
        ∀ f : A.action ⟶ Z.action.action,
          let ε := stackActionMixedQuotientMapAlong G F A a.classifying Z.stack Z.action f
          ∀ x : (a.mixed qF).X.toSchPseudofunctor.CoGrothendieck,
            ∃ e : W.obj ((map ε.left).obj x) ≅ (stackActionQuotientTotalMap G f).obj (WF.obj x),
              (totalProj H).IsHomLift (𝟙 x.base) e.hom.base ∧
              e.hom.base ≫ σ.app x = ρ₁.app ((map ε.left).obj x) := by
  intro G Z q B P H cF W R t ρ₁ hρ F A qF PF WF
  have hd := mixedChartTorsor_translation X T ρ a Y₁ yr₁ hyr₁Equiv P₁ πP ΔP hret ρ₁ hρ
  refine hd.elim fun δ hd => ?_
  have hc := mixedCanonicalTorsorMap_adjusted_vertical a F Z.stack A Z.action δ hd.1
  refine hc.elim fun σ hm => ⟨σ, hm.1, ?_⟩
  intro f ε x
  exact (hm.2 f x).elim fun e he => ⟨e, he.1, he.2.trans (hd.2 ((map ε.left).obj x))⟩

end HodgeAtoms.Stack
