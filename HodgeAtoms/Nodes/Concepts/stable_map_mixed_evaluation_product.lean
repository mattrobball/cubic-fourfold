module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Geometric marking of the proper mixed evaluation product, including its base map. -/
@[blueprint "stable_map_mixed_evaluation_product"]
def IsStableMapMixedEvaluationProduct
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d) (B : Over S) (Y : Over B.left) :=
    let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let Z := schemeActionEquivariantChowStack T X.over ρ
    let m := stackActionQuotientForget G M.stack M.action
    let z := stackActionQuotientForget G Z.stack Z.action
    let bM := StackOver.twoFibreProductSnd m a.classifying
    let bZ := StackOver.twoFibreProductSnd z a.classifying
    let P := ∏ᶜ (fun _ : Fin n => Y)
    fun (hM : IsSeparatedDMFiniteType (a.mixed m))
      (hP : IsSeparatedDMFiniteType (Rep ((Over.map B.hom).obj P)))
      (br : StackOver.Hom _ (Rep B))
      (yr : StackOver.Hom (a.mixed z) (Rep ((Over.map B.hom).obj Y)))
      (ev : StackOver.Hom (a.mixed m) (Rep ((Over.map B.hom).obj P))) =>
      (∀ V, ((br.left.app V).toFunctor).IsEquivalence) ∧
      (∀ V, ((yr.left.app V).toFunctor).IsEquivalence) ∧
      yr.left.vcomp (schemeStackMap Y.hom) = bZ.left.vcomp br.left ∧
      IsProperMorphismDMStacks hM hP ev ∧
      ev.left.vcomp (schemeStackMap P.hom) = bM.left.vcomp br.left ∧
        ∀ i : Fin n,
          let ε := stackActionMixedQuotientMapAlong G M.stack M.action a.classifying Z.stack Z.action
            (stableMapChowEvaluation X T hT n β ρ i)
          ev.left.vcomp (schemeStackMap (Pi.π (fun _ : Fin n => Y) i).left) = ε.left.vcomp yr.left

end HodgeAtoms
