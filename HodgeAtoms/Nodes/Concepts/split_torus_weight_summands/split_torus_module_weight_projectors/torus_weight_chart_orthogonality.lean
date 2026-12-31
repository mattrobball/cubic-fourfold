module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import Mathlib.Algebra.Homology.ShortComplex.Linear
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.torus_trivial_action

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

open scoped Classical in
@[blueprint "torus_weight_chart_orthogonality"]
theorem torusWeight_chartOrthogonality {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hTY := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T YOver hY
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    ∀ (H : DifferentialStackModules YOver.X)
      (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H)
      (lin : DmStackModuleLinearization S T.X hY act hTY hTTY H)
      (U : AffineEtaleChart YOver.X)
      (χ ψ : TauCeti.SplitTorus.characterGroup (Fin r)) (s : H.val.obj (op U.object)),
      let P := moduleWeightProjector r Y hY H hH lin
      ((P ψ).val.app (op U.object)) (((P χ).val.app (op U.object)) s) =
        if ψ = χ then ((P χ).val.app (op U.object)) s else 0 := by
  intro T YOver hTY hTTY RY act H hH lin U χ ψ s P
  have hglob : P χ ≫ P ψ = if ψ = χ then P χ else 0 :=
    moduleWeightProjector_comp r Y hY H hH lin χ ψ
  have happ := congrArg (fun f => (f.val.app (op U.object)) s) hglob
  dsimp only at happ
  rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply] at happ
  rw [happ]
  split_ifs <;> first | rfl | simp

end HodgeAtoms
