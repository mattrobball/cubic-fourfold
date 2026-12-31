module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.derived_sheaf_modules_coproducts_idempotent_complete
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derived_sum_images
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.coproduct_nonzero_qcoh
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors

import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- The module decomposition detects the derived coproduct, and the moving
part is then a retract of the original object. -/
theorem derived_decomposition_summands {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
    let hTY := groupSchemeActionProduct_isDeligneMumford T Y' hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T Y' hY
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    let hDerivedProd := HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct T.X Y').X
    let hDerivedTriple := HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := T.X) YOver.toBase)
    letI : HasCoproducts.{u + 1} (DerivedCategory.{u + 1} (DifferentialStackModules YOver.X)) :=
      (derivedSheafModules_hasCoproducts_and_isIdempotentComplete (ringCatSheaf RY)).1
    ∀ (K : DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (desc : EquivariantActionGroupoidDescent S T.X hY act K hTY hDerivedProd
          hTTY hDerivedTriple)
        (_hc : DerivedWeightCohomologyCompat r Y hY K desc)
        (Kχ : TauCeti.SplitTorus.characterGroup (Fin r) →
          DerivedCategory.{u + 1} (DifferentialStackModules YOver.X))
        (incl : ∀ χ, Kχ χ ⟶ K) (retract : ∀ χ, K ⟶ Kχ χ),
        (∀ χ, incl χ ≫ retract χ = 𝟙 (Kχ χ)) →
        (∀ χ, retract χ ≫ incl χ = derivedWeightProjector r Y hY K desc χ) →
        (∀ χ, IsDmSmallQcoh hY (Kχ χ)) ∧
        IsDmSmallQcoh hY
          (∐ fun χ : ULift.{u + 1} {χ : TauCeti.SplitTorus.characterGroup (Fin r) // χ ≠ 1} => Kχ χ.down.1) ∧
        IsIso (Limits.Sigma.desc
          (fun χ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) => incl χ.down)) := by
  refine fun K desc hc Kχ incl retract hir hri => ?_
  let X := (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
  let I := ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r))
  let _ : HasCoproducts.{u + 1} (DerivedCategory.{u + 1} (DifferentialStackModules X)) :=
    (derivedSheafModules_hasCoproducts_and_isIdempotentComplete
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).1
  have hs : IsIso (Sigma.desc (fun j : I => incl j.down)) := by
    refine derivedSumOfProjectorImages (C := DifferentialStackModules X)
      (fun j : I => Kχ j.down) (fun j => incl j.down) (fun j => retract j.down)
      (fun j => hir j.down) ?_
    intro n
    obtain ⟨hH, lin, _, hmap⟩ := hc
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules X) n
    let test (f : I → (H.obj K ⟶ H.obj K)) :=
      IsIso (Sigma.desc (fun j : I => image.ι (f j)))
    have eq : (fun j : I => H.map (retract j.down ≫ incl j.down)) =
        (fun j : I => moduleWeightProjector r Y hY _ (hH n) (lin n) j.down) := by
      funext j
      exact (congrArg (fun f : K ⟶ K => H.map f) (hri j.down)).trans (hmap n j.down)
    apply (congrArg test eq).mpr
    exact (splitTorus_moduleWeightProjectors r Y hY).2.2.2.1 _ (hH n) (lin n)
  exact ⟨fun χ => isDmSmallQcoh_of_retract hY desc.quasicoherent
      (incl χ) (retract χ) (hir χ),
    isDmSmallQcoh_coproduct_nonzero hY r desc.quasicoherent Kχ incl hs, hs⟩

end HodgeAtoms
