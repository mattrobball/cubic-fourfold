module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.base_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex.etale_dual.api

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

set_option backward.isDefEq.respectTransparency false

/-- The cotangent-morphism descent square for a base comparison datum yields the
obstruction-complex duality isomorphism. -/
theorem nonempty_relativeMapObstructionComplex_of_baseData
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (D : UniversalCotangentMorphismDescentBaseData Y n β p q h iU eAbs) :
    let S : Scheme := Spec (.of ℂ)
    let M := (stableMapDMRealization Y n β).X
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
    let y : StackInGroupoids.Hom (schemeStack Y.scheme) (schemeStack S) :=
      schemeStackMap Y.structureMap
    let Dline := (D.system.descent π D.hU D.hM D.hc).data
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism y D.hS D.hY).structureMap).1
    let FΩ := (modulePullback (Ret[schemeStack Y.scheme]) (Ret[U])
      (inducedEtaleRingedToposMorphism D.F D.hY D.hU)).obj Ω
    let A : Der[U] := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj FΩ
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj Dline.line
    let f := inducedEtaleRingedToposMorphism π D.hM D.hU
    let R : Der[U] ⥤ Der[M] := unboundedTotalDirectImage f
    Nonempty (R.obj (A ⊗ H) ≅ relativeMapObstructionComplex D.F π D.hY D.hU D.hM Ω) := by
  dsimp only
  have hs := universalCotangentMorphismDescentSquare Y n β p q h iU eAbs D
  dsimp only at hs
  rw [cotangentMorphismDescentOnSquare_iff] at hs
  obtain ⟨hDual, -⟩ := hs
  exact EtaleSingleDualComparison.nonempty_iso_relativeMapObstructionComplex _ _ _ _ _ _ _ _ hDual

end HodgeAtoms.Stack
