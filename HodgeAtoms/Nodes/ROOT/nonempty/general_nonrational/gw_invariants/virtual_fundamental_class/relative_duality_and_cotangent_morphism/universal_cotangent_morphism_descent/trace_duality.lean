module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.base_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_trace_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_trace_duality.smooth.api

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

/-- For the packaged universal comparison data `D`, this asserts the predicate
`pullbackCotangentTraceDuality` for `π = TauCeti.Stack.twoFiberProduct.fst p q`, `pY = Y.structureMap`
and `F = D.F`: the derived comparison `F^* Ω → RHom(F^* T, O)` is an isomorphism and,
tensored with `ω_π[1]` and pushed forward along `π`, yields the canonical derived
isomorphism `Rπ_*(F^* Ω ⊗^L ω_π[1]) → (Rπ_* F^* T)^∨` of complexes on the moduli stack,
compatibly with arbitrary derived pullbacks. Note `F^* Ω` itself lives on the universal
curve, not on the moduli stack. -/
@[blueprint "universal_cotangent_morphism_descent_trace_duality"]
theorem universalCotangentMorphismDescentTraceDuality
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
    pullbackCotangentTraceDuality (TauCeti.Stack.twoFiberProduct.fst p q) D.hU D.hM D.hc
      D.system Y.structureMap D.F := by
  have hsm : Smooth Y.structureMap := inferInstance
  exact pullbackCotangentTraceDuality_of_smooth _ D.hU D.hM D.hc D.system Y.structureMap D.F
    (fun V hV => nodalSingleTrace_isIso_of_affineCharts _
      ((stableMapDMRealization Y n β).toBase) D.hU D.hM D.proper D.flat
      D.locallyOfFinitePresentation D.hc _ D.normalizedTrace D.system V hV)

end HodgeAtoms.Stack
