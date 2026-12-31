module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option quotPrecheck false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X

set_option cleanup.letToHave false in
/-- The descended obstruction complex on a relative stable-map square, together with its
universal cotangent morphism on the atlas triples selected by `onAtlases`.
The optional continuation `beforeAtlases` receives the obstruction complex and the
whole atlas condition, so it can require data shared by all selected triples. -/
@[blueprint "stable_map_obstruction_complex_with"]
def StableMapObstructionComplexWith
    {Y S : Scheme.{u}} (y : Y ⟶ S) [Smooth y]
    {M U B C : StackInGroupoids.{u}} (p : StackInGroupoids.Hom M B)
    (q : StackInGroupoids.Hom C B) (π : StackInGroupoids.Hom U M)
    (ρ : StackInGroupoids.Hom U C)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (ρ.vcomp q))
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom U (schemeStack Y))
    (eF : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      (F.vcomp (schemeStackMap y)) (ρ.vcomp h))
    {tr : SchemeNodalTraceFamily.{u}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    (onAtlases : (SmoothAtlas B.toSchPseudofunctor →
      SmoothAtlas C.toSchPseudofunctor →
      SmoothAtlas (schemeStack S).toSchPseudofunctor → Prop) → Prop)
    (extra : SmoothAtlas B.toSchPseudofunctor →
      ∀ (I : RelativeDmCotangentPresentation p) (E : DerivedCategory (Modules M)),
      (E ⟶ I.cotangentObject hM hB) → Prop)
    (beforeAtlases : DerivedCategory (Modules M) → Prop → Prop := fun _ P => P) : Prop :=
  CotangentMorphismDescentOnSquare y p q π ρ e hM hU hB hC (SDM Y) (SDM S)
    hρ h F eF system hc ∧
  let Ω := (sheafDifferentialPair
    (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1
  let A := (DerivedCategory.singleFunctor (Modules U) 0).obj
    (dmModulePullbackObj (SDM Y) hU F Ω)
  let traceData := (system.descent π hU hM hc).data
  let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj
    traceData.line
  let E := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj (A ⊗ H)
  Nonempty (E ≅ relativeMapObstructionComplex F π (SDM Y) hU hM Ω) ∧
  PerfectAmplitudeComplex M hM E ∧
  beforeAtlases E (onAtlases (fun a a' aS =>
    let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hM hB a
    let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC a'
    let c := (RelativeDmCotangentDescent hM hU hB hC p ρ π q e I I').val
    ∃ (hbc : IsIso c), ∃ hproj,
      let φ := @universalCotangentMorphismComposite U M π hU hM A H
        (I'.cotangentObject hU hC) (I.cotangentObject hM hB)
        (smoothTargetRelativeDifferential y (SDM Y) (SDM S)
          aS hU hC ρ hρ a' h F eF).val
        c hbc
        (@NodalTraceData.trace U M π hU hM tr traceData ≫
          (etaleDerivedTensorUnitIso M).inv)
        hproj
      extra a I E φ))

end HodgeAtoms.Stack
