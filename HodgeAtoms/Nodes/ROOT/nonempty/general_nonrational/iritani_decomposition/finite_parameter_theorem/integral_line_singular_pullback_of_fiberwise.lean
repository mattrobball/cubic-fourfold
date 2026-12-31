module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_line_ulift_pullback_first_chern

public section

open CategoryTheory

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back in `ℤ` singular cohomology the `ULift ℤ`-identified first Chern class of `E`
along `g` gives the integral first Chern class of a bundle fibrewise isomorphic to the
pullback of `E`. -/
@[blueprint "integral_line_singular_pullback_of_fiberwise"]
theorem integralLineFirstChernClass_singularMap_pullback_of_fiberwise
    {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {g : C(T, S)}
    {E : S → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    {E' : T → Type} [∀ x, AddCommGroup (E' x)] [∀ x, Module ℂ (E' x)]
    [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (Bundle.TotalSpace ℂ E')]
    [FiberBundle ℂ E'] [VectorBundle ℂ ℂ E']
    {e : ∀ x, E' x ≃L[ℂ] ((g : T → S) *ᵖ E) x}
    (hcont : Continuous (fun v : Bundle.TotalSpace ℂ E' =>
      Bundle.TotalSpace.mk' ℂ v.proj (e v.proj v.snd))) :
    @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ ℤ) ℤ _
        ModuleCat.Algebra.instLinear (ModuleCat.of ℤ ℤ) _ _
        (TopCat.ofHom g) 2
        (singularCohomologyULiftEquiv ℤ (TopCat.of S) 2 (TauCeti.firstChernClass ℂ E)) =
      integralLineFirstChernClass T ℂ E' (Module.finrank_self ℂ) := by
  letI : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
  letI : IsScalarTower ℝ ℂ ℂ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI (t : T) : Module ℝ (E' t) := Module.restrictScalars ℝ ℂ (E' t)
  letI (t : T) : IsScalarTower ℝ ℂ (E' t) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  rw [← integralLineULiftEquiv_pullback_firstChernClass (g := g) (E := E),
    ← TauCeti.firstChernClass_pullback g,
    ← TauCeti.firstChernClass_eq_of_fiberwise hcont,
    TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ),
    ← integralLineFirstChernClass_eq T ℂ E' (Module.finrank_self ℂ)]

end HodgeAtoms
