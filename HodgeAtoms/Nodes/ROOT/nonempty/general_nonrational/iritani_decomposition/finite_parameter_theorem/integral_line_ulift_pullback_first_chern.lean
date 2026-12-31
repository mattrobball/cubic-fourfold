module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality
import TauCeti.CategoryTheory.Linear.Int

public section

open CategoryTheory

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the `ULift ℤ` coefficient identification at the first Chern class: pulling
back the first Chern class of `E` along `g` in `ULift ℤ` cohomology and then identifying
coefficients on `T` is pulling back in `ℤ` cohomology the identified class on `S`. -/
@[blueprint "integral_line_ulift_pullback_first_chern"]
theorem integralLineULiftEquiv_pullback_firstChernClass
    {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {g : C(T, S)}
    {E : S → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] :
    singularCohomologyULiftEquiv ℤ (TopCat.of T) 2
        (@TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
          CategoryTheory.Linear.preadditiveIntLinear (ModuleCat.of ℤ (ULift.{0} ℤ)) _ _
          (TopCat.ofHom g) 2 (TauCeti.firstChernClass ℂ E)) =
      TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ) (M := ModuleCat.of ℤ ℤ)
        (TopCat.ofHom g) 2
        (singularCohomologyULiftEquiv ℤ (TopCat.of S) 2 (TauCeti.firstChernClass ℂ E)) := by
  have h := ConcreteCategory.congr_hom
    ((singularCochainULiftIso_naturality ℤ (TopCat.ofHom g)).2 2)
    (TauCeti.firstChernClass ℂ E)
  simp only [CategoryTheory.ConcreteCategory.comp_apply, Functor.mapIso_hom,
    singularCohomologyULiftEquiv_apply] at h ⊢
  convert h using 1 <;> rfl

end HodgeAtoms
