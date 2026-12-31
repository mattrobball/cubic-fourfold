module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_same_arrow
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- Restriction to a termwise-pulled-back open substack takes the virtual class to that of
the restricted theory. Derived compatibility alone does not imply this. -/
@[blueprint "bf_virtual_class_open_restriction"]
theorem behrendFantechiVirtualClass_openRestriction
    {K : Type} [Field K]
    {X U B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hU : IsSeparatedDMFiniteType U)
    (hB : SmoothAlgebraicStackOfDimension B b) (j : StackOver.Hom U X)
    (openImmersion : representableOpenImmersion X.X.toSchPseudofunctor
      U.X.toSchPseudofunctor j.left)
    (flat : IsFlatMorphismDMStacks j.left) (pure : IsPureRelativeDimensionDMStacks j.left 0)
    (p : StackOver.Hom X B) (pU : StackOver.Hom U B)
    (e : (j.left ≫ p.left : U.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      pU.left ≫ (𝟙 B.X : StackInGroupoids.Hom B.X B.X))
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (EU : RelativePerfectObstructionTheory pU.left hU.1 hB.1)
    (compatible : E.IsBaseChangeCompatible EU j.left (𝟙 B.X) e)
    (termwise : let F := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing U.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism j.left hX.1 hU.1); letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing U.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)).choose; ∃ (eTerm : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅ EU.resolution), (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing X.X.toSchPseudofunctor) (structureSheafCommRing U.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism j.left hX.1 hU.1)).app E.resolution ≫ DerivedCategory.Q.map eTerm.hom ≫ EU.morphism = (dmStackDerivedPullback j.left hX.1 hU.1).map E.morphism ≫ (RelativeDmCotangentDescent hX.1 hU.1 hB.1 hB.1 p.left pU.left j.left (𝟙 B.X) e E.presentation EU.presentation).val)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀) (hEU : BehrendFantechiConeWitness (E := EU) hU hB pU r₁ r₀) :
    rationalChowReindex (X := U.X)
      (show b + (r₀ : ℤ) - r₁ + (0 : ℕ) = b + r₀ - r₁ by omega)
      (rationalChowFlatPullback hU hX j flat 0 pure _ (behrendFantechiVirtualClass hX hB p E hE)) =
      behrendFantechiVirtualClass hU hB pU EU hEU := by
  obtain ⟨hE₀, witnessU, q, hqFlat, hqPure, hqComm, hCone⟩ :=
    behrendFantechi_openRestrictionConeWitness hX hU hB j openImmersion flat pure
      p pU e E EU compatible termwise hE.geometry
  rw [behrendFantechiVirtualClass_sameArrow hX hB p E hE hE₀]
  exact (behrendFantechi_openRestrictionConeClass hX hU hB j flat pure p pU E EU
    hE₀ witnessU q hqFlat hqPure hqComm hCone).trans
      (behrendFantechiVirtualClass_sameArrow hU hB pU EU witnessU hEU)

end HodgeAtoms.Stack
