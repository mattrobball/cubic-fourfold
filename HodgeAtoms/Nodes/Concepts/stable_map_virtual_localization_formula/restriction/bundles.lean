module

public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison

/-!
# Presentations of a derived restriction by the restricted complex

An isomorphism from the termwise restriction of a complex to its derived restriction is determined
by the comparison map.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "Oet(" X ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- An isomorphism to a fixed object is determined by its inverse after transport of the source. -/
private theorem iso_heq_of_inv {C D : Type*} [Category* C] [Category* D] (Q : C ⥤ D) {U V : C} {K : D}
    (h : U = V) (e : Q.obj U ≅ K) (e' : Q.obj V ≅ K)
    (he : e.inv = e'.inv ≫ eqToHom (congrArg Q.obj h.symm)) : HEq e e' := by
  subst h
  apply heq_of_eq
  apply Iso.ext_inv
  simpa using he

unseal dmModulePullback in
/-- Two isomorphisms to the derived restriction of a complex `K`, from the termwise restriction of
`K` and from a complex equal to it, agree if both are inverse to the comparison map. -/
theorem restrictedComplex_heq {X F : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (K : CochainComplex (DifferentialStackModules X) ℤ)
    [(dmModulePullback i hX hF).Additive]
    [(Sheaf.modulePullback Oet(X) Oet(F) (inducedEtaleRingedToposMorphism i hX hF)).Additive]
    {C : CochainComplex (DifferentialStackModules F) ℤ}
    (e : DerivedCategory.Q.obj C ≅ (dmStackDerivedPullback i hX hF).obj (DerivedCategory.Q.obj K))
    (hC : C = ((dmModulePullback i hX hF).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    (he : e.inv = (Sheaf.ringedToposPullbackCochainComparison Oet(X) Oet(F)
        (inducedEtaleRingedToposMorphism i hX hF)).app K ≫
      eqToHom (congrArg (DerivedCategory.Q (C := DifferentialStackModules F)).obj hC.symm))
    (b : DerivedCategory.Q.obj (((Sheaf.modulePullback Oet(X) Oet(F)
        (inducedEtaleRingedToposMorphism i hX hF)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≅
      (dmStackDerivedPullback i hX hF).obj (DerivedCategory.Q.obj K))
    (hb : b.inv = (Sheaf.ringedToposPullbackCochainComparison Oet(X) Oet(F)
      (inducedEtaleRingedToposMorphism i hX hF)).app K) :
    C = ((Sheaf.modulePullback Oet(X) Oet(F)
        (inducedEtaleRingedToposMorphism i hX hF)).mapHomologicalComplex (ComplexShape.up ℤ)).obj K ∧
      HEq e b :=
  ⟨hC, iso_heq_of_inv DerivedCategory.Q hC e b (he.trans (congrArg (fun z => z ≫ _) hb.symm))⟩

end HodgeAtoms
