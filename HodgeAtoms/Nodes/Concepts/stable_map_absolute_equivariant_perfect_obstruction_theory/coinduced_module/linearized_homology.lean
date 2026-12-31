module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.cycles
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.homology_flat
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.coinduced_homology
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.faces_affine_flat
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.derived_linearization.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.derived_comparison.linearized.api

/-!
# The derived isomorphism of a linearized complex, on homology
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- For a complex of modules with linearizations of its terms which commute with the differentials, the
derived isomorphism given by the linearizations induces on homology the map induced by the
linearizations. -/
theorem linearizedCochainDescentIso_on_homology {S : Scheme.{0}} {G : Over S} [GrpObj G] [Flat G.hom]
    {X : StackInGroupoids.{0}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    (J : CochainComplex (DifferentialStackModules X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX a hG hT (J.X n))
    (diff : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
          (J.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback a.smul hX hG).map (J.d n (n + 1)))
    (n : ℤ)
    (χ : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).obj
        (J.homology n) ⟶ (dmModulePullback a.smul hX hG).obj (J.homology n))
    (hχ : IsInducedOnHomology
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG)
      (dmModulePullback a.smul hX hG) J J n (lin n).lin.hom χ)
    (x : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).obj
        ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).obj
          (DerivedCategory.Q.obj J)) ⟶
      (dmModulePullback a.smul hX hG).obj
        ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).obj
          (DerivedCategory.Q.obj J)))
    (hx : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
        ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).hom.app J) ≫ χ =
      x ≫ (dmModulePullback a.smul hX hG).map
        ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).hom.app J)) :
    @IsInducedCohomologyLinearization (groupSchemeActionProduct G ⟨X, toBase⟩).X X
      (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) a.smul hX hG
      (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory _) (DerivedCategory.Q.obj J)
      (linearizedCochainDescentIso (K := DerivedCategory.Q.obj J) hX a hG hT J lin diff
        (Iso.refl (DerivedCategory.Q.obj J))).hom n x := by
  have hp := actionProjection_flat (G := G) (tB := toBase)
  have ha := actionMap_flat a
  obtain ⟨hp₀, hp₁, hp₂⟩ := dmModulePullback_exact_of_flat _ hX hG hp
  obtain ⟨ha₀, ha₁, ha₂⟩ := dmModulePullback_exact_of_flat _ hX hG ha
  obtain ⟨ep, hep⟩ := actionFlatHomologyIso hX hG _ hp n
  obtain ⟨ea, hea⟩ := actionFlatHomologyIso hX hG _ ha n
  have hi := dmPullbackCochain_isIso a.smul hX hG ha J
  apply isInducedCohomologyLinearization_of_terms ep hep ea hea _ _
    (linearizedCochainDescentIso_comp_dmPullbackCochain hX a hG hT J lin diff) (χ := χ)
  · rw [termwiseHom_f]
    exact hχ
  · exact hx

end HodgeAtoms
