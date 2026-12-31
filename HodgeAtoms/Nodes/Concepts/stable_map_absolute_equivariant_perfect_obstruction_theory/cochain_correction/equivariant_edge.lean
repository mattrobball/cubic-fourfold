module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.edge
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.natural
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_correction.homology_compare.api

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] dmModulePullback_additive

/-- A map which is injective on cohomology stays so after derived pullback along a map whose
ordinary pullback is exact. -/
theorem dmDerivedPullback_homology_mono {X Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hl : PreservesFiniteLimits (dmModulePullback p hX hY))
    (hr : PreservesFiniteColimits (dmModulePullback p hX hY))
    {V W : DerivedCategory (DifferentialStackModules X)} (l : V ⟶ W) (n : ℤ)
    [Mono ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).map l)] :
    Mono ((DerivedCategory.homologyFunctor (DifferentialStackModules Y) n).map
      ((dmStackDerivedPullback p hX hY).map l)) := by
  obtain ⟨e⟩ := dmDerivedPullback_homologyIso p hX hY hl hr n
  exact ((NatIso.naturality_1 e l) ▸ (inferInstance : Mono (e.inv.app V ≫
    (dmModulePullback p hX hY).map ((DerivedCategory.homologyFunctor _ n).map l) ≫ e.hom.app W)))

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hT : IsDeligneMumford (tripDom (G := G) toBase))
    (J : CochainComplex (DifferentialStackModules X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S G hX a hG hT (J.X n))
    (diff : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
          (J.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫ (dmModulePullback a.smul hX hG).map (J.d n (n + 1)))
    (n : ℤ)
    (l : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).obj
          ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).obj
            (DerivedCategory.Q.obj J)) ⟶
        (dmModulePullback a.smul hX hG).obj
          ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).obj
            (DerivedCategory.Q.obj J)))
    (hl : @IsInducedCohomologyLinearization (groupSchemeActionProduct G ⟨X, toBase⟩).X X
      (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) a.smul hX hG
      (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory _)
      (DerivedCategory.Q.obj J)
      (linearizedCochainDescentIso (K := DerivedCategory.Q.obj J) hX a hG hT J lin diff
        (Iso.refl (DerivedCategory.Q.obj J))).hom n l)
include hl

/-- In a degree where all elements are cycles, the projection from a linearized complex to its
cohomology sheaf respects the linearizations. -/
theorem linearizedCochain_projection_square [IsIso (J.iCycles n)] :
    (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
        (inv (J.iCycles n) ≫ J.homologyπ n ≫
          ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).app J).inv) ≫ l =
      (lin n).lin.hom ≫ (dmModulePullback a.smul hX hG).map
        (inv (J.iCycles n) ≫ J.homologyπ n ≫
          ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).app J).inv) := by
  obtain ⟨m, hm, hm'⟩ := dmCochainLinearizationForward hX a hG hT J lin diff
  obtain ⟨hp, ha, h⟩ := inducedLinearization_homologyMap _ a.smul hX hG J _ m hm' n l hl
  rw [hm n]
  exact homologyProjection_square _ _ J m n
    ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).app J) l h

/-- In a degree without boundaries, the inclusion of the cohomology sheaf into a linearized
complex respects the linearizations. -/
theorem linearizedCochain_inclusion_square [IsIso (J.pOpcycles n)] :
    (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map
        (((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).app J).hom ≫
          J.homologyι n ≫ inv (J.pOpcycles n)) ≫ (lin n).lin.hom =
      l ≫ (dmModulePullback a.smul hX hG).map
        (((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).app J).hom ≫
          J.homologyι n ≫ inv (J.pOpcycles n)) := by
  obtain ⟨m, hm, hm'⟩ := dmCochainLinearizationForward hX a hG hT J lin diff
  obtain ⟨hp, ha, h⟩ := inducedLinearization_homologyMap _ a.smul hX hG J _ m hm' n l hl
  rw [hm n]
  exact homologyInclusion_square _ _ J m n
    ((DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n).app J) l h

end HodgeAtoms
