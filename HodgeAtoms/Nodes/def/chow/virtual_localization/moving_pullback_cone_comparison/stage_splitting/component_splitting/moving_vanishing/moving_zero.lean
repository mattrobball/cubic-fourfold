module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.projector_absorb
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightSummandsObjData
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_truncLT_preserves_qc
import StacksFrontier.AlgebraicGeometry.Duality.KoszulHighDegreeOrthogonality

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- A morphism fixed by the projector to the trivial character vanishes on the moving summand. -/
theorem movingIncl_comp_eq_zero_of_projector {X : StackInGroupoids.{u}} (r : ℕ)
    (hY : IsDeligneMumford X) {K M : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    {projector : TauCeti.SplitTorus.characterGroup (Fin r) → (K ⟶ K)}
    (W : SplitTorusWeightProjectorSplitting r hY K projector) (c : K ⟶ M)
    (hc : projector 1 ≫ c = c) : W.movingIncl ≫ c = 0 := by
  refine W.movingCoproduct.isColimit.hom_ext fun χ => ?_
  have hχ := χ.as.down.2
  have h1 : projector χ.as.down.1 ≫ projector 1 = 0 :=
    congrArg CategoryTheory.End.asHom (W.projectors_orthogonal.ortho hχ.symm)
  have h2 : (W.split χ.as.down.1).i ≫ projector χ.as.down.1 = (W.split χ.as.down.1).i := by
    rw [← W.split_r_i, (W.split χ.as.down.1).retract_assoc]
  rw [comp_zero, ← Category.assoc]
  refine (congrArg (· ≫ c) (W.movingι_incl χ.as)).trans ?_
  rw [← h2, ← hc, Category.assoc, reassoc_of% h1, zero_comp, comp_zero]

/-- The truncation of a complex with quasi-coherent cohomology has quasi-coherent cohomology. -/
theorem isDmSmallQcoh_truncGE {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M : DerivedCategory.{u + 1} (DifferentialStackModules X)) (hM : IsDmSmallQcoh hX M) (n : ℤ) :
    IsDmSmallQcoh hX ((DerivedCategory.TStructure.t.truncGE n).obj M) := by
  refine (isDmSmallQcoh_iff hX _).mpr fun i => ?_
  by_cases hi : n ≤ i
  · have := Stacks.DerivedTruncation.isIso_homologyMap_truncGEπ M n i hi
    exact (SheafOfModules.isQuasicoherent.{u + 1, u + 1, u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).prop_of_iso
      (asIso ((DerivedCategory.homologyFunctor (DifferentialStackModules X) i).map
        ((DerivedCategory.TStructure.t.truncGEπ n).app M))) ((isDmSmallQcoh_iff hX M).mp hM i)
  · have hz : IsZero ((DerivedCategory.homologyFunctor (DifferentialStackModules X) i).obj
        ((DerivedCategory.TStructure.t.truncGE n).obj M)) :=
      (DerivedCategory.isGE_iff _ n).mp inferInstance i (not_le.mp hi)
    exact HodgeAtoms.Stack.isQuasicoherent_of_zero_object _ hz

variable {S : Scheme.{u}} (r : ℕ)
  (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
  (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
  {K M : DerivedCategory.{u + 1}
    (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)}
  (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
    (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
      ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
       (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
    (smallEtaleHasDerivedCategory _)
    (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
      ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
       (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
    (smallEtaleHasDerivedCategory _))

/-- A morphism invariant under the descent automorphism vanishes on the moving summand. -/
theorem movingIncl_comp_eq_zero_of_invariant (W : SplitTorusWeightSummandsObjData r Y hY K desc)
    (hM : IsDmSmallQcoh hY M) (c : K ⟶ M)
    (h : (trivialActionDescentAut r Y hY K desc).hom ≫
          (trivialActionDescentPullback r Y hY).map c =
        (trivialActionDescentPullback r Y hY).map c) : W.movingIncl ≫ c = 0 :=
  movingIncl_comp_eq_zero_of_projector r hY W c
    (derivedWeightProjector_one_absorb r Y hY desc hM c h)

end HodgeAtoms
