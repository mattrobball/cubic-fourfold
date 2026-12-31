module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».derived_structure_sheaf_pushforward_unit
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Hironaka.AnalyticSpace.KSpace
public import Oka.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Oka.AlgebraicGeometry.Modules.AffineVanishing
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Normalization.Normal
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.FullyFaithful
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.StructureSheafMono
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit.child3.lift.vanishing
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.of_vanishing.unit
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.etale.unit
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence

namespace HodgeAtoms

/-- Derived-lift step of `stabilization_fiber_unit.child3`: given the ordinary unit iso and
the `H¹` vanishings on affine preimages and normalized components and on reduced fibers,
both derived units are isomorphisms. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit.child3.lift"]
theorem stabilization_fiber_unit_derived_of_ordinary
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (n : ℕ) (hn : 1 ≤ n) (hβn : β ≠ 0 ∨ 4 ≤ n)
    (S : Over (Spec (.of ℂ)))
    (ξ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor Y.structureMap n).obj
      (LocallyDiscrete.mk (op S)))
    (hβ : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      Y.scheme Y.structureMap n S ξ.obj β)
    (ζ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor Y.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op S)))
    (hβ' : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      Y.scheme Y.structureMap (n - 1) S ζ.obj β)
    (ρ : ξ.obj.of.obj.curve.total ⟶ ζ.obj.of.obj.curve.total)
    (hbase : ρ ≫ ζ.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase)
    (hmap : ρ ≫ ζ.obj.of.obj.map = ξ.obj.of.obj.map)
    (hmarks : ∀ i : Fin (n - 1),
      ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ ρ =
        ζ.obj.of.obj.curve.marking i)
    (K : Type) [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ S.left)
    (hcontract :
      let Fₛ := ξ.obj.of.obj.pullback s
      let Gₛ := ζ.obj.of.obj.pullback s
      let ρₛ : Fₛ.curve.total ⟶ Gₛ.curve.total :=
        pullback.map ξ.obj.of.obj.curve.toBase s ζ.obj.of.obj.curve.toBase s ρ (𝟙 _) (𝟙 _)
          (by simpa using hbase.symm) (by simp)
      ∃ (Z : Set Gₛ.curve.total) (hZ : IsClosed Z),
        let U : Gₛ.curve.total.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
        Z.Finite ∧
        IsIso (pullback.snd ρₛ U.ι))
    (hchart :
    let Fₛ := ξ.obj.of.obj.pullback s
    let Gₛ := ζ.obj.of.obj.pullback s
    let C'ₛ : Scheme.{0} := Fₛ.curve.total
    let Cₛ : Scheme.{0} := Gₛ.curve.total
    let π' : C'ₛ ⟶ Spec (.of K) := Fₛ.curve.toBase
    let ρₛ : C'ₛ ⟶ Cₛ :=
      pullback.map ξ.obj.of.obj.curve.toBase s ζ.obj.of.obj.curve.toBase s ρ (𝟙 _) (𝟙 _)
        (by simpa using hbase.symm) (by simp)
    letI : IsReduced C'ₛ :=
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := π')).isReduced
    let g' := Sigma.desc (fun Z : irreducibleComponents C'ₛ =>
      C'ₛ.fromSpecResidueField Z.property.1.genericPoint)
    letI : QuasiCompact g' := generic_residue_field_coproduct_quasi_compact K C'ₛ π'
    letI : QuasiSeparated g' := generic_residue_field_coproduct_quasi_separated K C'ₛ π'
    letI : IsLocallyNoetherian (Spec (.of K)) := inferInstance
    letI : IsLocallyNoetherian C'ₛ := LocallyOfFiniteType.isLocallyNoetherian π'
    letI : CompactSpace C'ₛ := QuasiCompact.compactSpace_of_compactSpace π'
    letI : IsNoetherian C'ₛ := {}
    let N' := Scheme.Hom.normalization g'
    let ν' : N' ⟶ C'ₛ := Scheme.Hom.fromNormalization g'
    letI : IsFinite ν' := normalization_finite_at_generic_residue_field_coproduct K C'ₛ π'
    letI : IsLocallyNoetherian N' := LocallyOfFiniteType.isLocallyNoetherian ν'
    letI : CompactSpace N' := QuasiCompact.compactSpace_of_compactSpace ν'
    letI : IsNoetherian N' := {}
    (∀ (U : Cₛ.Opens), IsAffineOpen U →
      Subsingleton (Scheme.Modules.Cohomology
        (SheafOfModules.unit (ρₛ ⁻¹ᵁ U).toScheme.ringCatSheaf) 1)) ∧
    (∀ (Z : Set N'), Z ∈ irreducibleComponents N' →
      Subsingleton (Scheme.Modules.Cohomology
        (SheafOfModules.unit (N'.irreducibleComponentOpen Z).toScheme.ringCatSheaf) 1)))
    (hfiber :
    let Fₛ := ξ.obj.of.obj.pullback s
    let Gₛ := ζ.obj.of.obj.pullback s
    let C'ₛ : Scheme.{0} := Fₛ.curve.total
    let Cₛ : Scheme.{0} := Gₛ.curve.total
    let π' : C'ₛ ⟶ Spec (.of K) := Fₛ.curve.toBase
    let ρₛ : C'ₛ ⟶ Cₛ :=
      pullback.map ξ.obj.of.obj.curve.toBase s ζ.obj.of.obj.curve.toBase s ρ (𝟙 _) (𝟙 _)
        (by simpa using hbase.symm) (by simp)
    (∀ (p : Cₛ) (hp : IsClosed ({p} : Set Cₛ)),
      let T : Scheme.{0} :=
        AlgebraicGeometry.reducedClosedSubscheme
          (⟨ρₛ ⁻¹' {p}, hp.preimage ρₛ.continuous⟩ : TopologicalSpace.Closeds C'ₛ)
      Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit T.ringCatSheaf) 1)))
    (hord :
    let Fₛ := ξ.obj.of.obj.pullback s
    let Gₛ := ζ.obj.of.obj.pullback s
    let C'ₛ : Scheme.{0} := Fₛ.curve.total
    let Cₛ : Scheme.{0} := Gₛ.curve.total
    let ρₛ : C'ₛ ⟶ Cₛ :=
      pullback.map ξ.obj.of.obj.curve.toBase s ζ.obj.of.obj.curve.toBase s ρ (𝟙 _) (𝟙 _)
        (by simpa using hbase.symm) (by simp)
    IsIso (SheafOfModules.unitToPushforwardObjUnit ρₛ.toRingCatSheafHom)) :
    let Fₛ := ξ.obj.of.obj.pullback s
    let Gₛ := ζ.obj.of.obj.pullback s
    let C'ₛ : Scheme.{0} := Fₛ.curve.total
    let Cₛ : Scheme.{0} := Gₛ.curve.total
    let ρₛ : C'ₛ ⟶ Cₛ :=
      pullback.map ξ.obj.of.obj.curve.toBase s ζ.obj.of.obj.curve.toBase s ρ (𝟙 _) (𝟙 _)
        (by simpa using hbase.symm) (by simp)
    IsIso (derivedStructureSheafPushforwardUnit (schemeStackMap ρₛ)
      (schemeStack_isDeligneMumford C'ₛ)
      (schemeStack_isDeligneMumford Cₛ)).2 ∧
    IsIso (AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit ρₛ) := by
  let Fₛ := ξ.obj.of.obj.pullback s
  let Gₛ := ζ.obj.of.obj.pullback s
  let ρₛ : Fₛ.curve.total ⟶ Gₛ.curve.total :=
    pullback.map ξ.obj.of.obj.curve.toBase s ζ.obj.of.obj.curve.toBase s ρ (𝟙 _) (𝟙 _)
      (by simpa using hbase.symm) (by simp)
  have hcomp : ρₛ ≫ Gₛ.curve.toBase = Fₛ.curve.toBase := by
    change pullback.map ξ.obj.of.obj.curve.toBase s ζ.obj.of.obj.curve.toBase s ρ
        (𝟙 _) (𝟙 _) _ _ ≫ pullback.snd (ζ.obj.of.obj.curve.toBase) s =
      pullback.snd (ξ.obj.of.obj.curve.toBase) s
    simpa only [Category.comp_id] using
      (Stacks.CategoryTheory.Limits.pullback.map_snd
        ξ.obj.of.obj.curve.toBase s ζ.obj.of.obj.curve.toBase s ρ (𝟙 _) (𝟙 _)
        (by simpa using hbase.symm) (by simp))
  have hZ : IsIso (AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit ρₛ) :=
    AlgebraicGeometry.Scheme.Modules.isIso_derivedStructureSheafUnit_of_ordinary ρₛ hord
      (isZero_rightDerived_pushforward_unit_of_prestable ρₛ Gₛ.curve.toBase Fₛ.curve.toBase hcomp
        hchart.1)
  have hproper : IsProper (ρₛ ≫ Gₛ.curve.toBase) := by
    rw [hcomp]
    infer_instance
  have hρ : IsProper ρₛ := IsProper.of_comp ρₛ Gₛ.curve.toBase
  exact ⟨isIso_derivedStructureSheafPushforwardUnit_schemeStackMap ρₛ _ _ hZ, hZ⟩

end HodgeAtoms
