module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».derived_structure_sheaf_pushforward_unit
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.branch_difference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit.child3
public import Hironaka.AnalyticSpace.KSpace
public import Oka.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Oka.AlgebraicGeometry.Modules.AffineVanishing
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Normalization.Normal
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence

namespace HodgeAtoms

/-- For every geometric fiber `ρₛ : C'ₛ ⟶ Cₛ` of a section-forgetting stabilization contraction
for a genus-zero stable map to a smooth projective complex variety `Y` (the contraction hypothesis
`hcontract` holds in particular for the universal curve contraction constructed in
`actualStabilization` via `extraMarkFiberDescription` and for `qstab2Part1`):
1. The derived structure-sheaf pushforward unit `O_{C_s} ⟶ Rρ_{s*} O_{C'_s}` is a
   quasi-isomorphism, both on the small étale site (`derivedStructureSheafPushforwardUnit` on
   `schemeStackMap ρₛ`) and on the Zariski site (`Scheme.Modules.derivedStructureSheafUnit ρₛ`).
2. On every affine target chart `U` of `Cₛ` (in particular every small affine nodal chart), the
   normalization node evaluation-difference map on `ρₛ⁻¹(U)` is surjective and its kernel is
   identified via `ρₛ♯` with `Γ(U, O_{C_s})`.
3. `H¹` of the structure sheaf vanishes on every reduced closed fiber (the exceptional rational
   trees), on every normalized irreducible component of `C'ₛ`, and on `ρₛ⁻¹(U)` for every affine
   target chart `U`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit"]
theorem stabilization_fiber_unit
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
        IsIso (pullback.snd ρₛ U.ι)) :
    let Fₛ := ξ.obj.of.obj.pullback s
    let Gₛ := ζ.obj.of.obj.pullback s
    let C'ₛ : Scheme.{0} := Fₛ.curve.total
    let Cₛ : Scheme.{0} := Gₛ.curve.total
    let π' : C'ₛ ⟶ Spec (.of K) := Fₛ.curve.toBase
    let ρₛ : C'ₛ ⟶ Cₛ :=
      pullback.map ξ.obj.of.obj.curve.toBase s ζ.obj.of.obj.curve.toBase s ρ (𝟙 _) (𝟙 _)
        (by simpa using hbase.symm) (by simp)
    IsIso (derivedStructureSheafPushforwardUnit (schemeStackMap ρₛ)
      (schemeStack_isDeligneMumford C'ₛ)
      (schemeStack_isDeligneMumford Cₛ)).2 ∧
    IsIso (AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit ρₛ) ∧
    (∃ (_hRed : IsReduced C'ₛ),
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
      let Q' := «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K C'ₛ π'
      ∃ (_hFinQ : Finite Q')
        (e : ∀ q : Q', Fin 2 ≃
          «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g' q.1),
        letI : Fintype Q' := Fintype.ofFinite Q'
        letI : HasFiniteBiproducts C'ₛ.Modules := Abelian.hasFiniteBiproducts
        letI : HasBiproduct (fun q : Q' => C'ₛ.skyscraperResidueField q.1) :=
          HasBiproduct.of_hasProduct _
        let source : C'ₛ.Modules :=
          (Scheme.Modules.pushforward ν').obj (SheafOfModules.unit N'.ringCatSheaf)
        let u : SheafOfModules.unit C'ₛ.ringCatSheaf ⟶ source :=
          SheafOfModules.unitToPushforwardObjUnit ν'.toRingCatSheafHom
        let Qsh : C'ₛ.Modules := ⨁ fun q : Q' => C'ₛ.skyscraperResidueField q.1
        let δ : source ⟶ Qsh :=
          branchDifference ν' (fun q => q.1) (fun q j => (e q j).val) (fun q j => (e q j).property)
            (fun q j => by
              let b := e q j
              let hbranches := two_branches_and_residue_maps K C'ₛ π' q
              exact (Function.Bijective.of_comp_iff
                (((C'ₛ.residueFieldCongr b.property).inv ≫ ν'.residueFieldMap b.val).hom) hbranches.1).mp
                (hbranches.2.2 b).2.1)
        (∀ (U : Cₛ.Opens), IsAffineOpen U →
          let V : C'ₛ.Opens := ρₛ ⁻¹ᵁ U
          let pullU : Cₛ.presheaf.obj (op U) → source.val.obj (op V) :=
            fun f => (u.val.app (op V)) (ρₛ.app U f)
          Function.Injective pullU ∧
          Function.Surjective (δ.val.app (op V)) ∧
          (∀ g : source.val.obj (op V), (δ.val.app (op V)) g = 0 ↔ ∃ f, pullU f = g) ∧
          Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit V.toScheme.ringCatSheaf) 1)) ∧
        (∀ (Z : Set N'), Z ∈ irreducibleComponents N' →
          Subsingleton (Scheme.Modules.Cohomology
            (SheafOfModules.unit (N'.irreducibleComponentOpen Z).toScheme.ringCatSheaf) 1))) ∧
    (∀ (p : Cₛ) (hp : IsClosed ({p} : Set Cₛ)),
      let T : Scheme.{0} :=
        AlgebraicGeometry.reducedClosedSubscheme
          (⟨ρₛ ⁻¹' {p}, hp.preimage ρₛ.continuous⟩ : TopologicalSpace.Closeds C'ₛ)
      Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit T.ringCatSheaf) 1)) := by
  have hchart := stabilization_fiber_unit_chart Y β n hn hβn S ξ hβ ζ hβ' ρ hbase hmap hmarks
    K s hcontract
  have hfiber := stabilization_fiber_unit_fiber_h1 Y β n hn hβn S ξ hβ ζ hβ' ρ hbase hmap hmarks
    K s hcontract
  obtain ⟨hstack, hscheme⟩ := stabilization_fiber_unit_derived_iso Y β n hn hβn S ξ hβ ζ hβ' ρ
    hbase hmap hmarks K s hcontract hchart hfiber
  exact ⟨hstack, hscheme, hchart, hfiber⟩

end HodgeAtoms
