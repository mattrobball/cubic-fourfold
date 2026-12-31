module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».derived_structure_sheaf_pushforward_unit
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.branch_difference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.genus_zero_node_edges_are_bridges
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.api
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.arithmetic_genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit.child1_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit.child1_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit.child1_chart
import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismSourceLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit.child1_mv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit.child1_h1source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit.child1_comp
import Oka.Topology.Sheaves.Cohomology.Dimension
import StacksFrontier.Homology.PseudoCoherentRelative.TildeExact
import StacksFrontier.AlgebraicGeometry.DerivedQCoh.EventualExtVanishing
import TauCeti.AlgebraicGeometry.Modules.Skyscraper
import TauCeti.Topology.Sheaves.Flasque.Products
import StacksFrontier.Topology.Dimension.Krull
import StacksFrontier.Topology.Dimension.KrullSupplement
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.GeometricFibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero.proper_connected_reduced_curve_h0_unit_isomorphism
import StacksFrontier.AlgebraicGeometry.AffinePushforward.Basic
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.normal_components.irreducible_component_open_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps.normalization_chart
import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.AffineOfNoProperComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_surjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Hironaka.AnalyticSpace.KSpace
public import Oka.Algebra.Category.ModuleCat.Sheaf.Colimits
import Oka.Algebra.Category.ModuleCat.Sheaf.Free
public import Oka.AlgebraicGeometry.Modules.AffineVanishing
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Normalization.Normal
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence

namespace HodgeAtoms

/-- Chart step of `stabilization_fiber_unit`: for a geometric fiber `ρₛ : C'ₛ ⟶ Cₛ` of a
section-forgetting stabilization contraction satisfying `hcontract`, use the normalization
`ν' : N' ⟶ C'ₛ` at the generic points of `C'ₛ`, the finite ordinary-node locus `Q'` of `C'ₛ`,
and the branch-difference map `δ`. On every affine target chart `U` of `Cₛ`, with
`V = ρₛ⁻¹(U)`, the pullback of functions `Γ(U, O_{C_s}) → Γ(V, ν'_* O_{N'})` is injective, `δ`
on `V` is surjective, its kernel is exactly the image of that pullback, and `H¹(V, O_V)`
vanishes. Also `H¹` vanishes on every normalized irreducible component of `C'ₛ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_fiber_unit.child1"]
theorem stabilization_fiber_unit_chart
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
    (∃ (_hRed : AlgebraicGeometry.IsReduced C'ₛ),
      let g' := Limits.Sigma.desc (fun Z : irreducibleComponents C'ₛ =>
        C'ₛ.fromSpecResidueField Z.property.1.genericPoint)
      letI : QuasiCompact g' := generic_residue_field_coproduct_quasi_compact K C'ₛ π'
      letI : QuasiSeparated g' := generic_residue_field_coproduct_quasi_separated K C'ₛ π'
      letI : IsLocallyNoetherian (Spec (.of K)) := inferInstance
      letI : IsLocallyNoetherian C'ₛ := LocallyOfFiniteType.isLocallyNoetherian π'
      letI : CompactSpace C'ₛ := QuasiCompact.compactSpace_of_compactSpace π'
      letI : AlgebraicGeometry.IsNoetherian C'ₛ := {}
      let N' := Scheme.Hom.normalization g'
      let ν' : N' ⟶ C'ₛ := Scheme.Hom.fromNormalization g'
      letI : IsFinite ν' := normalization_finite_at_generic_residue_field_coproduct K C'ₛ π'
      letI : IsLocallyNoetherian N' := LocallyOfFiniteType.isLocallyNoetherian ν'
      letI : CompactSpace N' := QuasiCompact.compactSpace_of_compactSpace ν'
      letI : AlgebraicGeometry.IsNoetherian N' := {}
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
            (SheafOfModules.unit (N'.irreducibleComponentOpen Z).toScheme.ringCatSheaf) 1))) := by
  classical
  intro F G C' C π' ρs
  have hpres : TauCeti.AlgebraicGeometry.PrestableFamily ξ.obj.of.obj.curve.toBase :=
    ξ.obj.of.obj.curve.prestableFamily
  have hN := Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.prestableFamily_geometricFiber_nodal
    ξ.obj.of.obj.curve.toBase K s
  have hRed : AlgebraicGeometry.IsReduced C' := hN.1
  haveI : AlgebraicGeometry.IsReduced C' := hRed
  refine Exists.intro hRed ?_
  have hDim : ∀ Z ∈ irreducibleComponents C',
      topologicalKrullDim {x : C' // x ∈ Z} = 1 := hN.2.1
  have hCompleted : ∀ (x : C'), IsClosed ({x} : Set C') →
      ∀ [hPrime : (π' x).asIdeal.IsPrime]
        [A : Algebra K (C'.presheaf.stalk x)],
      A = RingHom.toAlgebra ((π'.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of K) (π' x)).inv.hom.comp
          (algebraMap K (Localization.AtPrime (π' x).asIdeal)))) →
      (Nonempty (AlgEquiv K
          (AdicCompletion (IsLocalRing.maximalIdeal (C'.presheaf.stalk x))
            (C'.presheaf.stalk x)) (PowerSeries K)) ∨
        Nonempty (AlgEquiv K
          (AdicCompletion (IsLocalRing.maximalIdeal (C'.presheaf.stalk x))
            (C'.presheaf.stalk x))
          (MvPowerSeries (Fin 2) K ⧸ Ideal.span
            ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
              MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
              Set (MvPowerSeries (Fin 2) K))))) := by
    intro x hx _ A hA
    subst hA
    exact hN.2.2 x hx
  haveI : TauCeti.AlgebraicGeometry.PrestableFamily π' :=
    inferInstanceAs (TauCeti.AlgebraicGeometry.PrestableFamily
      (pullback.snd ξ.obj.of.obj.curve.toBase s))
  haveI : IsProper π' :=
    inferInstanceAs (IsProper (pullback.snd ξ.obj.of.obj.curve.toBase s))
  haveI : LocallyOfFiniteType π' := (isProper_iff π').1 inferInstance |>.2.2
  haveI : QuasiCompact π' := inferInstance
  haveI : QuasiCompact (Limits.Sigma.desc (fun Z : irreducibleComponents C' =>
      C'.fromSpecResidueField Z.property.1.genericPoint)) :=
    generic_residue_field_coproduct_quasi_compact K C' π'
  haveI : QuasiSeparated (Limits.Sigma.desc (fun Z : irreducibleComponents C' =>
      C'.fromSpecResidueField Z.property.1.genericPoint)) :=
    generic_residue_field_coproduct_quasi_separated K C' π'
  haveI : IsFinite (Scheme.Hom.fromNormalization (Limits.Sigma.desc
      (fun Z : irreducibleComponents C' =>
        C'.fromSpecResidueField Z.property.1.genericPoint))) :=
    normalization_finite_at_generic_residue_field_coproduct K C' π'
  haveI : AlgebraicGeometry.IsNoetherian (Scheme.Hom.normalization (Limits.Sigma.desc
      (fun Z : irreducibleComponents C' =>
        C'.fromSpecResidueField Z.property.1.genericPoint))) := {
    __ := LocallyOfFiniteType.isLocallyNoetherian
      (Scheme.Hom.fromNormalization (Limits.Sigma.desc
        (fun Z : irreducibleComponents C' =>
          C'.fromSpecResidueField Z.property.1.genericPoint)) ≫ π')
    __ := QuasiCompact.compactSpace_of_compactSpace
      (Scheme.Hom.fromNormalization (Limits.Sigma.desc
        (fun Z : irreducibleComponents C' =>
          C'.fromSpecResidueField Z.property.1.genericPoint)) ≫ π') }
  have hNζ := Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.prestableFamily_geometricFiber_nodal
    ζ.obj.of.obj.curve.toBase K s
  have hRedC : AlgebraicGeometry.IsReduced C := hNζ.1
  haveI : AlgebraicGeometry.IsReduced C := hRedC
  have hDimC : ∀ Z ∈ irreducibleComponents C,
      topologicalKrullDim {x : C // x ∈ Z} = 1 := hNζ.2.1
  haveI : TauCeti.AlgebraicGeometry.PrestableFamily (G.curve.toBase) :=
    inferInstanceAs (TauCeti.AlgebraicGeometry.PrestableFamily
      (pullback.snd ζ.obj.of.obj.curve.toBase s))
  haveI : IsProper (G.curve.toBase) :=
    inferInstanceAs (IsProper (pullback.snd ζ.obj.of.obj.curve.toBase s))
  have hH1C : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit C.ringCatSheaf) 1) :=
    HodgeAtoms.Stack.GenusZero.cohomology_fiber ζ.obj.of.property K s
  have hH1C' : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit C'.ringCatSheaf) 1) :=
    HodgeAtoms.Stack.GenusZero.cohomology_fiber ξ.obj.of.property K s
  obtain ⟨Z, hZclosed, hZfin, hiso⟩ := hcontract
  have hcomp : ρs ≫ G.curve.toBase = π' := by
    show pullback.map ξ.obj.of.obj.curve.toBase s ζ.obj.of.obj.curve.toBase s ρ (𝟙 _) (𝟙 _) _ _
        ≫ pullback.snd ζ.obj.of.obj.curve.toBase s =
      pullback.snd ξ.obj.of.obj.curve.toBase s
    simp [pullback.map]
  have hconstp : Function.Bijective π'.appTop := by
    letI : C'.Over (Spec (.of K)) := ⟨π'⟩
    haveI : ConnectedSpace C' := by
      have hgeo : GeometricallyConnected ξ.obj.of.obj.curve.toBase :=
        ξ.obj.of.obj.curve.prestableFamily.toGeometricallyConnected
      haveI : ConnectedSpace (Limits.pullback ξ.obj.of.obj.curve.toBase s : Scheme) :=
        (Stacks.AlgebraicGeometry.geometricallyConnected_iff_forall_isAlgClosed _).mp hgeo K s
      exact inferInstanceAs (ConnectedSpace
        (Limits.pullback ξ.obj.of.obj.curve.toBase s : Scheme))
    have hpure : TauCeti.IsPureDimensional 1 C' := TauCeti.isPureDimensional_iff.mpr hDim
    have hb := @proper_connected_reduced_curve_h0_unit_isomorphism K _ _ C' ⟨π'⟩
      (inferInstanceAs (IsProper π')) _ _ hpure
    have hb2 : Function.Bijective (Scheme.Modules.baseRingToGlobalSections K C') := by
      have hcomp : ⇑(Scheme.Modules.baseRingToGlobalSections K C') =
          (⇑(Scheme.Modules.cohomologyZeroBaseLinearEquiv K C'
            (SheafOfModules.unit C'.ringCatSheaf))) ∘
          (fun c => (Scheme.Modules.cohomologyZeroBaseLinearEquiv K C'
            (SheafOfModules.unit C'.ringCatSheaf)).symm
            ((Scheme.Modules.baseRingToGlobalSections K C') c)) := by
        funext c
        exact (LinearEquiv.apply_symm_apply _ _).symm
      rw [hcomp]
      exact (EquivLike.bijective _).comp hb
    have hfun : ⇑π'.appTop = (Scheme.Modules.baseRingToGlobalSections K C') ∘
        ⇑(Scheme.ΓSpecIso (.of K)).hom := by
      funext x
      rw [Function.comp_apply, Scheme.Modules.baseRingToGlobalSections_apply,
        ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Category.assoc,
        Iso.hom_inv_id,
        Category.id_comp]
      rfl
    rw [hfun]
    exact hb2.comp (ConcreteCategory.bijective_of_isIso _)
  haveI : IsLocallyNoetherian C :=
    LocallyOfFiniteType.isLocallyNoetherian (G.curve.toBase)
  haveI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (G.curve.toBase)
  haveI : AlgebraicGeometry.IsNoetherian C := {}
  haveI : LocallyOfFiniteType (G.curve.toBase) :=
    (isProper_iff (G.curve.toBase)).1 inferInstance |>.2.2
  haveI : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace (G.curve.toBase)
  have hfinclosed : ∀ p : C, (closure ({p} : Set C)).Finite →
      IsClosed ({p} : Set C) := by
    intro p hp
    have h1 : closure (closure ({p} : Set C) ∩ closedPoints C) =
        closure ({p} : Set C) :=
      JacobsonSpace.closure_inter_closedPoints isClosed_closure
    have hfin : (closure ({p} : Set C) ∩ closedPoints C).Finite :=
      hp.subset Set.inter_subset_left
    have hclosed : IsClosed (closure ({p} : Set C) ∩ closedPoints C) := by
      have heq : closure ({p} : Set C) ∩ closedPoints C =
          ⋃ q ∈ closure ({p} : Set C) ∩ closedPoints C, ({q} : Set C) := by
        ext x
        constructor
        · intro hx
          exact Set.mem_biUnion hx (Set.mem_singleton x)
        · intro hx
          obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.mp hx
          have hxq' : x = q := Set.mem_singleton_iff.mp hxq
          exact hxq' ▸ hq
      rw [heq]
      exact hfin.isClosed_biUnion (fun q hq => mem_closedPoints_iff.mp hq.2)
    rw [hclosed.closure_eq] at h1
    have hpmem : p ∈ closure ({p} : Set C) := subset_closure (Set.mem_singleton p)
    rw [← h1] at hpmem
    exact mem_closedPoints_iff.mp hpmem.2
  have hZpts : ∀ p ∈ Z, IsClosed ({p} : Set C) := by
    intro p hp
    refine hfinclosed p (hZfin.subset ?_)
    exact hZclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hp)
  have hdense : Dense (Zᶜ : Set C) := by
    intro x
    by_contra hx
    set U : C.Opens := ⟨(closure (Zᶜ : Set C))ᶜ, isClosed_closure.isOpen_compl⟩ with hUdef
    have hxU : x ∈ U := hx
    have hUZ : (U : Set C) ⊆ Z := by
      intro y hy
      by_contra hyZ
      exact hy (subset_closure hyZ)
    obtain ⟨W, hW, hxW⟩ : ∃ W ∈ irreducibleComponents C, x ∈ W := by
      have hcover : (⋃₀ irreducibleComponents C) = Set.univ :=
        sUnion_irreducibleComponents
      have hx' : x ∈ ⋃₀ irreducibleComponents C := hcover.symm ▸ Set.mem_univ x
      obtain ⟨W, hW, hxW⟩ := Set.mem_sUnion.mp hx'
      exact ⟨W, hW, hxW⟩
    have hη : (⟨W, hW⟩ : irreducibleComponents C).property.1.genericPoint ∈ U := by
      have hspec : (⟨W, hW⟩ : irreducibleComponents C).property.1.genericPoint ⤳ x := by
        rw [specializes_iff_mem_closure]
        have hclosure : closure ({(⟨W, hW⟩ : irreducibleComponents C).property.1.genericPoint} : Set C) = W :=
          (⟨W, hW⟩ : irreducibleComponents C).property.1.closure_genericPoint
            (isClosed_of_mem_irreducibleComponents W hW)
        rw [hclosure]
        exact hxW
      exact hspec.mem_open U.isOpen hxU
    have hηZ := hUZ hη
    have hclosureη : closure ({(⟨W, hW⟩ : irreducibleComponents C).property.1.genericPoint} : Set C) = W :=
      (⟨W, hW⟩ : irreducibleComponents C).property.1.closure_genericPoint
        (isClosed_of_mem_irreducibleComponents W hW)
    have hηfin : (closure ({(⟨W, hW⟩ : irreducibleComponents C).property.1.genericPoint} : Set C)).Finite :=
      hZfin.subset (hZclosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hηZ))
    have hηclosed := hfinclosed _ hηfin
    have hWsing : W = ({(⟨W, hW⟩ : irreducibleComponents C).property.1.genericPoint} : Set C) :=
      hclosureη.symm.trans hηclosed.closure_eq
    have hsub : Subsingleton {y : C // y ∈ W} := by
      refine ⟨fun a b => ?_⟩
      apply Subtype.ext
      have ha : a.1 ∈ ({(⟨W, hW⟩ : irreducibleComponents C).property.1.genericPoint} : Set C) := by
        rw [← hWsing]
        exact a.2
      have hb : b.1 ∈ ({(⟨W, hW⟩ : irreducibleComponents C).property.1.genericPoint} : Set C) := by
        rw [← hWsing]
        exact b.2
      rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]
    have hdim0 : topologicalKrullDim {y : C // y ∈ W} = 0 := by
      haveI : Nonempty {y : C // y ∈ W} := ⟨⟨x, hxW⟩⟩
      haveI : Subsingleton {y : C // y ∈ W} := hsub
      exact Stacks.AlgebraicGeometry.topologicalKrullDim_eq_zero_of_subsingleton
    have hdim1 := hDimC W hW
    rw [hdim0] at hdim1
    exact absurd hdim1 (by simp)
  haveI : IsIso (Stacks.AlgebraicGeometry.Scheme.Modules.unitToPushforwardUnit ρs) :=
    isIso_unitToPushforwardUnit_of_isIso_compl_finite K ρs hcomp hRedC hH1C hconstp
      Z hZclosed hZfin hZpts hdense ⟨Zᶜ, hZclosed.isOpen_compl⟩ rfl hiso
  intro g' N' ν' Q'
  haveI : Finite Q' := stabilizationFibre_finite_node_locus K C' π' hDim hCompleted
  let e : ∀ q : Q',
      Fin 2 ≃ «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g' q.1 :=
    fun q => Classical.choice (stabilizationFibre_branches K C' π' q)
  refine Exists.intro inferInstance (Exists.intro e ?_)
  intro source u Qsh δ
  haveI : Fintype Q' := Fintype.ofFinite Q'
  haveI : HasFiniteBiproducts C'.Modules := Abelian.hasFiniteBiproducts
  haveI : HasBiproduct (fun q : Q' => C'.skyscraperResidueField q.1) :=
    HasBiproduct.of_hasProduct _
  refine And.intro ?_ ?_
  · intro U hU V pullU
    haveI : Finite Q' := stabilizationFibre_finite_node_locus K C' π' hDim hCompleted
    obtain ⟨w, hSE⟩ := stabilizationChart_shortExact K C' π' hDim hCompleted e
    have hSE' : (ShortComplex.mk (C := SheafOfModules C'.ringCatSheaf) u δ w).ShortExact :=
      hSE
    haveI : Mono u := hSE'.mono_f
    have hρapp : Function.Bijective (ρs.app U) :=
      (ConcreteCategory.isIso_iff_bijective _).mp
        (Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit ρs inferInstance U)
    have hPLim : CategoryTheory.Limits.PreservesFiniteLimits
        (Scheme.Modules.restrictFunctor V.ι) :=
      Stacks.AffineTilde.preservesFiniteLimits_restrictFunctor V.ι
    have hPCo : CategoryTheory.Limits.PreservesFiniteColimits
        (Scheme.Modules.restrictFunctor V.ι) :=
      Stacks.DerivedQCoh.preservesFiniteColimits_restrictFunctor V.ι
    haveI : CategoryTheory.Limits.PreservesFiniteLimits
        (Scheme.Modules.restrictFunctor V.ι) := hPLim
    haveI : CategoryTheory.Limits.PreservesFiniteColimits
        (Scheme.Modules.restrictFunctor V.ι) := hPCo
    have hPZ : (Scheme.Modules.restrictFunctor V.ι).PreservesZeroMorphisms :=
      CategoryTheory.Functor.preservesZeroMorphisms_of_iso
        (F₁ := Scheme.Modules.pullback V.ι) (F₂ := Scheme.Modules.restrictFunctor V.ι)
        (Scheme.Modules.restrictFunctorIsoPullback V.ι).symm
    haveI : (Scheme.Modules.restrictFunctor V.ι).PreservesZeroMorphisms := hPZ
    let SV : ShortComplex V.toScheme.Modules :=
      ShortComplex.mk ((Scheme.Modules.restrictFunctor V.ι).map u)
        ((Scheme.Modules.restrictFunctor V.ι).map δ) (by
          show (Scheme.Modules.restrictFunctor V.ι).map (u ≫ δ) = 0
          have hw0 : (Scheme.Modules.restrictFunctor V.ι).map (u ≫ δ) =
              (Scheme.Modules.restrictFunctor V.ι).map 0 :=
            congrArg (Scheme.Modules.restrictFunctor V.ι).map w
          rw [hw0]
          exact hPZ.map_zero _ _)
    have hSEV : SV.ShortExact :=
      @CategoryTheory.ShortComplex.ShortExact.map_of_exact _ _ _ _ _ _ _ hSE'
        (Scheme.Modules.restrictFunctor V.ι) hPZ hPLim hPCo
    have hUV : V.ι ''ᵁ ⊤ = V := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, -, hy⟩ := hx
        rw [← hy]
        exact y.2
      · intro hx
        exact ⟨⟨x, hx⟩, trivial, rfl⟩
    let e1 : Γ(SV.X₁, ⊤) ≃+ Γ(SheafOfModules.unit C'.ringCatSheaf, V) :=
      (Scheme.Modules.restrictAppIso V.ι (SheafOfModules.unit C'.ringCatSheaf)
        ⊤).addCommGroupIsoToAddEquiv.trans
        (AddEquiv.cast (congrArg (fun U => Γ(SheafOfModules.unit C'.ringCatSheaf, U)) hUV))
    let e2 : Γ(SV.X₂, ⊤) ≃+ Γ(source, V) :=
      (source.restrictAppIso V.ι ⊤).addCommGroupIsoToAddEquiv.trans
        (AddEquiv.cast (congrArg (fun U => Γ(source, U)) hUV))
    let e3 : Γ(SV.X₃, ⊤) ≃+ Γ(Qsh, V) :=
      (Qsh.restrictAppIso V.ι ⊤).addCommGroupIsoToAddEquiv.trans
        (AddEquiv.cast (congrArg (fun U => Γ(Qsh, U)) hUV))
    have hcast : ∀ (U₁ U₂ : C'.Opens) (h : U₁ = U₂) {F G : C'.Modules} (φ : F ⟶ G)
        (z : Γ(F, U₁)),
        AddEquiv.cast (congrArg (fun U => Γ(G, U)) h)
            ((Scheme.Modules.Hom.app φ U₁) z) =
          (Scheme.Modules.Hom.app φ U₂)
            (AddEquiv.cast (congrArg (fun U => Γ(F, U)) h) z) := by
      intro U₁ U₂ h F G φ z
      cases h
      rfl
    have hcomm1 : ∀ s : Γ(SV.X₁, ⊤),
        e2 ((Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctor V.ι).map u) ⊤) s) =
          (u.val.app (op V)) (e1 s) := by
      intro s
      have hh := hcast (V.ι ''ᵁ ⊤) V hUV u
        ((Scheme.Modules.restrictAppIso V.ι (SheafOfModules.unit C'.ringCatSheaf) ⊤).hom s)
      exact hh
    have hcomm2 : ∀ s : Γ(SV.X₂, ⊤),
        e3 ((Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctor V.ι).map δ) ⊤) s) =
          (δ.val.app (op V)) (e2 s) := by
      intro s
      have hh := hcast (V.ι ''ᵁ ⊤) V hUV δ
        ((source.restrictAppIso V.ι ⊤).hom s)
      exact hh
    have hδsurjV : Function.Surjective (δ.val.app (op V)) := by
      have hδsurjC : Function.Surjective (δ.val.app (op ⊤)) :=
        Scheme.Modules.sections_surjective hSE' hH1C'
      intro t
      have hflasque : Qsh.presheaf.IsFlasque := by
        constructor
        intro U V i
        rw [AddCommGrpCat.epi_iff_surjective]
        intro t
        have hcomp : ∀ q : Q', ∃ s : (C'.skyscraperResidueField q.1).presheaf.obj U,
            ((C'.skyscraperResidueField q.1).presheaf.map i) s =
              ((Limits.biproduct.π (fun q => C'.skyscraperResidueField q.1) q).val.app V) t := by
          intro q
          exact (AddCommGrpCat.epi_iff_surjective _).mp
            (TopCat.Presheaf.IsFlasque.epi
              (F := (C'.skyscraperResidueField q.1).presheaf) i) _
        choose s hs using hcomp
        have hdecomp : t = ∑ q : Q',
            ((Limits.biproduct.ι (fun q => C'.skyscraperResidueField q.1) q).val.app V)
              (((Limits.biproduct.π (fun q => C'.skyscraperResidueField q.1) q).val.app V) t) := by
          have hid : (∑ q : Q',
              biproduct.π (fun q => C'.skyscraperResidueField q.1) q ≫
                biproduct.ι (fun q => C'.skyscraperResidueField q.1) q) = 𝟙 Qsh :=
            biproduct.total (f := fun q : Q' => C'.skyscraperResidueField q.1)
          have happ := ConcreteCategory.congr_hom
            (congrArg (fun φ : Qsh ⟶ Qsh => φ.val.app V) hid) t
          have hsum : ((∑ q : Q',
                biproduct.π (fun q : Q' => C'.skyscraperResidueField q.1) q ≫
                  biproduct.ι (fun q : Q' => C'.skyscraperResidueField q.1) q).val.app V) t =
              ∑ q : Q',
                ((biproduct.ι (fun q : Q' => C'.skyscraperResidueField q.1) q).val.app V)
                  (((biproduct.π (fun q : Q' => C'.skyscraperResidueField q.1) q).val.app V) t) := by
            have h2 := SheafOfModules.val_app_sum Finset.univ
              (fun q : Q' => biproduct.π (fun q : Q' => C'.skyscraperResidueField q.1) q ≫
                biproduct.ι (fun q : Q' => C'.skyscraperResidueField q.1) q) V t
            refine h2.trans (Finset.sum_congr rfl fun q _ => ?_)
            rfl
          exact (by rfl : t = ((𝟙 Qsh : Qsh ⟶ Qsh).val.app V) t).trans
            (happ.symm.trans hsum)
        refine ⟨∑ q : Q',
          ((Limits.biproduct.ι (fun q => C'.skyscraperResidueField q.1) q).val.app U) (s q), ?_⟩
        rw [hdecomp,
          show (Qsh.presheaf.map i)
              (∑ q : Q', ((Limits.biproduct.ι (fun q => C'.skyscraperResidueField q.1) q).val.app U) (s q)) =
            ∑ q : Q', (Qsh.presheaf.map i)
              (((Limits.biproduct.ι (fun q => C'.skyscraperResidueField q.1) q).val.app U) (s q)) from
            map_sum _ _ _]
        apply Finset.sum_congr rfl
        intro q _
        have hnat := ConcreteCategory.congr_hom
          ((Limits.biproduct.ι (fun q => C'.skyscraperResidueField q.1) q).val.naturality i) (s q)
        simp only [ConcreteCategory.comp_apply] at hnat
        exact hnat.symm.trans (congrArg
          ((Limits.biproduct.ι (fun q : Q' => C'.skyscraperResidueField q.1) q).val.app V) (hs q))
      obtain ⟨t', ht'⟩ := (AddCommGrpCat.epi_iff_surjective _).mp
        (hflasque.epi (homOfLE le_top).op) t
      obtain ⟨s, hs⟩ := hδsurjC t'
      refine ⟨source.presheaf.map (homOfLE le_top).op s, ?_⟩
      have hnat : (δ.val.app (op V)) (source.presheaf.map (homOfLE le_top).op s) =
          (Qsh.presheaf.map (homOfLE le_top).op) ((δ.val.app (op ⊤)) s) :=
        ConcreteCategory.congr_hom (δ.val.naturality (homOfLE (le_top : V ≤ ⊤)).op) s
      rw [hs] at hnat
      exact hnat.trans ht'
    have h1source : Subsingleton (Scheme.Modules.Cohomology SV.X₂ 1) :=
      stabilizationChart_pushforward_h1_zero K C' π' hDim
        (coproduct_normalization_component_h1_zero K C' π' hH1C') V
    have hH1V : Subsingleton (Scheme.Modules.Cohomology
        (SheafOfModules.unit V.toScheme.ringCatSheaf) 1) := by
      haveI := h1source
      refine ⟨fun a b => ?_⟩
      have hinj : Function.Injective (Scheme.Modules.cohomologyMap SV.f 1) := by
        intro a b hab
        have hab0 : Scheme.Modules.cohomologyMap SV.f 1 (a - b) = 0 := by
          rw [map_sub, hab, sub_self]
        obtain ⟨t, ht⟩ :=
          (Scheme.Modules.exact_cohomologyδ_cohomologyMap hSEV 0 1 rfl (a - b)).mp hab0
        have hδsurj0 : Function.Surjective (Scheme.Modules.cohomologyMap SV.g 0) := by
          intro y
          obtain ⟨x, hx⟩ := hδsurjV (e3 ((Scheme.Modules.cohomologyZeroEquiv SV.X₃) y))
          refine ⟨(Scheme.Modules.cohomologyZeroEquiv SV.X₂).symm (e2.symm x), ?_⟩
          apply (Scheme.Modules.cohomologyZeroEquiv SV.X₃).injective
          rw [Scheme.Modules.cohomologyZeroEquiv_cohomologyMap]
          simp only [AddEquiv.apply_symm_apply]
          apply e3.injective
          show e3 ((Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctor V.ι).map δ) ⊤)
              (e2.symm x)) =
            e3 ((Scheme.Modules.cohomologyZeroEquiv SV.X₃) y)
          rw [hcomm2, AddEquiv.apply_symm_apply e2 x]
          exact hx
        obtain ⟨s, hs⟩ := hδsurj0 t
        have hδ0 : Scheme.Modules.cohomologyδ hSEV 0 1 rfl t = 0 := by
          rw [← hs]
          exact (Scheme.Modules.exact_cohomologyMap_cohomologyδ hSEV 0 1 rfl
            (Scheme.Modules.cohomologyMap SV.g 0 s)).mpr ⟨s, rfl⟩
        have hab00 : a - b = 0 := by rw [← ht]; exact hδ0
        exact sub_eq_zero.mp hab00
      exact hinj (Subsingleton.elim _ _)
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    · haveI : Mono ((Scheme.Modules.restrictFunctor V.ι).map u) := hSEV.mono_f
      have hinju : Function.Injective (u.val.app (op V)) := by
        intro a b hab
        have h := Scheme.Modules.sections_injective
          ((Scheme.Modules.restrictFunctor V.ι).map u)
        have h2 := h (a₁ := e1.symm a) (a₂ := e1.symm b) (by
          apply e2.injective
          rw [hcomm1, hcomm1, AddEquiv.apply_symm_apply e1 a, AddEquiv.apply_symm_apply e1 b]
          exact hab)
        exact e1.symm.injective h2
      exact hinju.comp hρapp.injective
    · exact hδsurjV
    · intro g
      constructor
      · intro hg
        obtain ⟨a', ha'⟩ := (Scheme.Modules.exact_sections hSEV (e2.symm g)).mp (by
          apply e3.injective
          show e3 ((Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctor V.ι).map δ) ⊤)
              (e2.symm g)) = e3 0
          rw [hcomm2, AddEquiv.apply_symm_apply e2 g, hg]
          show (0 : Γ(Qsh, V)) = e3 0
          exact (map_zero e3).symm)
        have ha'' : (Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctor V.ι).map u) ⊤) a' =
            e2.symm g := ha'
        obtain ⟨f, hf⟩ := hρapp.surjective (e1 a')
        refine ⟨f, ?_⟩
        show (u.val.app (op V)) (ρs.app U f) = g
        rw [hf, ← hcomm1 a', ha'', AddEquiv.apply_symm_apply e2 g]
      · rintro ⟨f, hf⟩
        rw [← hf]
        show (δ.val.app (op V)) ((u.val.app (op V)) (ρs.app U f)) = 0
        have hw0 : ((u ≫ δ).val.app (op V)) (ρs.app U f) = 0 := by
          have htmp := congrFun (congrArg
            (fun φ : SheafOfModules.unit C'.ringCatSheaf ⟶ Qsh => ⇑(φ.val.app (op V))) w)
            (ρs.app U f)
          rw [htmp]
          rfl
        simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app] at hw0
        exact hw0
    · exact hH1V
  · intro Z hZ
    exact coproduct_normalization_component_h1_zero K C' π'
      (HodgeAtoms.Stack.GenusZero.cohomology_fiber ξ.obj.of.property K s) Z hZ

end HodgeAtoms

