module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.DimensionClassCodimension
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.CodimensionGysinFunctoriality
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme_hom
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward

public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.principalCartierChowIntersection_existsUnique

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.quasi_compact_of_stack_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.separated_of_stack_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.extract_tangent_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.open_part_product
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.parameter_flat
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Equidimensional
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.BaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Composition
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.AffineLine
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.FlatCodimensionZero
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.ExcessIntersectionCycles
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.SpreadOutFunctionFieldPolynomial
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FiniteTypeLocalAtSource

public section

open CategoryTheory AlgebraicGeometry
open Stacks.WeilCohomology
open HodgeAtoms.Chow.StacksHomotopyBridge
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "G₀" => fieldGysinSystem ℂ

open Stack TauCeti.AlgebraicGeometry

/-- A scheme chart for the entire deformation, with its projection and dimension bound. -/
theorem bigJFixed_deformation_chart (Y : Over S) [IsLocallyNoetherian Y.left]
    (n : ℕ) [SmoothOfRelativeDimension n Y.hom] [Smooth Y.hom]
    (hY : IsSeparatedDMFiniteType (schemeOverStack Y))
    {W : StackOver S} {w : StackOver.Hom W (schemeOverStack Y)}
    (D : StackDeformationSpace w) (hD : IsSeparatedDMFiniteType D.total)
    (ht : IsFlatMorphismDMStacks D.parameter)
    (ho : IsFlatMorphismDMStacks D.openProjection.left)
    (hr : IsPureRelativeDimensionDMStacks D.openProjection.left 1) :
    ∃ (T : Over S) (_ : IsLocallyNoetherian T.left) (_ : IsSeparated T.hom)
      (_ : QuasiCompact T.hom) (_ : LocallyOfFiniteType T.hom)
      (hT : IsSeparatedDMFiniteType (schemeOverStack T))
      (p : StackOver.Hom (schemeOverStack T) D.total)
      (_ : p.left.IsFiberwiseEquiv)
      (_ : IsProperMorphismDMStacks hT hD p)
      (u : T ⟶ Y) (_ : LocallyOfFiniteType u.left),
      p.left.vcomp D.projection.left = schemeStackMap u.left ∧
      Stacks.Chow.schemeDeltaDimension C₀ T.hom ≤ (((n : ℤ) + 1 : ℤ) : EInt) := by
  let t : StackOver.Hom (schemeOverStack Y) (schemeOverStack Y) := 𝟙 (schemeOverStack Y).toOver
  have hid : t.left.IsFiberwiseEquiv := StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeOverStack Y).X
  have het := (cartier_repEtaleSurj_of_fiberwiseEquiv (G := (schemeOverStack Y).X)
    («S» := Y.left) t.left
    (fun L => (StackInGroupoids.Hom.isFiberwiseEquiv_iff t.left).mp hid L.unop)).1
  obtain ⟨U, i, j, hi, hsq⟩ := exists_scheme_closed_chart (X := W.X)
    (Y := (schemeOverStack Y).X) (T := Y.left) w.left D.centreClosed t.left
  obtain ⟨a, ha, _⟩ := D.chart Y t het U i j hsq
  have he := isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom ha hid
  let d := Scheme.IdealSheafData.deformationSpace i.ker
  let f := d.hom ≫ (𝔸(PUnit; Y.left) ↘ Y.left)
  let T : Over S := Over.mk (f ≫ Y.hom)
  have hu : a.vcomp D.projection.left = schemeStackMap f := by
    obtain ⟨cell, -⟩ := ha.exists_lift_isEquivalence
    exact hom_schemeStack_eq_of_iso (X := schemeStack d.left) («S» := Y.left)
      (cell ≪≫ Pseudofunctor.StrongTrans.rightUnitor (schemeStackMap f))
  let p : StackOver.Hom (schemeOverStack T) D.total := Over.homMk a (by
    rw [← Over.w D.projection]
    refine (vcomp_assoc_schemeStack (X := schemeStack d.left) (Y := D.total.X)
      (Z := schemeStack Y.left) (A := S) a D.projection.left (schemeStackMap Y.hom)).trans ?_
    exact (congrArg (fun g : StackInGroupoids.Hom (schemeStack d.left) (schemeStack Y.left) =>
      g.vcomp (schemeStackMap Y.hom)) hu).trans (schemeStackMap_comp_eq f Y.hom).symm)
  obtain ⟨q, hq, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv p he
  have hT := isSeparatedDMFiniteType_of_isFiberwiseEquiv q hq hD
  have hft : LocallyOfFiniteType T.hom := by
    obtain ⟨hAlg, A, -, hA⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff _).mp hT.2.2
    have hl := (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff
      (schemeOverStack T)).mpr ⟨hAlg, A, hA⟩
    have hl' := chartStr_locallyOfFiniteType (schemeOverStack T) hl (schemeStackMap (𝟙 T.left))
      (schemeStackMap_isRepresentableWith_smooth _)
    change LocallyOfFiniteType ((𝟙 T.left ≫ 𝟙 T.left) ≫ T.hom) at hl'
    simpa only [Category.id_comp] using hl'
  have hf : LocallyOfFiniteType f := Stacks.AlgebraicGeometry.LocallyOfFiniteType.of_comp
    (g := Y.hom) hft
  refine ⟨T, LocallyOfFiniteType.isLocallyNoetherian T.hom,
    schemeStack_isSeparated_of_isSeparatedStack T hT.2.1,
    schemeStack_quasiCompact_of_isFiniteTypeStack T hT.2.2, hft, hT, p, he,
    (equiv_isProper_flat_pureDimensionZero hT hD p he).1, Over.homMk f rfl, hf, hu, ?_⟩
  let L := 𝔸(PUnit; S)
  let G := L.basicOpen (AffineSpace.coord S PUnit.unit)
  let π := d.hom ≫ AffineSpace.map PUnit Y.hom
  let V := π ⁻¹ᵁ G
  have hgen : genericPoints d.left ⊆ Set.range V.ι.base := by
    have : AlgebraicGeometry.IsIntegral L := by
      let e := AffineSpace.SpecIso PUnit (.of ℂ)
      have h1 : AlgebraicGeometry.IsIntegral (Spec (.of (MvPolynomial PUnit ℂ))) := inferInstance
      have : Nonempty L := h1.nonempty.map e.inv
      exact isIntegral_of_isOpenImmersion e.hom
    have hG : genericPoint L ∈ G := by
      apply (Stacks.Chow.genericPoint_mem_iff_nonempty L G).mpr
      let s := AffineSpace.homOfVector (𝟙 S) (fun _ : PUnit => 1)
      have htop : s ⁻¹ᵁ G = ⊤ := by
        unfold G
        rw [Scheme.preimage_basicOpen]
        change (S).basicOpen (s.appTop (AffineSpace.coord S PUnit.unit)) = ⊤
        unfold s
        rw [AffineSpace.homOfVector_appTop_coord, Scheme.basicOpen_one]
      obtain ⟨x⟩ := (inferInstance : Nonempty (S))
      exact ⟨s x, show x ∈ s ⁻¹ᵁ G by rw [htop]; trivial⟩
    have : Flat π := flat_deformationSpace_affineSpaceMap Y.hom i.ker
    intro x hx
    have hπ := Stacks.AlgebraicGeometry.mem_genericPoints_of_flat π hx
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hπ
    change x ∈ Set.range V.ι
    rw [Scheme.Opens.range_ι]
    change π x ∈ G
    rwa [hπ]
  have hpb := isPullback_deformationSpace_openPart Y.hom i.ker
  have hrel := Stacks.AlgebraicGeometry.RelativeDimension.of_isPullback hpb
    (Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension n Y.hom)
  have hline := Stacks.AlgebraicGeometry.RelativeDimension.comp_isOpenImmersion G.ι
    (L ↘ S) (Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension 1 (L ↘ S))
  have : LocallyOfFiniteType (π ∣_ G) := MorphismProperty.of_isPullback hpb inferInstance
  have : Flat (π ∣_ G) := MorphismProperty.of_isPullback hpb inferInstance
  have hdim := schemeDeltaDimension_le_of_relativeDimension _
    (Stacks.AlgebraicGeometry.RelativeDimension.comp_of_flat (π ∣_ G) (G.ι ≫ (L ↘ S)) hrel hline)
  rw [Nat.cast_add, Nat.cast_one] at hdim
  refine Stacks.Chow.schemeDeltaDimension_le_of_genericPoints_subset_range C₀ T.hom
    _ V.ι ?_ hgen hdim
  exact (Category.assoc V.ι f Y.hom).symm.trans hpb.w

end HodgeAtoms
