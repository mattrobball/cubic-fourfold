module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.IsDmConormalBaseChange.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.dmConormalBaseChangeRingMap.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.kernel_point_forms
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.flat_kernel_criterion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.flat_relations
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.kernel_generation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj

public noncomputable section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- An invertible modification between two morphisms of stacks. -/
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The conormal base-change map of a 2-Cartesian square over a flat morphism, for a closed
immersion, is an isomorphism. -/
@[blueprint "dm_conormal_base_change_iso"]
theorem isIso_of_isDmConormalBaseChange {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c₀ : Cell(F', X; g.vcomp i, i'.vcomp f))
    (hi : IsClosedImmersion i) (hf : IsFlatMorphismDMStacks f)
    (hc : IsTwoCartesianWithCell i f g i' c₀)
    (θ : (dmModulePullback g hF hF').obj (dmConormalModule i hX hF) ⟶
      dmConormalModule i' hX' hF')
    (hθ : IsDmConormalBaseChange hF hX hF' hX' i f g i' c₀ θ) : IsIso θ := by
  have hi' : IsClosedImmersion i' := isClosedImmersion_of_isTwoCartesianWithCell i f g i' c₀ hi hc
  let ri := inducedEtaleRingedToposMorphism i hX hF
  let rg := inducedEtaleRingedToposMorphism g hF hF'
  let rf := inducedEtaleRingedToposMorphism f hX hX'
  let ri' := inducedEtaleRingedToposMorphism i' hX' hF'
  let b := dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c₀
  have hcomm : (Sheaf.ringedInverseImage rg.geometric).map ri.structureMap ≫
      rg.structureMap = b ≫ ri'.structureMap :=
    dmConormalBaseChangeRingMap_square hF hX hF' hX' i f g i' c₀
  have := etaleSite_hasBinaryProducts F hF
  obtain ⟨j, hj, hjker⟩ := dmConormalKernelInclusion_spec i hX hF
  obtain ⟨j', hj', hjker'⟩ := dmConormalKernelInclusion_spec i' hX' hF'
  obtain ⟨E, hE⟩ := dmConormalClass_homEquiv i hX hF (dmConormalModule i hX hF)
  obtain ⟨E', hE'⟩ := dmConormalClass_homEquiv i' hX' hF' (dmConormalModule i' hX' hF')
  have hcls : ∀ V x, (E (𝟙 _)).val.app (op V) x = dmConormalClass i hX hF V x :=
    fun V x => hE (𝟙 _) V x
  have hcls' : ∀ V x, (E' (𝟙 _)).val.app (op V) x = dmConormalClass i' hX' hF' V x :=
    fun V x => hE' (𝟙 _) V x
  have gen : ∀ (U : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor)
      (d : (dmConormalAmbientRing i' hX' hF').obj.obj (op U)),
      ri'.structureMap.hom.app (op U) d = 0 →
      ∃ R ∈ etaleTopology F'.toSchPseudofunctor U, ∀ ⦃W⦄ (h : W ⟶ U), R h →
        ∃ (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
          (p : (rg.geometric.L.obj ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
            (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W)) (n : ℕ)
          (r : Fin n → (dmConormalAmbientRing i hX hF).obj.obj (op V))
          (c : Fin n → (dmConormalAmbientRing i' hX' hF').obj.obj (op W)),
          (∀ k, ri.structureMap.hom.app (op V) (r k) = 0) ∧
          (dmConormalAmbientRing i' hX' hF').obj.map h.op d =
            ∑ k, c k * cotangentPulledBackRingSections rg.geometric b p (r k) :=
    fun U d hd => exists_dmConormal_kernel_generators hF hX hF' hX' i f g i' c₀ hi hi' hc U d hd
  have flat : ∀ (W : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor)
      (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
      (p : (rg.geometric.L.obj ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
        (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W)) (n : ℕ)
      (r : Fin n → (dmConormalAmbientRing i hX hF).obj.obj (op V))
      (c : Fin n → (dmConormalAmbientRing i' hX' hF').obj.obj (op W)),
      ∑ k, c k * cotangentPulledBackRingSections rg.geometric b p (r k) = 0 →
      ∃ R ∈ etaleTopology F'.toSchPseudofunctor W, ∀ ⦃W'⦄ (h : W' ⟶ W), R h →
        ∃ (V' : AlgebraicSpaceEtaleObject F.toSchPseudofunctor) (v : V' ⟶ V)
          (p' : (rg.geometric.L.obj ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
            (Type (u + 1))).obj (yoneda.obj V'))).obj.obj (op W')) (m : ℕ)
          (α : Fin n → Fin m → (dmConormalAmbientRing i hX hF).obj.obj (op V'))
          (β : Fin m → (dmConormalAmbientRing i' hX' hF').obj.obj (op W')),
          (rg.geometric.L.map ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
              (Type (u + 1))).map (yoneda.map v))).hom.app (op W') p' =
            (rg.geometric.L.obj ((presheafToSheaf (etaleTopology F.toSchPseudofunctor)
              (Type (u + 1))).obj (yoneda.obj V))).obj.map h.op p ∧
          (∀ k, (dmConormalAmbientRing i' hX' hF').obj.map h.op (c k) =
            ∑ l, β l * cotangentPulledBackRingSections rg.geometric b p' (α k l)) ∧
          ∀ l, ∑ k, α k l * (dmConormalAmbientRing i hX hF).obj.map v.op (r k) = 0 :=
    fun W V p n r c h => exists_dmConormal_trivial_relation hF hX hF' hX' i f g i' c₀ hf
      W V p n r c h
  refine isIso_of_flat_of_kernel_generated rg ri.structureMap ri'.structureMap b hcomm
    (isLocallySurjective_structureMap_of_isClosedImmersion hX' hF' hi') j j'
    (fun V x => (hjker V).2.1 x) (fun V r hr => (hjker V).2.2 r hr)
    (fun U x => (hjker' U).2.1 x) (fun U => (hjker' U).1) (fun U r hr => (hjker' U).2.2 r hr)
    (E (𝟙 _)) (E' (𝟙 _)) ?_ ?_ ?_ ?_ (dmModulePullback g hF hF') (dmModulePullbackAdj g hF hF')
    θ ?_ gen flat
  · intro V y
    obtain ⟨R, hR, h⟩ := (dmConormalClass_quotient hX hF hi V).1 y
    refine ⟨R, hR, fun V' k hk => ?_⟩
    obtain ⟨x, hx⟩ := h k hk
    exact ⟨x, (hcls V' x).trans hx⟩
  · intro V x hx
    refine (hcls V x).trans (((dmConormalClass_quotient hX hF hi V).2 x).2
      ⟨⊤, GrothendieckTopology.top_mem _ _, fun V' k _ => ?_⟩)
    rw [← hj]
    exact map_mem_ker_sq ri.structureMap k _ hx
  · intro U y
    obtain ⟨R, hR, h⟩ := (dmConormalClass_quotient hX' hF' hi' U).1 y
    refine ⟨R, hR, fun U' k hk => ?_⟩
    obtain ⟨x, hx⟩ := h k hk
    exact ⟨x, (hcls' U' x).trans hx⟩
  · intro U x hx
    obtain ⟨R, hR, h⟩ := ((dmConormalClass_quotient hX' hF' hi' U).2 x).1
      ((hcls' U x).symm.trans hx)
    refine ⟨R, hR, fun U' k hk => ?_⟩
    rw [hj']
    exact h k hk
  · intro V U p x x' hx
    have h := hθ.app_dmConormalClass V U p x x' (((hj' U x').symm.trans hx).trans
      (congrArg (cotangentPulledBackRingSections rg.geometric b p) (hj V x)))
    rw [hcls, hcls']
    exact (dmEvaluateDirectImage_eq g hF hF' _ p _).symm.trans h

end HodgeAtoms
