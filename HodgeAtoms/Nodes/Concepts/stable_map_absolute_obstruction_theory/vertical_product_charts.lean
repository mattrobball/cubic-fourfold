module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.PullbackCarrier
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.charts_cover_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_atlas_scheme_projection_is_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.scheme_base_iso

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance_reducible] schemeStack AlgSpace.ofScheme

set_option synthInstance.maxSize 512
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- Étale product charts over a Deligne-Mumford stack compatible with a given
étale product chart of its target. -/
theorem verticalProductCharts {S X Y B U : Scheme.{0}}
    (b : B ⟶ S) (p : Y ⟶ B) (g : X ⟶ S) (a : U ⟶ B) [Etale a] [Surjective a]
    (z : pullback g (a ≫ b) ≅ pullback p a)
    (hz : z.hom ≫ pullback.snd p a = pullback.snd _ _)
    {M : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (v : StackInGroupoids.Hom M (schemeStack B)) :
    ∃ (I : Type) (T : I → Scheme.{0}) (t : ∀ k, StackInGroupoids.Hom (schemeStack (T k)) M)
      (htC : ∀ k, IsRepresentableWith (HoldsViaSome @Etale) (t k)),
      (etaleTopology M.toSchPseudofunctor).CoversTop
        (fun k => ⟨AlgSpace.ofScheme.obj (T k), t k, htC k⟩) ∧
      (∀ k, @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack (T k)))) ∧
      (∀ k, dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal (schemeStack (T k))) ∧
      ∀ k, ∃ (Z : Scheme.{0}) (a : Z ⟶ B) (_ : Etale a)
        (l : StackInGroupoids.Hom (schemeStack (T k)) (schemeStack Z)),
        Nonempty (@Iso (St[schemeStack (T k)] ⟶ St[schemeStack B])
          Pseudofunctor.StrongTrans.homCategory ((t k).vcomp v)
          (l.vcomp (schemeStackMap a))) ∧
        ∃ z : pullback g (a ≫ b) ≅ pullback p a, z.hom ≫ pullback.snd p a = pullback.snd _ _ := by
  obtain ⟨V, t0, ht0e, ht0s⟩ := hM.exists_etale_atlas
  obtain ⟨f, ⟨φ⟩⟩ := exists_schemeStackMap_iso (t0.vcomp v)
  have hφeq : t0.vcomp v = schemeStackMap f := schemeStack_hom_eq_of_iso φ
  have he : ∀ k, Etale ((pullback f a).affineCover.f k ≫ pullback.fst f a) :=
    fun k => inferInstance
  have hmem : ∀ x : V, ∃ k, x ∈ Set.range
      ((pullback f a).affineCover.f k ≫ pullback.fst f a) := by
    intro x
    obtain ⟨u, hu⟩ := a.surjective (f x)
    obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback x u hu.symm
    obtain ⟨k, y, hy⟩ := (pullback f a).affineCover.exists_eq w
    refine ⟨k, y, ?_⟩
    rw [Scheme.Hom.comp_apply, hy, hw1]
  refine ⟨(pullback f a).affineCover.I₀, (pullback f a).affineCover.X,
    fun k => (ofPresheafHom (yoneda.map
      ((pullback f a).affineCover.f k ≫ pullback.fst f a))).vcomp t0,
    fun k => @isRepresentableWith_etale_ofPresheafHom_vcomp _ _ _ (he k) _ t0 ht0e,
    ?_, ?_, ?_, ?_⟩
  · exact coversTop_of_etale_over_atlas hM t0 ht0e ht0s _ _ he hmem
  · intro k
    exact schemeStackPointsCompactAux
  · intro k
    exact schemeStackHasQuasiCompactAndQuasiSeparatedDiagonal
  · intro k
    have hcomp : ((pullback f a).affineCover.f k ≫ pullback.fst f a) ≫ f =
        ((pullback f a).affineCover.f k ≫ pullback.snd f a) ≫ a := by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
    have aux : ∀ {W U' : Scheme.{0}} {e : W ⟶ V} {s : W ⟶ U'} {a' : U' ⟶ B},
        e ≫ f = s ≫ a' →
        ((schemeStackMap e).vcomp t0).vcomp v =
          (schemeStackMap s).vcomp (schemeStackMap a') := by
      intro W U' e s a' hcomp'
      rw [← vcomp_assoc_schemeStack, hφeq,
        ← schemeStackMap_comp_eq, hcomp', schemeStackMap_comp_eq]
    refine ⟨U, a, inferInstance,
      schemeStackMap ((pullback f a).affineCover.f k ≫ pullback.snd f a), ⟨eqToIso ?_⟩, z, hz⟩
    change ((ofPresheafHom (yoneda.map
        ((pullback f a).affineCover.f k ≫ pullback.fst f a))).vcomp t0).vcomp v =
      (schemeStackMap ((pullback f a).affineCover.f k ≫ pullback.snd f a)).vcomp
        (schemeStackMap a)
    exact aux hcomp

end HodgeAtoms.Stack
