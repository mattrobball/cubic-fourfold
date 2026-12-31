module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.additive.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_etale
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift3

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DirectImageFullyFaithful
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.faithfulness.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Scheme-level maps at all test points determine a morphism of Cartesian bundles. -/
theorem stackFiniteLocallyFree_pullbackHom_ext {X : StackInGroupoids.{u}}
    {M N : StackFiniteLocallyFreeModule X} {f g : M.carrier ⟶ N.carrier}
    (h : ∀ x, stackFiniteLocallyFree_pullbackHom f x = stackFiniteLocallyFree_pullbackHom g x) :
    f = g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro x
  let y := x.unop
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  have hidM : ∀ t : M.carrier.val.obj (op y),
      ((M.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))).hom
        (((M.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))).hom t) = t := by
    intro t
    have key : (M.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) ≫
        (M.pullbackIso y).inv.app (op (Over.mk (𝟙 y))) = 𝟙 _ :=
      (PresheafOfModules.comp_app _ _ _).symm.trans
        ((congrArg (fun θ => θ.app (op (Over.mk (𝟙 y)))) (M.pullbackIso y).hom_inv_id).trans
          (PresheafOfModules.id_app _ _))
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) t
  have hf := stackFiniteLocallyFree_pullbackHom_arrowApp f (𝟙 y)
    (((M.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))).hom s)
  have hg := stackFiniteLocallyFree_pullbackHom_arrowApp g (𝟙 y)
    (((M.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))).hom s)
  rw [h y, hidM] at hf
  rw [hidM] at hg
  have h2 := hf.symm.trans hg
  have hidN : ∀ t : N.carrier.val.obj (op y),
      ((N.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))).hom
        (((N.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))).hom t) = t := by
    intro t
    have key : (N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) ≫
        (N.pullbackIso y).inv.app (op (Over.mk (𝟙 y))) = 𝟙 _ :=
      (PresheafOfModules.comp_app _ _ _).symm.trans
        ((congrArg (fun θ => θ.app (op (Over.mk (𝟙 y)))) (N.pullbackIso y).hom_inv_id).trans
          (PresheafOfModules.id_app _ _))
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom key) t
  have h3 := congrArg (((N.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))).hom) h2
  rw [hidN, hidN] at h3
  exact h3

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (M N : StackFiniteLocallyFreeModule Y.X) {rM rN : ℕ}
    (hM : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (M.pullback x).rank t = rM)
    (hN : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = rN)

include hY hM hN in
/-- The lift of an étale map is the unique carrier map inducing it. -/
theorem stackFiniteLocallyFree_toEtaleMap_bijective :
    Function.Bijective (stackFiniteLocallyFree_toEtaleMap (M₀ := M) (M₁ := N)) :=
  ⟨stackFiniteLocallyFree_toEtaleMap_injective hY M N,
    fun φ => ⟨etaleMap_carrierMap Y hY M N hM hN φ,
      etaleMap_carrierMap_toEtaleMap Y hY M N hM hN φ⟩⟩

include hY hM hN in
/-- A small étale isomorphism lifts uniquely, also after transport along the
structure sheaf comparison. -/
theorem stackFiniteLocallyFree_uniqueCarrierIso
    (e : (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
      (stackFiniteLocallyFree_toEtale M) ≅
      (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
      (stackFiniteLocallyFree_toEtale N)) :
    ∃! i : M.carrier ≅ N.carrier,
      (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
        (stackFiniteLocallyFree_toEtaleMap i.hom) = e.hom := by
  let R := SheafOfModules.restrictScalars.{u+1} (structureSheafComparison Y.X).hom
  let a := R.preimageIso e
  obtain ⟨f, hf⟩ := (stackFiniteLocallyFree_toEtaleMap_bijective Y hY M N hM hN).2 a.hom
  obtain ⟨g, hg⟩ := (stackFiniteLocallyFree_toEtaleMap_bijective Y hY N M hN hM).2 a.inv
  have hfg : f ≫ g = 𝟙 M.carrier := by
    apply stackFiniteLocallyFree_toEtaleMap_injective hY M M
    rw [stackFiniteLocallyFree_toEtaleMap_comp, hf, hg, a.hom_inv_id,
      stackFiniteLocallyFree_toEtaleMap_id]
  have hgf : g ≫ f = 𝟙 N.carrier := by
    apply stackFiniteLocallyFree_toEtaleMap_injective hY N N
    rw [stackFiniteLocallyFree_toEtaleMap_comp, hg, hf, a.inv_hom_id,
      stackFiniteLocallyFree_toEtaleMap_id]
  have H : R.map (stackFiniteLocallyFree_toEtaleMap f) = e.hom := by
    rw [hf]
    exact R.map_preimage e.hom
  refine ⟨⟨f, g, hfg, hgf⟩, H, fun j hj => Iso.ext ?_⟩
  exact stackFiniteLocallyFree_toEtaleMap_injective hY M N
    (R.map_injective (hj.trans H.symm))

include hY hM in
/-- Lift an isomorphism between two étale pullbacks of the same ranked bundle
to the unique Cartesian isomorphism compatible with both pullback comparisons. -/
theorem stackFiniteLocallyFree_uniquePullbackIso
    (Z : StackOver S) (hZ : IsDeligneMumford Z.X)
    (f g : StackInGroupoids.Hom Z.X Y.X)
    (e : (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism f hY hZ)).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
        (stackFiniteLocallyFree_toEtale M)) ≅
      (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hY hZ)).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
        (stackFiniteLocallyFree_toEtale M))) :
    ∃! i : (stackFiniteLocallyFree_pullback f M).carrier ≅
        (stackFiniteLocallyFree_pullback g M).carrier,
      stackFiniteLocallyFree_etalePullbackComparison f hY hZ M ≫
        (SheafOfModules.restrictScalars (structureSheafComparison Z.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap i.hom) =
      e.hom ≫ stackFiniteLocallyFree_etalePullbackComparison g hY hZ M := by
  letI := stackFiniteLocallyFree_etalePullbackComparison_iso f hY hZ M
  letI := stackFiniteLocallyFree_etalePullbackComparison_iso g hY hZ M
  let a := asIso (stackFiniteLocallyFree_etalePullbackComparison f hY hZ M)
  let b := asIso (stackFiniteLocallyFree_etalePullbackComparison g hY hZ M)
  obtain ⟨i, hi, hu⟩ := stackFiniteLocallyFree_uniqueCarrierIso Z hZ
    (stackFiniteLocallyFree_pullback f M) (stackFiniteLocallyFree_pullback g M)
    (stackFiniteLocallyFree_pullback_rank f M rM hM)
    (stackFiniteLocallyFree_pullback_rank g M rM hM) (a.symm ≪≫ e ≪≫ b)
  refine ⟨i, ?_, fun j hj => hu j ?_⟩
  · show stackFiniteLocallyFree_etalePullbackComparison f hY hZ M ≫
        (SheafOfModules.restrictScalars (structureSheafComparison Z.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap i.hom) =
      e.hom ≫ stackFiniteLocallyFree_etalePullbackComparison g hY hZ M
    rw [hi]
    exact a.hom_inv_id_assoc (e.hom ≫ b.hom)
  · exact (a.eq_inv_comp).mpr hj

end HodgeAtoms.Stack
