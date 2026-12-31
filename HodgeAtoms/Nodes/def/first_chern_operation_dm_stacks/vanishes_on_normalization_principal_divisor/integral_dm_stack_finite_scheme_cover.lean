module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.affine_etale_atlas_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.alg_space_finite_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.coarse_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.coarse_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_cover_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.map_map_op
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.finite_over_coarse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.isom_finite_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.quasi_finite_local_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.stacks_keel_mori_hodge_bridge
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The structure map of a scheme over a sheaf after precomposing with a morphism of schemes. -/
private theorem preimage_precomp {N S B : Scheme.{u}} {F : SchemePresheaf.{u}} (g : N ⟶ S)
    (s : yoneda.obj S ⟶ F) (r : F ⟶ yoneda.obj B) :
    yoneda.preimage ((yoneda.map g ≫ s) ≫ r) = g ≫ yoneda.preimage (s ≫ r) := by
  apply yoneda.map_injective
  rw [yoneda.map_preimage, yoneda.map_comp, yoneda.map_preimage, Category.assoc]

/-- A separated finite-type Deligne–Mumford stack over a Noetherian scheme has a finite
surjective scheme cover. -/
@[blueprint "integral_dm_stack_finite_scheme_cover"]
theorem integralDMStack_exists_finiteSchemeCover
    {B : Scheme.{u}} [IsNoetherian B]
    (S₀ : StackOver B)
    (hDM : IsDeligneMumford S₀.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack S₀)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack S₀) :
    ∃ (Z : Over B)
      (p : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) S₀),
      IsFiniteSurjectiveSchemeCoverDMStack S₀ Z p := by
  obtain ⟨M, π, hMsep, hMft, hπ⟩ :=
    StacksKeelMoriHodgeBridge.coarseModuliSpace_exists_of_compact_locallyNoetherian S₀ hDM hSep hFT
  obtain ⟨S, s, hsfin, hssurj, hSsep, hSlft, hSqc⟩ :=
    algSpace_exists_finiteSurjective_scheme M hMsep hMft
  obtain ⟨V, f, z, _, _, _, _, _, hz⟩ :=
    exists_quasiFinite_chart_over_coarse S₀ hDM hSep hFT M π hMsep hπ S (yonedaEquiv s)
  have hScomp : CompactSpace S :=
    QuasiCompact.compactSpace_of_compactSpace (yoneda.preimage (s ≫ M.hom.hom))
  have hSqs : QuasiSeparatedSpace S :=
    quasiSeparatedSpace_of_quasiSeparated (yoneda.preimage (s ≫ M.hom.hom))
  obtain ⟨S', g, J, hJ, hJ', W, hgfin, hgsurj, hcov, hWc, hW⟩ := quasiFinite_finiteLocalLift f
  have : CompactSpace S' := QuasiCompact.compactSpace_of_compactSpace g
  have : QuasiSeparatedSpace S' := quasiSeparatedSpace_of_quasiSeparated g
  obtain ⟨N, g', y, hg'fin, hg'surj, hy⟩ := exists_finiteCover_object S₀.X M.left.obj
    M.left.property.isSheaf (fun W x => pt M.left.obj ((π.left.app ⟨op W⟩).toFunctor.obj x))
    (fun W x y ⟨e⟩ => hom_eq M.left.obj ((π.left.app ⟨op W⟩).toFunctor.map e.hom))
    (fun g x => coarsePt_map π.left g x)
    (fun W x y hxy => isom_finite_surjective_of_coarse S₀ hDM hSep M π hπ.2 W x y hxy)
    (M.left.obj.map g.op (yonedaEquiv s)) W hcov hWc (fun i => by
      obtain ⟨T, h, t, hhfin, hhsurj, ht⟩ := hW i
      refine ⟨T, h, (S₀.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj z, hhfin, hhsurj, ?_⟩
      refine (coarsePt_map π.left t z).trans ?_
      rw [hz, map_map_op, map_map_op, ht, Category.assoc])
  have hpre := preimage_precomp (g' ≫ g) s M.hom.hom
  have hsur : Surjective (g' ≫ g) := inferInstance
  refine finiteSurjectiveCover_of_finite_over_coarse S₀ hDM hSep hFT M π hπ.2 N
    (yoneda.map (g' ≫ g) ≫ s)
    (presheaf_precomp @IsFinite (fun _ _ _ _ => inferInstance) (g' ≫ g) inferInstance s hsfin)
    (presheaf_precomp @Surjective (fun _ _ _ _ => inferInstance) (g' ≫ g) hsur s hssurj)
    ((congrArg (fun q => IsSeparated q) hpre).mpr inferInstance)
    ((congrArg (fun q => LocallyOfFiniteType q) hpre).mpr inferInstance)
    ((congrArg (fun q => QuasiCompact q) hpre).mpr inferInstance) y ?_
  refine hy.trans ?_
  rw [map_map_op, yonedaEquiv_naturality]

end HodgeAtoms.Stack
