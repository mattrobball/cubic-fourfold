module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_line_taut_samebase

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For an exact sequence `0 → F' → F → L → 0` with `L` a line bundle, `P(F')` maps to `P(F)`
over `Y`, is equivalent through this map to the zero substack of the section of
`Hom(𝒪(-1), p^* L)` given by `𝒪(-1) → p^* F → p^* L`, and pulls the tautological line back to
the tautological line. -/
theorem projectiveBundle_quotientLine_zeroSubstack {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X) {ρ : ℕ} (hρ : 1 ≤ ρ)
    (F' F L : StackFiniteLocallyFreeModule Y.X)
    (hF' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F'.pullback x).rank t = ρ - 1)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (L.pullback x).rank t = 1)
    (iF : F'.carrier ⟶ F.carrier) (qL : F.carrier ⟶ L.carrier)
    (hcomp : stackFiniteLocallyFree_toEtaleMap iF ≫ stackFiniteLocallyFree_toEtaleMap qL = 0)
    (hexact : (ShortComplex.mk (stackFiniteLocallyFree_toEtaleMap iF)
      (stackFiniteLocallyFree_toEtaleMap qL) hcomp).ShortExact)
    (hPdm : IsDeligneMumford (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X) :
    let P := stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
    let p := stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
    let P' := stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F')
      (stackFiniteLocallyFree_toEtale_hasRank hY F' (ρ - 1) hF')
    let p' := stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F')
      (stackFiniteLocallyFree_toEtale_hasRank hY F' (ρ - 1) hF')
    let taut := stackTautologicalLineSubbundle Y hY F hF
    let taut' := stackTautologicalLineSubbundle Y hY F' hF'
    let toCommP := SheafOfModules.restrictScalars (structureSheafComparison P.X).hom
    let Ominus1_comm := toCommP.obj (stackFiniteLocallyFree_toEtale taut.line)
    let pL_comm := toCommP.obj (stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback p.left L))
    let homLine := (ihom Ominus1_comm).obj pL_comm
    let tautComp : Ominus1_comm ⟶ pL_comm :=
      toCommP.map (stackFiniteLocallyFree_toEtaleMap
        (taut.inclusion ≫ stackFiniteLocallyFree_pullbackMap p.left qL))
    let θ : 𝟙_ _ ⟶ homLine := MonoidalClosed.curry' tautComp
    ∃ (hHom : SheafOfModules.isFiniteLocallyFree
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing P.X.toSchPseudofunctor))
        homLine) (ι : StackOver.Hom P' P),
      ι.left ≫ p.left = p'.left ∧
      (∃ e : StackOver.Hom P' ((locallyFreeSectionZeroSubstack hPdm homLine hHom θ).toStackOver P),
        StackInGroupoids.Hom.IsFiberwiseEquiv e.left ∧
        e.left ≫ ((locallyFreeSectionZeroSubstack hPdm homLine hHom θ).inclusionOver P).left =
          ι.left) ∧
      Nonempty ((stackFiniteLocallyFree_pullback ι.left taut.line).carrier ≅
        taut'.line.carrier) := by
  intro P p P' p' taut taut' toCommP Ominus1_comm pL_comm homLine tautComp θ
  have hS := stackFiniteLocallyFree_shortExact_pullback Y hY hρ F' F L hF' hF hL iF qL hcomp hexact
  have hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom iF x).op).hom := fun x =>
    (hS x).2.2.choose_spec.epi_g
  have hMono : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Mono (stackFiniteLocallyFree_pullbackHom iF x).hom := fun x =>
    Exists.elim (hS x) fun _ h => h.1.mono_f
  have hZ := (stackProjectiveBundle_sameBase_lift_and_closedImmersion Y hY hρ F' F L hF' hF hL
    iF qL hcomp hexact hEpi hPdm).2
  obtain ⟨hLine, -⟩ :=
    stackProjectiveBundle_sameBaseMapOfDualEpi_taut_of_mono Y hY F hF F' hF' iF hEpi hMono
  exact ⟨_, stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi,
    stackProjectiveBundle_sameBaseMapOfDualEpi_proj Y hY F hF F' hF' iF hEpi, hZ, ⟨hLine⟩⟩

end HodgeAtoms.Stack
