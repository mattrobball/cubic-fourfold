module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_pushforward_base_change
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_o1_twist
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Degree zero on a genus-zero prestable family, as a corollary of
`genusZero_pushforward_baseChange` at `e = 0`: the direct image is invertible of
constant rank one, base change holds, and the relative evaluation (counit) map
`π^* π_* L ⟶ L` is an isomorphism. The last clause upgrades the epimorphism in
`genusZero_pushforward_baseChange` at `e = 0` (that theorem's sources: tree cohomology
and Vistoli Proposition 4.37): an epimorphism from an invertible sheaf onto an
invertible sheaf whose stalk kernel contains the zero kernel is an isomorphism. This
supplies clause (b) of H-balanced in Fulton-Pandharipande section 3.3; it is a
standalone corollary, not a step of a decomposition. -/
theorem genusZero_pushforward_counit_isIso_of_eulerDegree_zero
    {X S : Scheme.{u}} (π : X ⟶ S) [PrestableFamily π] (hgenus : GenusZero π)
    (L : InvertibleSheaf X)
    (hfib : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
      let Ls := (InvertibleSheaf.pullback (pullback.fst π s)).obj L
      InvertibleSheaf.eulerDegree K Ls = 0 ∧
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        let g := Scheme.fromSpecResidueField (pullback π s) hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj Ls)) :
    let F := (Scheme.Modules.pushforward π).obj L.obj
    (∃ hF : Scheme.Modules.isFiniteLocallyFree _ F,
      FiniteLocallyFreeSheaf.isConstantRank S (0 + 1) ⟨F, hF⟩) ∧
    (∀ (T : Scheme.{u}) (g : T ⟶ S),
      IsIso ((Scheme.Modules.pushforwardBaseChange
        (CommSq.mk (pullback.condition (f := π) (g := g)))).app L.obj)) ∧
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj) := by
  obtain ⟨hFR, hbc, hepi⟩ := genusZero_pushforward_baseChange π hgenus L 0
    (fun K _ _ s => hfib K s)
  obtain ⟨hFfree, hconst⟩ := hFR
  have hFInv : SheafOfModules.isInvertible S
      ((Scheme.Modules.pushforward π).obj L.obj) := by
    let E : FiniteLocallyFreeSheaf.FixedRank S 1 := ⟨⟨_, hFfree⟩, hconst⟩
    let D := (FiniteLocallyFreeSheaf.determinant S 1).obj E
    have hD : SheafOfModules.isInvertible S D.obj := D.property
    rw [FiniteLocallyFreeSheaf.determinant_obj_obj] at hD
    haveI := hD
    let e1 := (_root_.SheafOfModules.exteriorPowerOneIso S.sheaf).app
      ((Scheme.Modules.pushforward π).obj L.obj)
    exact TauCeti.SheafOfModules.IsInvertible.of_iso (R := S.ringCatSheaf) e1
  haveI := hFInv
  haveI : SheafOfModules.isInvertible X
      ((Scheme.Modules.pullback π).obj
        ((Scheme.Modules.pushforward π).obj L.obj)) :=
    SheafOfModules.isInvertible_pullback π _
  haveI : SheafOfModules.isInvertible X ((𝟭 X.Modules).obj L.obj) := L.property
  haveI : Epi ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj) := hepi
  obtain ⟨ψ, hψ, -⟩ := existsUnique_iso_of_epi_of_stalk_ker_le
    (𝟙 ((Scheme.Modules.pullback π).obj
      ((Scheme.Modules.pushforward π).obj L.obj)))
    ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app L.obj)
    (fun x => by
      rw [Scheme.Modules.Hom.stalkₗ_id, LinearMap.ker_id]
      exact bot_le)
  refine ⟨⟨hFfree, hconst⟩, hbc, ?_⟩
  rw [Category.id_comp] at hψ
  rw [← hψ]
  infer_instance

end HodgeAtoms.Stack
