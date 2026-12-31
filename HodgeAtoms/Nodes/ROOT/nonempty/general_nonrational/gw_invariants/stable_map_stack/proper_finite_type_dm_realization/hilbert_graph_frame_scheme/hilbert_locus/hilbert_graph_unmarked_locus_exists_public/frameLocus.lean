module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists_public.isoLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.base_change_iso_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.HilbertGraph

universe u

/-- Let `π : X ⟶ S` be proper, flat and of finite presentation, over a square to `q : Q ⟶ B`, and
let `L` be a vector bundle on `Q` whose direct image is a vector bundle and whose pullback to the
fibres of `π` has no higher cohomology. The base change map from the direct image of `L` is an
isomorphism after pullback to `T` exactly when `T ⟶ S` factors through a fixed open of `S`. -/
theorem exists_opens_isIso_pushforwardBaseChange_iff {B Q X S : Scheme.{u}} (q : Q ⟶ B)
    (L : Q.Modules) (hL : Scheme.Modules.isFiniteLocallyFree Q L)
    (hqL : Scheme.Modules.isFiniteLocallyFree B ((Scheme.Modules.pushforward q).obj L))
    (π : X ⟶ S) [IsProper π] [Flat π] [LocallyOfFinitePresentation π] (p : X ⟶ Q) (s : S ⟶ B)
    (hp : p ≫ q = π ≫ s)
    (hac : ∀ (x : S) (i : ℕ), 1 ≤ i → Subsingleton (Cohomology
      ((Scheme.Modules.pullback (π.fiberι x)).obj ((Scheme.Modules.pullback p).obj L)) i)) :
    ∃ U : S.Opens, ∀ {T Z : Scheme.{u}} {a : T ⟶ S} {r : Z ⟶ X} {πZ : Z ⟶ T} {pZ : Z ⟶ Q}
      {t : T ⟶ B}, IsPullback r πZ π a → r ≫ p = pZ → a ≫ s = t → ∀ w : CommSq pZ πZ q t,
        ((∃ b : T ⟶ U.toScheme, b ≫ U.ι = a) ↔
          IsIso ((Scheme.Modules.pushforwardBaseChange w).app L)) := by
  have hpL : Scheme.Modules.isFiniteLocallyFree X ((Scheme.Modules.pullback p).obj L) := by
    have := hL.1
    have := hL.2
    exact ⟨Scheme.Modules.isLocallyFree_pullback p L,
      Scheme.Modules.isFinitePresentation_pullback p L⟩
  have hsL : Scheme.Modules.isFiniteLocallyFree S
      ((Scheme.Modules.pullback s).obj ((Scheme.Modules.pushforward q).obj L)) := by
    have := hqL.1
    have := hqL.2
    exact ⟨Scheme.Modules.isLocallyFree_pullback s _,
      Scheme.Modules.isFinitePresentation_pullback s _⟩
  have hqc : ((Scheme.Modules.pullback p).obj L).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ hpL
  obtain ⟨hN, -, hbc⟩ := acyclicPushforwardBaseChange π _ hpL hac
  have w₁ : CommSq p π q s := ⟨hp⟩
  obtain ⟨U, hU⟩ := exists_opens_isIso_pullback_iff ⟨_, hsL⟩ ⟨_, hN⟩
    ((Scheme.Modules.pushforwardBaseChange w₁).app L)
  refine ⟨U, fun {T Z a r πZ pZ t} hsq hpZ ht w => (hU a).trans ?_⟩
  subst hpZ ht
  have w₂ : CommSq r πZ π a := hsq.toCommSq
  have h2 : IsIso ((Scheme.Modules.pushforwardBaseChange w₂).app
      ((Scheme.Modules.pullback p).obj L)) :=
    isIso_pushforwardBaseChange_app_of_isIso_source _ hsq.flip.isoPullback.hom
      hsq.flip.isoPullback_hom_fst hsq.flip.isoPullback_hom_snd w₂ _ (hbc a).1
  have h := Scheme.Modules.pushforwardBaseChange_horiz_comp w₁ w₂ L
  have e : IsIso ((Scheme.Modules.pushforwardBaseChange w).app L) ↔
      IsIso ((Scheme.Modules.pullback a).map
        ((Scheme.Modules.pushforwardBaseChange w₁).app L)) := by
    rw [show (Scheme.Modules.pushforwardBaseChange w).app L = _ from h, isIso_comp_left_iff,
      isIso_comp_right_iff]
  exact e.symm

end HodgeAtoms.HilbertGraph
