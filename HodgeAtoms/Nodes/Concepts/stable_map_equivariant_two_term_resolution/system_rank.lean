module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.line_system_modules
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.fiber_generated
public import StacksFrontier.Topology.Sheaves.Modules.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.base_change_iso_source
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TensorTotalComplex
import StacksFrontier.AlgebraicGeometry.Chow.SubbundleTopChernClass
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
namespace HodgeAtoms.Stack
universe u

/-- A finite locally free module of rank `r` is free of rank `r` near every point. -/
theorem exists_open_free_of_rank {T : Scheme.{u}} (E : T.Modules) (r : ℕ)
    (h : IsFiniteLocallyFreeOfRank.{u, u, u} E r) (t : T) :
    ∃ V : T.Opens, t ∈ V ∧
      Nonempty (SheafOfModules.free (R := V.toScheme.ringCatSheaf) (ULift.{u} (Fin r)) ≅
        (Scheme.Modules.pullback V.ι).obj E) := by
  obtain ⟨V, ht, ⟨e⟩⟩ :=
    (Stacks.AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_iff E r).mpr h t
  exact ⟨V, ht, ⟨e.symm ≪≫ (restrictFunctorIsoPullback V.ι).app E⟩⟩

/-- A line bundle is finite locally free of rank one. -/
theorem rank_one_of_invertibleSheaf {X : Scheme.{u}} (L : InvertibleSheaf X) :
    IsFiniteLocallyFreeOfRank.{u, u, u} L.obj 1 := by
  have h := isFiniteLocallyFreeOfRank_of_forall_rank_eq
    ((InvertibleSheaf.toFixedRankOne X).obj L).obj 1
    ((FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp
      ((InvertibleSheaf.toFixedRankOne X).obj L).property)
  rw [InvertibleSheaf.toFixedRankOne_obj_obj] at h
  exact h

section General
variable {B : Scheme.{u}} {Y : Over B} {n : ℕ}

/-- The restrictions to one marking of a system of line bundles have rank one. -/
theorem MarkedLineSystem.rank_evaluation (L : MarkedLineSystem Y n) (i : Fin n) (S : Over B)
    (x : MarkedMapObject Y.hom S.hom n) :
    IsFiniteLocallyFreeOfRank.{u, u, u} ((L.evaluation i).obj S x) 1 :=
  have := rank_one_of_invertibleSheaf (L.sheaf S x)
  IsFiniteLocallyFreeOfRank.of_iso.{u, u, u} (L.evaluationIso i S x)
    (Stacks.Chow.isFiniteLocallyFreeOfRank_pullback_obj (x.of.obj.curve.marking i)
      (L.sheaf S x).obj 1)

/-- The rank of a finite direct sum of systems of modules is the sum of the ranks. -/
theorem MarkedModuleSystem.rank_directSum {I : Type} [Fintype I]
    (M : I → MarkedModuleSystem Y n) (r : I → ℕ) (S : Over B) (x : MarkedMapObject Y.hom S.hom n)
    (h : ∀ i, IsFiniteLocallyFreeOfRank.{u, u, u} ((M i).obj S x) (r i)) :
    IsFiniteLocallyFreeOfRank.{u, u, u} ((directSum M).obj S x) (∑ i, r i) :=
  IsFiniteLocallyFreeOfRank.of_iso.{u, u, u} (directSumIso M S x).symm
    (Stacks.Chow.isFiniteLocallyFreeOfRank_biproduct (Fintype.card I) rfl
      (fun i => (M i).obj S x) r h)

end General

variable {B : Scheme.{0}} {Y : Over B} {n : ℕ}

/-- The direct image of a fibrewise generated line bundle of degree `e` has rank `e + 1`. -/
theorem MarkedLineSystem.rank_directImage (L : MarkedLineSystem Y n) (S : Over B)
    (x : MarkedMapObject Y.hom S.hom n) {e : ℕ}
    (h : IsFiberGenerated x.of.obj.curve (L.sheaf S x) e) :
    IsFiniteLocallyFreeOfRank.{0, 0, 0} (L.directImage.obj S x) (e + 1) := by
  obtain ⟨⟨hF, hr⟩, -⟩ := IsFiberGenerated.pushforward x.of.property h
  exact IsFiniteLocallyFreeOfRank.of_iso.{0, 0, 0} (L.directImageIso S x)
    (isFiniteLocallyFreeOfRank_of_forall_rank_eq ⟨_, hF⟩ (e + 1)
      ((FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp hr))

/-- The direct images of a fibrewise generated line bundle commute with base change along every
cartesian map of marked maps. -/
theorem MarkedLineSystem.isIso_directImage_map (L : MarkedLineSystem Y n) {S T : Over B}
    {a : S ⟶ T} {y : MarkedMapObject Y.hom S.hom n} {x : MarkedMapObject Y.hom T.hom n}
    (c : MarkedCartesianMap a y x) {e : ℕ}
    (h : IsFiberGenerated x.of.obj.curve (L.sheaf T x) e) : IsIso (L.directImage.map c) := by
  have hbc := (IsFiberGenerated.pushforward x.of.property h).2 S.left a.left
  have : PrestableFamily x.of.obj.curve.toBase := x.of.obj.curve.prestableFamily
  have : (L.sheaf T x).obj.IsQuasicoherent := InvertibleSheaf.isQuasicoherent_obj _
  have h₁ : IsIso ((pushforwardBaseChange c.square.toCommSq).app (L.sheaf T x).obj) :=
    HodgeAtoms.isIso_pushforwardBaseChange_app_of_isIso_source
      (CommSq.mk (pullback.condition (f := x.of.obj.curve.toBase) (g := a.left)))
      c.square.isoPullback.hom c.square.isoPullback_hom_snd c.square.isoPullback_hom_fst
      c.square.toCommSq (L.sheaf T x).obj hbc
  have h₂ : IsIso ((pushforward y.of.obj.curve.toBase).map (L.moduleMap c)) := inferInstance
  have h₃ : IsIso (((pushforwardBaseChange c.square.toCommSq).app (L.sheaf T x).obj ≫
      (pushforward y.of.obj.curve.toBase).map (L.moduleMap c)) ≫ (L.directImageIso S y).hom) :=
    IsIso.comp_isIso' (IsIso.comp_isIso' h₁ h₂) inferInstance
  rw [← L.directImageIso_hom_map c] at h₃
  exact IsIso.of_isIso_comp_left
    ((Scheme.Modules.pullback a.left).map (L.directImageIso T x).hom) _

end HodgeAtoms.Stack
