module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import Mathlib.CategoryTheory.Sites.Over
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.PullbackSections
public import Mathlib.Algebra.Category.Grp.Ulift
import StacksFrontier.Topology.Simplicial.SliceSite
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.affine_module_torsor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_local_classes_small.affine_quasicoherent_torsor

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- An additive marking by the sections of a bundle identifies the marked sheaf
on each slice with the quasi-coherent sections of the pulled back bundle. -/
theorem exists_qc_kernel_comparison_of_marking {X : StackInGroupoids.{0}}
    {D : Type*} [Category* D] (K : GrothendieckTopology D)
    (b : X.toSchPseudofunctor.CoGrothendieck ⥤ D) [b.IsEquivalence]
    [b.IsDenseSubsite ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
      Scheme.fppfTopology) K]
    (A : Sheaf K AddCommGrpCat.{1}) (E : StackFiniteLocallyFreeModule X)
    (c : E.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅ b.op ⋙ A.obj)
    (x : X.toSchPseudofunctor.CoGrothendieck) :
    ∃ e : Over (b.obj x) ≌ Over x.base,
      (∀ (W : Over (b.obj x)) (R : Sieve W), R ∈ (K.over (b.obj x)) W ↔
        R.functorPushforward e.functor ∈ (Scheme.fppfTopology.over x.base) (e.functor.obj W)) ∧
      Nonempty (Stacks.AlgebraicGeometry.quasiCoherentPresheafFunctor x.base (E.pullback x).obj ⋙
        AddCommGrpCat.uliftFunctor.{1, 0} ≅ e.inverse.op ⋙ (A.over (b.obj x)).obj) := by
  let J := (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology
    Scheme.fppfTopology
  let p := Over.post (X := x) (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
  have : p.IsEquivalence := totalCategory_overPost_isEquivalence X x
  let u := Over.postEquiv x b.asEquivalence
  have : b.asEquivalence.functor.IsDenseSubsite J K := inferInstanceAs (b.IsDenseSubsite J K)
  have : u.inverse.IsDenseSubsite (K.over (b.obj x)) (J.over x) :=
    Stacks.CategoryTheory.Functor.overPostEquiv_inverse_isDenseSubsite J K b.asEquivalence x
  refine ⟨u.symm.trans p.asEquivalence, ?_, ?_⟩
  · intro W R
    change R ∈ (K.over (b.obj x)) W ↔ R.functorPushforward (u.inverse ⋙ p) ∈ _
    rw [Sieve.functorPushforward_comp]
    exact (u.inverse.functorPushforward_mem_iff (K.over (b.obj x)) (J.over x)).symm.trans
      (totalCategory_over_mem_iff X x (u.inverse.obj W) (R.functorPushforward u.inverse))
  let M := (E.pullback x).obj
  obtain ⟨β⟩ := nonempty_quasiCoherentPresheafFunctor_iso M
  let bigAb := (PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf x.base).obj).obj M.bigPresheaf
  let δ : (Over.forget x).op ⋙ E.carrier.val.presheaf ≅ p.op ⋙ bigAb :=
    (PresheafOfModules.toPresheaf _).mapIso (E.pullbackIso x)
  let i : p.op ⋙ bigAb ⋙ AddCommGrpCat.uliftFunctor.{1, 0} ≅
      u.functor.op ⋙ (A.over (b.obj x)).obj :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight δ.symm AddCommGrpCat.uliftFunctor.{1, 0} ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (Over.forget x).op c
  exact ⟨Functor.isoWhiskerRight β _ ≪≫
    Functor.isoWhiskerRight (NatIso.op p.asEquivalence.counitIso)
      (bigAb ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) ≪≫
    Functor.isoWhiskerLeft p.asEquivalence.inverse.op i⟩

end HodgeAtoms.Stack
