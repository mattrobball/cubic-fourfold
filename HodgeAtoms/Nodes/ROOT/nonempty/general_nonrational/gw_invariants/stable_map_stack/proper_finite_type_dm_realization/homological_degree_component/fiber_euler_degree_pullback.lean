module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
public import Mathlib.Data.FunLike.Fintype
import Mathlib.LinearAlgebra.TensorPower.Basic
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

set_option linter.style.haveILetI false in
/-- Base change commutes with the fibre Euler degree: the fibre of `pullback.snd p σ` over
`σ₀ : Spec K ⟶ M'` is carried over to the fibre of `p` over `σ₀ ≫ σ` by the pasting
isomorphism, and isomorphisms of schemes over `Spec K` preserve the Euler-characteristic
degree of the pullback of an invertible sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_pullback"]
theorem fiberEulerDegree_pullback.{u} {X M Y M' : Scheme.{u}} (p : X ⟶ M) (toY : X ⟶ Y)
    (H : InvertibleSheaf Y) (K : Type u) [Field K]
    (σ : M' ⟶ M) (σ₀ : Spec (.of K) ⟶ M') :
    fiberEulerDegree (pullback.snd p σ) (pullback.fst p σ ≫ toY) H K σ₀ =
      fiberEulerDegree p toY H K (σ₀ ≫ σ) := by
  letI : (pullback (pullback.snd p σ) σ₀).Over (Spec (.of K)) :=
    ⟨pullback.snd (pullback.snd p σ) σ₀⟩
  letI : (pullback p (σ₀ ≫ σ)).Over (Spec (.of K)) :=
    ⟨pullback.snd p (σ₀ ≫ σ)⟩
  haveI : (pullbackLeftPullbackSndIso p σ σ₀).hom.IsOver (Spec (.of K)) :=
    ⟨pullbackLeftPullbackSndIso_hom_snd p σ σ₀⟩
  have key : pullback.fst (pullback.snd p σ) σ₀ ≫ pullback.fst p σ =
      (pullbackLeftPullbackSndIso p σ σ₀).hom ≫ pullback.fst p (σ₀ ≫ σ) :=
    (pullbackLeftPullbackSndIso_hom_fst p σ σ₀).symm
  show ((InvertibleSheaf.pullback (pullback.fst (pullback.snd p σ) σ₀ ≫
      (pullback.fst p σ ≫ toY))).obj H).eulerDegree K =
    ((InvertibleSheaf.pullback (pullback.fst p (σ₀ ≫ σ) ≫ toY)).obj H).eulerDegree K
  rw [← Category.assoc, key, Category.assoc]
  simp only [InvertibleSheaf.eulerDegree_def, InvertibleSheaf.pullback_obj_obj]
  rw [Scheme.Modules.eulerCharBelow_congr K
    ((Scheme.Modules.pullbackComp (pullbackLeftPullbackSndIso p σ σ₀).hom
      (pullback.fst p (σ₀ ≫ σ) ≫ toY)).symm.app H.obj) 2, Functor.comp_obj]
  simp only [Scheme.Hom.eulerCharBelow_pullback_of_isIso]
  rw [← Scheme.Modules.eulerCharBelow_congr K
    (InvertibleSheaf.pullbackTrivialObjIso (pullbackLeftPullbackSndIso p σ σ₀).hom) 2]
  simp only [Scheme.Hom.eulerCharBelow_pullback_of_isIso]

end HodgeAtoms.HilbertGraph
