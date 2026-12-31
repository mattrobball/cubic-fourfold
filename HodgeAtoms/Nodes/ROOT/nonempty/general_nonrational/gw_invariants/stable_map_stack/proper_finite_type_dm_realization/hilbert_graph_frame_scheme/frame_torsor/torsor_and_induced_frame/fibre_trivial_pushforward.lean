module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.rigid_chart_represents.degree_zero_counit
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank

public section

open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- For a genus-zero prestable family `f` and an invertible sheaf `W` that is trivial on every
geometric fibre, the direct image `f_* W` is invertible and the evaluation
`f^* f_* W ⟶ W` is an isomorphism. -/
@[blueprint "genus_zero_fibre_trivial_line_pushforward"]
theorem genusZero_pushforward_isInvertible_of_fiber_trivial
    {Y Z : Scheme.{u}} (f : Y ⟶ Z) [PrestableFamily f] (hgenus : Stack.GenusZero f)
    (W : InvertibleSheaf Y)
    (hfib : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Z),
      Nonempty ((Scheme.Modules.pullback (pullback.fst f s)).obj W.obj ≅
        (InvertibleSheaf.trivial (pullback f s)).obj)) :
    SheafOfModules.isInvertible Z ((Scheme.Modules.pushforward f).obj W.obj) ∧
      IsIso ((Scheme.Modules.pullbackPushforwardAdjunction f).counit.app W.obj) := by
  have hdeg : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Z),
      letI : (pullback f s).Over (Spec (.of K)) := ⟨pullback.snd f s⟩
      let Ls := (InvertibleSheaf.pullback (pullback.fst f s)).obj W
      InvertibleSheaf.eulerDegree K Ls = 0 ∧
      ∀ (v : Set ↥(pullback f s)) (hv : v ∈ irreducibleComponents ↥(pullback f s)),
        let g := Scheme.fromSpecResidueField (pullback f s) hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd f s⟩
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj Ls) := by
    intro K _ _ s
    obtain ⟨e⟩ := hfib K s
    refine ⟨?_, ?_⟩
    · let : (pullback f s).Over (Spec (.of K)) := ⟨pullback.snd f s⟩
      show InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (pullback.fst f s)).obj W) = 0
      rw [InvertibleSheaf.eulerDegree_congr K e, InvertibleSheaf.eulerDegree_trivial]
    · intro v hv
      let : (pullback f s).Over (Spec (.of K)) := ⟨pullback.snd f s⟩
      let : (Scheme.fromSpecResidueField (pullback f s) hv.1.genericPoint).normalization.Over
          (Spec (.of K)) :=
        ⟨(Scheme.fromSpecResidueField (pullback f s) hv.1.genericPoint).fromNormalization ≫
          pullback.snd f s⟩
      show 0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback _).obj _)
      rw [InvertibleSheaf.eulerDegree_congr K
        ((Scheme.Modules.pullback _).mapIso e ≪≫ InvertibleSheaf.pullbackTrivialObjIso _),
        InvertibleSheaf.eulerDegree_trivial]
  obtain ⟨⟨hF, hconst⟩, -, hiso⟩ :=
    Stack.genusZero_pushforward_counit_isIso_of_eulerDegree_zero f hgenus W hdeg
  refine ⟨?_, hiso⟩
  exact (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one ⟨_, hF⟩).mpr
    ((FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp hconst)

end HodgeAtoms
