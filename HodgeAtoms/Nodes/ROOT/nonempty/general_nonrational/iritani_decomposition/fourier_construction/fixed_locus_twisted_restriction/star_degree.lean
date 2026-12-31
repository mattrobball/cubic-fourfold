module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.family_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_additive

public section
open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- Integral degrees add in an ordered simultaneous gluing of a center and
one or more branches, over an arbitrary base. -/
theorem bigJFixed_star_degree (Y : SmoothProjectiveComplexVariety)
    (S : Over (Spec (.of ℂ))) {n k : ℕ} {m : Fin (n+2) → ℕ}
    (A : ∀ i, (markedMapSlicePseudofunctor Y.structureMap (m i)).obj (LocallyDiscrete.mk (op S)))
    (u : Fin (n+1) ↪ Fin (m 0)) (v : ∀ w : Fin (n+1), Fin (m w.succ))
    (he : ∀ w, (A 0).of.obj.ev (u w) = (A w.succ).of.obj.ev (v w))
    (d : Fin (n+2) → AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hd : ∀ i, markedMapDescendedDegreeOpen Y.structureMap (m i) S (A i) (d i) = ⊤)
    (G : (markedMapSlicePseudofunctor Y.structureMap k).obj (LocallyDiscrete.mk (op S)))
    (ι : ∀ i, (A i).of.obj.curve.total ⟶ G.of.obj.curve.total)
    (hm : ∀ i, ι i ≫ G.of.obj.map = (A i).of.obj.map)
    (hn : ∀ w, (A 0).of.obj.curve.marking (u w) ≫ ι 0 =
      (A w.succ).of.obj.curve.marking (v w) ≫ ι w.succ)
    (univ : ∀ (Z : Scheme.{0}) (f : ∀ i, (A i).of.obj.curve.total ⟶ Z),
      (∀ w, (A 0).of.obj.curve.marking (u w) ≫ f 0 =
        (A w.succ).of.obj.curve.marking (v w) ≫ f w.succ) →
        ∃! b : G.of.obj.curve.total ⟶ Z, ∀ i, ι i ≫ b = f i) :
    markedMapDescendedDegreeOpen Y.structureMap k S G (∑ i, d i) = ⊤ := by
  let D := fun {l : ℕ} (B : PrestableMap (pullback.snd Y.structureMap S.hom) l)
      (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) =>
    ∀ h : GenusZero B.curve.toBase,
      markedMapDescendedDegreeOpen Y.structureMap l S ⟨⟨B,h⟩⟩ γ = ⊤
  refine bigJFixed_star_additive (m := m) (q := pullback.snd Y.structureMap S.hom) (@D) ?_
    (fun i => (A i).of.obj) (fun i => (A i).of.property) u v he d (fun i _ => hd i)
    G.of.obj G.of.property ι hm hn univ G.of.property
  intro i j l B C M hB hC hM a b α β dB dC f g push mf mg _
  exact oneNode_familyDegree Y S ⟨⟨B,hB⟩⟩ ⟨⟨C,hC⟩⟩ ⟨⟨M,hM⟩⟩ a b α β
    (dB hB) (dC hC) f g push mf mg

end HodgeAtoms
