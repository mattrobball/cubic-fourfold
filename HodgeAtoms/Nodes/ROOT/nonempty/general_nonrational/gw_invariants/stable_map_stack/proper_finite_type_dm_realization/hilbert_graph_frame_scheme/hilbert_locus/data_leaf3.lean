module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.exists_hilbertGraphRigidifiedCut
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "P" e => Sigma.fst (standardProjectiveO1 e)
local notation "O₁" e => Sigma.snd (standardProjectiveO1 e)

/-- The scheme `M'` over the marked incidence space `hilbertGraphLoci Y H n d`, cut out by
fiberwise stability of the marked map to `Y` and by fiberwise triviality of `O(1)|_Γ ⊗ A_Γ⁻¹`.
`H` is `embed^* O(1)`, the same ample polarization and the same `n`, `d` as the locus, and the
map `W ⟶ Y` is the second projection of `P^e ×_C Y`. On geometric fibers the Euler-characteristic
degree of the pullback of `H` is `d`. Forgetting stability induces a bijection on automorphisms
of each represented stable map, and the subgroup of automorphisms of its underlying marked map
which fix the pulled-back graph embedding is trivial. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.data_leaf3"]
def hilbertGraphRigidifiedCut
    (Y : Over Base) [IsGrothendieckProjective Y.hom]
    [LocallyOfFinitePresentation Y.hom]
    (N : ℕ) (embed : Y.left ⟶ (P N).left) (hembed : embed ≫ (P N).hom = Y.hom)
    [IsClosedImmersion embed]
    (hA : (LineBundleClass.mk ((InvertibleSheaf.pullback embed).obj (O₁ N))).IsAmple)
    (n d : ℕ) (he : 3 ≤ 3 * d + n) :
    let e := 3 * d + n - 2
    let A := (InvertibleSheaf.pullback embed).obj (O₁ N)
    let D := hilbertGraphLoci Y A hA n d he
    let Pframe := relativeProjectiveE Base e
    let r := pullback.snd Pframe.hom Y.hom
    letI := D.unmarked.locallyOfFinitePresentation
    HilbertGraphRigidifiedCut D Y r
      (show r ≫ Y.hom = pullback.fst Pframe.hom Y.hom ≫ Pframe.hom from
        (pullback.condition (f := Pframe.hom) (g := Y.hom)).symm) A d := by
  have _over : embed ≫ (P N).hom = Y.hom := hembed
  exact Classical.choice (exists_hilbertGraphRigidifiedCut Y _ hA n d he)

end HodgeAtoms.HilbertGraph
