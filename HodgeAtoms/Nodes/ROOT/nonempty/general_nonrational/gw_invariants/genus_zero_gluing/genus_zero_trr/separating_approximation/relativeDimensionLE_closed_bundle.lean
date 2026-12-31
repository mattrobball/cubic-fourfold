module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.frames
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import HodgeConjecture.Lemmas.Topology.Dimension.ClosedSubset
import Mathlib.Topology.LocalAtTarget
import Mathlib.Order.SuccPred.ENat
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)


/-- A closed subscheme of a rank w vector bundle missing a point in each fibre has relative dimension at most w minus one. -/
theorem relativeDimensionLE_closed_bundle {T : Scheme.{0}} (E : FiniteLocallyFreeSheaf T)
    {w : ℕ} (hw : 0 < w) (hr : ∀ t : T, E.rank t = w)
    {W : Scheme.{0}} (j : W ⟶ ((totalSpaceScheme T).obj E).left)
    (hj : AlgebraicGeometry.IsClosedImmersion j)
    (hm : ∀ t : T, ∃ u, ((totalSpaceScheme T).obj E).hom u = t ∧ u ∉ Set.range j.base) :
    RelativeDimensionLE (w - 1) (j ≫ ((totalSpaceScheme T).obj E).hom) := by
  let p := ((totalSpaceScheme T).obj E).hom
  have hs : SmoothOfRelativeDimension w p := totalSpaceScheme_smoothOfRelativeDimension E hr
  have : Smooth p := SmoothOfRelativeDimension.smooth w p
  have hirr (t : T) : IrreducibleSpace (p.fiber t) := by
    let k := T.residueField t
    let f := T.fromSpecResidueField t
    let M := (FiniteLocallyFreeSheaf.pullback f).obj E
    let e : ((totalSpaceScheme (Spec k)).obj M).left ≅ p.fiber t :=
      (Over.forget (Spec k)).mapIso ((MorphismProperty.Over.forget _ _ (Spec k)).mapIso
        ((totalSpaceSchemeBaseChangeIso f).app E))
    exact e.hom.homeomorph.irreducibleSpace_iff.mp
      (totalSpaceScheme_irreducibleSpace_spec_field (Field.toIsField _) M)
  have hdim := (smoothOfRelativeDimension_iff_forall_topologicalKrullDim_fiber_eq p).mp hs
  rw [relativeDimensionLE_iff_topologicalKrullDim_preimage_le]
  intro t
  let S := p ⁻¹' {t}
  have : IrreducibleSpace S := (p.fiberHomeo t).irreducibleSpace_iff.mp (hirr t)
  have hS : topologicalKrullDim S ≤ (w : WithBot ℕ∞) :=
    ((p.fiberHomeo t).isHomeomorph.topologicalKrullDim_eq.symm.trans (hdim t)).le
  have hclosed := hj.isClosedEmbedding.restrictPreimage S
  have hproper : Set.range (S.restrictPreimage j.base) ≠ Set.univ := by
    obtain ⟨u, hu, hmiss⟩ := hm t
    intro he
    have hmem : (⟨u, hu⟩ : S) ∈ Set.range (S.restrictPreimage j.base) := he.symm ▸ Set.mem_univ _
    obtain ⟨a, ha⟩ := hmem
    exact hmiss ⟨a.val, congrArg Subtype.val ha⟩
  have hlt := topologicalKrullDim_lt_of_isClosed_of_ne_univ hclosed.isClosed_range hproper hS
  apply ENat.WithBot.lt_add_one_iff.mp
  rw [← Nat.cast_succ, show (w - 1).succ = w by omega]
  exact lt_of_eq_of_lt hclosed.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq hlt

end HodgeAtoms.Stack
