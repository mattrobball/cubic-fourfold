module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.complement_homeomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.complement_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology.good_neighborhoods
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Hironaka.Scheme.BlowUp.UniversalProperty

public section

open CategoryTheory

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.relative_pair_cohomology"]
theorem relative_pair_cohomology
    {B X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    (φ : B ⟶ X)
    (I : X.left.IdealSheafData)
    (hXsmooth : AlgebraicGeometry.Smooth X.hom)
    (hXconnected : _root_.IsConnected (Set.univ : Set X.left))
    (hXprojective : AlgebraicGeometry.IsProjective X.hom)
    (hZsmooth : AlgebraicGeometry.Smooth (I.subschemeι ≫ X.hom))
    (hZconnected : _root_.IsConnected (Set.univ : Set I.subscheme))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : topologicalKrullDim X.left = topologicalKrullDim I.subscheme + r)
    (hblowup : AlgebraicGeometry.IsBlowUp I φ.left)
    (k : ℤ) :
    let Z : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.subschemeι ≫ X.hom)
    let i : Z ⟶ X := Over.homMk I.subschemeι rfl
    let zPoints : Set (AlgebraicGeometry.ComplexPoint X) :=
      Set.range (AlgebraicGeometry.Point.map i)
    let dPoints : Set (AlgebraicGeometry.ComplexPoint B) :=
      (AlgebraicGeometry.Point.map φ) ⁻¹' zPoints
    let xPair : TopPair := TopPair.ofSubset zPoints
    let bPair : TopPair := TopPair.ofSubset dPoints
    let blowdownPair : bPair ⟶ xPair :=
      TopPair.ofHom
        (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap φ))
        (TopCat.ofHom
          { toFun := fun b => ⟨AlgebraicGeometry.Point.map φ b.1, b.2⟩
            continuous_toFun :=
              ((AlgebraicGeometry.Point.continuousMap φ).continuous.comp
                continuous_subtype_val).subtype_mk (fun b => b.2) })
    match k with
    | .ofNat n =>
        Function.Bijective
          (AlgebraicTopology.Singular.relativeCohomologyMap ℚ n blowdownPair)
    | .negSucc _ => True := by
  intro Z i zPoints dPoints xPair bPair blowdownPair
  cases k with
  | ofNat n =>
    obtain ⟨hBA, hcompl⟩ := relative_pair_cohomology_complement_homeomorphism
      (B := B) (X := X) φ I hXsmooth hXconnected hXprojective hZsmooth hZconnected
      r hr hcodim hblowup
    obtain ⟨hzclosed, hdclosed, hzne, hdne, ⟨hgZ⟩, ⟨hgD⟩, hcompX, ht2X, hcompB, ht2B⟩ :=
      relative_pair_cohomology_good_neighborhoods (B := B) (X := X) φ I hXsmooth
        hXconnected hXprojective hZsmooth hZconnected r hr hcodim hblowup
    refine relative_pair_cohomology_complement_transfer
      (X := TopCat.of (AlgebraicGeometry.ComplexPoint B))
      (Y := TopCat.of (AlgebraicGeometry.ComplexPoint X))
      blowdownPair ?_ ?_ ?_ hdclosed hzclosed hdne hzne hgD hgZ hcompB hcompX ht2B
      ht2X n
    · intro x hx
      exact hx
    · intro y hy
      obtain ⟨b, hb, hby⟩ := hBA y hy
      exact ⟨b, hb, hby⟩
    · obtain ⟨e, he⟩ := hcompl
      exact ⟨e, he⟩
  | negSucc _ => trivial

end HodgeAtoms
