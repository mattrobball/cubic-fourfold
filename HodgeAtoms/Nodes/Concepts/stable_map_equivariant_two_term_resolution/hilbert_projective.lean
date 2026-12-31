module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.GrassmannianScheme.Projective
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.Representability
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.QuotRankBound
public import StacksFrontier.AlgebraicGeometry.Segre.Basic
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceProper

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry Stacks.AlgebraicGeometry.ProjectiveQuot
namespace HodgeAtoms
universe u

/-- A nonempty proper parameter scheme over a base is projective over that base if it carries a Hilbert family of quotients of a positive rank free module on projective space whose pullbacks distinguish all maps over the base. -/
theorem projectiveOfFaithfulHilbertFamily {V H : Scheme.{u}} (p : H ⟶ V) [IsProper p]
    (t : H) {n r : ℕ} (hr : 1 ≤ r) {P : Polynomial ℚ} {K : Subobject (freeModule n r H)}
    (hK : K ∈ hilbertFamilies n r P H)
    (faithful : ∀ (T : Scheme.{u}) (a b : T ⟶ H), a ≫ p = b ≫ p →
      ProjectiveQuot.baseChange a K = ProjectiveQuot.baseChange b K → a = b) :
    IsProjectiveMorphism p := by
  have hp := quotRank_le_freeRank hr hK t
  let N := freeRank.{u} n r (regularityIndex.{u} n r P)
  let k := N - quotRank.{u} n r P
  let m := Grassmannian.pluckerDim k N
  let i := Grassmannian.pluckerMap.{u} k N
  let j : H ⟶ projectiveSpaceOver m V :=
    pullback.lift p (toGrassmannian hp hK ≫ i) (terminal.hom_ext _ _)
  have hj : j ≫ (projectiveSpaceOver m V ↘ V) = p := pullback.lift_fst _ _ _
  have hs : j ≫ pullback.snd (terminal.from V) (terminal.from (projectiveSpaceAtUniverse m)) =
      toGrassmannian hp hK ≫ i := pullback.lift_snd _ _ _
  have hi : IsClosedImmersion i := Grassmannian.isClosedImmersion_pluckerMap k N
  have hjm : Mono j := by
    constructor
    intro T a b e
    apply faithful T a b
    · rw [← hj, ← Category.assoc, ← Category.assoc, e]
    have he : a ≫ toGrassmannian hp hK = b ≫ toGrassmannian hp hK := by
      apply (cancel_mono i).mp
      rw [Category.assoc, Category.assoc, ← hs, ← Category.assoc, ← Category.assoc, e]
    rw [comp_toGrassmannian, comp_toGrassmannian] at he
    exact (ofFamily_toGrassmannian hp (baseChange_mem_hilbertFamilies a hK)).symm.trans
      ((congrArg (ofFamily (n := n) (r := r) (P := P)) he).trans
        (ofFamily_toGrassmannian hp (baseChange_mem_hilbertFamilies b hK)))
  exact ⟨m, j, isClosedImmersion_of_mono_of_isProper_of_comp p _ j hj, hj⟩

end HodgeAtoms
