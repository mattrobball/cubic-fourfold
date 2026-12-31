module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.stable_contracted_curve_three_markings

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A nonempty scheme carrying a universal stable genus-zero marked curve whose target is the base
itself has at least three markings. -/
@[blueprint "universal_stable_marked_curve_three_le"]
theorem universalStableMarkedCurve_three_le {S : Scheme.{u}} {M : Over S} {n : ℕ}
    (U : universalStableMarkedCurve M n) [Nonempty M.left] : 3 ≤ n := by
  obtain ⟨x⟩ := ‹Nonempty M.left›
  let K := AlgebraicClosure (M.left.residueField x)
  let pt : Spec (CommRingCat.of K) ⟶ M.left :=
    Spec.map (CommRingCat.ofHom (algebraMap (M.left.residueField x) K)) ≫
      M.left.fromSpecResidueField x
  let T : Over S := Over.mk (pt ≫ M.hom)
  let a : T ⟶ M := Over.homMk pt rfl
  let v := ((stableMapSlicePseudofunctor (𝟙 S) n).map a.op.toLoc).toFunctor.obj U.family
  let q : pullback (𝟙 S) T.hom ⟶ Spec (CommRingCat.of K) := pullback.snd (𝟙 S) T.hom
  let F : PrestableMap q n := v.obj.of.obj
  refine HodgeAtoms.stable_contracted_curve_three_markings_field (K := K) F v.obj.of.property
    v.property fun E hE => (PrestableMap.isContractedComponent_iff _).mpr ⟨hE, ?_⟩
  have : IsIso q := inferInstanceAs (IsIso (pullback.snd (𝟙 S) T.hom))
  have : Subsingleton (Spec (CommRingCat.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have : Subsingleton (pullback q (𝟙 (Spec (CommRingCat.of K))) : Scheme.{u}) :=
    (Scheme.Hom.isOpenEmbedding (pullback.snd q (𝟙 (Spec (CommRingCat.of K))))).injective.subsingleton
  exact Set.subsingleton_of_subsingleton

end HodgeAtoms.Stack
