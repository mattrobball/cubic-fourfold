module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.GenusGoesDownUnconditional
public import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.GenusUnion
public import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.SepClosedComponents
public import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.BaseChangeDegree
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SpecialFibreDimension
import StacksFrontier.AlgebraicGeometry.LiftInvertible.ClosedUnion
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.AlgebraicClosureBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.FiniteIffQuasiFinite

set_option linter.style.haveILetI false

/-!
# Two genus-zero pieces meet in at most one point

Let `f : X ⟶ Spec k` be proper of dimension at most one and genus zero, `k` separably closed.
If `I`, `J` are ideal sheaves with nonempty connected supports, the two closed subschemes and
their union (cut out by `I ⊓ J`) are geometrically reduced, and the supports meet in finitely many
points, then they meet in at most one point. The intersection subscheme is not assumed reduced.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace HodgeAtoms.Stack

/-- On a proper genus-zero curve over a separably closed field, two closed subschemes with
nonempty connected supports, each geometrically reduced and with geometrically reduced union,
meet in at most one point when their supports meet in finitely many points. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.genus_zero_intersection_subsingleton"]
theorem subsingleton_support_inter_of_genus_eq_zero
    {k : Type u} [Field k] [IsSepClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    (hdim : topologicalKrullDim ↥X ≤ 1) (hgenus : Stacks.AlgebraicGeometry.genus f = 0)
    (I J : X.IdealSheafData)
    [GeometricallyReduced (I.subschemeι ≫ f)]
    [GeometricallyReduced (J.subschemeι ≫ f)]
    [GeometricallyReduced ((I ⊓ J).subschemeι ≫ f)]
    (hI : _root_.IsPreconnected (I.support : Set ↥X)) (hJ : _root_.IsPreconnected (J.support : Set ↥X))
    (hIne : (I.support : Set ↥X).Nonempty) (hJne : (J.support : Set ↥X).Nonempty)
    (hfin : ((I.support : Set ↥X) ∩ (J.support : Set ↥X)).Finite) :
    ((I.support : Set ↥X) ∩ (J.support : Set ↥X)).Subsingleton := by
  -- With an empty intersection there is nothing to prove; otherwise the union is connected.
  rcases Set.eq_empty_or_nonempty ((I.support : Set ↥X) ∩ (J.support : Set ↥X)) with h0 | ⟨z, hz⟩
  · rw [h0]; exact Set.subsingleton_empty
  have hsuppU : ((I ⊓ J).support : Set ↥X) = (I.support : Set ↥X) ∪ (J.support : Set ↥X) := by
    rw [Stacks.IdealSheafData.support_inf]
    rfl
  have hU : _root_.IsPreconnected ((I ⊓ J).support : Set ↥X) :=
    hsuppU ▸ hI.union z hz.1 hz.2 hJ
  have hUne : ((I ⊓ J).support : Set ↥X).Nonempty := hsuppU ▸ ⟨z, Or.inl hz.1⟩
  -- Each piece and the union have genus zero.
  have genus_eq_zero : ∀ K : X.IdealSheafData, Stacks.AlgebraicGeometry.genus (K.subschemeι ≫ f) = 0 := by
    intro K
    apply Nat.eq_zero_of_le_zero
    rw [← hgenus]
    exact Stacks.AlgebraicGeometry.genus_le_of_isFinite_of_isClosedImmersion_over_dense_open k f K.subschemeι hdim ⊤
      (by simp) inferInstance
  -- A connected geometrically reduced piece has only constants.
  have h0_eq_one : ∀ (K : X.IdealSheafData) [GeometricallyReduced (K.subschemeι ≫ f)],
      _root_.IsPreconnected (K.support : Set ↥X) → (K.support : Set ↥X).Nonempty →
      Module.finrank k (Stacks.AlgebraicGeometry.structureSheafCohomology (K.subschemeι ≫ f) 0) = 1 := by
    intro K hK hconn hne
    haveI := hK
    rw [Stacks.AlgebraicGeometry.ProperSectionsGeom.finrank_structureSheafCohomology_zero_eq_card_connectedComponents]
    haveI : ConnectedSpace ↥(K.support : Set ↥X) :=
      isConnected_iff_connectedSpace.mp ⟨hne, hconn⟩
    haveI : ConnectedSpace ↥K.subscheme :=
      (Stacks.Chow.subschemeHomeoSupport K).connectedSpace_iff.mpr inferInstance
    obtain ⟨a, ha⟩ := hne
    exact Nat.card_of_subsingleton
      (_root_.ConnectedComponents.mk ((Stacks.Chow.subschemeHomeoSupport K).symm ⟨a, ha⟩))
  -- The intersection subscheme is finite over `k`, hence discrete and affine.
  have hsuppD : ((I ⊔ J).support : Set ↥X) =
      (I.support : Set ↥X) ∩ (J.support : Set ↥X) := by
    rw [Scheme.IdealSheafData.support_sup]
    rfl
  haveI : Finite ↥(I ⊔ J).subscheme := by
    have hfinD : ((I ⊔ J).support : Set ↥X).Finite := hsuppD.symm ▸ hfin
    haveI := hfinD.fintype
    haveI : Finite ↥((I ⊔ J).support : Set ↥X) := Finite.of_fintype _
    exact (Stacks.Chow.subschemeHomeoSupport (I ⊔ J)).toEquiv.finite_iff.mpr inferInstance
  have hlqf : LocallyQuasiFinite ((I ⊔ J).subschemeι ≫ f) := by
    rw [locallyQuasiFinite_iff_finite_preimage_singleton]
    intro s
    exact Set.Finite.subset Set.finite_univ (Set.subset_univ _)
  haveI : IsFinite ((I ⊔ J).subschemeι ≫ f) :=
    (IsFinite.iff_isProper_and_locallyQuasiFinite ((I ⊔ J).subschemeι ≫ f)).mpr
      ⟨inferInstance, hlqf⟩
  haveI : DiscreteTopology ↥(I ⊔ J).subscheme :=
    Stacks.AlgebraicGeometry.discreteTopology_of_isFinite_over_field k ((I ⊔ J).subschemeι ≫ f)
  haveI : IsAffine (I ⊔ J).subscheme := inferInstance
  -- The genus formula bounds `h⁰` of the intersection by one.
  have key := Stacks.AlgebraicGeometry.genus_union_add_one k f I J
    (h0_eq_one (I ⊓ J) hU hUne) (h0_eq_one I hI hIne) (h0_eq_one J hJ hJne)
  rw [genus_eq_zero (I ⊓ J), genus_eq_zero I, genus_eq_zero J] at key
  have hfinrankD : Module.finrank k
      (Stacks.AlgebraicGeometry.structureSheafCohomology ((I ⊔ J).subschemeι ≫ f) 0) = 1 := by omega
  -- Hence the intersection has at most one connected component.
  have hcard : Nat.card (_root_.ConnectedComponents ↥(I ⊔ J).subscheme) ≤ 1 :=
    (Stacks.AlgebraicGeometry.ProperSectionsGeom.card_connectedComponents_le_finrank_globalSections
      k ((I ⊔ J).subschemeι ≫ f)).trans
      ((Stacks.AlgebraicGeometry.finrank_structureSheafCohomology_zero_eq_finrank_globalSections k
        ((I ⊔ J).subschemeι ≫ f)).symm.trans hfinrankD).le
  -- In a discrete space components are points.
  intro x hx y hy
  obtain ⟨a, ha⟩ := (Stacks.Chow.subschemeHomeoSupport (I ⊔ J)).surjective
    ⟨x, hsuppD.symm ▸ hx⟩
  obtain ⟨b, hb⟩ := (Stacks.Chow.subschemeHomeoSupport (I ⊔ J)).surjective
    ⟨y, hsuppD.symm ▸ hy⟩
  have hmk : _root_.ConnectedComponents.mk a = _root_.ConnectedComponents.mk b := by
    haveI : Finite (_root_.ConnectedComponents ↥(I ⊔ J).subscheme) := inferInstance
    have hsub := Finite.card_le_one_iff_subsingleton.mp hcard
    exact Subsingleton.elim _ _
  have hab : a = b := by
    have hmem : a ∈ connectedComponent b := _root_.ConnectedComponents.coe_eq_coe'.mp hmk
    exact isPreconnected_connectedComponent.subsingleton hmem mem_connectedComponent
  have hax : ((Stacks.Chow.subschemeHomeoSupport (I ⊔ J) a : ↥((I ⊔ J).support : Set ↥X)) : ↥X) = x :=
    congr_arg Subtype.val ha
  have hby : ((Stacks.Chow.subschemeHomeoSupport (I ⊔ J) b : ↥((I ⊔ J).support : Set ↥X)) : ↥X) = y :=
    congr_arg Subtype.val hb
  rw [← hax, hab, hby]

end HodgeAtoms.Stack
