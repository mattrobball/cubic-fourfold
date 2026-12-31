module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.StableMapContraction

noncomputable section

universe u

/-- A stable-map family contraction of an `n`-pointed prestable map `F` to a target
`q : V ⟶ S` over an arbitrary base scheme `S` in the sense of Tau Ceti
(`PrestableMap q n`): a prestable family (proper, nodal, geometrically connected
fibres) with ordered pairwise disjoint sections through the smooth locus, together
with an `S`-morphism to `V`. It consists of a second prestable map
`target : PrestableMap q n` to the same target and a morphism of prestable maps
`c : F ⟶ target`, which is projective, such that:

* stability: `target` is stable in the sense of
`TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap` — every
  irreducible component of a geometric fibre contracted by the map to
  `V ×_S Spec K` has positive log-canonical degree `2 g - 2 + N > 0`;
* iteration: every fibre map `c_s : F_s ⟶ target_s` is the composite of a finite
  sequence of morphisms `d j` of prestable maps over `Spec K`, where step `j`
  contracts exactly the irreducible components contracted by the current map
  whose log-canonical degree is nonpositive (`2 g - 2 + N ≤ 0`), each mapped to
  a point, with no point outside them mapping into the image, and an isomorphism
  over every open set disjoint from the image; every component of the last
  curve contracted by the map has positive log-canonical degree.

No existence of such a contraction is asserted. -/
@[blueprint "def.concept.gw.stable_map_family_contraction"]
structure StableMapFamilyContraction {V S : Scheme.{u}} (q : V ⟶ S) (n : ℕ)
    (F : PrestableMap q n) where
  /-- The contracted prestable map `(C̄ ⟶ S, x̄, f̄)`. -/
  target : PrestableMap q n
  /-- The contraction `c : F ⟶ target`, a morphism of prestable maps over `S`. -/
  c : F ⟶ target
  c_projective : IsGrothendieckProjective c.curve.hom
  /-- `target` is stable: every contracted component of every geometric fibre has
  positive log-canonical degree `2 g - 2 + N > 0`. -/
  stable : TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap target
  iteration : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ S),
      ∃ (m : ℕ) (X : Fin (m + 1) → PrestableMap (pullback.snd q s) n)
        (d : ∀ j : Fin m, X j.castSucc ⟶ X j.succ)
        (p : ∀ j : Fin (m + 1), X 0 ⟶ X j)
        (e₀ : X 0 ≅ F.pullback s) (e : X (Fin.last m) ≅ target.pullback s),
        p 0 = 𝟙 _ ∧ (∀ j : Fin m, p j.succ = p j.castSucc ≫ d j) ∧
        e₀.inv ≫ p (Fin.last m) ≫ e.hom = PrestableMap.pullbackMap s c ∧
        (∀ j : Fin m,
          Function.Surjective (d j).curve.hom ∧
          let E : Set (Set (X j.castSucc).curve.total) :=
            {Z | ∃ v : (X j.castSucc).curve.dualGraph.Vertex,
              (X j.castSucc).IsContractedVertex v ∧
              (X j.castSucc).curve.dualGraph.logCanonicalDegree v ≤ 0 ∧
              let C := (X j.castSucc).curve
              Z = (C.total.singularLocus K).blowupToBase ''
                (C.total.dualGraphVertexEquiv C.markingPoint v : Set _)}
          (∀ Z ∈ E, ((d j).curve.hom '' Z).Subsingleton) ∧
          (d j).curve.hom ⁻¹' ((d j).curve.hom '' ⋃₀ E) = ⋃₀ E ∧
          ∀ V : (X j.succ).curve.total.Opens,
            Disjoint (V : Set (X j.succ).curve.total) ((d j).curve.hom '' ⋃₀ E) →
              IsIso ((d j).curve.hom ∣_ V)) ∧
        (X (Fin.last m)).IsStableFiber

end

end HodgeAtoms.StableMapContraction
