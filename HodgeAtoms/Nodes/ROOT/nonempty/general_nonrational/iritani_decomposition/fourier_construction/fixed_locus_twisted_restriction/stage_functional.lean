module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_sum
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
public import HodgeAtoms.Nodes.Concepts.localized_equivariant_chow_isogeny_restriction.total_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.homological_bijective
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack _root_.AlgebraicGeometry
open scoped Classical
namespace HodgeAtoms
set_option cleanup.letToHave false

set_option backward.isDefEq.respectTransparency false in
/-- Integration over the proper evaluation image is additive in the cycle. -/
def bigJFixed_mixed_integral {n a b : ℕ} {Y B : TopCat}
    (D : FiniteBorelDescendantStage PUnit.{1} n a b Y B)
    (x : Fin n → OrdinaryCohomologyRing Y ℂ) (t : ℕ) :
    rationalChowGroup (D.M PUnit.unit).X (t : ℤ) →+ OrdinaryCohomologyRing B ℂ := by
  letI := D.hausdorff
  letI := D.charts
  letI := D.compact
  letI := D.integral
  letI := D.noetherian
  letI := D.projective
  letI := D.finiteType
  let e := (exists_addEquiv_chowGroup_schemeStack ℂ D.P.left (t : ℤ)).choose
  let cl := (show _ →ₗ[ℚ] Homology ℚ (TopCat.of (ComplexPoint D.P)) (2 * t) from
    projectiveCycleClass D.P (t : ℤ)).comp
      ((e.toIntLinearEquiv.toLinearMap.baseChange ℚ).comp
        (chowProperPushforward ℂ (t : ℤ) (D.hM PUnit.unit) D.hP
          (D.ev PUnit.unit) (D.proper PUnit.unit)))
  refine AddMonoidHom.mk' (fun z => cohomologyInvTotal
    (virtualBorelPushforward ℂ b (2 * t) D.orientation D.p
      (qToCHomology _ _ (cl z)) (externalCupProduct ℂ n D.pr x))) ?_
  intro u v
  rw [map_add cl, map_add, virtualBorelPushforward_add_class, map_add]

private theorem bigJFixed_integral_transport {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (Z M : StackOver (Spec (CommRingCat.of ℂ))) (l : ℤ)
    (g : ∀ t : ℕ, rationalChowGroup Z.X (t : ℤ) →+ W)
    (e : V →+ rationalChowGroup M.X l) :
    ∃ f : V →+ W, M = Z → ∀ t : ℕ, l = (t : ℤ) →
      ∀ u z, HEq (e u) z → f u = g t z := by
  by_cases h : M = Z
  · subst M
    by_cases ht : ∃ t : ℕ, l = (t : ℤ)
    · obtain ⟨t,rfl⟩ := ht
      refine ⟨(g t).comp e, fun _ r hr u z he => ?_⟩
      cases Nat.cast_injective (R := ℤ) hr
      exact congrArg (g t) (eq_of_heq he)
    exact ⟨0, fun _ t hl => (ht ⟨t,hl⟩).elim⟩
  exact ⟨0, fun he => (h he).elim⟩

/-- At a fixed stage only the homogeneous components in range are prescribed. -/
theorem bigJFixed_stage_functional {n s b : ℕ} {Y B : TopCat}
    (D : FiniteBorelDescendantStage PUnit.{1} n s b Y B)
    (x : Fin n → OrdinaryCohomologyRing Y ℂ)
    (X : AffineEquivariantDMStack ℂ 1) (hX : Nonempty (GeometricPoint X.toStackOver.X)) :
    ∃ Φ : equivariantChowTotalModule X →+ OrdinaryCohomologyRing B ℂ,
      ∀ (j : ℤ) (hc : X.toStackOver.chowDimension - j < (↑(s+1) : ℤ)),
      let a := mkStandardStablePair (k := ℂ) (r := 1) j X.toStackOver.chowDimension (s+1) hc
      a.mixed (stackActionQuotientForget _ X.stack X.action) = D.M PUnit.unit →
      ∀ (t : ℕ), j + a.pair.dimension - 1 = (t : ℤ) →
      ∀ (u : EquivariantChowGroup X j) (z : rationalChowGroup (D.M PUnit.unit).X (t : ℤ)),
      HEq (equivariantChowEval X j hX a u) z →
      Φ (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) j u) =
        bigJFixed_mixed_integral D x t z := by
  have localMap (j : ℤ) : ∃ f : EquivariantChowGroup X j →+ OrdinaryCohomologyRing B ℂ,
      ∀ hc : X.toStackOver.chowDimension - j < (↑(s+1) : ℤ),
      let a := mkStandardStablePair (k := ℂ) (r := 1) j X.toStackOver.chowDimension (s+1) hc
      a.mixed (stackActionQuotientForget _ X.stack X.action) = D.M PUnit.unit →
      ∀ (t : ℕ), j + a.pair.dimension - 1 = (t : ℤ) →
      ∀ (u : EquivariantChowGroup X j) (z : rationalChowGroup (D.M PUnit.unit).X (t : ℤ)),
      HEq (equivariantChowEval X j hX a u) z → f u = bigJFixed_mixed_integral D x t z := by
    by_cases hc : X.toStackOver.chowDimension - j < (↑(s+1) : ℤ)
    · let a := mkStandardStablePair (k := ℂ) (r := 1) j X.toStackOver.chowDimension (s+1) hc
      obtain ⟨f,hf⟩ := bigJFixed_integral_transport (D.M PUnit.unit) _ _
        (bigJFixed_mixed_integral D x) (equivariantChowEval X j hX a).toAddEquiv.toAddMonoidHom
      exact ⟨f, fun _ => hf⟩
    exact ⟨0, fun h => (hc h).elim⟩
  choose f hf using localMap
  refine ⟨DirectSum.toAddMonoid f, fun j hc h t ht u z he => ?_⟩
  exact (DirectSum.toAddMonoid_of f j u).trans (hf j hc h t ht u z he)


local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Homological restriction along a complex rank-one isogeny preserves the
homogeneous lifts, including when the restricted stack is presented separately. -/
theorem bigJFixed_total_restriction (b : T ⟶ T) (hb : TauCeti.GroupScheme.IsIsogeny b)
    (X₀ X : AffineEquivariantDMStack ℂ 1) (hX : X₀.restrictGroup b = X) :
    ∃ E : equivariantChowTotalModule X₀ ≃+ equivariantChowTotalModule X,
      (∀ (j l : ℤ) (z : EquivariantChowGroup X₀ j) (w : EquivariantChowGroup X l),
        l = j → HEq (equivariantChowHomologicalRestriction b X₀ j z) w →
        E (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X₀ i) j z) =
          DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) l w) := by
  subst X
  let g : ∀ j : ℤ, EquivariantChowGroup X₀ j →+ EquivariantChowGroup (X₀.restrictGroup b) j :=
    fun j => (equivariantChowHomologicalRestriction b X₀ j).toAddMonoidHom
  refine ⟨AddEquiv.ofBijective _ (directSum_toAddMonoid_of_comp_bijective g
    (bigJFixed_homological_bijective b hb X₀)), ?_⟩
  intro j l z w hl hw
  subst l
  obtain rfl := eq_of_heq hw
  exact DirectSum.toAddMonoid_of (β := fun j : ℤ => EquivariantChowGroup X₀ j)
    (fun j => (DirectSum.of (fun j : ℤ => EquivariantChowGroup (X₀.restrictGroup b) j) j).comp
      (g j)) j z

end HodgeAtoms
