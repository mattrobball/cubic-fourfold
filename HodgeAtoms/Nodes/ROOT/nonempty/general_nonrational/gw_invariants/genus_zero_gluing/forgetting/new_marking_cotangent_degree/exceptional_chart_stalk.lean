module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_chart_away
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.polynomial_chart_stalk_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.polynomial_chart_single_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.polynomial_chart_stalk_constants

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Removing one attachment of an exceptional projective line gives the stalk
presentation needed to differentiate a quotient with a unique zero on the chart. -/
@[blueprint "HodgeAtoms.Stack.exceptionalChartStalk"]
theorem exceptionalChartStalk {B Z : Scheme.{0}} (f : B ⟶ Spec (.of ℂ))
    (π : Z ⟶ B) [LocallyOfFiniteType π] [LocallyOfFiniteType (π ≫ f)]
    (p : Spec (.of ℂ) ⟶ B) [IsClosedImmersion p] (hp : p ≫ f = 𝟙 _)
    [IsNoetherian (pullback π p)] :
    let Y := pullback π p
    let k := pullback.fst π p
    ∀ (E : Set Y) (hE : E ∈ irreducibleComponents Y)
      (e : Y.irreducibleComponent E hE ≅ projectiveLine ℂ)
      (_ : e.hom ≫ (projectiveLine ℂ ↘ Spec (.of ℂ)) =
        Y.irreducibleComponentι E hE ≫ pullback.snd π p)
      (q : Y) (_ : q ∈ E) (_ : IsClosed ({q} : Set Y))
      (y : Y) (_ : y ∈ E \ {q}) (_ : y ∈ Y.irreducibleComponentOpen E)
      (W : Z.Opens) (h : Γ(Z, W)) (_ : ∀ a ∈ E \ {q}, k a ∈ W)
      (_ : ∃! a : Y, a ∈ E \ {q} ∧ k a ∉ Z.basicOpen h)
      (z : Z) (_ : k y = z) (hzW : z ∈ W) (_ : IsClosed ({z} : Set Z))
      [IsDomain (B.presheaf.stalk (π z))] [IsDiscreteValuationRing (B.presheaf.stalk (π z))],
      letI := (π.stalkMap z).hom.toAlgebra
      let A : Type := B.presheaf.stalk (π z)
      let R : Type := Z.presheaf.stalk z
      let H : R := Z.presheaf.germ W z hzW h
         ∃ (S : Type) (_ : CommRing S) (_ : Nontrivial S) (_ : Algebra (Polynomial ℂ) S)
           (M : Submonoid (Polynomial ℂ)) (_ : IsLocalization M S)
           (i : ℂ →+* A) (ε : R →+* ℂ) (_ : IsLocalHom ε),
           (ε.comp (algebraMap A R)).comp i = RingHom.id ℂ ∧
           ∃ (ρ : R →+* S) (_ : IsLocalHom ρ), Function.Surjective ρ ∧
             (ρ.comp (algebraMap A R)).comp i = (algebraMap (Polynomial ℂ) S).comp Polynomial.C ∧
             ∃ b : A, RingHom.ker ρ = Ideal.span {algebraMap A R b} ∧
             ∃ (q : Polynomial ℂ) (a : ℂ), (∀ z : ℂ, q.eval z = 0 ↔ z = a) ∧
               ρ H = algebraMap (Polynomial ℂ) S q := by
  intro Y k E hE e he q hq hqc y hy hyo W h hw hzero z hz hzW hzc hdom hdvr
  let ι := Y.irreducibleComponentι E hE
  have hr : Set.range ι = E := Stacks.AlgebraicGeometry.range_irreducibleComponentι Y E hE
  obtain ⟨j, hj, hjb, hjr⟩ := existsComponentChartAway ι (pullback.snd π p) e he q
    (hr.symm ▸ hq) hqc
  let g := j ≫ ι
  have hrg : Set.range g = E \ {q} := hjr.trans (by rw [hr])
  obtain ⟨t, rfl⟩ := (show y ∈ Set.range g from hrg.symm ▸ hy)
  subst z
  have hbij : Function.Bijective (g.stalkMap t).hom := by
    obtain ⟨a, ha, hba⟩ := Stacks.AlgebraicGeometry.exists_bijective_stalkMap_irreducibleComponentι
      Y E hE (g t) hyo
    have hat : a = j t := ι.injective ha
    subst a
    dsimp only [g]
    rw [Scheme.Hom.stalkMap_comp]
    exact (ConcreteCategory.bijective_of_isIso (j.stalkMap t)).comp hba
  let l := g ≫ k
  have hl : l ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))) := by
    change (g ≫ pullback.fst π p) ≫ π ≫ f = _
    rw [Category.assoc, pullback.condition_assoc, hp, Category.comp_id]
    exact (Category.assoc j ι _).trans hjb
  have hmem (a) : g a ∈ E \ {q} := hrg ▸ Set.mem_range_self a
  have hlw : ⊤ ≤ l ⁻¹ᵁ W := fun a _ ↦ hw _ (hmem a)
  have hlz : ∃! a, l a ∉ Z.basicOpen h := by
    obtain ⟨a, ha, ha'⟩ := hzero
    obtain ⟨b, rfl⟩ := (show a ∈ Set.range g from hrg.symm ▸ ha.1)
    exact ⟨b, ha.2, fun c hc ↦ g.injective (ha' _ ⟨hmem c, hc⟩)⟩
  obtain ⟨P, a, hP, hval⟩ := polynomialChartSingleZero l hlw h hlz
  obtain ⟨i, ε, hε, hi, hc⟩ := polynomialChartStalkConstants f π l hl t hzc
  obtain ⟨hs, hk⟩ := polynomialChartStalkKernel π p g t hbij
  have : IsDomain (B.presheaf.stalk (π (l t))) := hdom
  have : IsDiscreteValuationRing (B.presheaf.stalk (π (l t))) := hdvr
  obtain ⟨b, hb⟩ := IsDiscreteValuationRing.exists_irreducible (B.presheaf.stalk (π (l t)))
  erw [hb.maximalIdeal_eq, Ideal.map_span, Set.image_singleton] at hk
  let S := (Spec (.of (Polynomial ℂ))).presheaf.stalk t
  let alg : Algebra (Polynomial ℂ) S := StructureSheaf.stalkAlgebra (Polynomial ℂ) t
  have hlocal {T : Scheme.{0}} (r : T ⟶ Z) (x : T) : IsLocalHom (r.stalkMap x).hom :=
    inferInstance
  have : t.asIdeal.IsPrime := t.isPrime
  have loc : IsLocalization t.asIdeal.primeCompl S := StructureSheaf.IsLocalization.to_stalk (Polynomial ℂ) t
  exact ⟨S, inferInstance, inferInstance, alg, t.asIdeal.primeCompl, loc, i, ε, hε, hi,
    (l.stalkMap t).hom, hlocal l t, hs, RingHom.ext hc, b, hk, P, a, hP, hval t⟩

end HodgeAtoms.Stack
