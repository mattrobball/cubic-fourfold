module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.node_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.mark_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.one_root_localization_differential
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- At a special closed point `p` of the normalization of a component of a genus-zero prestable
curve, the pullback of a local coordinate function on the curve is a uniformizer on the
normalization, and the contraction of the extra marked point has the local form
`phi^# x = pi^# (nu^# x) * h`, where the relative
differential of `h` generates the relative differentials at `z`. -/
@[blueprint "HodgeAtoms.Stack.contraction_special_point_factor"]
theorem contraction_special_point_factor {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (G₀ : PrestableMap sY n) (hG₀ : GenusZero G₀.curve.toBase)
    (v : Set G₀.curve.total) (hv : v ∈ irreducibleComponents G₀.curve.total) :
    let g := G₀.curve.total.fromSpecResidueField hv.1.genericPoint
    let ν : g.normalization ⟶ G₀.curve.total := g.fromNormalization
    let a := ν ≫ G₀.curve.toBase
    let G := G₀.pullback a
    ∀ (F : PrestableMap (pullback.snd sY a) (n + 1)) (_hF : GenusZero F.curve.toBase)
      (r : F.curve.total ⟶ G.curve.total) (hbase : r ≫ G.curve.toBase = F.curve.toBase)
      (hδ : (F.curve.marking 0 ≫ r) ≫ G.curve.toBase = 𝟙 _)
      (_h0 : F.curve.marking 0 ≫ r ≫ pullback.fst G₀.curve.toBase a = ν)
      (_hdesc : extraMarkFiberDescription (Nat.le_add_left 1 n) F G (Iso.refl _) r hbase
        (F.curve.marking 0 ≫ r) hδ)
      (p : g.normalization) (_hp : IsClosed ({p} : Set g.normalization))
      (_hspec : ν p ∉ G₀.curve.toBase.smoothLocus ∨
        ∃ i : Fin n, ν p ∈ Set.range (G₀.curve.marking i)),
      let φ := r ≫ pullback.fst G₀.curve.toBase a
      let π := F.curve.toBase
      let z := F.curve.marking 0 p
      ∃ (U : G₀.curve.total.Opens) (x : Γ(G₀.curve.total, U)) (V : g.normalization.Opens)
        (hpV : p ∈ V) (hVU : V ≤ ν ⁻¹ᵁ U) (W : F.curve.total.Opens) (hzW : z ∈ W)
        (hWU : W ≤ φ ⁻¹ᵁ U) (hWV : W ≤ π ⁻¹ᵁ V) (h : Γ(F.curve.total, W)),
        Irreducible (g.normalization.presheaf.germ V p hpV (ν.appLE U V hVU x)) ∧
        φ.appLE U W hWU x = π.appLE V W hWV (ν.appLE U V hVU x) * h ∧
        (letI := (π.stalkMap z).hom.toAlgebra
         ∀ s : F.curve.total.presheaf.stalk z, ∃ c : F.curve.total.presheaf.stalk z,
          KaehlerDifferential.D (g.normalization.presheaf.stalk (π z)) _ s =
            c • KaehlerDifferential.D (g.normalization.presheaf.stalk (π z)) _
              (F.curve.total.presheaf.germ W z hzW h)) := by
  intro g ν a G F hF r hbase hδ h0 hdesc p hp hspec φ π z
  have e : ∃ (U : G₀.curve.total.Opens) (x : Γ(G₀.curve.total, U)) (V : g.normalization.Opens)
        (hpV : p ∈ V) (hVU : V ≤ ν ⁻¹ᵁ U) (W : F.curve.total.Opens) (hzW : z ∈ W)
        (hWU : W ≤ φ ⁻¹ᵁ U) (hWV : W ≤ π ⁻¹ᵁ V) (h : Γ(F.curve.total, W)),
        Irreducible (g.normalization.presheaf.germ V p hpV (ν.appLE U V hVU x)) ∧
        φ.appLE U W hWU x = π.appLE V W hWV (ν.appLE U V hVU x) * h ∧
        (letI := (π.stalkMap z).hom.toAlgebra
         let A : Type := g.normalization.presheaf.stalk (π z)
         let R : Type := F.curve.total.presheaf.stalk z
         let H : R := F.curve.total.presheaf.germ W z hzW h
         IsUnit H ∧
         ∃ (S : Type) (_ : CommRing S) (_ : Nontrivial S) (_ : Algebra (Polynomial ℂ) S)
           (M : Submonoid (Polynomial ℂ)) (_ : IsLocalization M S)
           (i : ℂ →+* A) (ε : R →+* ℂ) (_ : IsLocalHom ε),
           (ε.comp (algebraMap A R)).comp i = RingHom.id ℂ ∧
           ∃ (ρ : R →+* S) (_ : IsLocalHom ρ), Function.Surjective ρ ∧
             (ρ.comp (algebraMap A R)).comp i = (algebraMap (Polynomial ℂ) S).comp Polynomial.C ∧
             ∃ b : A, RingHom.ker ρ = Ideal.span {algebraMap A R b} ∧
             ∃ (q : Polynomial ℂ) (a : ℂ), (∀ z : ℂ, q.eval z = 0 ↔ z = a) ∧
               ρ H = algebraMap (Polynomial ℂ) S q) := by
    rcases hspec with hn | hm
    · exact contraction_factor_node sY n G₀ hG₀ v hv F hF r hbase hδ h0 hdesc p hp hn
    · exact contraction_factor_mark sY n G₀ hG₀ v hv F hF r hbase hδ h0 hdesc p hp hm
  obtain ⟨U, x, V, hpV, hVU, W, hzW, hWU, hWV, h, hx, he, hu, S, cS, nS, alg, M, loc,
    i, ε, leps, hi, ρ, lr, hs, hc, b, hk, q, a', ha, hh⟩ := e
  refine ⟨U, x, V, hpV, hVU, W, hzW, hWU, hWV, h, hx, he, ?_⟩
  let := (π.stalkMap z).hom.toAlgebra
  have := π.essFiniteType_stalkMap_toAlgebra z
  exact oneRootLocalizationDifferential M i ε hi ρ hs hc b hk _ hu q a' ha hh


end HodgeAtoms.Stack
