module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.InheritedTopology.Stack
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified
import StacksFrontier.CategoryTheory.FiberedInGroupoids.CostructuredArrowTerminalPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.fibred_groupoid_maps

/-!
# Extensions of chart maps are determined on a cover

Let `x₀` be an object over `T` of a category fibred in groupoids over schemes and `T ⟶ T'` a closed
immersion with nilpotent ideal. Two natural ways to extend the maps from restrictions of `x₀` to charts
from `T` to `T'` are equal as soon as they are equal for one chart around each point of `T'`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open Stacks.CategoryTheory

namespace HodgeAtoms

universe u v₂ u₂

/-- Two morphisms of schemes that agree on an étale neighbourhood of every point are equal. -/
private theorem eq_of_etale_neighbourhoods {W Z : Scheme.{u}} (f g : W ⟶ Z)
    (h : ∀ y : W, ∃ (V : Scheme.{u}) (μ : V ⟶ W), Etale μ ∧ y ∈ Set.range μ ∧ μ ≫ f = μ ≫ g) :
    f = g := by
  choose V μ he hy hm using h
  have hP : IsZariskiLocalAtSource @Etale := HasRingHomProperty.instIsZariskiLocalAtSource
  have h₁ : Etale (Sigma.desc μ) := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) he
  have h₂ : Surjective (Sigma.desc μ) := ⟨fun y => by
    obtain ⟨z, hz⟩ := hy y
    refine ⟨Sigma.ι V y z, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc, hz]⟩
  have h₃ : Epi (Sigma.desc μ) := Flat.epi_of_flat_of_surjective _
  rw [← cancel_epi (Sigma.desc μ)]
  apply Sigma.hom_ext
  intro y
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, hm]

variable {𝒳 : Type u₂} [Category.{v₂} 𝒳] {p : 𝒳 ⥤ Scheme.{u}}

/-- Let `x₀` be an object over `T` of a category fibred in groupoids over schemes, `i : T ⟶ T'` a closed
immersion with nilpotent ideal, and call the objects satisfying `P` charts. Suppose that two maps from one
object to charts factor étale locally through one chart which is étale over the first (`hov`). Let `Φ`
and `Φ'` extend the map `W ⟶ v` of every morphism from a restriction `x₀|W` to a chart `v` to the scheme
`W'` étale over `T'` with restriction `W`, naturally. If every point of `T'` is in the image of one `W'`
on which `Φ` and `Φ'` agree for one chart, then `Φ` and `Φ'` agree everywhere. -/
theorem chart_maps_eq_of_cover (hg : Functor.IsFiberedInGroupoids p)
    {x₀ : 𝒳} {T' : Scheme.{u}} (i : p.obj x₀ ⟶ T') [IsClosedImmersion i]
    (hi : IsNilpotent (Scheme.Hom.ker i)) (P : 𝒳 → Prop)
    (hov : ∀ ⦃r v₁ v₂ : 𝒳⦄ (c₁ : r ⟶ v₁) (c₂ : r ⟶ v₂), P v₁ → P v₂ → ∀ y : p.obj r,
      ∃ (s v : 𝒳) (m : s ⟶ r) (c : s ⟶ v) (n₁ : v ⟶ v₁) (n₂ : v ⟶ v₂), P v ∧
        IsAffine (p.obj s) ∧ Etale (p.map m) ∧ Etale (p.map n₁) ∧ y ∈ Set.range (p.map m) ∧
        c ≫ n₁ = m ≫ c₁ ∧ c ≫ n₂ = m ≫ c₂)
    (Φ Φ' : ∀ ⦃r v : 𝒳⦄ ⦃W' : Scheme.{u}⦄ (a : r ⟶ x₀) (_ : r ⟶ v) (j : p.obj r ⟶ W')
      (e : W' ⟶ T'), Etale e → P v → IsPullback j (p.map a) e i → (W' ⟶ p.obj v))
    (hΦ : ∀ ⦃r v : 𝒳⦄ ⦃W' : Scheme.{u}⦄ (a : r ⟶ x₀) (c : r ⟶ v) (j : p.obj r ⟶ W')
      (e : W' ⟶ T') (hE : Etale e) (hv : P v) (h : IsPullback j (p.map a) e i),
      j ≫ Φ a c j e hE hv h = p.map c)
    (hΦ' : ∀ ⦃r v : 𝒳⦄ ⦃W' : Scheme.{u}⦄ (a : r ⟶ x₀) (c : r ⟶ v) (j : p.obj r ⟶ W')
      (e : W' ⟶ T') (hE : Etale e) (hv : P v) (h : IsPullback j (p.map a) e i),
      j ≫ Φ' a c j e hE hv h = p.map c)
    (hnat : ∀ ⦃r v : 𝒳⦄ ⦃W' : Scheme.{u}⦄ (a : r ⟶ x₀) (c : r ⟶ v) (j : p.obj r ⟶ W')
      (e : W' ⟶ T') (hE : Etale e) (hv : P v) (h : IsPullback j (p.map a) e i)
      ⦃r₁ v₁ : 𝒳⦄ ⦃W₁' : Scheme.{u}⦄ (a₁ : r₁ ⟶ x₀) (c₁ : r₁ ⟶ v₁) (j₁ : p.obj r₁ ⟶ W₁')
      (e₁ : W₁' ⟶ T') (hE₁ : Etale e₁) (hv₁ : P v₁) (h₁ : IsPullback j₁ (p.map a₁) e₁ i)
      (m : r₁ ⟶ r) (n : v₁ ⟶ v) (μ : W₁' ⟶ W'), m ≫ a = a₁ → m ≫ c = c₁ ≫ n →
      j₁ ≫ μ = p.map m ≫ j → μ ≫ e = e₁ →
        μ ≫ Φ a c j e hE hv h = Φ a₁ c₁ j₁ e₁ hE₁ hv₁ h₁ ≫ p.map n)
    (hnat' : ∀ ⦃r v : 𝒳⦄ ⦃W' : Scheme.{u}⦄ (a : r ⟶ x₀) (c : r ⟶ v) (j : p.obj r ⟶ W')
      (e : W' ⟶ T') (hE : Etale e) (hv : P v) (h : IsPullback j (p.map a) e i)
      ⦃r₁ v₁ : 𝒳⦄ ⦃W₁' : Scheme.{u}⦄ (a₁ : r₁ ⟶ x₀) (c₁ : r₁ ⟶ v₁) (j₁ : p.obj r₁ ⟶ W₁')
      (e₁ : W₁' ⟶ T') (hE₁ : Etale e₁) (hv₁ : P v₁) (h₁ : IsPullback j₁ (p.map a₁) e₁ i)
      (m : r₁ ⟶ r) (n : v₁ ⟶ v) (μ : W₁' ⟶ W'), m ≫ a = a₁ → m ≫ c = c₁ ≫ n →
      j₁ ≫ μ = p.map m ≫ j → μ ≫ e = e₁ →
        μ ≫ Φ' a c j e hE hv h = Φ' a₁ c₁ j₁ e₁ hE₁ hv₁ h₁ ≫ p.map n)
    (hcov : ∀ y : T', ∃ (r v : 𝒳) (W' : Scheme.{u}) (a : r ⟶ x₀) (c : r ⟶ v) (j : p.obj r ⟶ W')
      (e : W' ⟶ T') (hE : Etale e) (hv : P v) (h : IsPullback j (p.map a) e i),
      y ∈ Set.range e ∧ Φ a c j e hE hv h = Φ' a c j e hE hv h)
    ⦃r v : 𝒳⦄ ⦃W' : Scheme.{u}⦄ (a : r ⟶ x₀) (c : r ⟶ v) (j : p.obj r ⟶ W') (e : W' ⟶ T')
    (hE : Etale e) (hv : P v) (h : IsPullback j (p.map a) e i) :
    Φ a c j e hE hv h = Φ' a c j e hE hv h := by
  refine eq_of_etale_neighbourhoods _ _ fun y₁ => ?_
  have hisurj : Surjective i := surjective_of_isNilpotent_ker i hi
  obtain ⟨r₀, v₀, W₀, a₀, c₀, j₀, e₀, hE₀, hv₀, h₀, ⟨w₀, hw₀⟩, heq⟩ := hcov (e y₁)
  have hjs : Surjective j := MorphismProperty.of_isPullback (P := @Surjective) h.flip hisurj
  have hjs₀ : Surjective j₀ := MorphismProperty.of_isPullback (P := @Surjective) h₀.flip hisurj
  have haE : Etale (p.map a) := MorphismProperty.of_isPullback (P := @Etale) h hE
  have haE₀ : Etale (p.map a₀) := MorphismProperty.of_isPullback (P := @Etale) h₀ hE₀
  obtain ⟨t₁, ht₁⟩ := hjs.surj y₁
  obtain ⟨t₀, ht₀⟩ := hjs₀.surj w₀
  have ht : p.map a t₁ = p.map a₀ t₀ := by
    refine i.isClosedEmbedding.injective ?_
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← h.w, ← h₀.w, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply, ht₁, ht₀, hw₀]
  obtain ⟨z, hz₁, hz₀⟩ := Scheme.Pullback.exists_preimage_pullback t₁ t₀ ht
  obtain ⟨r₂, hr₂, m₁, hm₁⟩ := hg.exists_lift_eqToHom r (pullback.fst (p.map a) (p.map a₀))
  obtain ⟨m₀, hm₀, hm₀'⟩ := exists_fill hg a₀ (m₁ ≫ a)
    (eqToHom hr₂ ≫ pullback.snd (p.map a) (p.map a₀))
    (by rw [Category.assoc, ← pullback.condition, p.map_comp, hm₁, Category.assoc])
  obtain ⟨s, v₂, m, c₂, n₀, n₁, hv₂, hA, hEm, hEn, ⟨y₃, hy₃⟩, hn₀, hn₁⟩ :=
    hov (m₀ ≫ c₀) (m₁ ≫ c) hv₀ hv ((eqToHom hr₂.symm) z)
  have hEm₁ : Etale (p.map m₁) := by
    rw [hm₁]
    infer_instance
  have hEma : Etale (p.map (m ≫ m₁ ≫ a)) := by
    rw [p.map_comp, p.map_comp]
    infer_instance
  obtain ⟨V, e', j', hA', hE', hsq⟩ :=
    exists_affine_etale_thickening i hi (p.map (m ≫ m₁ ≫ a)) hEma hA
  obtain ⟨μ₁, hμ₁, hμ₁e⟩ := exists_etale_thickening_map hi hE' hE hsq h (p.map (m ≫ m₁))
    (by rw [← p.map_comp, Category.assoc])
  obtain ⟨μ₀, hμ₀, hμ₀e⟩ := exists_etale_thickening_map hi hE' hE₀ hsq h₀ (p.map (m ≫ m₀))
    (by rw [← p.map_comp, Category.assoc, hm₀'])
  have hj' : Surjective j' := MorphismProperty.of_isPullback (P := @Surjective) hsq.flip hisurj
  have key : Φ (m ≫ m₁ ≫ a) c₂ j' e' hE' hv₂ hsq = Φ' (m ≫ m₁ ≫ a) c₂ j' e' hE' hv₂ hsq := by
    refine ext_of_surjective_of_formallyUnramified (p.map n₀) ?_ j' ?_
    · rw [← hnat a₀ c₀ j₀ e₀ hE₀ hv₀ h₀ (m ≫ m₁ ≫ a) c₂ j' e' hE' hv₂ hsq (m ≫ m₀) n₀ μ₀
          (by rw [Category.assoc, hm₀']) (by rw [Category.assoc, hn₀]) hμ₀ hμ₀e, heq,
        hnat' a₀ c₀ j₀ e₀ hE₀ hv₀ h₀ (m ≫ m₁ ≫ a) c₂ j' e' hE' hv₂ hsq (m ≫ m₀) n₀ μ₀
          (by rw [Category.assoc, hm₀']) (by rw [Category.assoc, hn₀]) hμ₀ hμ₀e]
    · rw [hΦ, hΦ']
  refine ⟨V, μ₁, ?_, ⟨j' y₃, ?_⟩, ?_⟩
  · have h' : Etale (μ₁ ≫ e) := by rw [hμ₁e]; exact hE'
    exact MorphismProperty.of_postcomp (W := @Etale) μ₁ e hE h'
  · rw [← Scheme.Hom.comp_apply, hμ₁, p.map_comp, Category.assoc, Scheme.Hom.comp_apply, hy₃,
      ← ht₁, ← hz₁, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hm₁]
    simp
  · rw [hnat a c j e hE hv h (m ≫ m₁ ≫ a) c₂ j' e' hE' hv₂ hsq (m ≫ m₁) n₁ μ₁
        (by rw [Category.assoc]) (by rw [Category.assoc, hn₁]) hμ₁ hμ₁e, key,
      hnat' a c j e hE hv h (m ≫ m₁ ≫ a) c₂ j' e' hE' hv₂ hsq (m ≫ m₁) n₁ μ₁
        (by rw [Category.assoc]) (by rw [Category.assoc, hn₁]) hμ₁ hμ₁e]

end HodgeAtoms
