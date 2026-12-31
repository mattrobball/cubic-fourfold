module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_mark_contraction

public section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A point off the markings in a given set has a neighbourhood missing those markings. -/
theorem exists_open_avoiding_markings {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (G : PrestableMap q n) (y : G.curve.total) (P : Fin n → Prop)
    (hy : ∀ k, P k → y ∉ Set.range (G.curve.marking k)) :
    ∃ W : G.curve.total.Opens, y ∈ W ∧ ∀ k, P k → ∀ s, G.curve.marking k s ∉ W := by
  have : IsProper G.curve.toBase := G.curve.prestableFamily.toIsProper
  have hcl : ∀ k, IsClosed (Set.range (G.curve.marking k)) := by
    intro k
    have : IsClosedImmersion (G.curve.marking k ≫ G.curve.toBase) := by
      rw [G.curve.marking_comp_toBase k]
      infer_instance
    have : IsClosedImmersion (G.curve.marking k) :=
      IsClosedImmersion.of_comp (G.curve.marking k) G.curve.toBase
    exact (G.curve.marking k).isClosedEmbedding.isClosed_range
  have hopen : IsOpen (⋂ k ∈ {k | P k}, (Set.range (G.curve.marking k))ᶜ) :=
    (Set.toFinite _).isOpen_biInter fun k _ => (hcl k).isOpen_compl
  refine ⟨⟨_, hopen⟩, ?_, ?_⟩
  · exact Set.mem_iInter₂.mpr fun k hk => hy k hk
  · intro k hk s hs
    have := Set.mem_iInter₂.mp hs k hk
    exact this (Set.mem_range_self s)

/-- A scheme mapping to the preimage of a neighbourhood missing a marking is empty if it would
carry the marking. -/
theorem isEmpty_of_marking_not_mem {S Y X : Scheme.{u}} {r : X ⟶ Y} {x : S ⟶ X} {W : Y.Opens}
    (hW : ∀ s, r (x s) ∉ W) {Z : Scheme.{u}} (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme)
    (h : a ≫ (r ⁻¹ᵁ W).ι = z ≫ x) : IsEmpty Z := by
  refine ⟨fun t => hW (z t) ?_⟩
  have e : (r ⁻¹ᵁ W).ι (a t) = x (z t) := by
    change (a ≫ (r ⁻¹ᵁ W).ι) t = (z ≫ x) t
    rw [h]
  rw [← e]
  exact (a t).2

/-- Two morphisms out of an empty scheme are equal. -/
theorem hom_eq_of_isEmpty {Z T : Scheme.{u}} [IsEmpty Z] (f g : Z ⟶ T) : f = g :=
  isInitialOfIsEmpty.hom_ext f g

/-- Preservation of a section by an isomorphism over `W` restricts to smaller opens. -/
theorem preserve_restrict {S Y X X' : Scheme.{u}} {r : X ⟶ Y} {r' : X' ⟶ Y} {W W' : Y.Opens}
    (h : W' ≤ W) (e : (r ⁻¹ᵁ W).toScheme ≅ (r' ⁻¹ᵁ W).toScheme)
    (e' : (r ⁻¹ᵁ W').toScheme ≅ (r' ⁻¹ᵁ W').toScheme)
    (hcomp : e'.hom ≫ (r' ⁻¹ᵁ W').ι = X.homOfLE (r.preimage_mono h) ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι)
    {x : S ⟶ X} {x' : S ⟶ X'}
    (hx : ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
      a ≫ (r ⁻¹ᵁ W).ι = z ≫ x → a ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι = z ≫ x')
    ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W').toScheme)
    (ha : a ≫ (r ⁻¹ᵁ W').ι = z ≫ x) : a ≫ e'.hom ≫ (r' ⁻¹ᵁ W').ι = z ≫ x' := by
  have := hx z (a ≫ X.homOfLE (r.preimage_mono h)) (by
    rw [Category.assoc, X.homOfLE_ι]
    exact ha)
  calc a ≫ e'.hom ≫ (r' ⁻¹ᵁ W').ι = a ≫ (e'.hom ≫ (r' ⁻¹ᵁ W').ι) := rfl
    _ = a ≫ (X.homOfLE (r.preimage_mono h) ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι) := by rw [hcomp]
    _ = (a ≫ X.homOfLE (r.preimage_mono h)) ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι := (Category.assoc _ _ _).symm
    _ = z ≫ x' := this

/-- **Local existence from partial preservation.** An isomorphism over a neighbourhood of a point
which preserves the first marking, and the markings in a set `P` whose complement misses the
point, can be shrunk to one preserving all markings. -/
theorem exists_local_of_preserve_some {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F F' : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total} {r' : F'.curve.total ⟶ G.curve.total}
    (hmarks : ∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i)
    (y : G.curve.total) (P : Fin n → Prop)
    (hy : ∀ k, ¬ P k → y ∉ Set.range (G.curve.marking k))
    {W₁ : G.curve.total.Opens} (hyW₁ : y ∈ W₁)
    (e : (r ⁻¹ᵁ W₁).toScheme ≅ (r' ⁻¹ᵁ W₁).toScheme) (he : e.hom ≫ (r' ∣_ W₁) = (r ∣_ W₁))
    (h0 : ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W₁).toScheme),
      a ≫ (r ⁻¹ᵁ W₁).ι = z ≫ F.curve.marking 0 →
        a ≫ e.hom ≫ (r' ⁻¹ᵁ W₁).ι = z ≫ F'.curve.marking 0)
    (hP : ∀ k, P k → ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W₁).toScheme),
      a ≫ (r ⁻¹ᵁ W₁).ι = z ≫ F.curve.marking k.succ →
        a ≫ e.hom ≫ (r' ⁻¹ᵁ W₁).ι = z ≫ F'.curve.marking k.succ) :
    ∃ W : G.curve.total.Opens, y ∈ W ∧
      ∃ e : (r ⁻¹ᵁ W).toScheme ≅ (r' ⁻¹ᵁ W).toScheme,
        e.hom ≫ (r' ∣_ W) = (r ∣_ W) ∧
        ∀ (j : Fin (n + 1)) ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
          a ≫ (r ⁻¹ᵁ W).ι = z ≫ F.curve.marking j →
            a ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι = z ≫ F'.curve.marking j := by
  obtain ⟨Wa, hyWa, hWa⟩ := exists_open_avoiding_markings G y (fun k => ¬ P k) hy
  obtain ⟨e', he', hcomp⟩ := exists_iso_over_restrict (inf_le_left : W₁ ⊓ Wa ≤ W₁) e he
  refine ⟨W₁ ⊓ Wa, ⟨hyW₁, hyWa⟩, e', he', fun j => ?_⟩
  refine Fin.cases ?_ (fun k => ?_) j
  · exact preserve_restrict inf_le_left e e' hcomp h0
  · intro Z z a ha
    by_cases hk : P k
    · exact preserve_restrict inf_le_left e e' hcomp (hP k hk) z a ha
    · have : IsEmpty Z := by
        refine isEmpty_of_marking_not_mem (x := F.curve.marking k.succ) (fun s hmem => ?_) z a ha
        have hrs : r (F.curve.marking k.succ s) = G.curve.marking k s := by
          change (F.curve.marking k.succ ≫ r) s = _
          rw [hmarks k]
        rw [hrs] at hmem
        exact hWa k hk s hmem.2
      exact hom_eq_of_isEmpty _ _

/-- An automorphism of the preimage of `W` over `W` is the identity when the restriction of the
morphism to `W` is an isomorphism. -/
theorem eq_id_of_isIso_morphismRestrict {Y X : Scheme.{u}} {r : X ⟶ Y} {W : Y.Opens}
    [IsIso (r ∣_ W)] (σ : (r ⁻¹ᵁ W).toScheme ≅ (r ⁻¹ᵁ W).toScheme)
    (hσ : σ.hom ≫ (r ∣_ W) = (r ∣_ W)) : σ.hom = 𝟙 _ := by
  rw [← cancel_mono (r ∣_ W), Category.id_comp]
  exact hσ

/-- Rigidity over a smaller open implies that an automorphism over a larger open restricts to the
identity there. -/
theorem homOfLE_comp_eq_of_rigid {S Y X : Scheme.{u}} {r : X ⟶ Y} {ι : Type*}
    (p : ι → (S ⟶ X)) {W W' : Y.Opens} (h : W' ≤ W)
    (σ : (r ⁻¹ᵁ W).toScheme ≅ (r ⁻¹ᵁ W).toScheme) (hσ : σ.hom ≫ (r ∣_ W) = r ∣_ W)
    (hp : ∀ (i : ι) ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
      a ≫ (r ⁻¹ᵁ W).ι = z ≫ p i → a ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι = z ≫ p i)
    (hrig : ∀ σ' : (r ⁻¹ᵁ W').toScheme ≅ (r ⁻¹ᵁ W').toScheme, σ'.hom ≫ (r ∣_ W') = r ∣_ W' →
      (∀ (i : ι) ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W').toScheme),
        a ≫ (r ⁻¹ᵁ W').ι = z ≫ p i → a ≫ σ'.hom ≫ (r ⁻¹ᵁ W').ι = z ≫ p i) → σ'.hom = 𝟙 _) :
    X.homOfLE (r.preimage_mono h) ≫ σ.hom = X.homOfLE (r.preimage_mono h) := by
  obtain ⟨e', he', hcomp⟩ := exists_iso_over_restrict h σ hσ
  have hid : e'.hom = 𝟙 _ := hrig e' he' (fun i Z z a ha =>
    preserve_restrict h σ e' hcomp (hp i) z a ha)
  rw [← cancel_mono (r ⁻¹ᵁ W).ι, Category.assoc, ← hcomp, hid, Category.id_comp,
    X.homOfLE_ι]

end HodgeAtoms
