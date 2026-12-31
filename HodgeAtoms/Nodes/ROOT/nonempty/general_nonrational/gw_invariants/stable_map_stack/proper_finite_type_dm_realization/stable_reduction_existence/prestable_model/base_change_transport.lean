module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Fibers
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Sections
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.PseudoCoherentThree.DerivedChowBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.finite_projective_line_aut»

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- base change of a morphism over the base is a pullback square -/
theorem comparison_isPullback {S₀ S₁ X₀ X₁ P₀ P₁ : Scheme.{u}} {k : S₁ ⟶ S₀}
    {c₀ : X₀ ⟶ S₀} {c₁ : X₁ ⟶ S₁} {r : X₁ ⟶ X₀} (hX : IsPullback r c₁ c₀ k)
    {q₀ : P₀ ⟶ S₀} {q₁ : P₁ ⟶ S₁} {π : P₁ ⟶ P₀} (hP : IsPullback π q₁ q₀ k)
    {ν₀ : P₀ ⟶ X₀} (h₀ : ν₀ ≫ c₀ = q₀) {ν₁ : P₁ ⟶ X₁} (h₁ : ν₁ ≫ c₁ = q₁)
    (hr : ν₁ ≫ r = π ≫ ν₀) : IsPullback π ν₁ ν₀ r :=
  IsPullback.of_bot (by rw [h₀, h₁]; exact hP) hr.symm hX

theorem comparison_restrict_isOpenImmersion {S₀ S₁ X₀ X₁ P₀ P₁ : Scheme.{u}} {k : S₁ ⟶ S₀}
    [Flat k] {c₀ : X₀ ⟶ S₀} {c₁ : X₁ ⟶ S₁} [LocallyOfFinitePresentation c₀]
    [LocallyOfFinitePresentation c₁] {r : X₁ ⟶ X₀} (hX : IsPullback r c₁ c₀ k)
    {π : P₁ ⟶ P₀} {ν₀ : P₀ ⟶ X₀} {ν₁ : P₁ ⟶ X₁} (sq : IsPullback π ν₁ ν₀ r)
    (h : IsOpenImmersion (ν₀ ∣_ c₀.smoothLocus)) : IsOpenImmersion (ν₁ ∣_ c₁.smoothLocus) := by
  rw [Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback hX (Or.inr ‹_›)]
  exact Stacks.AlgebraicGeometry.of_isPullback_morphismRestrict @IsOpenImmersion sq _ h

/-- a point over the value of a section lies on the base-changed section -/
theorem exists_section_through {S₀ S₁ P₀ P₁ : Scheme.{u}} {k : S₁ ⟶ S₀}
    {q₀ : P₀ ⟶ S₀} {q₁ : P₁ ⟶ S₁} {π : P₁ ⟶ P₀} (hP : IsPullback π q₁ q₀ k)
    (p₀ : S₀ ⟶ P₀) (hp₀ : p₀ ≫ q₀ = 𝟙 _) (y : P₁) (hy : π y ∈ Set.range p₀) :
    ∃ p₁ : S₁ ⟶ P₁, p₁ ≫ q₁ = 𝟙 _ ∧ p₁ ≫ π = k ≫ p₀ ∧ y ∈ Set.range p₁ := by
  let p₁ : S₁ ⟶ P₁ := hP.lift (k ≫ p₀) (𝟙 _) (by rw [Category.assoc, hp₀]; simp)
  have h1 : p₁ ≫ π = k ≫ p₀ := hP.lift_fst _ _ _
  have h2 : p₁ ≫ q₁ = 𝟙 _ := hP.lift_snd _ _ _
  have sq : IsPullback p₁ k π p₀ :=
    IsPullback.of_right (h₁₂ := q₁) (h₂₂ := q₀) (v₁₃ := k)
      (by rw [h2, hp₀]; exact IsPullback.of_horiz_isIso ⟨by simp⟩) h1 hP.flip
  obtain ⟨s, hs⟩ := hy
  obtain ⟨t, ht, -⟩ := Scheme.exists_preimage_of_isPullback sq y s hs.symm
  exact ⟨p₁, h2, h1, t, ht⟩

/-- base change of a model along a commuting square of bases -/
theorem exists_model_baseChange {R K R' K' : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
    [IsFractionRing R K]
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Field K'] [Algebra R' K']
    [IsFractionRing R' K']
    {C C' : Scheme.{u}} {toK : C ⟶ Spec (.of K)} {toK' : C' ⟶ Spec (.of K')}
    (M : TauCeti.Model R K C toK) (kR : Spec (.of R') ⟶ Spec (.of R))
    (kK : Spec (.of K') ⟶ Spec (.of K))
    (w : kK ≫ Spec.map (CommRingCat.ofHom (algebraMap R K)) =
      Spec.map (CommRingCat.ofHom (algebraMap R' K')) ≫ kR)
    {c : C' ⟶ C} (hc : IsPullback c toK' toK kK) :
    ∃ (M' : TauCeti.Model R' K' C' toK') (v : M'.total ⟶ M.total),
      IsPullback v M'.toBase M.toBase kR ∧ M'.genericι ≫ v = c ≫ M.genericι := by
  have := M.flat
  have := M.locallyOfFinitePresentation
  have := M.quasiCompact
  have := M.quasiSeparated
  have h0 := hc.paste_horiz M.isPullback_genericι
  let j : C' ⟶ pullback M.toBase kR := pullback.lift (c ≫ M.genericι)
    (toK' ≫ Spec.map (CommRingCat.ofHom (algebraMap R' K'))) (by
      rw [h0.w, w, Category.assoc])
  have hj : IsPullback j toK' (pullback.snd M.toBase kR)
      (Spec.map (CommRingCat.ofHom (algebraMap R' K'))) :=
    IsPullback.of_right (by
      rw [pullback.lift_fst, ← w]
      exact h0) (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  let e : (TauCeti.Model.ofIsPullback _ hj).total ≅ pullback M.toBase kR :=
    eqToIso (TauCeti.Model.ofIsPullback_total _ hj)
  refine ⟨TauCeti.Model.ofIsPullback _ hj, e.hom ≫ pullback.fst _ _, ?_, ?_⟩
  · exact (IsPullback.of_hasPullback M.toBase kR).of_iso e.symm (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp) (by simp [e]) (by simp) (by simp)
  · simp [e, j]

theorem comparison_injective {X₀ X₁ P₀ P₁ : Scheme.{u}} {r : X₁ ⟶ X₀} {π : P₁ ⟶ P₀}
    {ι : Type*} {ν₀ : ι → (P₀ ⟶ X₀)} {ν₁ : ι → (P₁ ⟶ X₁)} (w : ∀ i, ν₁ i ≫ r = π ≫ ν₀ i)
    (U : X₀.Opens)
    (hinj : ∀ i i' y y', ν₀ i y = ν₀ i' y' → ν₀ i y ∈ U → i = i' ∧ y = y')
    (hopen : ∀ i, IsOpenImmersion (ν₁ i ∣_ (r ⁻¹ᵁ U)))
    (i i' : ι) (y y' : P₁) (h : ν₁ i y = ν₁ i' y') (hs : ν₁ i y ∈ r ⁻¹ᵁ U) :
    i = i' ∧ y = y' := by
  have e (i : ι) (y : P₁) : r (ν₁ i y) = ν₀ i (π y) := by
    rw [← Scheme.Hom.comp_apply, w, Scheme.Hom.comp_apply]
  obtain ⟨rfl, -⟩ := hinj i i' (π y) (π y') (by rw [← e, ← e, h]) (by rw [← e]; exact hs)
  refine ⟨rfl, ?_⟩
  have := hopen i
  let a : (ν₁ i ⁻¹ᵁ (r ⁻¹ᵁ U)).toScheme := ⟨y, hs⟩
  let b : (ν₁ i ⁻¹ᵁ (r ⁻¹ᵁ U)).toScheme := ⟨y', by
    change ν₁ i y' ∈ r ⁻¹ᵁ U
    rw [← h]; exact hs⟩
  have hab : (ν₁ i ∣_ (r ⁻¹ᵁ U)) a = (ν₁ i ∣_ (r ⁻¹ᵁ U)) b := by
    apply (r ⁻¹ᵁ U).ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, morphismRestrict_ι]
    exact h
  exact congrArg Subtype.val ((ν₁ i ∣_ (r ⁻¹ᵁ U)).isOpenEmbedding.injective hab)

theorem comparison_surjective {X₀ X₁ P₀ P₁ : Scheme.{u}} {r : X₁ ⟶ X₀} {π : P₁ ⟶ P₀}
    {ι : Type*} {ν₀ : ι → (P₀ ⟶ X₀)} {ν₁ : ι → (P₁ ⟶ X₁)}
    (sq : ∀ i, IsPullback π (ν₁ i) (ν₀ i) r) (h : ∀ x, ∃ i y, ν₀ i y = x) (x : X₁) :
    ∃ i y, ν₁ i y = x := by
  obtain ⟨i, y, hy⟩ := h (r x)
  obtain ⟨z, -, hz⟩ := Scheme.exists_preimage_of_isPullback (sq i) y x hy
  exact ⟨i, z, hz⟩

theorem special_section_descends {K L : Type u} [Field K] [Field L]
    {k : Spec (.of L) ⟶ Spec (.of K)} {X₀ X₁ P₀ P₁ : Scheme.{u}}
    {c₀ : X₀ ⟶ Spec (.of K)} {q₀ : P₀ ⟶ Spec (.of K)} {q₁ : P₁ ⟶ Spec (.of L)}
    {r : X₁ ⟶ X₀} {π : P₁ ⟶ P₀} (hP : IsPullback π q₁ q₀ k)
    {ν₀ : P₀ ⟶ X₀} (hν₀ : ν₀ ≫ c₀ = q₀) {ν₁ : P₁ ⟶ X₁} (w : ν₁ ≫ r = π ≫ ν₀)
    (U : X₀.Opens) (hinj : ∀ y y', ν₀ y = ν₀ y' → ν₀ y ∈ U → y = y')
    (hopen : IsOpenImmersion (ν₀ ∣_ U))
    (hbranch : ∀ y, ν₀ y ∉ U → ∃ p : Spec (.of K) ⟶ P₀, p ≫ q₀ = 𝟙 _ ∧ y ∈ Set.range p)
    {ι : Type*} (m₀ : ι → (Spec (.of K) ⟶ X₀)) (hm₀ : ∀ l, m₀ l ≫ c₀ = 𝟙 _)
    (hmU : ∀ l, Set.range (m₀ l) ⊆ U)
    (m₁ : ι → (Spec (.of L) ⟶ X₁)) (hm : ∀ l, m₁ l ≫ r = k ≫ m₀ l)
    (p' : Spec (.of L) ⟶ P₁) (hp' : p' ≫ q₁ = 𝟙 _)
    (hs : ¬ Set.range (p' ≫ ν₁) ⊆ (r ⁻¹ᵁ U : Set X₁) ∨ ∃ l, p' ≫ ν₁ = m₁ l) :
    ∃ p : Spec (.of K) ⟶ P₀, p ≫ q₀ = 𝟙 _ ∧ p' ≫ π = k ≫ p ∧
      (¬ Set.range (p ≫ ν₀) ⊆ (U : Set X₀) ∨ ∃ l, p ≫ ν₀ = m₀ l) := by
  let t : Spec (.of L) := IsLocalRing.closedPoint L
  have key : ∀ p : Spec (.of K) ⟶ P₀, p ≫ q₀ = 𝟙 _ → π (p' t) ∈ Set.range p →
      p' ≫ π = k ≫ p := by
    intro p hp hy
    obtain ⟨p₁, h1, h2, z, hz⟩ := exists_section_through hP p hp (p' t) hy
    have : p₁ = p' := eq_of_apply_closedPoint_eq_of_comp_eq_id h1 hp' (by
      rw [← hz]; exact congrArg p₁ (Subsingleton.elim _ _))
    rw [← this, h2]
  have e (y : P₁) : r (ν₁ y) = ν₀ (π y) := by
    rw [← Scheme.Hom.comp_apply, w, Scheme.Hom.comp_apply]
  rcases hs with hs | ⟨l, hl⟩
  · have hn : ν₀ (π (p' t)) ∉ U := by
      intro hmem
      apply hs
      rintro _ ⟨z, rfl⟩
      obtain rfl : z = t := Subsingleton.elim _ _
      change r (ν₁ (p' t)) ∈ U
      exact (e (p' t)).symm ▸ hmem
    obtain ⟨p, hp, z, hz⟩ := hbranch _ hn
    refine ⟨p, hp, key p hp ⟨z, hz⟩, Or.inl fun h => hn ?_⟩
    rw [← hz]
    exact h ⟨z, rfl⟩
  · have hpt : ν₀ (π (p' t)) = m₀ l (k t) :=
      (e (p' t)).symm.trans ((congrArg (fun f : Spec (.of L) ⟶ X₁ => r (f t)) hl).trans
        (congrArg (fun f : Spec (.of L) ⟶ X₀ => f t) (hm l)))
    have hyU : ν₀ (π (p' t)) ∈ U := by rw [hpt]; exact hmU l ⟨_, rfl⟩
    let a : Spec (.of K) ⟶ U.toScheme := IsOpenImmersion.lift U.ι (m₀ l) (by
      rw [Scheme.Opens.range_ι]; exact hmU l)
    have ha : a ≫ U.ι = m₀ l := IsOpenImmersion.lift_fac _ _ _
    have har : Set.range a ⊆ Set.range (ν₀ ∣_ U) := by
      rintro _ ⟨z, rfl⟩
      let b : (ν₀ ⁻¹ᵁ U).toScheme := ⟨π (p' t), hyU⟩
      refine ⟨b, U.ι.isOpenEmbedding.injective ?_⟩
      have h1 : U.ι ((ν₀ ∣_ U) b) = ν₀ (π (p' t)) :=
        congrArg (fun f : (ν₀ ⁻¹ᵁ U).toScheme ⟶ X₀ => f b) (morphismRestrict_ι ν₀ U)
      have h2 : U.ι (a z) = m₀ l z := congrArg (fun f : Spec (.of K) ⟶ X₀ => f z) ha
      exact h1.trans (hpt.trans ((congrArg (m₀ l) (Subsingleton.elim _ _)).trans h2.symm))
    let p : Spec (.of K) ⟶ P₀ := IsOpenImmersion.lift (ν₀ ∣_ U) a har ≫ (ν₀ ⁻¹ᵁ U).ι
    have hpν : p ≫ ν₀ = m₀ l := by
      rw [Category.assoc, ← morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, ha]
    have hp : p ≫ q₀ = 𝟙 _ := by rw [← hν₀, ← Category.assoc, hpν, hm₀]
    refine ⟨p, hp, key p hp ⟨k t, ?_⟩, Or.inr ⟨l, hpν⟩⟩
    refine (hinj _ _ ?_ hyU).symm
    exact hpt.trans (congrArg (fun f : Spec (.of K) ⟶ X₀ => f (k t)) hpν).symm

theorem sections_baseChange {S S' X X' : Scheme.{u}} {kR : S' ⟶ S} {b : X ⟶ S} {b' : X' ⟶ S'}
    [Flat b] [LocallyOfFinitePresentation b] [LocallyOfFinitePresentation b'] {v : X' ⟶ X}
    (sq : IsPullback v b' b kR) {ι : Type*} (s : ι → (S ⟶ X)) (hs : ∀ j, s j ≫ b = 𝟙 _)
    (hsm : ∀ j, Set.range (s j) ⊆ b.smoothLocus)
    (hd : Pairwise fun i j => Disjoint (Set.range (s i)) (Set.range (s j))) :
    ∃ σ : ι → (S' ⟶ X'), (∀ j, σ j ≫ b' = 𝟙 _ ∧ σ j ≫ v = kR ≫ s j ∧
      Set.range (σ j) ⊆ b'.smoothLocus) ∧
      Pairwise fun i j => Disjoint (Set.range (σ i)) (Set.range (σ j)) := by
  let σ (j : ι) : S' ⟶ X' := sq.lift (kR ≫ s j) (𝟙 _) (by rw [Category.assoc, hs]; simp)
  have h1 (j : ι) : σ j ≫ v = kR ≫ s j := sq.lift_fst _ _ _
  have h2 (j : ι) (x : S') : v (σ j x) = s j (kR x) := by
    rw [← Scheme.Hom.comp_apply, h1, Scheme.Hom.comp_apply]
  refine ⟨σ, fun j => ⟨sq.lift_snd _ _ _, h1 j, ?_⟩, fun i j hij => ?_⟩
  · rintro _ ⟨x, rfl⟩
    rw [Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback sq (Or.inl ‹_›)]
    change v (σ j x) ∈ b.smoothLocus
    rw [h2]
    exact hsm j ⟨_, rfl⟩
  · refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, rfl⟩ ⟨x', hx'⟩
    exact Set.disjoint_left.mp (hd hij) ⟨kR x, rfl⟩
      ⟨kR x', (h2 j x').symm.trans ((congrArg v hx').trans (h2 i x))⟩

end HodgeAtoms.Stack
