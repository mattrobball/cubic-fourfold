module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Restrict
import StacksFrontier.AlgebraicGeometry.Descent.GlueDataOverBase
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Gluing the targets of morphisms given on an open cover

Let `U i` be an open cover of a scheme `X` and `q i : U i ⟶ N i` surjective morphisms that are
epimorphisms over every open of `N i`. If each intersection `U i ∩ U j` is the preimage of an open
`O` of `N i` and the map to `N j` factors through `O`, then the `N i` glue to a scheme `Y`, and
the `q i` to a morphism `X ⟶ Y` with preimage `U i` of `N i`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace HodgeAtoms

section

variable {X : Scheme.{u}} {I : Type u} {U : I → X.Opens} {N : I → Scheme.{u}}
  {q : ∀ i, (U i).toScheme ⟶ N i} {O : ∀ i, I → (N i).Opens}
  {τ : ∀ i j, (O i j).toScheme ⟶ N j}

/-- Two morphisms to `U i` and `U j` with the same composite to `X` have the images in `N i` and
`N j` that the transition morphism identifies. -/
private theorem comp_transition
    (hO : ∀ i j, q i ⁻¹ᵁ O i j = (U i).ι ⁻¹ᵁ U j)
    (hτ : ∀ i j (w : (q i ⁻¹ᵁ O i j).toScheme ⟶ (U j).toScheme),
      w ≫ (U j).ι = (q i ⁻¹ᵁ O i j).ι ≫ (U i).ι → (q i ∣_ O i j) ≫ τ i j = w ≫ q j)
    {i j : I} {T : Scheme.{u}} (a : T ⟶ (U i).toScheme) (b : T ⟶ (U j).toScheme)
    (hab : a ≫ (U i).ι = b ≫ (U j).ι) (y : T ⟶ (O i j).toScheme)
    (hy : y ≫ (O i j).ι = a ≫ q i) : y ≫ τ i j = b ≫ q j := by
  let c : T ⟶ (q i ⁻¹ᵁ O i j).toScheme := IsOpenImmersion.lift (q i ⁻¹ᵁ O i j).ι a (by
    rintro _ ⟨s, rfl⟩
    rw [Scheme.Opens.range_ι]
    change (q i) (a s) ∈ O i j
    rw [← Scheme.Hom.comp_apply, ← hy, Scheme.Hom.comp_apply]
    exact (y s).2)
  have hc : c ≫ (q i ⁻¹ᵁ O i j).ι = a := IsOpenImmersion.lift_fac _ _ _
  let w : (q i ⁻¹ᵁ O i j).toScheme ⟶ (U j).toScheme :=
    IsOpenImmersion.lift (U j).ι ((q i ⁻¹ᵁ O i j).ι ≫ (U i).ι) (by
      rintro _ ⟨s, rfl⟩
      rw [Scheme.Opens.range_ι]
      have hs : s.1 ∈ (U i).ι ⁻¹ᵁ U j := (hO i j).le s.2
      exact hs)
  have hw : w ≫ (U j).ι = (q i ⁻¹ᵁ O i j).ι ≫ (U i).ι := IsOpenImmersion.lift_fac _ _ _
  have hcy : c ≫ (q i ∣_ O i j) = y := by
    rw [← cancel_mono (O i j).ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hc, hy]
  have hcw : c ≫ w = b := by
    rw [← cancel_mono (U j).ι, Category.assoc, hw, ← Category.assoc, hc, hab]
  rw [← hcy, Category.assoc, hτ i j w hw, ← Category.assoc, hcw]

/-- The transition morphism maps the part of `N i` over `U k` to the part of `N j` over `U k`. -/
private theorem transition_mem [∀ i, Surjective (q i)]
    (hO : ∀ i j, q i ⁻¹ᵁ O i j = (U i).ι ⁻¹ᵁ U j)
    (hτ : ∀ i j (w : (q i ⁻¹ᵁ O i j).toScheme ⟶ (U j).toScheme),
      w ≫ (U j).ι = (q i ⁻¹ᵁ O i j).ι ≫ (U i).ι → (q i ∣_ O i j) ≫ τ i j = w ≫ q j)
    {i j k : I} (y : (O i j).toScheme) (hk : (O i j).ι y ∈ O i k) : τ i j y ∈ O j k := by
  obtain ⟨z, hz⟩ := (q i).surjective ((O i j).ι y)
  have hzj : z ∈ q i ⁻¹ᵁ O i j := by
    change q i z ∈ O i j
    rw [hz]
    exact y.2
  have hzk : (U i).ι z ∈ U k := by
    have h : z ∈ q i ⁻¹ᵁ O i k := by
      change q i z ∈ O i k
      rwa [hz]
    exact (hO i k).le h
  let w : (q i ⁻¹ᵁ O i j).toScheme ⟶ (U j).toScheme :=
    IsOpenImmersion.lift (U j).ι ((q i ⁻¹ᵁ O i j).ι ≫ (U i).ι) (by
      rintro _ ⟨s, rfl⟩
      rw [Scheme.Opens.range_ι]
      have hs : s.1 ∈ (U i).ι ⁻¹ᵁ U j := (hO i j).le s.2
      exact hs)
  have hw : w ≫ (U j).ι = (q i ⁻¹ᵁ O i j).ι ≫ (U i).ι := IsOpenImmersion.lift_fac _ _ _
  let s : (q i ⁻¹ᵁ O i j).toScheme := ⟨z, hzj⟩
  have h1 : (q i ∣_ O i j) s = y := by
    apply (O i j).ι.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    exact hz
  have h2 : (U j).ι (w s) = (U i).ι z := by
    rw [← Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply]
    rfl
  have h3 : w s ∈ q j ⁻¹ᵁ O j k := by
    rw [hO j k]
    change (U j).ι (w s) ∈ U k
    rwa [h2]
  rw [← h1, ← Scheme.Hom.comp_apply, hτ i j w hw, Scheme.Hom.comp_apply]
  exact h3

/-- The gluing datum of the targets. -/
private theorem exists_glueData {S : Scheme.{u}} (x : X ⟶ S) (n : ∀ i, N i ⟶ S)
    (hq : ∀ i, q i ≫ n i = (U i).ι ≫ x) [∀ i, Surjective (q i)]
    (hepi : ∀ i (V : (N i).Opens), Epi (q i ∣_ V))
    (hO : ∀ i j, q i ⁻¹ᵁ O i j = (U i).ι ⁻¹ᵁ U j)
    (hτ : ∀ i j (w : (q i ⁻¹ᵁ O i j).toScheme ⟶ (U j).toScheme),
      w ≫ (U j).ι = (q i ⁻¹ᵁ O i j).ι ≫ (U i).ι → (q i ∣_ O i j) ≫ τ i j = w ≫ q j) :
    ∃ (Y : Scheme.{u}) (y : Y ⟶ S) (ι : ∀ i, N i ⟶ Y), (∀ i, IsOpenImmersion (ι i)) ∧
      (∀ i, ι i ≫ y = n i) ∧ (∀ z : Y, ∃ i c, ι i c = z) ∧
      (∀ i j, (O i j).ι ≫ ι i = τ i j ≫ ι j) ∧
      ∀ i j c, ι i c ∈ Set.range (ι j) ↔ c ∈ O i j := by
  have hself : ∀ i, O i i = ⊤ := by
    intro i
    refine top_le_iff.mp fun c _ => ?_
    obtain ⟨z, rfl⟩ := (q i).surjective c
    have h : z ∈ q i ⁻¹ᵁ O i i := by
      rw [hO i i]
      exact z.2
    exact h
  have hbase : ∀ i j (V : (N i).Opens), V ≤ O i j →
      ∃ w : (q i ⁻¹ᵁ V).toScheme ⟶ (U j).toScheme,
        (q i ⁻¹ᵁ V).ι ≫ (U i).ι = w ≫ (U j).ι := by
    intro i j V hV
    refine ⟨IsOpenImmersion.lift (U j).ι ((q i ⁻¹ᵁ V).ι ≫ (U i).ι) ?_,
      (IsOpenImmersion.lift_fac _ _ _).symm⟩
    rintro _ ⟨s, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hs : s.1 ∈ (U i).ι ⁻¹ᵁ U j := (hO i j).le (hV s.2)
    exact hs
  have hmem2 : ∀ i j, Set.range (τ i j) ⊆ Set.range (O j i).ι := by
    rintro i j _ ⟨s, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact transition_mem hO hτ s (by rw [hself i]; trivial)
  have hmem3 : ∀ i j k, Set.range ((N i).homOfLE (inf_le_left : O i j ⊓ O i k ≤ O i j) ≫ τ i j) ⊆
      Set.range (O j k ⊓ O j i).ι := by
    rintro i j k _ ⟨s, rfl⟩
    rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
    have hs : (O i j).ι ((N i).homOfLE (inf_le_left : O i j ⊓ O i k ≤ O i j) s) = s.1 := by
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      rfl
    exact ⟨transition_mem hO hτ _ (by rw [hs]; exact s.2.2),
      transition_mem hO hτ _ (by rw [hself i]; trivial)⟩
  let t : ∀ i j, (O i j).toScheme ⟶ (O j i).toScheme := fun i j =>
    IsOpenImmersion.lift (O j i).ι (τ i j) (hmem2 i j)
  have ht : ∀ i j, t i j ≫ (O j i).ι = τ i j := fun i j => IsOpenImmersion.lift_fac _ _ _
  let t' : ∀ i j k, (O i j ⊓ O i k).toScheme ⟶ (O j k ⊓ O j i).toScheme := fun i j k =>
    IsOpenImmersion.lift (O j k ⊓ O j i).ι
      ((N i).homOfLE (inf_le_left : O i j ⊓ O i k ≤ O i j) ≫ τ i j) (hmem3 i j k)
  have ht' : ∀ i j k, t' i j k ≫ (O j k ⊓ O j i).ι =
      (N i).homOfLE (inf_le_left : O i j ⊓ O i k ≤ O i j) ≫ τ i j :=
    fun i j k => IsOpenImmersion.lift_fac _ _ _
  have hpoint : ∀ i j k {T : Scheme.{u}} (a : T ⟶ (U i).toScheme) (b : T ⟶ (U j).toScheme)
      (_ : a ≫ (U i).ι = b ≫ (U j).ι) (y : T ⟶ (O i j ⊓ O i k).toScheme)
      (_ : y ≫ (O i j ⊓ O i k).ι = a ≫ q i),
      (y ≫ t' i j k) ≫ (O j k ⊓ O j i).ι = b ≫ q j := by
    intro i j k T a b hab y hy
    rw [Category.assoc, ht', ← Category.assoc]
    refine comp_transition hO hτ a b hab _ ?_
    rw [Category.assoc, Scheme.homOfLE_ι, hy]
  let D : Stacks.AlgebraicGeometry.Scheme.GlueDataOverBase S :=
    { J := I
      obj := N
      proj := n
      overlap := O
      overlap_self := hself
      t := t
      t_over := by
        intro i j
        have := hepi i (O i j)
        obtain ⟨w, hw⟩ := hbase i j (O i j) le_rfl
        rw [← cancel_epi (q i ∣_ O i j), ← Category.assoc (t i j), ht, ← Category.assoc,
          hτ i j w hw.symm, Category.assoc, hq, ← Category.assoc w, ← hw, ← Category.assoc,
          morphismRestrict_ι, Category.assoc, Category.assoc, hq]
      t_self := by
        intro i
        have := hepi i (O i i)
        rw [← cancel_epi (q i ∣_ O i i), ← cancel_mono (O i i).ι, Category.assoc, ht,
          hτ i i (q i ⁻¹ᵁ O i i).ι rfl, Category.comp_id, morphismRestrict_ι]
      t' := t'
      t'_fac := by
        intro i j k
        rw [← cancel_mono (O j i).ι, Category.assoc, Scheme.homOfLE_ι, ht', Category.assoc, ht]
      cocycle := by
        intro i j k
        have := hepi i (O i j ⊓ O i k)
        obtain ⟨b, hb⟩ := hbase i j (O i j ⊓ O i k) inf_le_left
        obtain ⟨c, hc⟩ := hbase i k (O i j ⊓ O i k) inf_le_right
        have h1 := hpoint i j k _ b hb (q i ∣_ (O i j ⊓ O i k)) (morphismRestrict_ι _ _)
        have h2 := hpoint j k i b c (hb.symm.trans hc) _ h1
        have h3 := hpoint k i j c _ hc.symm _ h2
        rw [← cancel_epi (q i ∣_ (O i j ⊓ O i k)), ← cancel_mono (O i j ⊓ O i k).ι,
          Category.comp_id, morphismRestrict_ι, ← h3]
        simp only [Category.assoc] }
  refine ⟨D.glued, D.toBase, D.ι, fun i => D.isOpenImmersion_ι i, D.ι_toBase,
    D.ι_jointly_surjective, fun i j => ?_, fun i j c =>
      iff_of_eq (congrArg (fun V : (N i).Opens => c ∈ V) (D.preimage_opensRange_ι i j))⟩
  have h := D.t_ι i j
  rw [← Category.assoc] at h
  rw [← ht i j]
  exact h.symm

end

/-- Let `U i` be an open cover of a scheme `X` over `S` and `q i : U i ⟶ N i` surjective morphisms
over `S` that are epimorphisms over every open of `N i`. Suppose that for all `i` and `j` the
intersection of `U i` and `U j` is the preimage of an open `O` of `N i`, and that there is a
morphism `O ⟶ N j` compatible with `q i` and `q j`. Then the `N i` are the members of an open
cover of a scheme `Y` over `S` with a morphism `X ⟶ Y` over `S` that restricts to `q i` over
`N i`. -/
theorem exists_glued_target {S X : Scheme.{u}} (x : X ⟶ S) {I : Type u} (U : I → X.Opens)
    (hU : ∀ z, ∃ i, z ∈ U i) (N : I → Scheme.{u}) (n : ∀ i, N i ⟶ S)
    (q : ∀ i, (U i).toScheme ⟶ N i) (hq : ∀ i, q i ≫ n i = (U i).ι ≫ x)
    (hsurj : ∀ i, Surjective (q i)) (hepi : ∀ i (V : (N i).Opens), Epi (q i ∣_ V))
    (h : ∀ i j, ∃ O : (N i).Opens, q i ⁻¹ᵁ O = (U i).ι ⁻¹ᵁ U j ∧
      ∃ t : O.toScheme ⟶ N j, ∀ w : (q i ⁻¹ᵁ O).toScheme ⟶ (U j).toScheme,
        w ≫ (U j).ι = (q i ⁻¹ᵁ O).ι ≫ (U i).ι → (q i ∣_ O) ≫ t = w ≫ q j) :
    ∃ (Y : Scheme.{u}) (y : Y ⟶ S) (p : X ⟶ Y) (ι : ∀ i, N i ⟶ Y),
      (∀ i, IsOpenImmersion (ι i)) ∧ p ≫ y = x ∧ (∀ i, ι i ≫ y = n i) ∧
      (∀ i, IsPullback (q i) (U i).ι (ι i) p) ∧ ∀ z : Y, ∃ i c, ι i c = z := by
  choose O hO τ hτ using h
  obtain ⟨Y, y, ι, hι, hιy, hcov, hglue, hrange⟩ := exists_glueData x n hq hepi hO hτ
  let 𝒰 : X.OpenCover := Scheme.Cover.mkOfCovers I (fun i => (U i).toScheme) (fun i => (U i).ι)
    (fun z => (hU z).imp fun _ hi => ⟨⟨z, hi⟩, rfl⟩) (fun _ => inferInstance)
  have hcond : ∀ i j : I, pullback.fst (U i).ι (U j).ι ≫ q i ≫ ι i =
      pullback.snd (U i).ι (U j).ι ≫ q j ≫ ι j := by
    intro i j
    let c : pullback (U i).ι (U j).ι ⟶ (O i j).toScheme :=
      IsOpenImmersion.lift (O i j).ι (pullback.fst (U i).ι (U j).ι ≫ q i) (by
        rintro _ ⟨s, rfl⟩
        rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
        have hs : pullback.fst (U i).ι (U j).ι s ∈ q i ⁻¹ᵁ O i j := by
          rw [hO i j]
          change (U i).ι (pullback.fst (U i).ι (U j).ι s) ∈ U j
          rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply]
          exact (pullback.snd (U i).ι (U j).ι s).2
        exact hs)
    have hc : c ≫ (O i j).ι = pullback.fst (U i).ι (U j).ι ≫ q i := IsOpenImmersion.lift_fac _ _ _
    rw [← Category.assoc, ← hc, Category.assoc, hglue, ← Category.assoc,
      comp_transition hO hτ _ _ pullback.condition c hc, Category.assoc]
  let p : X ⟶ Y := 𝒰.glueMorphisms (fun i => q i ≫ ι i) hcond
  have hp : ∀ i, (U i).ι ≫ p = q i ≫ ι i := fun i => Scheme.Cover.ι_glueMorphisms 𝒰 _ _ i
  have hpt : ∀ i (c : (U i).toScheme), p ((U i).ι c) = ι i (q i c) := by
    intro i c
    rw [← Scheme.Hom.comp_apply, hp, Scheme.Hom.comp_apply]
  have hpy : ∀ i, (U i).ι ≫ p ≫ y = (U i).ι ≫ x := by
    intro i
    rw [← Category.assoc, hp, Category.assoc, hιy, hq]
  refine ⟨Y, y, p, ι, hι, Scheme.Cover.hom_ext 𝒰 _ _ hpy, hιy, fun i => ?_, hcov⟩
  refine IsOpenImmersion.isPullback (q i) (U i).ι (ι i) p (hp i) ?_
  rw [Scheme.Opens.opensRange_ι]
  ext z
  constructor
  · intro hz
    obtain ⟨j, hj⟩ := hU z
    have h1 : p z = ι j (q j ⟨z, hj⟩) := hpt j ⟨z, hj⟩
    have h2 : ι j (q j ⟨z, hj⟩) ∈ Set.range (ι i) := by
      rw [← h1]
      exact hz
    have h3 : (⟨z, hj⟩ : (U j).toScheme) ∈ q j ⁻¹ᵁ O j i := (hrange j i _).mp h2
    exact (hO j i).le h3
  · intro hz
    exact ⟨q i ⟨z, hz⟩, (hpt i ⟨z, hz⟩).symm⟩

end HodgeAtoms
