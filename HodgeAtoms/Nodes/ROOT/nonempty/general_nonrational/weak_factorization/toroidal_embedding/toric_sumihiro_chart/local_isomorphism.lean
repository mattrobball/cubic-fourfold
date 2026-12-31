module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.LocalIso
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Local isomorphisms of integral separated schemes
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- A nonempty open subscheme of an irreducible scheme is dominant. -/
private theorem isDominant_of_nonempty {W X : Scheme} [IrreducibleSpace X] [Nonempty W]
    (f : W ⟶ X) [IsOpenImmersion f] : IsDominant f :=
  ⟨f.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩

/-- A local isomorphism from an integral separated scheme to a scheme is injective on points. -/
private theorem injective_of_isLocalIso {X Y : Scheme} (f : Y ⟶ X) [IsIntegral Y] [IsIntegral X]
    [Y.IsSeparated] [IsLocalIso f] : Function.Injective f := by
  intro y₁ y₂ hy
  obtain ⟨U₁, hy₁, h₁⟩ := IsLocalIso.exists_isOpenImmersion (f := f) y₁
  obtain ⟨U₂, hy₂, h₂⟩ := IsLocalIso.exists_isOpenImmersion (f := f) y₂
  let O : X.Opens := (U₁.ι ≫ f).opensRange ⊓ (U₂.ι ≫ f).opensRange
  have hO₁ : Set.range O.ι ⊆ Set.range (U₁.ι ≫ f) := by
    rw [Scheme.Opens.range_ι]
    exact fun x hx => hx.1
  have hO₂ : Set.range O.ι ⊆ Set.range (U₂.ι ≫ f) := by
    rw [Scheme.Opens.range_ι]
    exact fun x hx => hx.2
  let l₁ := IsOpenImmersion.lift (U₁.ι ≫ f) O.ι hO₁
  let l₂ := IsOpenImmersion.lift (U₂.ι ≫ f) O.ι hO₂
  have e₁ : l₁ ≫ U₁.ι ≫ f = O.ι := IsOpenImmersion.lift_fac _ _ _
  have e₂ : l₂ ≫ U₂.ι ≫ f = O.ι := IsOpenImmersion.lift_fac _ _ _
  -- the two sections agree over the image of `U₁ ∩ U₂`
  let U := U₁ ⊓ U₂
  have hUf : IsOpenImmersion (U.ι ≫ f) := by
    have : U.ι ≫ f = Y.homOfLE inf_le_left ≫ U₁.ι ≫ f := by simp [U]
    rw [this]
    infer_instance
  have hUne : Nonempty U := by
    obtain ⟨y, h⟩ := nonempty_preirreducible_inter U₁.isOpen U₂.isOpen ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    exact ⟨⟨y, h⟩⟩
  have hUO : Set.range (U.ι ≫ f) ⊆ Set.range O.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨⟨y.1, y.2.1⟩, rfl⟩, ⟨⟨y.1, y.2.2⟩, rfl⟩⟩
  let w := IsOpenImmersion.lift O.ι (U.ι ≫ f) hUO
  have ew : w ≫ O.ι = U.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hw : IsOpenImmersion w := by
    have : IsOpenImmersion (w ≫ O.ι) := by rw [ew]; exact hUf
    exact IsOpenImmersion.of_comp w O.ι
  have hx : f y₁ ∈ O := ⟨⟨⟨y₁, hy₁⟩, rfl⟩, ⟨⟨y₂, hy₂⟩, hy.symm⟩⟩
  let z : O.toScheme := ⟨f y₁, hx⟩
  have hOne : Nonempty O := ⟨z⟩
  have hwd : IsDominant w := isDominant_of_nonempty w
  have k₁ : w ≫ l₁ = Y.homOfLE inf_le_left := by
    rw [← cancel_mono (U₁.ι ≫ f), Category.assoc, e₁, ew]
    simp [U]
  have k₂ : w ≫ l₂ = Y.homOfLE inf_le_right := by
    rw [← cancel_mono (U₂.ι ≫ f), Category.assoc, e₂, ew]
    simp [U]
  have hs : l₁ ≫ U₁.ι = l₂ ≫ U₂.ι := by
    refine ext_of_isDominant w ?_
    rw [← Category.assoc, ← Category.assoc, k₁, k₂]
    simp [U]
  have p₁ : (l₁ ≫ U₁.ι) z = y₁ := by
    have h : l₁ z = ⟨y₁, hy₁⟩ := (U₁.ι ≫ f).isOpenEmbedding.injective
      (congrArg (fun k : O.toScheme ⟶ X => k z) e₁)
    exact congrArg (fun k : U₁.toScheme => U₁.ι k) h
  have p₂ : (l₂ ≫ U₂.ι) z = y₂ := by
    have h : l₂ z = ⟨y₂, hy₂⟩ := (U₂.ι ≫ f).isOpenEmbedding.injective
      ((congrArg (fun k : O.toScheme ⟶ X => k z) e₂).trans hy)
    exact congrArg (fun k : U₂.toScheme => U₂.ι k) h
  rw [← p₁, ← p₂, hs]

/-- A local isomorphism of integral schemes with separated source is an open immersion. -/
theorem isOpenImmersion_of_isLocalIso {X Y : Scheme} (f : Y ⟶ X) [IsIntegral Y] [IsIntegral X]
    [Y.IsSeparated] [IsLocalIso f] : IsOpenImmersion f := by
  have hopen : IsOpenMap f := by
    refine isOpenMap_iff_nhds_le.2 fun y => ?_
    obtain ⟨U, hy, h⟩ := IsLocalIso.exists_isOpenImmersion (f := f) y
    have h1 := (U.ι ≫ f).isOpenEmbedding.isOpenMap.nhds_le ⟨y, hy⟩
    refine h1.trans ?_
    have h2 : (U.ι ≫ f : U.toScheme → X) = f ∘ U.ι := by ext; simp
    rw [h2, ← Filter.map_map]
    exact Filter.map_mono U.ι.continuous.continuousAt
  have h1 : Topology.IsOpenEmbedding f :=
    .of_continuous_injective_isOpenMap f.continuous (injective_of_isLocalIso f) hopen
  have h4 : ∀ y, IsIso (f.stalkMap y) := by
   intro y
   obtain ⟨U, hy, h⟩ := IsLocalIso.exists_isOpenImmersion (f := f) y
   obtain ⟨z, rfl⟩ : ∃ z : U.toScheme, U.ι z = y := ⟨⟨y, hy⟩, rfl⟩
   have h3 : IsIso ((U.ι ≫ f).stalkMap z) := inferInstance
   rw [Scheme.Hom.stalkMap_comp U.ι f z] at h3
   have h4 : IsIso (f.stalkMap (U.ι z) ≫ U.ι.stalkMap z) := h3
   exact IsIso.of_isIso_comp_right _ (U.ι.stalkMap z)
  exact IsOpenImmersion.of_isIso_stalkMap f h1

/-- Let `X` and `Y` be integral separated schemes with a dominant morphism `γ` from the spectrum of a
field `k` to `Y` and a morphism `δ` from it to `X`, and let open subsets `V i` cover `Y`. Open
immersions `V i ⟶ X` which map `γ` to `δ` glue to an open immersion `Y ⟶ X`. -/
theorem exists_isOpenImmersion_of_cover {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    [X.IsSeparated] [Y.IsSeparated] {k : Type} [Field k] (γ : Spec (CommRingCat.of k) ⟶ Y)
    [IsDominant γ] (δ : Spec (CommRingCat.of k) ⟶ X) {I : Type} (V : I → Y.Opens)
    (hV : ∀ y, ∃ i, y ∈ V i) (g : ∀ i, (V i).toScheme ⟶ X) (hg : ∀ i, IsOpenImmersion (g i))
    (hγ : ∀ i, ∃ e : Spec (CommRingCat.of k) ⟶ (V i).toScheme, e ≫ (V i).ι = γ ∧ e ≫ g i = δ) :
    ∃ f : Y ⟶ X, IsOpenImmersion f ∧ γ ≫ f = δ ∧ ∀ i, (V i).ι ≫ f = g i := by
  choose e he1 he2 using hγ
  let 𝒰 : Y.OpenCover := Y.openCoverOfIsOpenCover V
    (TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun y => by
      obtain ⟨i, hi⟩ := hV y
      simpa using ⟨i, hi⟩))
  let pt : Spec (CommRingCat.of k) := (⊥ : PrimeSpectrum k)
  have hpt : ∀ z : Spec (CommRingCat.of k), z = pt := fun z =>
    Subsingleton.elim (α := PrimeSpectrum k) z pt
  have hgen : ∀ y : Y, γ pt ⤳ y := by
    intro y
    rw [specializes_iff_mem_closure]
    have h1 : Set.range γ = {γ pt} := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        rw [hpt w]
        rfl
      · rintro rfl
        exact ⟨pt, rfl⟩
    rw [← h1]
    exact γ.denseRange y
  have h𝒰 : ∀ i j : I, pullback.fst (V i).ι (V j).ι ≫ g i = pullback.snd (V i).ι (V j).ι ≫ g j := by
    intro i j
    let P := pullback (V i).ι (V j).ι
    let p : P ⟶ Y := pullback.fst (V i).ι (V j).ι ≫ (V i).ι
    have hred : IsReduced P := isReduced_of_isOpenImmersion p
    let r : Spec (CommRingCat.of k) ⟶ P := pullback.lift (e i) (e j) ((he1 i).trans (he1 j).symm)
    have hr : r ≫ p = γ := by rw [← he1 i, ← Category.assoc, pullback.lift_fst]
    have hd : IsDominant r := by
      refine ⟨fun z => ?_⟩
      have h1 : r pt ⤳ z := by
        rw [← p.isOpenEmbedding.isInducing.specializes_iff]
        have h2 : p (r pt) = γ pt := congrArg (fun m : Spec (CommRingCat.of k) ⟶ Y => m pt) hr
        rw [h2]
        exact hgen _
      exact closure_mono (Set.singleton_subset_iff.2 (Set.mem_range_self pt))
        (specializes_iff_mem_closure.1 h1)
    refine ext_of_isDominant r ?_
    rw [← Category.assoc, ← Category.assoc, pullback.lift_fst, pullback.lift_snd, he2, he2]
  let f : Y ⟶ X := 𝒰.glueMorphisms g h𝒰
  have hf : ∀ i, (V i).ι ≫ f = g i := fun i => 𝒰.ι_glueMorphisms g h𝒰 i
  have h1 : IsLocalIso f := ⟨fun y => by
    obtain ⟨i, hi⟩ := hV y
    exact ⟨V i, hi, by rw [hf]; exact hg i⟩⟩
  refine ⟨f, isOpenImmersion_of_isLocalIso f, ?_, hf⟩
  obtain ⟨i, -⟩ := hV (γ pt)
  rw [← he1 i, Category.assoc, hf, he2]

end HodgeAtoms
