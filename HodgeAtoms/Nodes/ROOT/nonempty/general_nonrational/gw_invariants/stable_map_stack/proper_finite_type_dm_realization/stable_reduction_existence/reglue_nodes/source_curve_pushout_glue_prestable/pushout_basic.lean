module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions
public import StacksFrontier.AlgebraicGeometry.Pushout.Gluing
public import StacksFrontier.AlgebraicGeometry.Pushout.TopologicalRestriction
public import StacksFrontier.AlgebraicGeometry.Pushout.SquareSections
public import StacksFrontier.AlgebraicGeometry.Pushout.Separation
public import StacksFrontier.AlgebraicGeometry.Pushout.FlatSectionsDescent
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Hironaka.Resolution.Algebraic.Wlo05.EmbeddedFunctorSplit

public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms.Stack

/-- A pushout of two closed immersions of schemes has both legs closed immersions, its
square is also a pullback square, and every point of the pushout comes from one of the two
pieces. -/
theorem pushoutBasic_A4 {S Z X Y P : Scheme.{u}} {i : Z ⟶ X} {j : Z ⟶ Y} {a : X ⟶ P} {b : Y ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion j] (h : IsPushout i j a b) :
    IsClosedImmersion a ∧ IsClosedImmersion b ∧ IsPullback i j a b ∧
      ∀ p : P, p ∈ Set.range a ∨ p ∈ Set.range b := by
  classical
  have ha : IsClosedImmersion a := by
    have h0 := Stacks.AlgebraicGeometry.pushout_inl_isClosedImmersion i j
    rw [← h.inl_isoPushout_hom] at h0
    exact (CategoryTheory.MorphismProperty.cancel_right_of_respectsIso
      (@AlgebraicGeometry.IsClosedImmersion) a h.isoPushout.hom).mp h0
  have hb : IsClosedImmersion b := by
    have h0 := Stacks.AlgebraicGeometry.pushout_inr_isClosedImmersion i j
    rw [← h.inr_isoPushout_hom] at h0
    exact (CategoryTheory.MorphismProperty.cancel_right_of_respectsIso
      (@AlgebraicGeometry.IsClosedImmersion) b h.isoPushout.hom).mp h0
  have hpb : IsPullback i j a b := by
    have h0 := Stacks.AlgebraicGeometry.isPullback_pushout_of_isClosedImmersion i j
    exact h0.of_iso' (Iso.refl Z) (Iso.refl X) (Iso.refl Y) h.isoPushout
      (by simp) (by simp)
      (by simpa using h.inl_isoPushout_hom.symm)
      (by simpa using h.inr_isoPushout_hom.symm)
  have hcov : ∀ p : P, p ∈ Set.range a ∨ p ∈ Set.range b := by
    let s : Stacks.AlgebraicGeometry.PushoutAlongClosedImmersionAndIntegralSituation.{u} :=
      { S := ⊤_ Scheme.{u}
        X := X
        Y := Y
        Z := Z
        pX := terminal.from X
        pY := terminal.from Y
        pZ := terminal.from Z
        i := i
        j := j
        i_over := Subsingleton.elim _ _
        j_over := Subsingleton.elim _ _
        fiber_preimage_subset_affine := by
          intro y
          by_cases hy : ∃ z, j z = y
          · obtain ⟨z, rfl⟩ := hy
            obtain ⟨_, ⟨U, hU, rfl⟩, hzi, _⟩ :=
              X.isBasis_affineOpens.exists_subset_of_mem_open (a := i z) (by trivial) isOpen_univ
            refine ⟨U, hU, fun z' hz' => ?_⟩
            obtain rfl := j.isClosedEmbedding.1.injective hz'
            simpa using hzi
          · exact ⟨⊥, isAffineOpen_bot X, fun z hz => absurd ⟨z, hz⟩ hy⟩ }
    let hSit := Stacks.AlgebraicGeometry.pushoutAlongClosedImmersionAndIntegral s
    let e₁ : Stacks.AlgebraicGeometry.pushoutScheme s ≅ pushout i j :=
      hSit.isPushout.isColimit.coconePointUniqueUpToIso (pushout.isColimit i j)
    have he₁l : Stacks.AlgebraicGeometry.pushoutInl s ≫ e₁.hom = pushout.inl i j :=
      hSit.isPushout.isColimit.comp_coconePointUniqueUpToIso_hom (pushout.isColimit i j)
        WalkingSpan.left
    have he₁r : Stacks.AlgebraicGeometry.pushoutInr s ≫ e₁.hom = pushout.inr i j :=
      hSit.isPushout.isColimit.comp_coconePointUniqueUpToIso_hom (pushout.isColimit i j)
        WalkingSpan.right
    have hs_top : IsPushout i.base j.base
        (Stacks.AlgebraicGeometry.pushoutInl s).base
        (Stacks.AlgebraicGeometry.pushoutInr s).base := by
      exact Stacks.Pushout.isPushout_base_of_isPushout
        (Stacks.Pushout.isPushout_map_pushoutObj s)
    have hinj_i : Function.Injective ⇑i.base :=
      (inferInstance : IsClosedImmersion i).isClosedEmbedding.1.injective
    let hquot := Stacks.Pushout.isQuotientMap_sum_of_isPushout i.base j.base hinj_i hs_top
    have hcoverPushout :
        ∀ q : ↥(pushout i j), q ∈ Set.range (pushout.inl i j) ∨
          q ∈ Set.range (pushout.inr i j) := by
      intro q
      obtain ⟨w, hw⟩ := hquot.surjective (e₁.inv q)
      rcases w with x | y
      · left
        refine ⟨x, ?_⟩
        have hw' : Stacks.AlgebraicGeometry.pushoutInl s x = e₁.inv q := hw
        have h1 : e₁.hom (Stacks.AlgebraicGeometry.pushoutInl s x) = q := by
          rw [hw']
          have hc := congrArg (fun f : pushout i j ⟶ pushout i j => f q) e₁.inv_hom_id
          simpa [Scheme.Hom.comp_apply] using hc
        have h2 : e₁.hom (Stacks.AlgebraicGeometry.pushoutInl s x) = pushout.inl i j x := by
          rw [← Scheme.Hom.comp_apply, he₁l]
        exact h2.symm.trans h1
      · right
        refine ⟨y, ?_⟩
        have hw' : Stacks.AlgebraicGeometry.pushoutInr s y = e₁.inv q := hw
        have h1 : e₁.hom (Stacks.AlgebraicGeometry.pushoutInr s y) = q := by
          rw [hw']
          have hc := congrArg (fun f : pushout i j ⟶ pushout i j => f q) e₁.inv_hom_id
          simpa [Scheme.Hom.comp_apply] using hc
        have h2 : e₁.hom (Stacks.AlgebraicGeometry.pushoutInr s y) = pushout.inr i j y := by
          rw [← Scheme.Hom.comp_apply, he₁r]
        exact h2.symm.trans h1
    have hinjHom : Function.Injective (fun z : P => h.isoPushout.hom z) := by
      intro z1 z2 hz
      have h1 : h.isoPushout.inv (h.isoPushout.hom z1) = z1 := by
        have hc := congrArg (fun f : P ⟶ P => f z1) h.isoPushout.hom_inv_id
        simpa [Scheme.Hom.comp_apply] using hc
      have h2 : h.isoPushout.inv (h.isoPushout.hom z2) = z2 := by
        have hc := congrArg (fun f : P ⟶ P => f z2) h.isoPushout.hom_inv_id
        simpa [Scheme.Hom.comp_apply] using hc
      have hz' : h.isoPushout.hom z1 = h.isoPushout.hom z2 := hz
      exact h1.symm.trans ((congrArg (fun z => h.isoPushout.inv z) hz').trans h2)
    intro p
    have hq := hcoverPushout (h.isoPushout.hom p)
    rcases hq with ⟨x, hx⟩ | ⟨y, hy⟩
    · left
      refine ⟨x, ?_⟩
      have hha : h.isoPushout.hom (a x) = pushout.inl i j x := by
        rw [← Scheme.Hom.comp_apply, h.inl_isoPushout_hom]
      exact hinjHom (hha.trans hx)
    · right
      refine ⟨y, ?_⟩
      have hhb : h.isoPushout.hom (b y) = pushout.inr i j y := by
        rw [← Scheme.Hom.comp_apply, h.inr_isoPushout_hom]
      exact hinjHom (hhb.trans hy)
  exact ⟨ha, hb, hpb, hcov⟩

/-- A pushout of two closed immersions whose two pieces are proper and locally of finite type
over a base is proper over the base. -/
theorem A6 {S Z X Y P : Scheme.{u}} {i : Z ⟶ X} {j : Z ⟶ Y} {a : X ⟶ P} {b : Y ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion j] (h : IsPushout i j a b) (p : P ⟶ S)
    [IsProper (a ≫ p)] [IsProper (b ≫ p)] [LocallyOfFiniteType p] : IsProper p := by
  classical
  have hcov : ∀ q : P, q ∈ Set.range a ∨ q ∈ Set.range b := (pushoutBasic_A4 (S := S) h).2.2.2
  let s : Stacks.AlgebraicGeometry.PushoutAlongClosedImmersionAndIntegralSituation.{u} :=
    { S := S
      X := X
      Y := Y
      Z := Z
      pX := a ≫ p
      pY := b ≫ p
      pZ := (i ≫ a) ≫ p
      i := i
      j := j
      i_over := by rw [Category.assoc]
      j_over := by
        rw [← Category.assoc]
        change (j ≫ b) ≫ p = (i ≫ a) ≫ p
        rw [h.w]
      fiber_preimage_subset_affine := by
        intro y
        by_cases hy : ∃ z, j z = y
        · obtain ⟨z, rfl⟩ := hy
          obtain ⟨_, ⟨U, hU, rfl⟩, hzi, _⟩ :=
            X.isBasis_affineOpens.exists_subset_of_mem_open (a := i z) (by trivial) isOpen_univ
          refine ⟨U, hU, fun z' hz' => ?_⟩
          obtain rfl := j.isClosedEmbedding.1.injective hz'
          simpa using hzi
        · exact ⟨⊥, isAffineOpen_bot X, fun z hz => absurd ⟨z, hz⟩ hy⟩ }
  let hSit := Stacks.AlgebraicGeometry.pushoutAlongClosedImmersionAndIntegral s
  let e₁ : Stacks.AlgebraicGeometry.pushoutScheme s ≅ pushout i j :=
    hSit.isPushout.isColimit.coconePointUniqueUpToIso (pushout.isColimit i j)
  have he₁l : Stacks.AlgebraicGeometry.pushoutInl s ≫ e₁.hom = pushout.inl i j :=
    hSit.isPushout.isColimit.comp_coconePointUniqueUpToIso_hom (pushout.isColimit i j)
      WalkingSpan.left
  have he₁r : Stacks.AlgebraicGeometry.pushoutInr s ≫ e₁.hom = pushout.inr i j :=
    hSit.isPushout.isColimit.comp_coconePointUniqueUpToIso_hom (pushout.isColimit i j)
      WalkingSpan.right
  let e : P ≅ Stacks.AlgebraicGeometry.pushoutScheme s := h.isoPushout ≪≫ e₁.symm
  have he_inl : a ≫ e.hom = Stacks.AlgebraicGeometry.pushoutInl s := by
    change a ≫ (h.isoPushout.hom ≫ e₁.inv) = Stacks.AlgebraicGeometry.pushoutInl s
    rw [← Category.assoc, h.inl_isoPushout_hom]
    rw [← he₁l, Category.assoc, e₁.hom_inv_id, Category.comp_id]
  have he_inr : b ≫ e.hom = Stacks.AlgebraicGeometry.pushoutInr s := by
    change b ≫ (h.isoPushout.hom ≫ e₁.inv) = Stacks.AlgebraicGeometry.pushoutInr s
    rw [← Category.assoc, h.inr_isoPushout_hom]
    rw [← he₁r, Category.assoc, e₁.hom_inv_id, Category.comp_id]
  have hp_eq : p = e.hom ≫ Stacks.AlgebraicGeometry.pushoutToBase s := by
    apply h.hom_ext
    · rw [← Category.assoc, he_inl]
      have hdesc : Stacks.AlgebraicGeometry.pushoutInl s ≫
          Stacks.AlgebraicGeometry.pushoutToBase s = a ≫ p :=
        hSit.isPushout.inl_desc s.pX s.pY (s.i_over.trans s.j_over.symm)
      rw [hdesc]
    · rw [← Category.assoc, he_inr]
      have hdesc : Stacks.AlgebraicGeometry.pushoutInr s ≫
          Stacks.AlgebraicGeometry.pushoutToBase s = b ≫ p :=
        hSit.isPushout.inr_desc s.pX s.pY (s.i_over.trans s.j_over.symm)
      rw [hdesc]
  have hsep_s : IsSeparated (Stacks.AlgebraicGeometry.pushoutToBase s) :=
    Stacks.AlgebraicGeometry.pushoutToBase_isSeparated s
  have hsep : IsSeparated p := by
    rw [hp_eq]
    exact (CategoryTheory.MorphismProperty.cancel_left_of_respectsIso
      (@AlgebraicGeometry.IsSeparated) e.hom
      (Stacks.AlgebraicGeometry.pushoutToBase s)).mpr hsep_s
  have huc : UniversallyClosed p :=
    Stacks.AlgebraicGeometry.universallyClosed_of_jointly_surjective a b p hcov
  haveI : IsSeparated p := hsep
  haveI : UniversallyClosed p := huc
  exact IsProper.mk

/-- If a pushout of two closed immersions is locally of finite presentation over a base and one
piece is locally of finite presentation over the base, then any smooth point of that piece away
from the glued locus maps to a smooth point of the pushout over the base. -/
theorem A7 {S Z X Y P : Scheme.{u}} {i : Z ⟶ X} {j : Z ⟶ Y} {a : X ⟶ P} {b : Y ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion j] (h : IsPushout i j a b) (p : P ⟶ S)
    [LocallyOfFinitePresentation p] [LocallyOfFinitePresentation (a ≫ p)] (x : X)
    (hx : x ∈ (a ≫ p).smoothLocus) (hxi : x ∉ Set.range i) : a x ∈ p.smoothLocus := by
  classical
  obtain ⟨ha, hb, hpb, hcov⟩ := pushoutBasic_A4 (S := S) h
  haveI : IsClosedImmersion a := ha
  haveI : IsClosedImmersion b := hb
  let U : P.Opens := ⟨(Set.range ⇑b)ᶜ,
    isOpen_compl_iff.mpr (inferInstance : IsClosedImmersion b).isClosedEmbedding.2⟩
  have hbU : b ⁻¹ᵁ U = ⊥ := by
    ext y
    simp [U]
  have haxU : a x ∈ U := by
    show a x ∉ Set.range ⇑b
    rintro ⟨y, hxy⟩
    obtain ⟨z, hz1, hz2⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := a) (g := b)
        x y hxy.symm
    have hweq : i (hpb.isoPullback.inv z) = x := by
      rw [← Scheme.Hom.comp_apply, hpb.isoPullback_inv_fst, hz1]
    exact hxi ⟨hpb.isoPullback.inv z, hweq⟩
  haveI : IsIso (a ∣_ U) :=
    Stacks.AlgebraicGeometry.isIso_morphismRestrict_of_isPushout_of_preimage_eq_bot h U hbU
  let V : X.Opens := a ⁻¹ᵁ U
  let xV : V.toScheme := ⟨x, haxU⟩
  have hVx : V.ι xV = x := by
    rw [Scheme.Opens.ι_apply]
  have hxV : xV ∈ (V.ι ≫ (a ≫ p)).smoothLocus := by
    rw [← Scheme.Hom.preimage_smoothLocus_eq V.ι (a ≫ p)]
    show V.ι xV ∈ (a ≫ p).smoothLocus
    rw [hVx]
    exact hx
  have hmap1 : V.ι ≫ (a ≫ p) = (a ∣_ U) ≫ (U.ι ≫ p) := by
    rw [← Category.assoc V.ι a p, ← Category.assoc (a ∣_ U) U.ι p,
      morphismRestrict_ι a U]
  have hx2 : xV ∈ ((a ∣_ U) ≫ (U.ι ≫ p)).smoothLocus := by
    rw [← Hironaka.Resolution.smoothLocus_congr hmap1]
    exact hxV
  have hyU : ((a ∣_ U) xV) ∈ (U.ι ≫ p).smoothLocus := by
    rw [← Scheme.Hom.preimage_smoothLocus_eq (a ∣_ U) (U.ι ≫ p)] at hx2
    exact hx2
  have hxU : U.ι ((a ∣_ U) xV) ∈ p.smoothLocus := by
    have hpre := Scheme.Hom.preimage_smoothLocus_eq U.ι p
    have hy' : ((a ∣_ U) xV) ∈ (U.ι ⁻¹ᵁ p.smoothLocus : U.toScheme.Opens) := by
      rw [hpre]
      exact hyU
    exact hy'
  have hpt : U.ι ((a ∣_ U) xV) = a x := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι a U, Scheme.Hom.comp_apply, hVx]
  rw [← hpt]
  exact hxU

end HodgeAtoms.Stack
