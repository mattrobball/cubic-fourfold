module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A morphism relatively representable by algebraic spaces has relative diagonal
representable by schemes. -/
@[blueprint "chart_fibre_presheaf_relative_diagonal_representable"]
theorem relativeDiagonal_representable_of_relativelyRepresentable_map
    {F G : SchemePresheaf.{u}} (f : F ⟶ G)
    (hf : AlgSpace.toPresheaf.relativelyRepresentable f) :
    yoneda.relativelyRepresentable (pullback.diagonal f) := by
  intro T g
  change yoneda.obj T ⟶ pullback f f at g
  let e := AlgSpace.ofSchemeCompToPresheafIso
  let eT := e.hom.app T
  let eTinv := e.inv.app T
  let u := g ≫ pullback.fst f f
  let v := g ≫ pullback.snd f f
  have huv : u ≫ f = v ≫ f := by
    simpa [u, v, Category.assoc] using
      congrArg (fun k => g ≫ k) pullback.condition
  let gT := eT ≫ u ≫ f
  obtain ⟨A, q, k, hP⟩ := hf gT
  have hA_diag : RepresentableDiagonal A.obj := A.property.representableDiagonal
  let a₁ : yoneda.obj T ⟶ A.obj :=
    eTinv ≫ hP.lift (eT ≫ u) (𝟙 _) (by simp [gT, eT, u, Category.assoc])
  let a₂ : yoneda.obj T ⟶ A.obj :=
    eTinv ≫ hP.lift (eT ≫ v) (𝟙 _) (by simp [gT, eT, u, v, Category.assoc, huv])
  have hD : yoneda.relativelyRepresentable (diag A.obj) :=
    representableDiagonal_iff_diag.1 hA_diag
  have hDtest := hD (prod.lift a₁ a₂)
  obtain ⟨B, p, r, hPB⟩ := hDtest
  have ha₁k : a₁ ≫ k = u := by
    dsimp [a₁]
    simp [eTinv, eT, Category.assoc]
  have ha₂k : a₂ ≫ k = v := by
    dsimp [a₂]
    simp [eTinv, eT, Category.assoc]
  have ha₁q : a₁ ≫ q.hom = eTinv := by
    dsimp [a₁]
    simp [eTinv, eT, Category.assoc]
  have ha₂q : a₂ ≫ q.hom = eTinv := by
    dsimp [a₂]
    simp [eTinv, eT, Category.assoc]
  have hr₁ : r = yoneda.map p ≫ a₁ := by
    have h := congrArg (fun x => x ≫ prod.fst) hPB.w
    simpa using h
  have hr₂ : r = yoneda.map p ≫ a₂ := by
    have h := congrArg (fun x => x ≫ prod.snd) hPB.w
    simpa using h
  have hcomm : (r ≫ k) ≫ pullback.diagonal f = yoneda.map p ≫ g := by
    apply pullback.hom_ext
    · simp [Category.assoc, hr₁, ha₁k, u]
    · simp [Category.assoc, hr₂, ha₂k, v]
  let lift : ∀ s : PullbackCone (pullback.diagonal f) g, s.pt ⟶ yoneda.obj B :=
    fun s => by
      have hsu : s.fst = s.snd ≫ u := by
        have h := congrArg (fun x => x ≫ pullback.fst f f) s.condition
        simpa [u] using h
      have hsv : s.fst = s.snd ≫ v := by
        have h := congrArg (fun x => x ≫ pullback.snd f f) s.condition
        simpa [v] using h
      let z := hP.lift s.fst (s.snd ≫ eTinv) (by
        rw [hsu]
        simp [gT, eTinv, eT, Category.assoc])
      have hz₁ : z = s.snd ≫ a₁ := by
        apply hP.hom_ext
        · calc
            z ≫ k = s.fst := by simp [z]
            _ = s.snd ≫ u := hsu
            _ = s.snd ≫ a₁ ≫ k := by simp [ha₁k]
        · simp [z, Category.assoc, ha₁q]
      have hz₂ : z = s.snd ≫ a₂ := by
        apply hP.hom_ext
        · calc
            z ≫ k = s.fst := by simp [z]
            _ = s.snd ≫ v := hsv
            _ = s.snd ≫ a₂ ≫ k := by simp [ha₂k]
        · simp [z, Category.assoc, ha₂q]
      apply hPB.lift z s.snd
      apply prod.hom_ext
      · simpa using hz₁
      · simpa using hz₂
  have lift_fst (s : PullbackCone (pullback.diagonal f) g) :
      lift s ≫ (r ≫ k) = s.fst := by
    dsimp [lift]
    simp
  have lift_snd (s : PullbackCone (pullback.diagonal f) g) :
      lift s ≫ yoneda.map p = s.snd := by
    dsimp [lift]
    simp
  refine ⟨B, p, r ≫ k, IsPullback.of_isLimit
    (PullbackCone.IsLimit.mk hcomm lift ?_ ?_ ?_)⟩
  · exact lift_fst
  · exact lift_snd
  · intro s m hm₁ hm₂
    apply hPB.hom_ext
    · apply hP.hom_ext
      · calc
          m ≫ r ≫ k = s.fst := by simpa [Category.assoc] using hm₁
          _ = lift s ≫ r ≫ k := (lift_fst s).symm
      · calc
          m ≫ r ≫ q.hom =
              m ≫ yoneda.map p ≫ eTinv := by
            rw [hr₁]
            simp [Category.assoc, ha₁q]
          _ = s.snd ≫ eTinv := congrArg (fun x => x ≫ eTinv) hm₂
          _ = lift s ≫ yoneda.map p ≫ eTinv :=
            congrArg (fun x => x ≫ eTinv) (lift_snd s).symm
          _ = lift s ≫ r ≫ q.hom := by
            rw [hr₁]
            simp [Category.assoc, ha₁q]
    · exact hm₂.trans (lift_snd s).symm

end HodgeAtoms.Stack
