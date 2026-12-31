module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.Sheaf

import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Sites.LocallyFullyFaithful
import TauCeti.CategoryTheory.Limits.Final

public section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- The essential-image inclusion of a cover-dense functor is cover-dense: every arrow through
the original functor factors through the inclusion, so `Sieve.coverByImage` only gets larger. -/
theorem essImage_ι_isCoverDense {Sq : Type*} [Category Sq] {C : Type*} [Category C]
    (J : GrothendieckTopology C) (p : Sq ⥤ C) [p.IsCoverDense J] :
    p.essImage.ι.IsCoverDense J where
  is_cover U := by
    refine J.superset_covering ?_ (Functor.is_cover_of_isCoverDense p J U)
    intro V f hf
    obtain ⟨h⟩ := hf
    exact ⟨{
      obj := p.toEssImage.obj h.obj
      lift := h.lift
      map := h.map
      fac := h.fac
    }⟩

/-- If every structured arrow into `p` is preconnected, then `p.toEssImage` is final.
`StructuredArrow.post` along the fully faithful inclusion is an equivalence, so preconnectedness
passes to the structured arrows of `toEssImage`. Essential surjectivity of `toEssImage` supplies
an object via the inverse of `objObjPreimageIso`. -/
theorem toEssImage_final_of_preconnected {Sq : Type*} [Category Sq] {C : Type*} [Category C]
    (p : Sq ⥤ C) (hPre : ∀ U : C, IsPreconnected (StructuredArrow U p)) :
    p.toEssImage.Final where
  out Y := by
    let q := p.toEssImage
    let i := p.essImage.ι
    have hPreY : IsPreconnected (StructuredArrow Y q) :=
      (isPreconnected_iff_of_equivalence
        (StructuredArrow.post Y q i).asEquivalence).mpr (hPre (i.obj Y))
    exact {
      toIsPreconnected := hPreY
      is_nonempty := ⟨StructuredArrow.mk (q.objObjPreimageIso Y).inv⟩
    }

/-- Whiskering along `p.op` is whiskering along `toEssImage.op` after whiskering along the
essential-image inclusion. Both factorizations agree on components. -/
theorem whiskerLeft_toEssImage_comp {Sq : Type*} [Category Sq] {C : Type*} [Category C]
    {A : Type*} [Category A] (p : Sq ⥤ C) (E : A) (P : Cᵒᵖ ⥤ A)
    (φ : (Functor.const Cᵒᵖ).obj E ⟶ P) :
    Functor.whiskerLeft p.toEssImage.op (Functor.whiskerLeft p.essImage.ι.op φ) =
      Functor.whiskerLeft p.op φ := by
  ext S
  simp [Functor.whiskerLeft_app]

/-- Let `p : Sq ⥤ C` be cover-dense, and suppose each structured-arrow category `StructuredArrow U p`
is preconnected. Whiskering along `p.op` is then a bijection on morphisms from a constant presheaf
into the underlying presheaf of a sheaf. The two categories may live in different universes.
The restriction bijectivity hypothesized by `inverse_image_exact_transpose_iso` is the application
`coverDensePreconnectedWhiskerBijective J p hPre (AddCommGrpCat.of (ULift.{u} ℤ)) G`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.cover_dense_preconnected_whisker"]
theorem coverDensePreconnectedWhiskerBijective {Sq : Type*} [Category Sq] {C : Type*} [Category C]
    (J : GrothendieckTopology C) (p : Sq ⥤ C) [p.IsCoverDense J]
    (hPre : ∀ U : C, IsPreconnected (StructuredArrow U p))
    {A : Type*} [Category A] (E : A) (G : Sheaf J A) :
    Function.Bijective
      (fun φ : (Functor.const Cᵒᵖ).obj E ⟶ (sheafToPresheaf J A).obj G =>
        Functor.whiskerLeft p.op φ) := by
  let i := p.essImage.ι
  let q := p.toEssImage
  have : i.IsCoverDense J := essImage_ι_isCoverDense J p
  have : q.Final := toEssImage_final_of_preconnected p hPre
  let P := (sheafToPresheaf J A).obj G
  let eRestrict :=
    (Functor.IsCoverDense.restrictHomEquivHom (G := i)
      (ℱ := (Functor.const Cᵒᵖ).obj E) (ℱ' := G)).symm
  let eConst := Functor.Initial.constHomEquiv q.op (i.op ⋙ P) E
  have hcomp : ∀ φ : (Functor.const Cᵒᵖ).obj E ⟶ P,
      (eRestrict.trans eConst) φ = Functor.whiskerLeft p.op φ := by
    intro φ
    rw [Equiv.trans_apply]
    rw [Functor.Initial.constHomEquiv_apply]
    rw [show eRestrict φ = Functor.whiskerLeft i.op φ from rfl]
    exact whiskerLeft_toEssImage_comp p E P φ
  have hfun :
      (fun φ : (Functor.const Cᵒᵖ).obj E ⟶ P => (eRestrict.trans eConst) φ) =
        fun φ => Functor.whiskerLeft p.op φ := by
    funext φ
    exact hcomp φ
  rw [← hfun]
  exact (eRestrict.trans eConst).bijective

end HodgeAtoms.Stack
