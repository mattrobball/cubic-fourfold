module

public import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images

public section
open CategoryTheory Limits

namespace HodgeAtoms

/-- Reflect an identification or vanishing of the image of a conjugate
endomorphism through an equivalence of abelian categories: if `q` is conjugate
to `p` under the equivalence (transported along `e`), then the image of `p` is
the preimage of the image of `q`, so nonemptiness of `image q ≅ F.obj V` gives
`image p ≅ V`, and vanishing of `image q` gives vanishing of `image p`. -/
theorem bigJFixed_weight_reflection {A D : Type*} [Category* A] [Category* D]
    [Abelian A] [Abelian D] (F : A ⥤ D) [F.IsEquivalence] {U V : A} (p : U ⟶ U)
    {W : D} (e : F.obj U ≅ W) (q : W ⟶ W) (h : e.hom ≫ q = F.map p ≫ e.hom) :
    (Nonempty (image q ≅ F.obj V) → Nonempty (image p ≅ V)) ∧
      (IsZero (image q) → IsZero (image p)) := by
  have harr : Arrow.mk (F.map p) ≅ Arrow.mk q := Arrow.isoMk e e h
  have iso2 : image (F.map p) ≅ image q := im.mapIso harr
  have isoA : F.obj (image p) ≅ image q := (PreservesImage.iso F p).symm.trans iso2
  refine ⟨fun hq => ?_, fun hz => ?_⟩
  · obtain ⟨i⟩ := hq
    exact ⟨F.preimageIso (isoA.trans i)⟩
  · have hzF : IsZero (F.obj (image p)) := hz.of_iso isoA
    rw [IsZero.iff_id_eq_zero]
    apply F.map_injective
    rw [F.map_id]
    exact hzF.eq_of_tgt _ _

end HodgeAtoms
