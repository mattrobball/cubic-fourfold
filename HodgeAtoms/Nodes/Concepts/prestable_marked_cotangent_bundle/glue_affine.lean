module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Pullbacks

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false

/-- Descent of a sheaf on the big fppf site along a jointly surjective
étale family of affine schemes, checking compatibility on affine overlaps. -/
theorem markedLift_glue_affine (R : CommRingCat.{u}) (ι : Type u)
    (A : ι → CommRingCat.{u}) (f : ∀ i, R ⟶ A i)
    (he : ∀ i, Etale (Spec.map (f i)))
    (hs : ∀ x : Spec R, ∃ i, ∃ y : Spec (A i), Spec.map (f i) y = x)
    (F : Scheme.{u}ᵒᵖ ⥤ Type v) (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    (x : ∀ i, F.obj (op (Spec (A i))))
    (hx : ∀ i j (B : CommRingCat.{u}) (p : A i ⟶ B) (q : A j ⟶ B),
      f i ≫ p = f j ≫ q → F.map (Spec.map p).op (x i) = F.map (Spec.map q).op (x j)) :
    ∃! t, ∀ i, F.map (Spec.map (f i)).op t = x i := by
  let π := fun i => Spec.map (f i)
  let U : Scheme.Cover.{u} Scheme.etalePrecoverage (Spec R) :=
    Scheme.Cover.mkOfCovers ι (fun i => Spec (A i)) π hs he
  have hc : Presieve.IsSheafFor F (Presieve.ofArrows (fun i => Spec (A i)) π) := by
    apply ((isSheaf_iff_isSheaf_of_type _ _).mp hF).isSheafFor
    apply Scheme.etaleTopology_le_fppfTopology
    exact U.mem_grothendieckTopology
  apply (Presieve.isSheafFor_arrows_iff_pullbacks F π).mp hc x
  intro i j
  let p := pushout.inl (f i) (f j)
  let q := pushout.inr (f i) (f j)
  have sq : IsPullback (Spec.map p) (Spec.map q) (π i) (π j) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (IsPushout.of_hasPushout _ _)
  let e := sq.isoPullback
  apply (ConcreteCategory.bijective_of_isIso (F.map e.hom.op)).1
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
  dsimp only [e]
  rw [IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd]
  exact hx i j _ p q pushout.condition

end HodgeAtoms.Stack
