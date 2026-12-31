module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_jet_trivialization
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_jet_trivialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stalk_order
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
import Mathlib.AlgebraicGeometry.ResidueField

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The stalk criterion for contact order is invariant under a pointed change of coordinates. -/
theorem contact_stalkIdeal_iso {X Y W : Scheme.{u}} (e : X ≅ Y) (f : Y ⟶ W)
    (D : W.IdealSheafData) (p : X) (q : Y) (hp : e.hom p = q) (j : ℕ) :
    (D.comap (e.hom ≫ f)).stalkIdeal p ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk p) ^ j ↔
    (D.comap f).stalkIdeal q ≤ IsLocalRing.maximalIdeal (Y.presheaf.stalk q) ^ j := by
  have go {A B : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ W) (x : A) (y : B) (h : a x = y)
      (hy : (D.comap b).stalkIdeal y ≤ IsLocalRing.maximalIdeal (B.presheaf.stalk y) ^ j) :
      (D.comap (a ≫ b)).stalkIdeal x ≤ IsLocalRing.maximalIdeal (A.presheaf.stalk x) ^ j := by
    subst y
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.stalkIdeal_comap]
    refine (Ideal.map_mono hy).trans ?_
    rw [Ideal.map_pow]
    exact pow_le_pow_left' (IsLocalRing.map_maximalIdeal_le _) _
  refine ⟨fun h => ?_, go e.hom f p q hp⟩
  have he : e.inv q = p := by rw [← hp, ← Scheme.Hom.comp_apply, e.hom_inv_id]; rfl
  simpa only [e.inv_hom_id_assoc] using go e.inv (e.hom ≫ f) q p he h

/-- Contact order at a geometric marking is unchanged by arbitrary base change. -/
theorem contactOrderGe_baseChange {T U W : Scheme.{u}} {m : ℕ}
    (P : PointedPrestableFamily T m) (idx : Fin m) (f : P.total ⟶ W)
    (D : W.IdealSheafData) (hD : D.IsEffectiveCartier) (j : ℕ) (g : U ⟶ T) (x : U) :
    HasContactOrderGe (P.pullback g) idx (pullback.fst P.toBase g ≫ f) D j x ↔
      HasContactOrderGe P idx f D j (g x) := by
  let test {K : Type u} [Field K] (Q : PointedPrestableFamily (Spec (.of K)) m)
      (a : Q.total ⟶ W) : Prop :=
    let p := Q.marking idx (IsLocalRing.closedPoint K)
    (D.comap a).stalkIdeal p ≤ IsLocalRing.maximalIdeal (Q.total.presheaf.stalk p) ^ j
  have iter {V : Scheme.{u}} {K : Type u} [Field K] (b : V ⟶ T) (a : Spec (.of K) ⟶ V) :
      test ((P.pullback b).pullback a)
        (pullback.fst (P.pullback b).toBase a ≫ pullback.fst P.toBase b ≫ f) ↔
      test (P.pullback (a ≫ b)) (pullback.fst P.toBase (a ≫ b) ≫ f) := by
    let e := pullbackLeftPullbackSndIso P.toBase b a
    have he : e.hom ((P.pullback b).pullback a |>.marking idx (IsLocalRing.closedPoint K)) =
        (P.pullback (a ≫ b)).marking idx (IsLocalRing.closedPoint K) := by
      have hm := (P.pullbackCompIso b a).hom.marking_comp_hom idx
      rw [PointedPrestableFamily.pullbackCompIso_hom_hom] at hm
      exact congrArg (fun l : Spec (.of K) ⟶ (P.pullback (a ≫ b)).total =>
        l (IsLocalRing.closedPoint K)) hm
    have h := contact_stalkIdeal_iso e (pullback.fst P.toBase (a ≫ b) ≫ f) D _ _ he j
    rw [show e.hom ≫ pullback.fst P.toBase (a ≫ b) ≫ f = _ from
      pullbackLeftPullbackSndIso_hom_fst_assoc P.toBase b a f] at h
    exact h
  let b := T.fromSpecResidueField (g x)
  let a := Spec.map (g.residueFieldMap x)
  have hcomp : a ≫ b = U.fromSpecResidueField x ≫ g :=
    g.SpecMap_residueFieldMap_fromSpecResidueField x
  have h := iter g (U.fromSpecResidueField x)
  have hh := h.trans (iff_of_eq (congrArg (fun z : Spec (U.residueField x) ⟶ T =>
    test (P.pullback z) (pullback.fst P.toBase z ≫ f)) hcomp.symm))
  rw [HasContactOrderGe_def, HasContactOrderGe_def]
  exact (pointedPrestableFamily_contact_le_pow_iff_stalkIdeal_le_pow
    ((P.pullback g).pullback (U.fromSpecResidueField x)) idx _ D hD j).trans
    (hh.trans ((iter b a).symm.trans
      (((pointedPrestableFamily_contact_stalkIdeal_baseChange (P.pullback b) idx
        (pullback.fst P.toBase b ≫ f) D a).1 j).trans
        (pointedPrestableFamily_contact_le_pow_iff_stalkIdeal_le_pow (P.pullback b)
          idx (pullback.fst P.toBase b ≫ f) D hD j).symm)))

/-- A pointed isomorphism preserving the pulled-back divisor ideal preserves all orders
of contact. This allows the two maps to differ by an action preserving the divisor. -/
theorem contactOrderGe_invariant {T W : Scheme.{u}} {m : ℕ}
    {P Q : PointedPrestableFamily T m} (e : P ≅ Q) (idx : Fin m)
    (f : P.total ⟶ W) (g : Q.total ⟶ W) (D : W.IdealSheafData)
    (hD : D.IsEffectiveCartier) (he : D.comap f = D.comap (e.hom.hom ≫ g)) (j : ℕ) (t : T) :
    HasContactOrderGe P idx f D j t ↔ HasContactOrderGe Q idx g D j t := by
  let a := T.fromSpecResidueField t
  let i := (PointedPrestableFamily.pullbackFunctor a).mapIso e
  let E : (P.pullback a).total ≅ (Q.pullback a).total :=
    (PointedPrestableFamily.toOver ⋙ Over.forget _).mapIso i
  let x := IsLocalRing.closedPoint (T.residueField t)
  have hx : E.hom ((P.pullback a).marking idx x) = (Q.pullback a).marking idx x :=
    congrArg (fun l : Spec (T.residueField t) ⟶ (Q.pullback a).total => l x)
      (i.hom.marking_comp_hom idx)
  have hw : pullback.fst P.toBase a ≫ e.hom.hom = E.hom ≫ pullback.fst Q.toBase a :=
    (PointedPrestableFamily.isPullback_pullbackMap_hom a e.hom).w
  have hh : D.comap (pullback.fst P.toBase a ≫ f) =
      D.comap (E.hom ≫ pullback.fst Q.toBase a ≫ g) := by
    rw [Scheme.IdealSheafData.comap_comp, he, ← Scheme.IdealSheafData.comap_comp,
      ← Category.assoc, hw]
    exact congrArg (fun z => D.comap z) (Category.assoc E.hom (pullback.fst Q.toBase a) g)
  have h := contact_stalkIdeal_iso E (pullback.fst Q.toBase a ≫ g) D _ _ hx j
  rw [← hh] at h
  rw [HasContactOrderGe_def, HasContactOrderGe_def]
  exact (pointedPrestableFamily_contact_le_pow_iff_stalkIdeal_le_pow
    (P.pullback a) idx (pullback.fst P.toBase a ≫ f) D hD j).trans (h.trans
      (pointedPrestableFamily_contact_le_pow_iff_stalkIdeal_le_pow
        (Q.pullback a) idx (pullback.fst Q.toBase a ≫ g) D hD j).symm)

end HodgeAtoms
