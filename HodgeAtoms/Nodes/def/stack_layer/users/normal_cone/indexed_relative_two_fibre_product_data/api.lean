module

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.indexed_relative_two_fibre_product_data
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.indexed_relative_two_fibre_product_data

public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Reindexing the finite enumeration preserves the smooth representability of the
corresponding factor projection. -/
@[blueprint "indexed_relative_two_fibre_product_data_proj_reindex"]
theorem indexedRelativeTwoFibreProductData_proj_reindex
    {I : Type*} (n : ℕ) (e : Fin (n + 1) ≃ I) (S : SchPseudofunctor.{u})
    (P : I → Scheme.{u})
    (f : ∀ i, (schemeStack (P i)).toSchPseudofunctor ⟶ S)
    (h : ∀ j : Fin (n + 1),
      IsRepresentableWith (HoldsViaSome @Smooth)
        ((indexedRelativeTwoFibreProductData n (Equiv.refl (Fin (n + 1))) S
          (fun j => P (e j)) (fun j => f (e j))).2.2 j).1) :
    ∀ i : I, IsRepresentableWith (HoldsViaSome @Smooth)
      ((indexedRelativeTwoFibreProductData n e S P f).2.2 i).1 := by
  classical
  let result := Nat.rec
    (motive := fun m => ∀ (Q : Fin (m + 1) → Scheme.{u})
      (q : ∀ j, (schemeStack (Q j)).toSchPseudofunctor ⟶ S),
      Σ Z : SchPseudofunctor.{u}, Σ p : Z ⟶ S,
        ∀ j, Σ π : Z ⟶ (schemeStack (Q j)).toSchPseudofunctor, π ≫ q j ≅ p)
    (fun Q q => ⟨(schemeStack (Q 0)).toSchPseudofunctor, q 0,
      fun j => Fin.cases ⟨𝟙 _, λ_ (q 0)⟩ (fun k => Fin.elim0 k) j⟩)
    (fun m previous Q q =>
      let prior := previous (fun j => Q j.castSucc) (fun j => q j.castSucc)
      let next := q (Fin.last (m + 1))
      let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} prior.2.1 next
      ⟨TauCeti.Stack.twoFiberProduct.{u + 1, u} prior.2.1 next, first ≫ prior.2.1,
        Fin.lastCases
          ⟨TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} prior.2.1 next,
            (twoFibreProductComm.{u, u + 1} prior.2.1 next).symm⟩
          (fun j => ⟨first ≫ (prior.2.2 j).1,
            (α_ first (prior.2.2 j).1 (q j.castSucc)) ≪≫
              whiskerLeftIso first (prior.2.2 j).2⟩)⟩)
    n (fun j => P (e j)) (fun j => f (e j))
  let R : I → Type _ := fun i =>
    Σ π : result.1 ⟶ (schemeStack (P i)).toSchPseudofunctor, π ≫ f i ≅ result.2.1
  let Q : I → Type _ := fun i =>
    PSigma fun d : R i => IsRepresentableWith (HoldsViaSome @Smooth) d.1
  let R0 : Fin (n + 1) → Type _ := fun j => R (e j)
  have hraw : ∀ j : Fin (n + 1), IsRepresentableWith (HoldsViaSome @Smooth)
      ((result.2.2 j).1) := by
    intro j
    let raw : ∀ a : Fin (n + 1), R0 ((Equiv.refl (Fin (n + 1))) a) :=
      fun a => result.2.2 a
    have hcast : cast (congrArg R0
        ((Equiv.refl (Fin (n + 1))).apply_symm_apply j))
        (result.2.2 ((Equiv.refl (Fin (n + 1))).symm j)) = result.2.2 j := by
      apply cast_eq_iff_heq.mpr
      exact HEq.rfl
    have hj := h j
    change IsRepresentableWith (HoldsViaSome @Smooth)
      ((Equiv.piCongrLeft R0 (Equiv.refl (Fin (n + 1))) raw j).1) at hj
    rw [Equiv.piCongrLeft_apply_eq_cast] at hj
    change IsRepresentableWith (HoldsViaSome @Smooth)
      ((cast (congrArg R0 ((Equiv.refl (Fin (n + 1))).apply_symm_apply j))
        (result.2.2 ((Equiv.refl (Fin (n + 1))).symm j))).1) at hj
    rw [hcast] at hj
    exact hj
  let hQ : ∀ j : Fin (n + 1), Q (e j) := fun j => ⟨result.2.2 j, hraw j⟩
  have cast_fst {a b : I} (hab : a = b) (x : Q a) :
      (cast (congrArg Q hab) x).1 = cast (congrArg R hab) x.1 := by
    cases hab
    rfl
  intro i
  have hdata : (Equiv.piCongrLeft Q e hQ i).1 =
      Equiv.piCongrLeft R e result.2.2 i := by
    simp only [Equiv.piCongrLeft_apply_eq_cast]
    rw [cast_fst]
    exact e.apply_symm_apply i
  have haug := (Equiv.piCongrLeft Q e hQ i).2
  rw [hdata] at haug
  simpa [indexedRelativeTwoFibreProductData, result] using haug

end HodgeAtoms.Stack
