module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Properties
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleAffineRefinement
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.MorphismProperty.Local
import Mathlib.Tactic.Choose

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- A scheme morphism which represents an algebraic space over `E`, and which is
etale and surjective after pullback to an affine etale neighbourhood of every
point of `E`, is itself etale and surjective. -/
@[blueprint "finite_scheme_map_etale_surj_of_etale_local"]
theorem finiteSchemeMap_etaleSurj_of_etaleLocal
    {E : Scheme.{u}} {F : SchemePresheaf.{u}} (hF : IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj E) (T : Scheme.{u}) (e : yoneda.obj T ≅ F) (k : T ⟶ E)
    (hk : e.hom ≫ q = yoneda.map k)
    (hLoc : ∀ x : E, ∃ (V : Scheme.{u}) (v : V ⟶ E),
      IsAffine V ∧ Etale v ∧ x ∈ Set.range v ∧
        ∃ (Z : Scheme.{u}) (f : Z ⟶ V)
          (iso : yoneda.obj Z ≅ pullback q (yoneda.map v)),
          Etale f ∧ Surjective f ∧
            iso.hom ≫ pullback.snd q (yoneda.map v) = yoneda.map f) :
    Etale k ∧ Surjective k := by
  classical
  have _ := hF
  choose V v hpack using hLoc
  have hRest (x : E) :
      IsAffine (V x) ∧ Etale (v x) ∧ x ∈ Set.range (v x) ∧
        ∃ (Z : Scheme.{u}) (f : Z ⟶ V x)
          (iso : yoneda.obj Z ≅ pullback q (yoneda.map (v x))),
          Etale f ∧ Surjective f ∧
            iso.hom ≫ pullback.snd q (yoneda.map (v x)) = yoneda.map f :=
    hpack x
  have hvEt (x : E) : Etale (v x) := (hRest x).2.1
  have hx (x : E) : x ∈ Set.range (v x) := (hRest x).2.2.1
  have hEx : ∀ x : E, ∃ (Z : Scheme.{u}) (f : Z ⟶ V x)
      (iso : yoneda.obj Z ≅ pullback q (yoneda.map (v x))),
      Etale f ∧ Surjective f ∧
        iso.hom ≫ pullback.snd q (yoneda.map (v x)) = yoneda.map f :=
    fun x => (hRest x).2.2.2
  choose Z f isoZ hpack2 using hEx
  have hEt (x : E) : Etale (f x) := (hpack2 x).1
  have hSurjF (x : E) : Surjective (f x) := (hpack2 x).2.1
  have hcomm (x : E) :
      (isoZ x).hom ≫ pullback.snd q (yoneda.map (v x)) = yoneda.map (f x) :=
    (hpack2 x).2.2
  have hq : e.inv ≫ yoneda.map k = q := by
    rw [← hk, Iso.inv_hom_id_assoc]
  /- Yoneda preserves pullbacks and is fully faithful, so `Z x` is the scheme
  pullback of `k` along `v x`, over `V x`. -/
  have hCompare (x : E) : ∃ (φ : Z x ≅ pullback k (v x)),
      φ.hom ≫ pullback.snd k (v x) = f x := by
    have hcond1 :
        (pullback.fst q (yoneda.map (v x)) ≫ e.inv) ≫ yoneda.map k =
          pullback.snd q (yoneda.map (v x)) ≫ yoneda.map (v x) := by
      rw [Category.assoc, hq, pullback.condition]
    have hcond2 :
        (pullback.fst (yoneda.map k) (yoneda.map (v x)) ≫ e.hom) ≫ q =
          pullback.snd (yoneda.map k) (yoneda.map (v x)) ≫ yoneda.map (v x) := by
      rw [Category.assoc, hk, pullback.condition]
    let γhom : pullback q (yoneda.map (v x)) ⟶
        pullback (yoneda.map k) (yoneda.map (v x)) :=
      pullback.lift (pullback.fst q (yoneda.map (v x)) ≫ e.inv)
        (pullback.snd q (yoneda.map (v x))) hcond1
    let γinv : pullback (yoneda.map k) (yoneda.map (v x)) ⟶
        pullback q (yoneda.map (v x)) :=
      pullback.lift (pullback.fst (yoneda.map k) (yoneda.map (v x)) ≫ e.hom)
        (pullback.snd (yoneda.map k) (yoneda.map (v x))) hcond2
    have hidP : γhom ≫ γinv = 𝟙 (pullback q (yoneda.map (v x))) := by
      dsimp only [γhom, γinv]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.id_comp, Category.assoc, pullback.lift_fst, ← Category.assoc,
          pullback.lift_fst, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      · rw [Category.id_comp, Category.assoc, pullback.lift_snd, pullback.lift_snd]
    have hidQ : γinv ≫ γhom = 𝟙 (pullback (yoneda.map k) (yoneda.map (v x))) := by
      dsimp only [γhom, γinv]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.id_comp, Category.assoc, pullback.lift_fst, ← Category.assoc,
          pullback.lift_fst, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      · rw [Category.id_comp, Category.assoc, pullback.lift_snd, pullback.lift_snd]
    let γ : pullback q (yoneda.map (v x)) ≅
        pullback (yoneda.map k) (yoneda.map (v x)) :=
      { hom := γhom, inv := γinv, hom_inv_id := hidP, inv_hom_id := hidQ }
    let isoQ : yoneda.obj (Z x) ≅ pullback (yoneda.map k) (yoneda.map (v x)) :=
      (isoZ x).trans γ
    have hisoQ : isoQ.hom ≫ pullback.snd (yoneda.map k) (yoneda.map (v x)) =
        yoneda.map (f x) := by
      rw [Iso.trans_hom, Category.assoc]
      have hγsnd : γ.hom ≫ pullback.snd (yoneda.map k) (yoneda.map (v x)) =
          pullback.snd q (yoneda.map (v x)) := by
        simp only [γ, γhom, pullback.lift_snd]
      rw [hγsnd, hcomm x]
    let iP := Limits.PreservesPullback.iso yoneda k (v x)
    have hInvSnd : iP.inv ≫ yoneda.map (pullback.snd k (v x)) =
        pullback.snd (yoneda.map k) (yoneda.map (v x)) := by
      rw [show iP = Limits.PreservesPullback.iso yoneda k (v x) from rfl,
        ← Limits.PreservesPullback.iso_hom_snd yoneda k (v x), Iso.inv_hom_id_assoc]
    let β : yoneda.obj (Z x) ≅ yoneda.obj (pullback k (v x)) := isoQ.trans iP.symm
    have hβ : β.hom ≫ yoneda.map (pullback.snd k (v x)) = yoneda.map (f x) := by
      rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, hInvSnd, hisoQ]
    refine ⟨yoneda.preimageIso β, ?_⟩
    apply yoneda.map_injective
    simp only [yoneda.map_comp, Functor.preimageIso_hom, yoneda.map_preimage]
    exact hβ
  have hEtale : Etale k := by
    refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
      (P := (@Etale.{u} : MorphismProperty Scheme.{u}))
      (K := Scheme.etalePrecoverage) (f := k) (R := Presieve.ofArrows V v) ?_ ?_
    · rw [Stacks.AlgebraicGeometry.Scheme.ofArrows_mem_etalePrecoverage_iff]
      exact ⟨fun x => ⟨x, hx x⟩, hvEt⟩
    · intro U g _ hg
      obtain ⟨x⟩ := hg
      obtain ⟨φ, hφ⟩ := hCompare x
      have hcomp : Etale (φ.hom ≫ pullback.snd k (v x)) := by
        rw [hφ]
        exact hEt x
      exact (MorphismProperty.cancel_left_of_respectsIso
        (P := (@Etale.{u} : MorphismProperty Scheme.{u})) φ.hom
        (pullback.snd k (v x))).mp hcomp
  have hSurjK : Surjective k := by
    constructor
    intro x
    obtain ⟨y, hy⟩ := hx x
    obtain ⟨z, hz⟩ := (hSurjF x).surj y
    obtain ⟨φ, hφ⟩ := hCompare x
    refine ⟨(pullback.fst k (v x)) (φ.hom z), ?_⟩
    calc
      k ((pullback.fst k (v x)) (φ.hom z))
          = (pullback.fst k (v x) ≫ k) (φ.hom z) := by
            rw [← Scheme.Hom.comp_apply]
      _ = (pullback.snd k (v x) ≫ v x) (φ.hom z) := by
            rw [pullback.condition]
      _ = (v x) ((φ.hom ≫ pullback.snd k (v x)) z) := by
            simp only [Scheme.Hom.comp_apply]
      _ = (v x) ((f x) z) := by rw [hφ]
      _ = (v x) y := by rw [hz]
      _ = x := hy
  exact ⟨hEtale, hSurjK⟩

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
