module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality

public section

open CategoryTheory
open scoped BigOperators Classical

namespace HodgeAtoms

/-- Pullback of an integral-type degree two class commutes with coefficient change and unlifting. -/
theorem singularClass_change_unlift_pullback {R k : Type} [CommRing R] [CommRing k] (φ : R →+* k)
    {X Y : TopCat.{0}} (gTop : X ⟶ Y)
    (c₁ : X.singularCohomology (ModuleCat.of R (ULift.{0} R)) R
      (ModuleCat.of R (ULift.{0} R)) 2)
    (c₂ : Y.singularCohomology (ModuleCat.of R (ULift.{0} R)) R
      (ModuleCat.of R (ULift.{0} R)) 2)
    (hc : (TopCat.singularCohomologyMap (R := ModuleCat.of R (ULift.{0} R)) (k := R)
      (M := ModuleCat.of R (ULift.{0} R)) gTop 2).hom c₂ = c₁) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) gTop 2).hom
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso k Y).1).hom.hom
        (((singularCoefficientChange.{0} φ Y).1.2 2).hom c₂)) =
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) 2).mapIso
      (singularCochainULiftIso k X).1).hom.hom
      (((singularCoefficientChange.{0} φ X).1.2 2).hom c₁) := by
  have hsq : ∀ {A₁ A₂ : ModuleCat.{0} R} {B₁ B₂ : ModuleCat.{0} k}
      (f : A₂ ⟶ A₁) (g : B₂ ⟶ B₁)
      (u₁ : A₁ ⟶ (ModuleCat.restrictScalars φ).obj B₁)
      (u₂ : A₂ ⟶ (ModuleCat.restrictScalars φ).obj B₂)
      (_ : f ≫ u₁ = u₂ ≫ (ModuleCat.restrictScalars φ).map g) (a : A₂),
      g.hom (u₂.hom a) = u₁.hom (f.hom a) := by
    intro A₁ A₂ B₁ B₂ f g u₁ u₂ h a
    have h1 := congrArg (fun u => u.hom a) h
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at h1
    exact h1.symm
  have hsq2 : ∀ {A₁ A₂ B₁ B₂ : ModuleCat.{0} k}
      (f : A₂ ⟶ A₁) (g : B₂ ⟶ B₁) (u₁ : A₁ ⟶ B₁) (u₂ : A₂ ⟶ B₂)
      (_ : f ≫ u₁ = u₂ ≫ g) (a : A₂),
      g.hom (u₂.hom a) = u₁.hom (f.hom a) := by
    intro A₁ A₂ B₁ B₂ f g u₁ u₂ h a
    have h1 := congrArg (fun u => u.hom a) h
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at h1
    exact h1.symm
  have hu := hsq2 _ _ _ _ ((singularCochainULiftIso_naturality k gTop).2 2)
    (((singularCoefficientChange.{0} φ Y).1.2 2).hom c₂)
  have hcoeff := hsq _ _ _ _ ((singularCoefficientChange_naturality φ gTop).2 2) c₂
  rw [hu, hcoeff, hc]

private theorem linear_int_eq :
    (Linear.preadditiveIntLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ)) =
      ModuleCat.instLinear := by
  cases (Linear.preadditiveIntLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ)) with
  | mk h₁ _ _ =>
    cases (ModuleCat.instLinear : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ)) with
    | mk h₂ _ _ =>
      congr
      funext X Y
      exact Subsingleton.elim _ _

private theorem cast_int_c1 {l₁ l₂ : CategoryTheory.Linear ℤ (ModuleCat.{0} ℤ)} (hl : l₁ = l₂)
    {X Y : TopCat.{0}} (gTop : X ⟶ Y)
    (c₁ : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
      l₁ (ModuleCat.of ℤ (ULift.{0} ℤ)) X 2)
    (c₂ : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
      l₁ (ModuleCat.of ℤ (ULift.{0} ℤ)) Y 2)
    (hc : (@TopCat.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
      l₁ (ModuleCat.of ℤ (ULift.{0} ℤ)) X Y gTop 2).hom c₂ = c₁) :
    (@TopCat.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
      l₂ (ModuleCat.of ℤ (ULift.{0} ℤ)) X Y gTop 2).hom
      (cast (congrArg (fun l => (@TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ l (ModuleCat.of ℤ (ULift.{0} ℤ)) Y 2 : Type)) hl) c₂) =
    cast (congrArg (fun l => (@TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _
      (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ l (ModuleCat.of ℤ (ULift.{0} ℤ)) X 2 : Type)) hl) c₁ := by
  subst hl
  exact hc

private theorem int_class_cast_eq (k : Type) [CommRing k] (X : TopCat.{0})
    (c : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
      Linear.preadditiveIntLinear (ModuleCat.of ℤ (ULift.{0} ℤ)) X 2) :
    ((singularCoefficientChange.{0} (Int.castRingHom k) X).1.2 2).hom
        (cast (congrArg (fun l => (@TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ l (ModuleCat.of ℤ (ULift.{0} ℤ)) X 2 : Type))
          linear_int_eq) c) =
      ((singularCoefficientChange.{0} (Int.castRingHom k) X).1.2 2).hom c := by
  congr 1

/-- The pullback identity of `singularClass_change_unlift_pullback` for integral classes written
with the preadditive `ℤ`-linear structure, as characteristic classes are. -/
theorem singularClass_change_unlift_pullback_int (k : Type) [CommRing k]
    {X Y : TopCat.{0}} (gTop : X ⟶ Y)
    (c₁ : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
      Linear.preadditiveIntLinear (ModuleCat.of ℤ (ULift.{0} ℤ)) X 2)
    (c₂ : @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
      Linear.preadditiveIntLinear (ModuleCat.of ℤ (ULift.{0} ℤ)) Y 2)
    (hc : (@TopCat.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
      Linear.preadditiveIntLinear (ModuleCat.of ℤ (ULift.{0} ℤ)) X Y gTop 2).hom c₂ = c₁) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) gTop 2).hom
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso k Y).1).hom.hom
        (((singularCoefficientChange.{0} (Int.castRingHom k) Y).1.2 2).hom c₂)) =
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) 2).mapIso
      (singularCochainULiftIso k X).1).hom.hom
      (((singularCoefficientChange.{0} (Int.castRingHom k) X).1.2 2).hom c₁) := by
  have h1 := cast_int_c1 linear_int_eq gTop c₁ c₂ hc
  have h2 := singularClass_change_unlift_pullback (Int.castRingHom k) gTop _ _ h1
  rwa [int_class_cast_eq k Y, int_class_cast_eq k X] at h2

/-- A Grothendieck relation pulls back along a continuous map over the base. -/
theorem grothendieck_relation_pullback (T : Type) [TopologicalSpace T] (k : Type) [CommRing k]
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (π₁ : C(X, T)) (π₂ : C(Y, T))
    (hπ : π₂.comp g = π₁)
    (pK₁ : (TopCat.of X).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 2)
    (pK₂ : (TopCat.of Y).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 2)
    (hpK : (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
      (M := ModuleCat.of k k) (TopCat.ofHom g) 2).hom pK₂ = pK₁)
    (r : ℕ) (c : Fin (r + 1) → OrdinaryCohomologyRing T k)
    (hrel₂ : ∑ i : Fin (r + 1),
      (DirectSum.map fun n =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
          (TopCat.ofHom π₂) n).hom.toAddMonoidHom) (c i) *
        (DirectSum.of (fun n : ℕ => ((TopCat.of Y).singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) n : Type)) 2 pK₂) ^ (r - i.1) = 0) :
    ∑ i : Fin (r + 1),
      (DirectSum.map fun n =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
          (TopCat.ofHom π₁) n).hom.toAddMonoidHom) (c i) *
        (DirectSum.of (fun n : ℕ => ((TopCat.of X).singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) n : Type)) 2 pK₁) ^ (r - i.1) = 0 := by
  have hgStar_of : ∀ (n : ℕ)
      (x : (TopCat.of Y).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n),
      ordinaryCohomologyPullback k g
        (DirectSum.of (fun m : ℕ => ((TopCat.of Y).singularCohomology (ModuleCat.of k k) k
          (ModuleCat.of k k) m : Type)) n x) =
      DirectSum.of (fun m : ℕ => ((TopCat.of X).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k k) m : Type)) n
        ((TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k k) (TopCat.ofHom g) n).hom x) := by
    intro n x
    have hlin := congrArg (fun L => L (DirectSum.of
      (fun m : ℕ => ((TopCat.of Y).singularCohomology (ModuleCat.of k k) k
        (ModuleCat.of k k) m : Type)) n x))
      (ordinaryCohomologyPullback_toLinearMap k (TopCat.ofHom g))
    simpa [TopCat.ofHom_hom, DirectSum.lmap_of] using hlin
  have hgStar_pi : ∀ x : OrdinaryCohomologyRing T k,
      ordinaryCohomologyPullback k g
        (DirectSum.map (fun n =>
          (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
            (TopCat.ofHom π₂) n).hom.toAddMonoidHom) x) =
      DirectSum.map (fun n =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
          (TopCat.ofHom π₁) n).hom.toAddMonoidHom) x := by
    intro x
    refine DirectSum.induction_on x (by simp) (fun n a => ?_) (fun a b ha hb => by
      rw [map_add, map_add, map_add, ha, hb])
    rw [DirectSum.map_of, DirectSum.map_of, hgStar_of]
    congr 1
    have hcompTop : TopCat.ofHom π₁ = TopCat.ofHom g ≫ TopCat.ofHom π₂ := by
      rw [← TopCat.ofHom_comp, hπ]
    rw [hcompTop, TopCat.singularCohomologyMap_comp]
    rfl
  have h0 := congrArg (ordinaryCohomologyPullback k g) hrel₂
  rw [map_zero, map_sum] at h0
  refine Eq.trans ?_ h0
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, hgStar_pi, hgStar_of, hpK]

end HodgeAtoms
