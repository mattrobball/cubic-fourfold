module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.derived_comparison.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.cycles
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization.api
import Mathlib.CategoryTheory.Abelian.Exact
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization

/-!
# Maps of derived pullbacks given by maps of termwise pullbacks, on homology
-/

public section

open CategoryTheory Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "cochain" => ComplexShape.up ℤ
local notation "Hh(" X ", " n ")" => DerivedCategory.homologyFunctor (DifferentialStackModules X) n
local notation "fac(" X ", " n ")" =>
  DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n
local notation "Lp(" p ", " hX ", " hU ")" => dmStackDerivedPullback p hX hU
local notation "Mp(" p ", " hX ", " hU ")" => dmModulePullback p hX hU

variable {X U : StackInGroupoids.{u}} {p a : StackInGroupoids.Hom U X} {hX : IsDeligneMumford X}
  {hU : IsDeligneMumford U}

/-- A map of derived pullbacks which is given by a map of the termwise pullbacks induces on homology
the map induced by its terms. -/
theorem derived_map_on_homology [Mp(p, hX, hU).Additive] [Mp(a, hX, hU).Additive]
    [Mp(p, hX, hU).PreservesHomology] [Mp(a, hX, hU).PreservesHomology]
    {n : ℤ}
    (ep : Hh(X, n) ⋙ Mp(p, hX, hU) ≅ Lp(p, hX, hU) ⋙ Hh(U, n))
    (hep : IsDerivedPullbackHomologyComparison.{u + 1} (inducedEtaleRingedToposMorphism p hX hU) n
      (by simpa only [dmModulePullback, dmStackDerivedPullback] using ep))
    (ea : Hh(X, n) ⋙ Mp(a, hX, hU) ≅ Lp(a, hX, hU) ⋙ Hh(U, n))
    (hea : IsDerivedPullbackHomologyComparison.{u + 1} (inducedEtaleRingedToposMorphism a hX hU) n
      (by simpa only [dmModulePullback, dmStackDerivedPullback] using ea))
    {C C' : CochainComplex (DifferentialStackModules X) ℤ}
    [IsIso (dmPullbackCochain a hX hU C')]
    (f : Lp(p, hX, hU).obj (DerivedCategory.Q.obj C) ⟶ Lp(a, hX, hU).obj (DerivedCategory.Q.obj C'))
    (j : (Mp(p, hX, hU).mapHomologicalComplex cochain).obj C ⟶
      (Mp(a, hX, hU).mapHomologicalComplex cochain).obj C')
    (hf : f ≫ dmPullbackCochain a hX hU C' = dmPullbackCochain p hX hU C ≫ DerivedCategory.Q.map j)
    {χ : Mp(p, hX, hU).obj (C.homology n) ⟶ Mp(a, hX, hU).obj (C'.homology n)}
    (hχ : IsInducedOnHomology Mp(p, hX, hU) Mp(a, hX, hU) C C' n (j.f n) χ) :
    Mp(p, hX, hU).map (fac(X, n).hom.app C) ≫ χ ≫ Mp(a, hX, hU).map (fac(X, n).inv.app C') ≫
        ea.hom.app (DerivedCategory.Q.obj C') =
      ep.hom.app (DerivedCategory.Q.obj C) ≫ Hh(U, n).map f := by
  have : Mp(p, hX, hU).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (dmModulePullbackAdj p hX hU)
  have : Mp(a, hX, hU).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_map_exact _ fun _ h => h.map _
  have hc : χ = ((C.sc n).mapHomologyIso Mp(p, hX, hU)).inv ≫
      HomologicalComplex.homologyMap j n ≫ ((C'.sc n).mapHomologyIso Mp(a, hX, hU)).hom :=
    hχ.unique (isInducedOnHomology_of_hom _ _ C C' j n)
  have h₁ := dmPullbackCochain_homology p hX hU n ep hep C
  have h₂ := dmPullbackCochain_homology a hX hU n ea hea C'
  have h₃ : Hh(U, n).map (DerivedCategory.Q.map j) ≫
      fac(U, n).hom.app ((Mp(a, hX, hU).mapHomologicalComplex cochain).obj C') =
      fac(U, n).hom.app ((Mp(p, hX, hU).mapHomologicalComplex cochain).obj C) ≫
        HomologicalComplex.homologyMap j n := fac(U, n).hom.naturality j
  have h₄ : Mp(a, hX, hU).map (fac(X, n).inv.app C') ≫ Mp(a, hX, hU).map (fac(X, n).hom.app C') =
      𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  rw [← cancel_mono (Hh(U, n).map (dmPullbackCochain a hX hU C') ≫
    fac(U, n).hom.app ((Mp(a, hX, hU).mapHomologicalComplex cochain).obj C'))]
  have hl : (Mp(p, hX, hU).map (fac(X, n).hom.app C) ≫ χ ≫
      Mp(a, hX, hU).map (fac(X, n).inv.app C') ≫ ea.hom.app (DerivedCategory.Q.obj C')) ≫
        Hh(U, n).map (dmPullbackCochain a hX hU C') ≫
          fac(U, n).hom.app ((Mp(a, hX, hU).mapHomologicalComplex cochain).obj C') =
      Mp(p, hX, hU).map (fac(X, n).hom.app C) ≫ ((C.sc n).mapHomologyIso Mp(p, hX, hU)).inv ≫
        HomologicalComplex.homologyMap j n := by
    rw [Category.assoc, Category.assoc, Category.assoc, h₂, reassoc_of% h₄, hc]
    simp only [Category.assoc]
    rw [Iso.hom_inv_id, Category.comp_id]
  have hr : (ep.hom.app (DerivedCategory.Q.obj C) ≫ Hh(U, n).map f) ≫
        Hh(U, n).map (dmPullbackCochain a hX hU C') ≫
          fac(U, n).hom.app ((Mp(a, hX, hU).mapHomologicalComplex cochain).obj C') =
      Mp(p, hX, hU).map (fac(X, n).hom.app C) ≫ ((C.sc n).mapHomologyIso Mp(p, hX, hU)).inv ≫
        HomologicalComplex.homologyMap j n := by
    rw [Category.assoc, ← Functor.map_comp_assoc, hf, Functor.map_comp_assoc, h₃,
      reassoc_of% h₁]
  exact hl.trans hr.symm

/-- The linearization on homology induced by the terms is induced by the derived linearization. -/
theorem isInducedCohomologyLinearization_of_terms [Mp(p, hX, hU).Additive]
    [Mp(a, hX, hU).Additive] [Mp(p, hX, hU).PreservesHomology] [Mp(a, hX, hU).PreservesHomology]
    {n : ℤ}
    (ep : Hh(X, n) ⋙ Mp(p, hX, hU) ≅ Lp(p, hX, hU) ⋙ Hh(U, n))
    (hep : IsDerivedPullbackHomologyComparison.{u + 1} (inducedEtaleRingedToposMorphism p hX hU) n
      (by simpa only [dmModulePullback, dmStackDerivedPullback] using ep))
    (ea : Hh(X, n) ⋙ Mp(a, hX, hU) ≅ Lp(a, hX, hU) ⋙ Hh(U, n))
    (hea : IsDerivedPullbackHomologyComparison.{u + 1} (inducedEtaleRingedToposMorphism a hX hU) n
      (by simpa only [dmModulePullback, dmStackDerivedPullback] using ea))
    {C : CochainComplex (DifferentialStackModules X) ℤ} [IsIso (dmPullbackCochain a hX hU C)]
    (f : Lp(p, hX, hU).obj (DerivedCategory.Q.obj C) ⟶ Lp(a, hX, hU).obj (DerivedCategory.Q.obj C))
    (j : (Mp(p, hX, hU).mapHomologicalComplex cochain).obj C ⟶
      (Mp(a, hX, hU).mapHomologicalComplex cochain).obj C)
    (hf : f ≫ dmPullbackCochain a hX hU C = dmPullbackCochain p hX hU C ≫ DerivedCategory.Q.map j)
    {χ : Mp(p, hX, hU).obj (C.homology n) ⟶ Mp(a, hX, hU).obj (C.homology n)}
    (hχ : IsInducedOnHomology Mp(p, hX, hU) Mp(a, hX, hU) C C n (j.f n) χ)
    (x : Mp(p, hX, hU).obj (Hh(X, n).obj (DerivedCategory.Q.obj C)) ⟶
      Mp(a, hX, hU).obj (Hh(X, n).obj (DerivedCategory.Q.obj C)))
    (hx : Mp(p, hX, hU).map (fac(X, n).hom.app C) ≫ χ =
      x ≫ Mp(a, hX, hU).map (fac(X, n).hom.app C)) :
    IsInducedCohomologyLinearization p a hX hU (DerivedCategory.Q.obj C) f n x := by
  refine isInducedCohomologyLinearization_of_comparisons p a hX hU _ f n x ep ea hep hea ?_
  have h := derived_map_on_homology ep hep ea hea f j hf hχ
  have h₄ : Mp(a, hX, hU).map (fac(X, n).hom.app C) ≫ Mp(a, hX, hU).map (fac(X, n).inv.app C) =
      𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  rw [reassoc_of% hx, reassoc_of% h₄] at h
  exact h

/-- The map on homology induced by an evaluation of complexes recovers the map on homology induced
by the derived map to which the evaluation is adjoint. -/
theorem evaluation_on_homology [Mp(p, hX, hU).Additive]
    [Mp(a, hX, hU).Additive] [Mp(p, hX, hU).PreservesHomology] [Mp(a, hX, hU).PreservesHomology]
    {n : ℤ} {J D : CochainComplex (DifferentialStackModules X) ℤ}
    [IsIso (dmPullbackCochain a hX hU D)] {K : DerivedCategory (DifferentialStackModules X)}
    (e : DerivedCategory.Q.obj D ≅ K) (k : Lp(p, hX, hU).obj K ⟶ Lp(a, hX, hU).obj K)
    (h : K ⟶ DerivedCategory.Q.obj J)
    (t : (Mp(p, hX, hU).mapHomologicalComplex cochain).obj J ⟶
      (Mp(a, hX, hU).mapHomologicalComplex cochain).obj D)
    (ht : Lp(p, hX, hU).map h ≫ dmPullbackCochain p hX hU J ≫ DerivedCategory.Q.map t =
      k ≫ Lp(a, hX, hU).map e.inv ≫ dmPullbackCochain a hX hU D)
    {ev : Mp(p, hX, hU).obj (J.homology n) ⟶ Mp(a, hX, hU).obj (D.homology n)}
    (hev : IsInducedOnHomology Mp(p, hX, hU) Mp(a, hX, hU) J D n (t.f n) ev)
    (y : Mp(p, hX, hU).obj (Hh(X, n).obj K) ⟶ Mp(a, hX, hU).obj (Hh(X, n).obj K))
    (hy : IsInducedCohomologyLinearization p a hX hU K k n y) :
    Mp(p, hX, hU).map (Hh(X, n).map h) ≫ (Mp(p, hX, hU).map (fac(X, n).hom.app J) ≫ ev) ≫
      Mp(a, hX, hU).map (fac(X, n).inv.app D ≫ Hh(X, n).map e.hom) = y := by
  unfold IsInducedCohomologyLinearization at hy
  obtain ⟨ep, ea, hep, hea, hy⟩ := hy
  let f : Lp(p, hX, hU).obj (DerivedCategory.Q.obj J) ⟶
      Lp(a, hX, hU).obj (DerivedCategory.Q.obj D) :=
    (dmPullbackCochain p hX hU J ≫ DerivedCategory.Q.map t) ≫ inv (dmPullbackCochain a hX hU D)
  have hf : f ≫ dmPullbackCochain a hX hU D =
      dmPullbackCochain p hX hU J ≫ DerivedCategory.Q.map t := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have h₁ := derived_map_on_homology ep hep ea hea f t hf hev
  have h₂ : Lp(p, hX, hU).map h ≫ f ≫ Lp(a, hX, hU).map e.hom = k := by
    have h₃ : Lp(p, hX, hU).map h ≫ f = k ≫ Lp(a, hX, hU).map e.inv := by
      rw [← cancel_mono (dmPullbackCochain a hX hU D), Category.assoc, hf, ht, Category.assoc]
    rw [reassoc_of% h₃, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  have h₃ : Mp(p, hX, hU).map (Hh(X, n).map h) ≫ ep.hom.app (DerivedCategory.Q.obj J) =
      ep.hom.app K ≫ Hh(U, n).map (Lp(p, hX, hU).map h) := ep.hom.naturality h
  have h₄ : Mp(a, hX, hU).map (Hh(X, n).map e.hom) ≫ ea.hom.app K =
      ea.hom.app (DerivedCategory.Q.obj D) ≫ Hh(U, n).map (Lp(a, hX, hU).map e.hom) :=
    ea.hom.naturality e.hom
  rw [← cancel_mono (ea.hom.app K), hy, Functor.map_comp]
  simp only [Category.assoc]
  rw [h₄, reassoc_of% h₁, reassoc_of% h₃, ← Functor.map_comp, ← Functor.map_comp, h₂]

end HodgeAtoms
