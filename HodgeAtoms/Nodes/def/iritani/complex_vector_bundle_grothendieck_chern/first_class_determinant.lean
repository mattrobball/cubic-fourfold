module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern.coefficient_change_cup
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.cup_compatibility
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso
import HodgeAtoms.Nodes.«def».thom_class.ulift_integral_cohomology_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api
import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.Basic
import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.FirstChernClass
import SymplecticGeometry.AlgebraicTopology.Cohomology.EvenIntegralCohomology
import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralCohomologyULift
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public noncomputable section

open Bundle CategoryTheory
open scoped BigOperators Classical

namespace HodgeAtoms

open MonoidalCategory AlgebraicTopology
open scoped DirectSum

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear

/-- Coefficient change sends the integral unit class to the unit class. -/
private theorem detCoeffOne (X : TopCat.{0}) (k : Type) [CommRing k] :
    let H (n : ℕ) := X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n
    let f (n : ℕ) (a : X.integralCohomology n) : H n :=
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso k X).1).hom
          (((singularCoefficientChange (Int.castRingHom k) X).1.2 n).hom
            ((X.uliftIntegralCohomologyIso n).inv a))
    f 0 X.integralCohomologyOne = X.singularCohomologyZeroOne (k := k) := by
  intro H f
  let e (d : ℕ) := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
      (ComplexShape.up ℕ) d).mapIso (singularCochainULiftIso ℤ X).1
  have he (d : ℕ) (c : X.integralCohomology d) :
      (X.uliftIntegralCohomologyIso d).inv c = (e d).inv (X.integralCohomologyEquiv d c) := by
    have t := uliftIntegralCohomologyIso_eq_cochainULiftIso X d
      ((X.uliftIntegralCohomologyIso d).inv c)
    rw [Iso.inv_hom_id_apply] at t
    rw [t]
    exact ((e d).hom_inv_id_apply _).symm
  let F := ModuleCat.restrictScalars.{0} (Int.castRingHom k)
  let changeC : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 0 →
      X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 0 := fun x =>
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℤ X).1).inv ≫
      (singularCoefficientChange (Int.castRingHom k) X).1.2 0 ≫
      F.map ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso k X).1).hom).hom x
  have hchangezero : changeC (X.singularCohomologyZeroOne (k := ℤ)) =
      X.singularCohomologyZeroOne (k := k) := by
    show changeC (X.singularCohomologyZeroOne (k := ℤ)) =
      X.singularCohomologyZeroOne (k := k)
    let cochainMap : X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) ⟶
        (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)) :=
      (singularCochainULiftIso ℤ X).1.inv ≫
        (singularCoefficientChange (Int.castRingHom k) X).1.1 ≫
        (F.mapHomologicalComplex (ComplexShape.up ℕ)).map (singularCochainULiftIso k X).1.hom
    let cZ := X.constSingularCocycle ℤ (𝟙 (ModuleCat.of ℤ ℤ))
    let cK := X.constSingularCocycle k (𝟙 (ModuleCat.of k k))
    have hco : (cochainMap.f 0).hom
        ((X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).iCycles 0 cZ) =
        (X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles 0 cK := by
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro v
      have hv : v = v • (1 : k) := (mul_one v).symm
      rw [hv, map_smul, map_smul]
      congr 1
      let fZ := (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).iCycles 0 cZ
      let fU := ((singularCochainULiftIso ℤ X).1.inv.f 0).hom fZ
      have hfU : ((SSet.ιChainComplex (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.toSSet.obj X) σ ≫
          fU).hom (ULift.up 1)).down =
        (SSet.ιChainComplex (R := ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj X) σ ≫ fZ).hom 1 := by
        have h1 := (singularCochainULiftIso ℤ X).2 0 fU σ
        have h2 : ((singularCochainULiftIso ℤ X).1.hom.f 0).hom fU = fZ := by
          change (((singularCochainULiftIso ℤ X).1.inv ≫
            (singularCochainULiftIso ℤ X).1.hom).f 0).hom fZ = fZ
          rw [(singularCochainULiftIso ℤ X).1.inv_hom_id]; rfl
        rw [h2] at h1
        exact h1.symm
      have hC1 := (singularCochainULiftIso k X).2 0
        (((singularCoefficientChange (Int.castRingHom k) X).1.1.f 0).hom fU) σ
      have hC2 := (singularCoefficientChange (Int.castRingHom k) X).2.1 0 fU σ
      have hLHS : (SSet.ιChainComplex (R := ModuleCat.of k k) (TopCat.toSSet.obj X) σ ≫
          ((cochainMap.f 0).hom fZ : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)).X 0 ⟶
            ModuleCat.of k k)).hom 1 =
          (Int.castRingHom k) ((SSet.ιChainComplex (R := ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj X) σ ≫
            fZ).hom 1) := hC1.trans (hC2.trans (congrArg (Int.castRingHom k) hfU))
      change (SSet.ιChainComplex (R := ModuleCat.of k k) (TopCat.toSSet.obj X) σ ≫
          ((cochainMap.f 0).hom fZ : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)).X 0 ⟶
            ModuleCat.of k k)).hom 1 =
        (SSet.ιChainComplex (R := ModuleCat.of k k) (TopCat.toSSet.obj X) σ ≫
          (X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles 0 cK).hom 1
      rw [hLHS]
      have hZ1 : (SSet.ιChainComplex (R := ModuleCat.of ℤ ℤ) (TopCat.toSSet.obj X) σ ≫ fZ).hom 1 = 1 := by
        dsimp only [fZ, cZ]
        rw [TopCat.iCycles_constSingularCocycle, SSet.ιChainComplex_constCochain]
        rfl
      have hK_rhs : (SSet.ιChainComplex (R := ModuleCat.of k k) (TopCat.toSSet.obj X) σ ≫
          (X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles 0 cK).hom 1 = 1 := by
        dsimp only [cK]
        rw [TopCat.iCycles_constSingularCocycle, SSet.ιChainComplex_constCochain]
        rfl
      rw [hZ1, hK_rhs, map_one]
    let cZ_mapped : (X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).cycles 0 :=
      (((X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).sc 0).mapCyclesIso F).hom.hom
        ((HomologicalComplex.cyclesMap cochainMap 0).hom cZ)
    have hcEq : cZ_mapped = cK := by
      have hi : Function.Injective
          ((X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).iCycles 0).hom :=
        (ModuleCat.mono_iff_injective _).mp inferInstance
      apply hi
      have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (HomologicalComplex.cyclesMap_i cochainMap 0)) cZ
      have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
        (((X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).sc 0).mapCyclesIso_hom_iCycles F))
        ((HomologicalComplex.cyclesMap cochainMap 0).hom cZ)
      exact (h2.trans h1).trans hco
    rw [TopCat.singularCohomologyZeroOne_def, TopCat.singularCohomologyZeroOne_def]
    have hmap : changeC =
        fun x => ((((X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).sc 0).mapHomologyIso F).hom.hom
          ((HomologicalComplex.homologyMap cochainMap 0).hom x)) := by
      funext x
      dsimp only [changeC, cochainMap]
      rw [(singularCoefficientChange (Int.castRingHom k) X).2.2 0]
      simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply,
        Functor.mapIso_inv, Functor.mapIso_hom]
      have hnat := ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor _ (ComplexShape.up ℕ) 0).map
          (singularCochainULiftIso k X).1.hom) F
      let y := (HomologicalComplex.homologyMap (singularCoefficientChange (Int.castRingHom k) X).1.1 0).hom
        ((HomologicalComplex.homologyMap (singularCochainULiftIso ℤ X).1.inv 0).hom x)
      exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hnat) y).symm
    rw [hmap]
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.homologyπ_naturality cochainMap 0)) cZ
    have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (ShortComplex.homologyπ_mapHomologyIso_hom
        ((X.singularCochainComplex (ModuleCat.of k k) k (ModuleCat.of k k)).sc 0) F))
      ((HomologicalComplex.cyclesMap cochainMap 0).hom cZ)
    exact ((congrArg _ h1).trans h2).trans (congrArg _ hcEq)
  have hone : (X.integralCohomologyEquiv 0) X.integralCohomologyOne =
      X.singularCohomologyZeroOne (k := ℤ) :=
    X.integralCohomologyEquiv_integralCohomologyOne
  unfold f
  rw [he 0 X.integralCohomologyOne, hone]
  exact hchangezero

/-- Pullback of lifted integral classes commutes with coefficient change to `k` and with
removing the lift on `k`. -/
private theorem detCoeffPull (k : Type) [CommRing k] {X Y : TopCat.{0}} (g : X ⟶ Y) (n : ℕ)
    (uY : Y.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (uX : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (hu : (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
      (M := ModuleCat.of ℤ (ULift.{0} ℤ)) g n).hom uY = uX) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      g n).hom
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso k Y).1).hom.hom
        (((singularCoefficientChange (Int.castRingHom k) Y).1.2 n).hom uY))) =
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso k X).1).hom.hom
      (((singularCoefficientChange (Int.castRingHom k) X).1.2 n).hom uX)) := by
  have hsq : ∀ {A₁ A₂ : ModuleCat.{0} ℤ} {B₁ B₂ : ModuleCat.{0} k}
      (f : A₂ ⟶ A₁) (g' : B₂ ⟶ B₁)
      (u₁ : A₁ ⟶ (ModuleCat.restrictScalars (Int.castRingHom k)).obj B₁)
      (u₂ : A₂ ⟶ (ModuleCat.restrictScalars (Int.castRingHom k)).obj B₂)
      (_ : f ≫ u₁ = u₂ ≫ (ModuleCat.restrictScalars (Int.castRingHom k)).map g') (a : A₂),
      g'.hom (u₂.hom a) = u₁.hom (f.hom a) := by
    intro A₁ A₂ B₁ B₂ f g' u₁ u₂ h a
    have h1 := congrArg (fun u => u.hom a) h
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at h1
    exact h1.symm
  have hsq2 : ∀ {A₁ A₂ B₁ B₂ : ModuleCat.{0} k}
      (f : A₂ ⟶ A₁) (g' : B₂ ⟶ B₁) (u₁ : A₁ ⟶ B₁) (u₂ : A₂ ⟶ B₂)
      (_ : f ≫ u₁ = u₂ ≫ g') (a : A₂),
      g'.hom (u₂.hom a) = u₁.hom (f.hom a) := by
    intro A₁ A₂ B₁ B₂ f g' u₁ u₂ h a
    have h1 := congrArg (fun u => u.hom a) h
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at h1
    exact h1.symm
  have hu' := hsq2 _ _ _ _ ((singularCochainULiftIso_naturality k g).2 n)
    (((singularCoefficientChange (Int.castRingHom k) Y).1.2 n).hom uY)
  have hcoeff := hsq _ _ _ _ ((singularCoefficientChange_naturality (Int.castRingHom k) g).2 n) uY
  rw [hu', hcoeff, hu]

/-- Coefficient change commutes with pullback of integral classes. -/
private theorem detCoeffNat (k : Type) [CommRing k] {X Y : TopCat.{0}} (g : X ⟶ Y) (n : ℕ)
    (a : Y.integralCohomology n) :
    let H (Z : TopCat.{0}) (m : ℕ) :=
      Z.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) m
    let f (Z : TopCat.{0}) (m : ℕ) (c : Z.integralCohomology m) : H Z m :=
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) m).mapIso
        (singularCochainULiftIso k Z).1).hom
          (((singularCoefficientChange (Int.castRingHom k) Z).1.2 m).hom
            ((Z.uliftIntegralCohomologyIso m).inv c))
    f X n (@TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
        Linear.preadditiveIntLinear (ModuleCat.of ℤ ℤ) X Y g n a) =
      TopCat.singularCohomologyMap g n (f Y n a) := by
  intro H f
  have stepA : (X.uliftIntegralCohomologyIso n).inv
        (@TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
          Linear.preadditiveIntLinear (ModuleCat.of ℤ ℤ) X Y g n a) =
      @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
        Linear.preadditiveIntLinear (ModuleCat.of ℤ (ULift.{0} ℤ)) X Y g n
        ((Y.uliftIntegralCohomologyIso n).inv a) := by
    have hnat := TopCat.uliftIntegralCohomologyIso_naturality_apply g n
      ((Y.uliftIntegralCohomologyIso n).inv a)
    rw [Iso.inv_hom_id_apply] at hnat
    exact (congrArg ((X.uliftIntegralCohomologyIso n).inv) hnat.symm).trans
      ((X.uliftIntegralCohomologyIso n).hom_inv_id_apply _)
  have hgen : ∀ {L : Linear ℤ (ModuleCat.{0} ℤ)} (h : L = ModuleCat.instLinear)
      (x : @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
        (ModuleCat.of ℤ (ULift.{0} ℤ)) Y n),
      (@TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
          ModuleCat.instLinear (ModuleCat.of ℤ (ULift.{0} ℤ)) X Y g n).hom
          (cast (congrArg (fun L' : Linear ℤ (ModuleCat.{0} ℤ) =>
            (@TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L'
              (ModuleCat.of ℤ (ULift.{0} ℤ)) Y n : Type)) h) x :
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
              ModuleCat.instLinear (ModuleCat.of ℤ (ULift.{0} ℤ)) Y n) =
        (cast (congrArg (fun L' : Linear ℤ (ModuleCat.{0} ℤ) =>
            (@TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L'
              (ModuleCat.of ℤ (ULift.{0} ℤ)) X n : Type)) h)
          ((@TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L
            (ModuleCat.of ℤ (ULift.{0} ℤ)) X Y g n) x) :
            @TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
              ModuleCat.instLinear (ModuleCat.of ℤ (ULift.{0} ℤ)) X n) := by
    intro L h x
    subst h
    rfl
  let uY : Y.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n :=
    cast (congrArg (fun L' : Linear ℤ (ModuleCat.{0} ℤ) =>
      (@TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L'
        (ModuleCat.of ℤ (ULift.{0} ℤ)) Y n : Type)) (Subsingleton.elim _ _))
      ((Y.uliftIntegralCohomologyIso n).inv a)
  let uX : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n :=
    cast (congrArg (fun L' : Linear ℤ (ModuleCat.{0} ℤ) =>
      (@TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L'
        (ModuleCat.of ℤ (ULift.{0} ℤ)) X n : Type)) (Subsingleton.elim _ _))
      ((X.uliftIntegralCohomologyIso n).inv
        (@TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
          Linear.preadditiveIntLinear (ModuleCat.of ℤ ℤ) X Y g n a))
  have hu : (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{0} ℤ)) g n).hom uY = uX :=
    (hgen (Subsingleton.elim _ _) _).trans
      (congrArg (cast (congrArg (fun L' : Linear ℤ (ModuleCat.{0} ℤ) =>
        (@TopCat.singularCohomology _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _ L'
          (ModuleCat.of ℤ (ULift.{0} ℤ)) X n : Type)) (Subsingleton.elim _ _))) stepA.symm)
  have hX : (((singularCoefficientChange (Int.castRingHom k) X).1.2 n).hom uX) =
      (((singularCoefficientChange (Int.castRingHom k) X).1.2 n).hom
        ((X.uliftIntegralCohomologyIso n).inv
          (@TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
            Linear.preadditiveIntLinear (ModuleCat.of ℤ ℤ) X Y g n a))) := by
    congr 1
  have hY : (((singularCoefficientChange (Int.castRingHom k) Y).1.2 n).hom uY) =
      (((singularCoefficientChange (Int.castRingHom k) Y).1.2 n).hom
        ((Y.uliftIntegralCohomologyIso n).inv a)) := by
    congr 1
  show (((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso k X).1).hom.hom
      (((singularCoefficientChange (Int.castRingHom k) X).1.2 n).hom
        ((X.uliftIntegralCohomologyIso n).inv
          (@TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ _
            Linear.preadditiveIntLinear (ModuleCat.of ℤ ℤ) X Y g n a)))) =
    (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
      g n).hom
      ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso k Y).1).hom.hom
        (((singularCoefficientChange (Int.castRingHom k) Y).1.2 n).hom
          ((Y.uliftIntegralCohomologyIso n).inv a))))
  exact (congrArg
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso k X).1).hom.hom) hX.symm).trans
    ((detCoeffPull k g n uY uX hu).symm.trans
      (congrArg (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k)
          (M := ModuleCat.of k k) g n).hom
        (congrArg
          (((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
            (singularCochainULiftIso k Y).1).hom.hom) hY)))

/-- The coefficient-change ring homomorphism from even integral cohomology to ordinary
cohomology with coefficients in `k`. -/
private theorem detThetaExists (Y : Type) [TopologicalSpace Y] (k : Type) [CommRing k] :
    let H (n : ℕ) := (TopCat.of Y).singularCohomology (ModuleCat.of k k) k
      (ModuleCat.of k k) n
    let f (n : ℕ) (a : (TopCat.of Y).integralCohomology n) : H n :=
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
        (singularCochainULiftIso k (TopCat.of Y)).1).hom
          (((singularCoefficientChange (Int.castRingHom k) (TopCat.of Y)).1.2 n).hom
            (((TopCat.of Y).uliftIntegralCohomologyIso n).inv a))
    ∃ Θ : (TopCat.of Y).EvenIntegralCohomology →+* OrdinaryCohomologyRing Y k,
      ∀ (i : ℕ) (a : (TopCat.of Y).integralCohomology (2 * i)),
        Θ ((TopCat.of Y).evenIntegralCohomologyOf i a) =
          DirectSum.of (fun n : ℕ => ((TopCat.of Y).singularCohomology
            (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) (2 * i) (f (2 * i) a) := by
  intro H f
  let θadd : ∀ i : ℕ, (TopCat.of Y).integralCohomology (2 * i) →+ H (2 * i) := fun i =>
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) (2 * i)).mapIso
        (singularCochainULiftIso k (TopCat.of Y)).1).hom.hom.toAddMonoidHom.comp
      (((singularCoefficientChange (Int.castRingHom k) (TopCat.of Y)).1.2 (2 * i)).hom.toAddMonoidHom.comp
        ((TopCat.of Y).uliftIntegralCohomologyIso (2 * i)).inv.hom.toAddMonoidHom))
  have hθ : ∀ (i : ℕ) (a : (TopCat.of Y).integralCohomology (2 * i)), θadd i a = f (2 * i) a :=
    fun i a => rfl
  refine ⟨DirectSum.toSemiring (fun i => (DirectSum.of _ (2 * i)).comp (θadd i)) ?_ ?_,
    fun i a => ?_⟩
  · have h1 : f 0 (TopCat.of Y).integralCohomologyOne =
        (TopCat.of Y).singularCohomologyZeroOne (k := k) :=
      detCoeffOne (TopCat.of Y) k
    have h1u : DirectSum.of (fun n : ℕ => ((TopCat.of Y).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) 0
        ((TopCat.of Y).singularCohomologyZeroOne (k := k)) = 1 := by
      rw [← singularCohomology_gOne_eq]
      exact DirectSum.of_zero_one _
    simp only [AddMonoidHom.comp_apply, hθ, TopCat.EvenIntegralCohomology.gOne_one]
    show DirectSum.of (fun n : ℕ => ((TopCat.of Y).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) 0
        (f 0 (TopCat.of Y).integralCohomologyOne) = 1
    rw [h1]
    exact h1u
  · intro i j a b
    have hcup' : f (2 * (i + j))
        ((TopCat.of Y).integralCup (2 * i) (2 * j) (2 * (i + j)) (by ring) a b) =
        (TopCat.of Y).singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * (i + j))
          (by ring) (f (2 * i) a) (f (2 * j) b) :=
      coefficientChangeCup (TopCat.of Y) k (2 * i) (2 * j) (2 * (i + j)) (by ring) a b
    simp only [AddMonoidHom.comp_apply, hθ, TopCat.EvenIntegralCohomology.gMul_mul]
    rw [hcup', DirectSum.of_mul_of, singularCohomology_gMul_eq]
    have hcast : ∀ (m n : ℕ) (h : m = n) (x : H m),
        DirectSum.of (fun n : ℕ => ((TopCat.of Y).singularCohomology
            (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) m x =
          DirectSum.of _ n (cast (congrArg (fun n : ℕ => ((TopCat.of Y).singularCohomology
            (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) h) x) := by
      intro m n h x
      subst h
      rfl
    rw [hcast (2 * (i + j)) (2 * i + 2 * j) (by ring)]
    congr 1
    have hcupcast : ∀ (t : ℕ) (h : 2 * (i + j) = t) (ht : 2 * i + 2 * j = t)
        (x : (TopCat.of Y).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) (2 * i))
        (y : (TopCat.of Y).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) (2 * j)),
        cast (congrArg (fun n : ℕ => ((TopCat.of Y).singularCohomology
            (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) h)
            ((TopCat.of Y).singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) (2 * (i + j))
              (by ring) x y) =
          (TopCat.of Y).singularCup k (λ_ _).inv (λ_ _).hom (2 * i) (2 * j) t ht x y := by
      intro t h ht x y
      subst h
      rfl
    exact hcupcast (2 * i + 2 * j) (by ring) rfl _ _
  · rw [DirectSum.toSemiring_of, AddMonoidHom.comp_apply, hθ]

/-- Changing the signs of the classes by `(-1)^i` changes the hyperplane class `q` in the
projective bundle relation to `-q`. -/
private theorem detSignRel {P T : Type} [TopologicalSpace P] [TopologicalSpace T]
    (k : Type) [CommRing k] (πTop : TopCat.of P ⟶ TopCat.of T) (r : ℕ)
    (c : Fin (r + 1) → OrdinaryCohomologyRing T k) (q : OrdinaryCohomologyRing P k)
    (hrel : ∑ i : Fin (r + 1),
      (DirectSum.map (fun n =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
          πTop n).hom.toAddMonoidHom)) (c i) * q ^ (r - i.1) = 0) :
    ∑ i : Fin (r + 1),
      (DirectSum.map (fun n =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
          πTop n).hom.toAddMonoidHom)) (((-1 : ℤ) ^ i.1) • c i) * (-q) ^ (r - i.1) = 0 := by
  have hnegpow : ∀ m : ℕ, (-q) ^ m = ((-1 : ℤ) ^ m) • q ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc ((-q) ^ (m + 1)) = (((-1 : ℤ) ^ m) • q ^ m) * (-q) := by
            rw [pow_succ (-q), ih]
        _ = ((-1 : ℤ) ^ m) • (q ^ m * (-q)) := smul_mul_assoc _ _ _
        _ = ((-1 : ℤ) ^ m) • (-(q ^ m * q)) := by rw [mul_neg]
        _ = -(((-1 : ℤ) ^ m) • (q ^ m * q)) := smul_neg _ _
        _ = ((-1 : ℤ) ^ (m + 1)) • q ^ (m + 1) := by
            rw [pow_succ q, pow_succ ((-1 : ℤ)), mul_neg_one, neg_smul]
  have hterm : ∀ i : Fin (r + 1),
      (DirectSum.map (fun n =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
          πTop n).hom.toAddMonoidHom)) (((-1 : ℤ) ^ i.1) • c i) * (-q) ^ (r - i.1) =
        ((-1 : ℤ) ^ r) • ((DirectSum.map (fun n =>
          (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
            πTop n).hom.toAddMonoidHom)) (c i) * q ^ (r - i.1)) := by
    intro i
    rw [map_zsmul, hnegpow, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add,
      Nat.add_sub_cancel' (Nat.le_of_lt_succ i.isLt)]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  simp only [← Finset.smul_sum, hrel, smul_zero]

attribute [instance] CategoryTheory.Linear.preadditiveIntLinear

/-- Two tuples satisfying the projective bundle relation for the class of `+c₁` of the
tautological line agree in degree `1`. -/
private theorem detUniquePair
    (T : Type) [TopologicalSpace T]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (E : T → Type) [∀ t, AddCommGroup (E t)] [∀ t, Module ℂ (E t)]
    [∀ t, TopologicalSpace (E t)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]
    (k : Type) [CommRing k] :
    let r := Module.finrank ℂ F
    let P := SymplecticGeometry.Bundle.ProjectiveBundle ℂ F E
    let πTop : TopCat.of P ⟶ TopCat.of T :=
      TopCat.ofHom (SymplecticGeometry.Bundle.ProjectiveBundle.projection ℂ F E)
    let c1TautInt : (TopCat.of P).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
      TauCeti.lineFirstChernClass ℂ
        (SymplecticGeometry.Bundle.ProjectiveBundle.Tautological ℂ F E) (Module.finrank_self ℂ)
    let unliftK := (HomologicalComplex.homologyFunctor (ModuleCat.{0} k)
      (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso k (TopCat.of P)).1
    let pK : (TopCat.of P).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 2 :=
      unliftK.hom.hom
        (((singularCoefficientChange.{0} (Int.castRingHom k) (TopCat.of P)).1.2 2).hom
          c1TautInt)
    let p : OrdinaryCohomologyRing P k :=
      DirectSum.of (fun n : ℕ => ((TopCat.of P).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) 2 pK
    let πStar : OrdinaryCohomologyRing T k →+ OrdinaryCohomologyRing P k :=
      DirectSum.map (fun n =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
          πTop n).hom.toAddMonoidHom)
    ∀ (c g : Fin (r + 1) → OrdinaryCohomologyRing T k),
      c 0 = 1 → g 0 = 1 →
      (∀ i : Fin (r + 1), ∃ α : (TopCat.of T).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) (2 * i.1),
        c i = DirectSum.of (fun n : ℕ => ((TopCat.of T).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) (2 * i.1) α) →
      (∀ i : Fin (r + 1), ∃ α : (TopCat.of T).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) (2 * i.1),
        g i = DirectSum.of (fun n : ℕ => ((TopCat.of T).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) (2 * i.1) α) →
      (∑ i : Fin (r + 1), πStar (c i) * p ^ (r - i.1) = 0) →
      (∑ i : Fin (r + 1), πStar (g i) * p ^ (r - i.1) = 0) →
      ∀ (h : 1 < r + 1), c ⟨1, h⟩ = g ⟨1, h⟩ := by
  intro r P πTop c1TautInt unliftK pK p πStar c g hc0 hg0 hcdeg hgdeg hcrel hgrel h
  exact congrFun ((complexVectorBundleGrothendieckChern_exists_unique T F E k).unique
    ⟨hc0, hcdeg, hcrel⟩ ⟨hg0, hgdeg, hgrel⟩) ⟨1, h⟩

/-- Grothendieck's first Chern class is the class of the determinant line: for a tuple
satisfying the projective bundle relation for `p`, the coefficient-change image of
`+c₁` of the tautological line, its degree-one class is `-c₁(det E)` with coefficients in `k`. -/
@[blueprint "grothendieck_first_chern_class_determinant"]
theorem grothendieck_first_chern_class_determinant
    (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (E : T → Type) [∀ t, AddCommGroup (E t)] [∀ t, Module ℂ (E t)]
    [∀ t, TopologicalSpace (E t)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]
    (k : Type) [CommRing k] :
    let r := Module.finrank ℂ F
    let P := SymplecticGeometry.Bundle.ProjectiveBundle ℂ F E
    let πTop : TopCat.of P ⟶ TopCat.of T :=
      TopCat.ofHom (SymplecticGeometry.Bundle.ProjectiveBundle.projection ℂ F E)
    let c1TautInt : (TopCat.of P).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
      TauCeti.lineFirstChernClass ℂ
        (SymplecticGeometry.Bundle.ProjectiveBundle.Tautological ℂ F E) (Module.finrank_self ℂ)
    let unliftK := (HomologicalComplex.homologyFunctor (ModuleCat.{0} k)
      (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso k (TopCat.of P)).1
    let pK : (TopCat.of P).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 2 :=
      unliftK.hom.hom
        (((singularCoefficientChange.{0} (Int.castRingHom k) (TopCat.of P)).1.2 2).hom
          c1TautInt)
    let p : OrdinaryCohomologyRing P k :=
      DirectSum.of (fun n : ℕ => ((TopCat.of P).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) 2 pK
    let πStar : OrdinaryCohomologyRing T k →+ OrdinaryCohomologyRing P k :=
      DirectSum.map (fun n =>
        (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
          πTop n).hom.toAddMonoidHom)
    ∀ (c : Fin (r + 1) → OrdinaryCohomologyRing T k),
      c 0 = 1 →
      (∀ i : Fin (r + 1), ∃ α : (TopCat.of T).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) (2 * i.1),
        c i = DirectSum.of (fun n : ℕ => ((TopCat.of T).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) (2 * i.1) α) →
      (∑ i : Fin (r + 1), πStar (c i) * p ^ (r - i.1) = 0) →
      ∀ (h : 1 < r + 1), c ⟨1, h⟩ =
        -DirectSum.of (fun n : ℕ => ((TopCat.of T).singularCohomology
            (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) 2
          (((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) 2).mapIso
            (singularCochainULiftIso k (TopCat.of T)).1).hom.hom
            (((singularCoefficientChange.{0} (Int.castRingHom k) (TopCat.of T)).1.2 2).hom
              (TauCeti.firstChernClass F E))) := by
  intro r P πTop c1TautInt unliftK pK p πStar c hc0 hcdeg hcrel h
  letI : ∀ t, Module ℝ (E t) := fun t => Module.restrictScalars ℝ ℂ (E t)
  letI : ∀ t, IsScalarTower ℝ ℂ (E t) := fun t => IsScalarTower.restrictScalars ℝ ℂ (E t)
  let fT (n : ℕ) (a : (TopCat.of T).integralCohomology n) :
      (TopCat.of T).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n :=
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso k (TopCat.of T)).1).hom
        (((singularCoefficientChange (Int.castRingHom k) (TopCat.of T)).1.2 n).hom
          (((TopCat.of T).uliftIntegralCohomologyIso n).inv a))
  let fP (n : ℕ) (a : (TopCat.of P).integralCohomology n) :
      (TopCat.of P).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n :=
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} k) (ComplexShape.up ℕ) n).mapIso
      (singularCochainULiftIso k (TopCat.of P)).1).hom
        (((singularCoefficientChange (Int.castRingHom k) (TopCat.of P)).1.2 n).hom
          (((TopCat.of P).uliftIntegralCohomologyIso n).inv a))
  obtain ⟨ΘT, hΘT⟩ := detThetaExists T k
  obtain ⟨ΘP, hΘP⟩ := detThetaExists P k
  have hΘT' : ∀ (i : ℕ) (a : (TopCat.of T).integralCohomology (2 * i)),
      ΘT ((TopCat.of T).evenIntegralCohomologyOf i a) =
        DirectSum.of (fun n : ℕ => ((TopCat.of T).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) (2 * i) (fT (2 * i) a) := hΘT
  have hΘP' : ∀ (i : ℕ) (a : (TopCat.of P).integralCohomology (2 * i)),
      ΘP ((TopCat.of P).evenIntegralCohomologyOf i a) =
        DirectSum.of (fun n : ℕ => ((TopCat.of P).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) (2 * i) (fP (2 * i) a) := hΘP
  let dN : ℕ → OrdinaryCohomologyRing T k := fun i =>
    ΘT ((TopCat.of T).evenIntegralCohomologyOf i
      (SymplecticGeometry.Bundle.chernClass F E i))
  let d : Fin (r + 1) → OrdinaryCohomologyRing T k := fun i => dN i.1
  let g : Fin (r + 1) → OrdinaryCohomologyRing T k := fun i => ((-1 : ℤ) ^ i.1) • d i
  have hΘx : ΘP ((TopCat.of P).evenIntegralCohomologyOf 1
      (SymplecticGeometry.Bundle.projectiveBundleClass F E)) = -p := by
    have heu : ((TopCat.of P).uliftIntegralCohomologyIso 2).hom c1TautInt =
        -SymplecticGeometry.Bundle.projectiveBundleClass F E := by
      show ((TopCat.of P).uliftIntegralCohomologyIso 2).hom
          (TauCeti.lineFirstChernClass ℂ
            (SymplecticGeometry.Bundle.ProjectiveBundle.Tautological ℂ F E)
            (Module.finrank_self ℂ)) =
        -SymplecticGeometry.Bundle.projectiveBundleClass F E
      rw [TauCeti.lineFirstChernClass_def, SymplecticGeometry.Bundle.projectiveBundleClass_def,
        neg_neg]
    have hcx : ((TopCat.of P).uliftIntegralCohomologyIso 2).inv
        (SymplecticGeometry.Bundle.projectiveBundleClass F E) = -c1TautInt := by
      have hx : SymplecticGeometry.Bundle.projectiveBundleClass F E =
          -((TopCat.of P).uliftIntegralCohomologyIso 2).hom c1TautInt := by
        rw [heu, neg_neg]
      rw [hx, map_neg, Iso.hom_inv_id_apply]
    have hfx : fP 2 (SymplecticGeometry.Bundle.projectiveBundleClass F E) = -pK := by
      show unliftK.hom.hom
          (((singularCoefficientChange.{0} (Int.castRingHom k) (TopCat.of P)).1.2 2).hom
            (((TopCat.of P).uliftIntegralCohomologyIso 2).inv
              (SymplecticGeometry.Bundle.projectiveBundleClass F E))) =
        -unliftK.hom.hom
          (((singularCoefficientChange.{0} (Int.castRingHom k) (TopCat.of P)).1.2 2).hom
            c1TautInt)
      rw [hcx]
      exact (congrArg unliftK.hom.hom
        (map_neg (((singularCoefficientChange.{0} (Int.castRingHom k) (TopCat.of P)).1.2 2).hom)
          c1TautInt)).trans
        (map_neg unliftK.hom.hom
          (((singularCoefficientChange.{0} (Int.castRingHom k) (TopCat.of P)).1.2 2).hom
            c1TautInt))
    show ΘP ((TopCat.of P).evenIntegralCohomologyOf 1
        (SymplecticGeometry.Bundle.projectiveBundleClass F E)) = -p
    rw [hΘP' 1 _, show fP (2 * 1) (SymplecticGeometry.Bundle.projectiveBundleClass F E) =
        fP 2 (SymplecticGeometry.Bundle.projectiveBundleClass F E) from rfl, hfx]
    exact map_neg (DirectSum.of (fun n : ℕ => ((TopCat.of P).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) 2) pK
  have hrel_d_range : ∑ i ∈ Finset.range (r + 1), πStar (dN i) * (-p) ^ (r - i) = 0 := by
    have hlib := SymplecticGeometry.Bundle.sum_chernClass_mul_projectiveBundleClass_pow F E
    have h0 := congrArg ΘP hlib
    simp only [map_zero, map_sum, map_mul, map_pow] at h0
    refine (Finset.sum_congr rfl fun i _ => ?_).trans h0
    rw [hΘx, TopCat.evenIntegralCohomologyMap_of, hΘP']
    congr 1
    show πStar (dN i) = DirectSum.of _ (2 * i)
        (fP (2 * i) (TopCat.singularCohomologyMap πTop (2 * i)
          (SymplecticGeometry.Bundle.chernClass F E i)))
    rw [show dN i = DirectSum.of (fun n : ℕ => ((TopCat.of T).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) (2 * i)
        (fT (2 * i) (SymplecticGeometry.Bundle.chernClass F E i)) from hΘT' i _]
    show (DirectSum.map (fun n =>
          (TopCat.singularCohomologyMap (R := ModuleCat.of k k) (k := k) (M := ModuleCat.of k k)
            πTop n).hom.toAddMonoidHom))
          (DirectSum.of _ (2 * i)
            (fT (2 * i) (SymplecticGeometry.Bundle.chernClass F E i))) =
        DirectSum.of _ (2 * i) (fP (2 * i) (TopCat.singularCohomologyMap πTop (2 * i)
          (SymplecticGeometry.Bundle.chernClass F E i)))
    rw [DirectSum.map_of]
    congr 1
    exact (detCoeffNat k πTop (2 * i) (SymplecticGeometry.Bundle.chernClass F E i)).symm
  have hrel_d : ∑ i : Fin (r + 1), πStar (d i) * (-p) ^ (r - i.1) = 0 := by
    show ∑ i : Fin (r + 1), πStar (dN i.1) * (-p) ^ (r - i.1) = 0
    rw [Fin.sum_univ_eq_sum_range (fun i => πStar (dN i) * (-p) ^ (r - i)) (r + 1)]
    exact hrel_d_range
  have hrel_g : ∑ i : Fin (r + 1), πStar (g i) * p ^ (r - i.1) = 0 := by
    have hsgn := detSignRel k πTop r d (-p) hrel_d
    rw [neg_neg] at hsgn
    exact hsgn
  have hg0 : g 0 = 1 := by
    show ((-1 : ℤ) ^ ((0 : Fin (r + 1)).1)) • d 0 = 1
    simp only [Fin.val_zero, pow_zero, one_zsmul]
    show ΘT ((TopCat.of T).evenIntegralCohomologyOf 0
      (SymplecticGeometry.Bundle.chernClass F E 0)) = 1
    rw [SymplecticGeometry.Bundle.chernClass_zero, TopCat.evenIntegralCohomologyOf_one, map_one]
  have hgdeg : ∀ i : Fin (r + 1), ∃ α : (TopCat.of T).singularCohomology
      (ModuleCat.of k k) k (ModuleCat.of k k) (2 * i.1),
      g i = DirectSum.of (fun n : ℕ => ((TopCat.of T).singularCohomology
        (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) (2 * i.1) α := by
    intro i
    refine ⟨((-1 : ℤ) ^ i.1) • fT (2 * i.1)
      (SymplecticGeometry.Bundle.chernClass F E i.1), ?_⟩
    show ((-1 : ℤ) ^ i.1) • d i =
      DirectSum.of _ (2 * i.1) (((-1 : ℤ) ^ i.1) • fT (2 * i.1)
        (SymplecticGeometry.Bundle.chernClass F E i.1))
    rw [show d i = DirectSum.of (fun n : ℕ => ((TopCat.of T).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) (2 * i.1)
        (fT (2 * i.1) (SymplecticGeometry.Bundle.chernClass F E i.1)) from hΘT' i.1 _,
      map_zsmul]
  have heq1 := detUniquePair T F E k c g hc0 hg0 hcdeg hgdeg hcrel hrel_g h
  rw [heq1]
  show ((-1 : ℤ) ^ (1 : ℕ)) • d ⟨1, h⟩ =
    -DirectSum.of _ 2 (((HomologicalComplex.homologyFunctor (ModuleCat.{0} k)
        (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso k (TopCat.of T)).1).hom.hom
        (((singularCoefficientChange.{0} (Int.castRingHom k) (TopCat.of T)).1.2 2).hom
          (TauCeti.firstChernClass F E)))
  rw [pow_one, neg_one_zsmul]
  congr 1
  show ΘT ((TopCat.of T).evenIntegralCohomologyOf 1
      (SymplecticGeometry.Bundle.chernClass F E 1)) =
    DirectSum.of _ 2 (((HomologicalComplex.homologyFunctor (ModuleCat.{0} k)
        (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso k (TopCat.of T)).1).hom.hom
        (((singularCoefficientChange.{0} (Int.castRingHom k) (TopCat.of T)).1.2 2).hom
          (TauCeti.firstChernClass F E)))
  rw [hΘT' 1 _, show fT (2 * 1) (SymplecticGeometry.Bundle.chernClass F E 1) =
      fT 2 (SymplecticGeometry.Bundle.chernClass F E 1) from rfl,
    SymplecticGeometry.Bundle.chernClass_one_eq_firstChernClass]
  show DirectSum.of (fun n : ℕ => ((TopCat.of T).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) 2
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} k)
        (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso k (TopCat.of T)).1).hom.hom
        (((singularCoefficientChange (Int.castRingHom k) (TopCat.of T)).1.2 2).hom
          (((TopCat.of T).uliftIntegralCohomologyIso 2).inv
            (((TopCat.of T).uliftIntegralCohomologyIso 2).hom
              (TauCeti.firstChernClass F E))))) = _
  rw [Iso.hom_inv_id_apply]

end HodgeAtoms
