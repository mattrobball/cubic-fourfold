module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.masterNormalChernClass
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality
import HodgeAtoms.Nodes.«def».iritani.complex_vector_bundle_grothendieck_chern_public.pull_relation
import SymplecticGeometry.Topology.VectorBundle.ProjectiveBundle.Basic
import SymplecticGeometry.Topology.VectorBundle.ProjectiveBundle.Tautological
import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass

public noncomputable section

open Bundle CategoryTheory
open scoped BigOperators Classical

namespace HodgeAtoms

private theorem pull_tautological_c1
    (T : Type) [TopologicalSpace T]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (E₁ : T → Type) [∀ t, AddCommGroup (E₁ t)] [∀ t, Module ℂ (E₁ t)]
    [∀ t, TopologicalSpace (E₁ t)] [TopologicalSpace (Bundle.TotalSpace F E₁)]
    [FiberBundle F E₁] [VectorBundle ℂ F E₁]
    (E₂ : T → Type) [∀ t, AddCommGroup (E₂ t)] [∀ t, Module ℂ (E₂ t)]
    [∀ t, TopologicalSpace (E₂ t)] [TopologicalSpace (Bundle.TotalSpace F E₂)]
    [FiberBundle F E₂] [VectorBundle ℂ F E₂]
    (φ : ∀ t, E₁ t ≃L[ℂ] E₂ t)
    (hφ : Continuous fun v : Bundle.TotalSpace F E₁ =>
      Bundle.TotalSpace.mk' F v.proj (φ v.proj v.snd)) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{0} ℤ))
        (TopCat.ofHom (SymplecticGeometry.Bundle.ProjectiveBundle.map φ hφ).toContinuousMap) 2).hom
        (TauCeti.lineFirstChernClass ℂ
          (SymplecticGeometry.Bundle.ProjectiveBundle.Tautological ℂ F E₂)
          (Module.finrank_self ℂ)) =
      TauCeti.lineFirstChernClass ℂ
        (SymplecticGeometry.Bundle.ProjectiveBundle.Tautological ℂ F E₁)
        (Module.finrank_self ℂ) := by
  change TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
      (M := ModuleCat.of ℤ (ULift.{0} ℤ))
      (TopCat.ofHom (SymplecticGeometry.Bundle.ProjectiveBundle.map φ hφ).toContinuousMap) 2
      (TauCeti.lineFirstChernClass ℂ
        (SymplecticGeometry.Bundle.ProjectiveBundle.Tautological ℂ F E₂)
        (Module.finrank_self ℂ)) =
    TauCeti.lineFirstChernClass ℂ
      (SymplecticGeometry.Bundle.ProjectiveBundle.Tautological ℂ F E₁)
      (Module.finrank_self ℂ)
  rw [TauCeti.lineFirstChernClass_def, TauCeti.lineFirstChernClass_def]
  symm
  exact TauCeti.complexEulerClass_eq_singularCohomologyMap_of_fiberwise (r := 0)
    (Module.finrank_self ℂ) (Module.finrank_self ℂ)
    (g := (SymplecticGeometry.Bundle.ProjectiveBundle.map φ hφ).toContinuousMap)
    (φ := SymplecticGeometry.Bundle.ProjectiveBundle.tautologicalMapEquiv hφ)
    ((Pullback.continuous_lift ℂ _ _).comp
      (SymplecticGeometry.Bundle.ProjectiveBundle.continuous_tautologicalMapEquiv hφ))

private theorem masterNormalChernClass_eq_of_spec
    (T : Type) [TopologicalSpace T]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (E : T → Type) [∀ t, AddCommGroup (E t)] [∀ t, Module ℂ (E t)]
    [∀ t, TopologicalSpace (E t)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℂ F E]
    (k : Type) [CommRing k]
    (c : Fin (Module.finrank ℂ F + 1) → OrdinaryCohomologyRing T k)
    (hc0 : c 0 = 1)
    (hcdeg : ∀ i : Fin (Module.finrank ℂ F + 1),
      ∃ α : (TopCat.of T).singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) (2 * i.1),
        c i = DirectSum.of (fun n : ℕ => ((TopCat.of T).singularCohomology
          (ModuleCat.of k k) k (ModuleCat.of k k) n : Type)) (2 * i.1) α)
    (hcrel :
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
      ∑ i : Fin (r + 1), πStar (c i) * p ^ (r - i.1) = 0) :
    masterNormalChernClass T F E k = c :=
  (complexVectorBundleGrothendieckChern_exists_unique T F E k).unique
    (masterNormalChernClass_spec T F E k) ⟨hc0, hcdeg, hcrel⟩

/-- Isomorphic finite-rank complex topological vector bundles over the same base have the same
Grothendieck Chern classes (`masterNormalChernClass`). -/
@[blueprint "master_normal_chern_class_congr"]
theorem masterNormalChernClass_congr
    (T : Type) [TopologicalSpace T]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (E₁ : T → Type) [∀ t, AddCommGroup (E₁ t)] [∀ t, Module ℂ (E₁ t)]
    [∀ t, TopologicalSpace (E₁ t)] [TopologicalSpace (Bundle.TotalSpace F E₁)]
    [FiberBundle F E₁] [VectorBundle ℂ F E₁]
    (E₂ : T → Type) [∀ t, AddCommGroup (E₂ t)] [∀ t, Module ℂ (E₂ t)]
    [∀ t, TopologicalSpace (E₂ t)] [TopologicalSpace (Bundle.TotalSpace F E₂)]
    [FiberBundle F E₂] [VectorBundle ℂ F E₂]
    (φ : ∀ t, E₁ t ≃L[ℂ] E₂ t)
    (hφ : Continuous fun v : Bundle.TotalSpace F E₁ =>
      Bundle.TotalSpace.mk' F v.proj (φ v.proj v.snd))
    (k : Type) [CommRing k] :
    masterNormalChernClass T F E₁ k = masterNormalChernClass T F E₂ k := by
  have hc1 := pull_tautological_c1 T F E₁ E₂ φ hφ
  have hpK := singularClass_change_unlift_pullback_int k
    (TopCat.ofHom (SymplecticGeometry.Bundle.ProjectiveBundle.map φ hφ).toContinuousMap)
    _ _ hc1
  have hspec₂ := masterNormalChernClass_spec T F E₂ k
  have hrel₁ := grothendieck_relation_pullback T k
    (SymplecticGeometry.Bundle.ProjectiveBundle.map φ hφ).toContinuousMap
    (SymplecticGeometry.Bundle.ProjectiveBundle.projection ℂ F E₁)
    (SymplecticGeometry.Bundle.ProjectiveBundle.projection ℂ F E₂)
    (ContinuousMap.ext fun _ => rfl)
    _ _ hpK (Module.finrank ℂ F) (masterNormalChernClass T F E₂ k) hspec₂.2.2
  exact masterNormalChernClass_eq_of_spec T F E₁ k (masterNormalChernClass T F E₂ k)
    hspec₂.1 hspec₂.2.1 hrel₁

end HodgeAtoms
