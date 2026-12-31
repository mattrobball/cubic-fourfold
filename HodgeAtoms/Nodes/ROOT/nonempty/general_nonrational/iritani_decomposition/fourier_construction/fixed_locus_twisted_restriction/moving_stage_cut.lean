module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_weights
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_etale
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_alt_clopen_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.zero_finite_locally_free
import HodgeAtoms.Nodes.def.chow.equivariant_chern_operations_compatible.split_modules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.filtered_path
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

open TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Classical
namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Eu[" X ", " π ", " E ", " n ", " χ "]" =>
  localizedEquivariantChowCap X
    (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback π E) n χ)

open CategoryTheory.Pretriangulated

/-- Ranks of the pulled back bundles after extending by zero along the character lattice. -/
theorem movingStageRank {X Y : StackInGroupoids.{0}} (f : StackInGroupoids.Hom X Y)
    (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ))
    (B : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule Y) (r : (Fin 1 →₀ ℤ) → ℕ)
    (hr : ∀ i x, ∀ t : x.base, ((B i).pullback x).rank t = r i) :
    let C := Function.extend emb B (fun _ => stackFiniteLocallyFree_zero Y)
    let c := Function.extend emb r (fun _ => 0)
    ∀ i x, ∀ t : x.base, ((stackFiniteLocallyFree_pullback f (C i)).pullback x).rank t = c i := by
  classical
  intro C c i
  unfold C c
  by_cases hi : i ∈ Set.range emb
  · obtain ⟨j,rfl⟩ := hi
    rw [emb.injective.extend_apply,emb.injective.extend_apply]
    exact stackFiniteLocallyFree_pullback_rank f _ _ (hr j)
  · rw [Function.extend_apply' _ _ _ hi,Function.extend_apply' _ _ _ hi]
    exact stackFiniteLocallyFree_pullback_rank f _ 0 (fun x =>
      (FiniteLocallyFreeSheaf.isZero_obj_iff_forall_rank_eq_zero _).mp
        (stackFiniteLocallyFree_zero_pullback_obj_isZero x))

/-- Identify both ends of an ordered normalization path with the chosen moving complexes. -/
theorem movingStageCut {X : StackInGroupoids.{0}} {q₀ : ℕ}
    (N S : Fin q₀ → StackFiniteLocallyFreeModule X)
    (K₀ K₁ : CochainComplex (DifferentialStackModules X) ℤ) :
    let D := DifferentialStackModules X
    ∀ (A₀ A₁ : DerivedCategory D), (A₀ ≅ DerivedCategory.Q.obj K₀) →
      (A₁ ≅ DerivedCategory.Q.obj K₁) →
        ((q₀ = 0 ∧ Nonempty (A₀ ≅ A₁)) ∨
        ∃ (NT : DerivedCategory D) (WN : Fin q₀ → DerivedCategory D)
          (P R₀ : Fin q₀ → D) (M : DerivedCategory D)
          (a : NT ⟶ A₁) (b : A₁ ⟶ M) (δ : M ⟶ NT⟦(1 : ℤ)⟧) (c : A₀ ⟶ M),
          Triangle.mk a b δ ∈ distTriang (DerivedCategory D) ∧
          TrianglePath (List.ofFn fun j => (DerivedCategory.singleFunctor D 0).obj (R₀ j)) c ∧
          Nonempty (NT ≅ ⨁ WN) ∧
          (∀ j, Nonempty (WN j ≅ (DerivedCategory.singleFunctor D 0).obj (P j))) ∧
          (∀ j, FLF[P j]) ∧ (∀ j, FLF[R₀ j]) ∧
          (∀ j, Nonempty (EtaleOf (N j) ≅ (P j).dual)) ∧
          (∀ j, Nonempty (EtaleOf (S j) ≅ (R₀ j).dual))) →
    FilteredCut X ((List.ofFn N).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero X))
      S K₀ K₁ := by
  intro D A₀ A₁ e₀ e₁ h
  rcases h with ⟨hq,⟨i⟩⟩ | ⟨NT,WN,P,R,M,a,b,δ,c,ht,hp,⟨en⟩,hn,hP,hR,hN,hS⟩
  · subst q₀
    rw [List.ofFn_zero]
    exact filteredCut_empty K₀ K₁ (e₀.symm ≪≫ i ≪≫ e₁) S
  · exact filteredCut_of_path P R N S ⟨M,a,b,δ,c,ht,hp⟩ e₁ e₀ en hn hP hR hN hS
end HodgeAtoms.BigJAssembly
