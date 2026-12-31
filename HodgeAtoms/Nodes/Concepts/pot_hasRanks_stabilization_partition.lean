module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_resolution_biproduct_iso
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_resolution_biproduct_iso_pullback_hasRanks
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_pullbacks_reflect
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_pullback_exact
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_natural_iso
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_rank_of_piece_pullbacks
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.hasRanks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import StacksFrontier.AlgebraicGeometry.HighTwistDevissage.FiniteSum
import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.HomotopyCofiber
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import TauCeti.CategoryTheory.Exact.HomologicalComplex

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- Stabilizing a relative perfect obstruction theory over a finite clopen partition:
if the theory pulls back to each piece compatibly with constant ranks whose difference
is the fixed integer `R` on every inhabited piece, then the same obstruction arrow is
realized by a relative perfect obstruction theory whose two resolution terms have
constant ranks with difference `R`. The new theory has the
same presentation as the old one, and there is an isomorphism of the two-term
resolutions in the derived category intertwining the obstruction morphisms. -/
@[blueprint "pot_hasRanks_stabilization_partition"]
theorem pot_hasRanks_stabilization_partition
    {S : Scheme.{0}} {X B : StackOver S} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    {ι : Type} [Fintype ι] (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver X))
    (r₁ r₀ : ι → ℕ)
    (Ei : ∀ i : ι, RelativePerfectObstructionTheory
      (((partition.piece i).inclusionOver X).left.vcomp p.left) (hPiece i).1 hB.1)
    (hPull : ∀ i : ι, ∃ e : ((((partition.piece i).inclusionOver X).left ≫ p.left :
        ((partition.piece i).toStackOver X).X.toSchPseudofunctor ⟶
          B.X.toSchPseudofunctor)) ≅
      (((partition.piece i).inclusionOver X).left.vcomp p.left) ≫ (𝟙 B.X),
      Nonempty (E.Pullback (Ei i)
        ((partition.piece i).inclusionOver X).left (𝟙 B.X) e))
    (hRanks : ∀ i : ι, (Ei i).HasRanks (r₁ i) (r₀ i))
    (R : ℤ)
    (hDiff : ∀ i : ι,
      Nonempty (GeometricPoint ((partition.piece i).toStackOver X).X) →
        (r₀ i : ℤ) - (r₁ i : ℤ) = R) :
    ∃ (r₁' r₀' : ℕ) (E' : RelativePerfectObstructionTheory p.left hX.1 hB.1)
      (hPres : E'.presentation = E.presentation)
      (α : DerivedCategory.Q.obj E'.resolution ≅ DerivedCategory.Q.obj E.resolution),
      α.hom ≫ E.morphism =
        E'.morphism ≫ eqToHom (congrArg (fun P => P.cotangentObject hX.1 hB.1) hPres) ∧
      E'.HasRanks r₁' r₀' ∧ (r₀' : ℤ) - (r₁' : ℤ) = R := by
  classical
  have hAddPull : ∀ i : ι, (potPiecePullback hX partition hPiece i).Additive :=
    fun i => (pot_piece_pullback_exactData hX partition hPiece i).1
  haveI : ∀ i : ι, (potPiecePullback hX partition hPiece i).Additive := hAddPull
  have hAddDir : ∀ i : ι, (potPieceDirectImage hX partition hPiece i).Additive :=
    fun i => (potPieceAdjunction hX partition hPiece i).right_adjoint_additive
  haveI : ∀ i : ι, (potPieceDirectImage hX partition hPiece i).Additive := hAddDir
  have hFinP : ∀ i : ι, HasFiniteBiproducts (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing
        ((partition.piece i).toStackOver X).X.toSchPseudofunctor))) :=
    fun i => Abelian.hasFiniteBiproducts
  haveI := hFinP
  have hBinP : ∀ i : ι, HasBinaryBiproducts (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing
        ((partition.piece i).toStackOver X).X.toSchPseudofunctor))) :=
    fun i => hasBinaryBiproducts_of_finite_biproducts _
  haveI := hBinP
  have hFinX : HasFiniteBiproducts (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) :=
    Abelian.hasFiniteBiproducts
  haveI := hFinX
  have hBinX : HasBinaryBiproducts (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) :=
    hasBinaryBiproducts_of_finite_biproducts _
  haveI := hBinX
  let N : ℕ := Finset.univ.sup r₁ + Int.toNat |R|
  have hN : ∀ i : ι, r₁ i ≤ N := by
    intro i
    exact Nat.le_trans (Finset.le_sup (f := r₁) (Finset.mem_univ i)) (Nat.le_add_right _ _)
  have hNR : |R| ≤ (N : ℤ) := by
    have hto : ((Int.toNat |R| : ℕ) : ℤ) = |R| :=
      Int.toNat_of_nonneg (abs_nonneg R)
    have hle_nat : Int.toNat |R| ≤ N := by
      dsimp only [N]
      exact Nat.le_add_left _ _
    have hle : ((Int.toNat |R| : ℕ) : ℤ) ≤ (N : ℤ) := by
      exact_mod_cast hle_nat
    omega
  let singleFree : ∀ i : ι, CochainComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing
        ((partition.piece i).toStackOver X).X.toSchPseudofunctor))) ℤ :=
    fun i => (HomologicalComplex.single
      (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing
          ((partition.piece i).toStackOver X).X.toSchPseudofunctor)))
      (ComplexShape.up ℤ) 0).obj
        (⨁ fun _ : Fin (N - r₁ i) =>
          SheafOfModules.unit (ringCatSheaf
            (structureSheafCommRing
              ((partition.piece i).toStackOver X).X.toSchPseudofunctor)))
  let cone : ∀ i : ι, CochainComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing
        ((partition.piece i).toStackOver X).X.toSchPseudofunctor))) ℤ :=
    fun i =>
      @CochainComplex.mappingCone (SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing
          ((partition.piece i).toStackOver X).X.toSchPseudofunctor))) _ _
        (singleFree i) (singleFree i) (𝟙 (singleFree i))
        { hasBinaryBiproduct := fun _ _ _ => (hBinP i).has_binary_biproduct _ _ }
  let Gi : ∀ i : ι, CochainComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing
        ((partition.piece i).toStackOver X).X.toSchPseudofunctor))) ℤ :=
    fun i =>
      @CategoryTheory.Limits.biprod
        (CochainComplex (SheafOfModules.{1}
          (ringCatSheaf (structureSheafCommRing
            ((partition.piece i).toStackOver X).X.toSchPseudofunctor))) ℤ)
        inferInstance inferInstance
        (Ei i).resolution (cone i)
        ((TauCeti.instHasBinaryBiproductsHomologicalComplex_tauCeti
          (C := SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing
            ((partition.piece i).toStackOver X).X.toSchPseudofunctor)))
          (c := ComplexShape.up ℤ)).has_binary_biproduct _ _)
  let Ci : ∀ i : ι, CochainComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) ℤ :=
    fun i => ((potPieceDirectImage hX partition hPiece i).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (Gi i)
  let K : CochainComplex (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) ℤ :=
    ⨁ fun i : ι => Ci i
  have hF1 := HodgeAtoms.Stack.pot_resolution_biproduct_iso_pullback_hasRanks
    hX hB p E partition hPiece r₁ r₀ Ei hPull hRanks R hDiff N hN hNR
  have hRank_neg : ∀ i : ι,
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison ((partition.piece i).toStackOver X).X).inv).obj
          ((potPiecePullback hX partition hPiece i).obj (K.X (-1)))) N := by
    intro i
    have hi := (hF1 i).1
    simpa only [K, Ci, Gi, cone, singleFree,
      CategoryTheory.Functor.mapHomologicalComplex_obj_X] using hi
  have hRank_zero : ∀ i : ι,
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison ((partition.piece i).toStackOver X).X).inv).obj
          ((potPiecePullback hX partition hPiece i).obj (K.X 0))) ((N : ℤ) + R).toNat := by
    intro i
    have hi := (hF1 i).2
    simpa only [K, Ci, Gi, cone, singleFree,
      CategoryTheory.Functor.mapHomologicalComplex_obj_X] using hi
  have hHasRank_neg : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X.X).inv).obj
        (K.X (-1))) N :=
    pot_rank_of_piece_pullbacks hX partition hPiece (K.X (-1)) N hRank_neg
  have hHasRank_zero : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X.X).inv).obj
        (K.X 0)) ((N : ℤ) + R).toNat :=
    pot_rank_of_piece_pullbacks hX partition hPiece (K.X 0) ((N : ℤ) + R).toNat hRank_zero
  have flf_of_rank : ∀ {r : ℕ}
      {M : SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))},
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison X.X).inv).obj M) r →
      SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) M := by
    intro r M h
    obtain ⟨q0, hq0, hr0⟩ := h.exists_frames
    obtain ⟨q', hq', hr'⟩ := rankData_of_restrictScalars_cancel
      (structureSheafComparison X.X) M r q0 hq0 hr0
    letI : q'.IsLocallyFreeData := hq'
    letI : q'.IsFiniteType :=
      ⟨fun k => ⟨((hr' k).some.finite_iff).mpr inferInstance⟩⟩
    exact ⟨q'.isLocallyFree, q'.isFinitePresentation⟩
  have hFLF_neg := flf_of_rank hHasRank_neg
  have hFLF_zero := flf_of_rank hHasRank_zero
  have hBound : ∀ i : ι, (Ci i).IsStrictlyGE (-1) ∧ (Ci i).IsStrictlyLE 0 := by
    intro i
    haveI hpair : ∀ n : ℤ, HasBinaryBiproduct ((Ei i).resolution.X n)
        ((cone i).X n) :=
      fun n => (hBinP i).has_binary_biproduct _ _
    letI : HasBinaryBiproduct (Ei i).resolution (cone i) :=
      (TauCeti.instHasBinaryBiproductsHomologicalComplex_tauCeti
        (C := SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing
          ((partition.piece i).toStackOver X).X.toSchPseudofunctor)))
        (c := ComplexShape.up ℤ)).has_binary_biproduct _ _
    let R_i := potPieceDirectImage hX partition hPiece i
    have hGi_ge : (Gi i).IsStrictlyGE (-1) := by
      rw [CochainComplex.isStrictlyGE_iff]
      intro n hn
      have hres : IsZero ((Ei i).resolution.X n) :=
        (CochainComplex.isStrictlyGE_iff (Ei i).resolution (-1)).mp
          (Ei i).boundedBelow n hn
      have hcone : IsZero ((cone i).X n) := by
        dsimp only [cone]
        rw [CochainComplex.mappingCone.isZero_X_iff]
        constructor
        · exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ (n + 1) (by omega)
        · exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ n (by omega)
      have hbiprod : IsZero ((Ei i).resolution.X n ⊞ (cone i).X n) :=
        (CategoryTheory.Limits.biprod_isZero_iff _ _).mpr ⟨hres, hcone⟩
      dsimp only [Gi]
      exact CategoryTheory.Limits.IsZero.of_iso hbiprod
        (HomologicalComplex.biprodXIso (Ei i).resolution (cone i) n)
    have hGi_le : (Gi i).IsStrictlyLE 0 := by
      rw [CochainComplex.isStrictlyLE_iff]
      intro n hn
      have hres : IsZero ((Ei i).resolution.X n) :=
        (CochainComplex.isStrictlyLE_iff (Ei i).resolution 0).mp
          (Ei i).boundedAbove n hn
      have hcone : IsZero ((cone i).X n) := by
        dsimp only [cone]
        rw [CochainComplex.mappingCone.isZero_X_iff]
        constructor
        · exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ (n + 1) (by omega)
        · exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ n (by omega)
      have hbiprod : IsZero ((Ei i).resolution.X n ⊞ (cone i).X n) :=
        (CategoryTheory.Limits.biprod_isZero_iff _ _).mpr ⟨hres, hcone⟩
      dsimp only [Gi]
      exact CategoryTheory.Limits.IsZero.of_iso hbiprod
        (HomologicalComplex.biprodXIso (Ei i).resolution (cone i) n)
    constructor
    · rw [CochainComplex.isStrictlyGE_iff]
      intro n hn
      have hGi := (CochainComplex.isStrictlyGE_iff (Gi i) (-1)).mp hGi_ge n hn
      change IsZero (((R_i.mapHomologicalComplex (ComplexShape.up ℤ)).obj (Gi i)).X n)
      rw [CategoryTheory.Functor.mapHomologicalComplex_obj_X]
      exact CategoryTheory.Functor.map_isZero R_i hGi
    · rw [CochainComplex.isStrictlyLE_iff]
      intro n hn
      have hGi := (CochainComplex.isStrictlyLE_iff (Gi i) 0).mp hGi_le n hn
      change IsZero (((R_i.mapHomologicalComplex (ComplexShape.up ℤ)).obj (Gi i)).X n)
      rw [CategoryTheory.Functor.mapHomologicalComplex_obj_X]
      exact CategoryTheory.Functor.map_isZero R_i hGi
  have hK_ge : K.IsStrictlyGE (-1) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    have hzero : IsZero ((HomologicalComplex.eval
        (SheafOfModules.{1}
          (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
        (ComplexShape.up ℤ) n).obj (⨁ fun i : ι => Ci i)) := by
      let e := (HomologicalComplex.eval
        (SheafOfModules.{1}
          (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
        (ComplexShape.up ℤ) n).mapBiproduct (fun i : ι => Ci i)
      exact CategoryTheory.Limits.IsZero.of_iso
        (Stacks.HighTwistDevissage.isZero_biproduct
          (fun i : ι => (HomologicalComplex.eval
            (SheafOfModules.{1}
              (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
            (ComplexShape.up ℤ) n).obj (Ci i))
          (fun i => (CochainComplex.isStrictlyGE_iff (Ci i) (-1)).mp (hBound i).1 n hn)) e
    dsimp only [K]
    exact hzero
  have hK_le : K.IsStrictlyLE 0 := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro n hn
    have hzero : IsZero ((HomologicalComplex.eval
        (SheafOfModules.{1}
          (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
        (ComplexShape.up ℤ) n).obj (⨁ fun i : ι => Ci i)) := by
      let e := (HomologicalComplex.eval
        (SheafOfModules.{1}
          (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
        (ComplexShape.up ℤ) n).mapBiproduct (fun i : ι => Ci i)
      exact CategoryTheory.Limits.IsZero.of_iso
        (Stacks.HighTwistDevissage.isZero_biproduct
          (fun i : ι => (HomologicalComplex.eval
            (SheafOfModules.{1}
              (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
            (ComplexShape.up ℤ) n).obj (Ci i))
          (fun i => (CochainComplex.isStrictlyLE_iff (Ci i) 0).mp (hBound i).2 n hn)) e
    dsimp only [K]
    exact hzero
  have hReflect : JointlyReflectIsomorphisms (fun i : ι =>
      Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
        (structureSheafCommRing
          ((partition.piece i).toStackOver X).X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism ((partition.piece i).inclusionOver X).left
          hX.1 (hPiece i).1)) :=
    pot_piece_pullbacks_jointlyReflectIsomorphisms hX partition hPiece
  obtain ⟨α⟩ := HodgeAtoms.Stack.pot_resolution_biproduct_iso
    hX hB p E partition hPiece hReflect r₁ Ei hPull N hN
  let αK : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj E.resolution := by
    dsimp only [K, Ci, Gi, singleFree]
    exact α
  have hIsoH0 : IsIso ((DerivedCategory.homologyFunctor _ 0).map
      (αK.hom ≫ E.morphism)) := by
    have h1 : IsIso ((DerivedCategory.homologyFunctor _ 0).map αK.hom) :=
      ((DerivedCategory.homologyFunctor _ 0).mapIso αK).isIso_hom
    have h2 : IsIso ((DerivedCategory.homologyFunctor _ 0).map E.morphism) := E.isoH0
    have hmap : (DerivedCategory.homologyFunctor _ 0).map (αK.hom ≫ E.morphism) =
        (DerivedCategory.homologyFunctor _ 0).map αK.hom ≫
          (DerivedCategory.homologyFunctor _ 0).map E.morphism :=
      (DerivedCategory.homologyFunctor _ 0).map_comp αK.hom E.morphism
    rw [hmap]
    exact CategoryTheory.IsIso.comp_isIso' h1 h2
  have hEpiHMinus1 : Epi ((DerivedCategory.homologyFunctor _ (-1)).map
      (αK.hom ≫ E.morphism)) := by
    have h1 : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map αK.hom) :=
      ((DerivedCategory.homologyFunctor _ (-1)).mapIso αK).isIso_hom
    have h2 : Epi ((DerivedCategory.homologyFunctor _ (-1)).map E.morphism) := E.epiHMinus1
    have hmap : (DerivedCategory.homologyFunctor _ (-1)).map (αK.hom ≫ E.morphism) =
        (DerivedCategory.homologyFunctor _ (-1)).map αK.hom ≫
          (DerivedCategory.homologyFunctor _ (-1)).map E.morphism :=
      (DerivedCategory.homologyFunctor _ (-1)).map_comp αK.hom E.morphism
    rw [hmap]
    haveI : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map αK.hom) := h1
    exact CategoryTheory.epi_comp'
      (CategoryTheory.IsIso.epi_of_iso ((DerivedCategory.homologyFunctor _ (-1)).map αK.hom)) h2
  have hdiff : ((((N : ℤ) + R).toNat : ℤ) - (N : ℤ) = R) := by
    have hnonneg : 0 ≤ (N : ℤ) + R := by
      have h := (abs_le.mp hNR).1
      omega
    rw [Int.toNat_of_nonneg hnonneg]
    ring
  refine ⟨N, ((N : ℤ) + R).toNat, {
      presentation := E.presentation
      resolution := K
      boundedBelow := hK_ge
      boundedAbove := hK_le
      finiteLocallyFreeMinusOne := hFLF_neg
      finiteLocallyFreeZero := hFLF_zero
      morphism := αK.hom ≫ E.morphism
      isoH0 := hIsoH0
      epiHMinus1 := hEpiHMinus1 }, rfl, αK, ?_, ?_, ?_⟩
  · exact (Category.comp_id (αK.hom ≫ E.morphism)).symm
  · exact ⟨hHasRank_neg, hHasRank_zero⟩
  · exact hdiff

end HodgeAtoms.Stack
