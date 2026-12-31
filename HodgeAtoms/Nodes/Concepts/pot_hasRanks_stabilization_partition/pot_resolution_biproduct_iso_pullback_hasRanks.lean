module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_natural_iso
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_pullback_exact
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_iso
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_rank_biprod_comm
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_rank_free_biprod
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_rank_biprod
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_etaleModuleHasRank_empty
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.orthogonal_pieces
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.hasRanks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.Biprod
public import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.points.basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

local notation "OS(" X ")" =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Φ(" h ", " hX ", " hY ")" =>
  inducedEtaleRingedToposMorphism h hX hY

set_option backward.isDefEq.respectTransparency false in
/-- The pullback of the biproduct resolution along the piece inclusion `j_k` has constant
ranks `N` and `N + R` (in degrees `-1` and `0`). Here `N` is at least every `r1_i` and at least
`|R|`, so `(N : ℤ) + R` is a natural number. -/
theorem pot_resolution_biproduct_iso_pullback_hasRanks
    {S : Scheme.{u}} {X B : StackOver S} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    {ι : Type} [Finite ι] (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver X))
    [∀ i : ι, (potPieceDirectImage hX partition hPiece i).Additive]
    [∀ i : ι, (potPiecePullback hX partition hPiece i).Additive]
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
        (r₀ i : ℤ) - (r₁ i : ℤ) = R)
    (N : ℕ) (hN : ∀ i : ι, r₁ i ≤ N) (hNR : |R| ≤ (N : ℤ)) :
    ∀ k : ι,
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison ((partition.piece k).toStackOver X).X).inv).obj
          ((((potPiecePullback hX partition hPiece k).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj
            (⨁ fun i : ι =>
              ((potPieceDirectImage hX partition hPiece i).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj
                ((Ei i).resolution ⊞
                  CochainComplex.mappingCone (𝟙
                    ((HomologicalComplex.single
                        (SheafOfModules.{u + 1}
                          (ringCatSheaf (OS(((partition.piece i).toStackOver X).X))))
                        (ComplexShape.up ℤ) 0).obj
                      (⨁ fun _ : Fin (N - r₁ i) =>
                        SheafOfModules.unit (ringCatSheaf
                          (OS(((partition.piece i).toStackOver X).X))))))))).X (-1))) N ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{u + 1}
            (structureSheafComparison ((partition.piece k).toStackOver X).X).inv).obj
          ((((potPiecePullback hX partition hPiece k).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj
            (⨁ fun i : ι =>
              ((potPieceDirectImage hX partition hPiece i).mapHomologicalComplex
                (ComplexShape.up ℤ)).obj
                ((Ei i).resolution ⊞
                  CochainComplex.mappingCone (𝟙
                    ((HomologicalComplex.single
                        (SheafOfModules.{u + 1}
                          (ringCatSheaf (OS(((partition.piece i).toStackOver X).X))))
                        (ComplexShape.up ℤ) 0).obj
                      (⨁ fun _ : Fin (N - r₁ i) =>
                        SheafOfModules.unit (ringCatSheaf
                          (OS(((partition.piece i).toStackOver X).X))))))))).X 0))
        (((N : ℤ) + R).toNat) := by
  classical
  have hgi : ∀ i : ι,
      IsRepresentableWith (HoldsViaSome @Etale)
        ((partition.piece i).inclusionOver X).left :=
    fun i => pot_piece_etale_of_isOpenImmersion _ (partition.isOpen i)
  have hpull_add : ∀ i : ι, (potPiecePullback hX partition hPiece i).Additive :=
    fun i => (pot_piece_pullback_exactData hX partition hPiece i).1
  haveI : ∀ i : ι, (potPiecePullback hX partition hPiece i).Additive := hpull_add
  haveI : ∀ i : ι, (potPieceDirectImage hX partition hPiece i).Additive :=
    fun i => (potPieceAdjunction hX partition hPiece i).right_adjoint_additive
  have hcounit : ∀ i : ι, ∀ N' : SheafOfModules.{u + 1}
      (ringCatSheaf (OS(((partition.piece i).toStackOver X).X))),
      IsIso ((potPieceAdjunction hX partition hPiece i).counit.app N') := by
    intro i N'
    simpa only [potPieceAdjunction] using
      pot_piece_counit_isIso_general hX.1 (hPiece i).1
        ((partition.piece i).inclusionOver X).left (hgi i)
        (fun U T => pot_piece_sectionPairId_cartesian hX.1 (partition.piece i)
          (hPiece i).1 (hgi i) U T) N'
  have horth : ∀ i k : ι, i ≠ k → ∀ Y : SheafOfModules.{u + 1}
      (ringCatSheaf (OS(((partition.piece i).toStackOver X).X))),
      IsZero ((potPiecePullback hX partition hPiece k).obj
        ((potPieceDirectImage hX partition hPiece i).obj Y)) := by
    intro i k hik Y
    simpa only [potPiecePullback, potPieceDirectImage] using
      pot_piece_cross_zero hX.1 partition (fun i => (hPiece i).1) i k hik Y
  -- The rank of a module pulled back to a piece is read from its resolution.
  intro k
  let Pk := ((partition.piece k).toStackOver X).X
  let Rk := ringCatSheaf (OS(Pk))
  let K : CochainComplex (SheafOfModules.{u + 1} Rk) ℤ :=
    (HomologicalComplex.single (SheafOfModules.{u + 1} Rk) (ComplexShape.up ℤ) 0).obj
      (⨁ fun _ : Fin (N - r₁ k) => SheafOfModules.unit Rk)
  let Gk : CochainComplex (SheafOfModules.{u + 1} Rk) ℤ :=
    (Ei k).resolution ⊞ CochainComplex.mappingCone (𝟙 K)
  let B : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf (OS(X.X)))) ℤ :=
    ⨁ fun i : ι =>
      ((potPieceDirectImage hX partition hPiece i).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        ((Ei i).resolution ⊞
          CochainComplex.mappingCone (𝟙
            ((HomologicalComplex.single
                (SheafOfModules.{u + 1}
                  (ringCatSheaf (OS(((partition.piece i).toStackOver X).X))))
                (ComplexShape.up ℤ) 0).obj
              (⨁ fun _ : Fin (N - r₁ i) =>
                SheafOfModules.unit (ringCatSheaf
                  (OS(((partition.piece i).toStackOver X).X)))))))
  -- Degreewise restriction of the biproduct to piece `k` recovers `Gk`.
  have hrestrict : ∀ n : ℤ,
      Nonempty (((((potPiecePullback hX partition hPiece k).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj B).X n) ≅ (Gk).X n) := by
    intro n
    obtain ⟨e⟩ := HodgeAtoms.OrthogonalPieces.nonempty_restrict_X_iso
      (L := fun i : ι => potPiecePullback hX partition hPiece i)
      (R := fun i : ι => potPieceDirectImage hX partition hPiece i)
      (adj := fun i : ι => potPieceAdjunction hX partition hPiece i)
      hcounit horth
      (G := fun i : ι => (Ei i).resolution ⊞
        CochainComplex.mappingCone (𝟙
          ((HomologicalComplex.single
              (SheafOfModules.{u + 1}
                (ringCatSheaf (OS(((partition.piece i).toStackOver X).X))))
              (ComplexShape.up ℤ) 0).obj
            (⨁ fun _ : Fin (N - r₁ i) =>
              SheafOfModules.unit (ringCatSheaf
                (OS(((partition.piece i).toStackOver X).X))))))) k n
    exact ⟨(eqToIso (by
      rw [CategoryTheory.Functor.mapHomologicalComplex_obj_X])).trans e⟩
  -- The mapping cone term is the free module in degree `0` in both degrees `-1` and `0`.
  have cone_iso_neg : (CochainComplex.mappingCone (𝟙 K)).X (-1) ≅ K.X 0 :=
    (HomologicalComplex.homotopyCofiber.XIsoBiprod (𝟙 K) (-1) 0
      (by simp [ComplexShape.up])) ≪≫
      (Limits.isoBiprodZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
          (⨁ fun _ : Fin (N - r₁ k) => SheafOfModules.unit Rk) (-1) (by decide))).symm
  have cone_iso_zero : (CochainComplex.mappingCone (𝟙 K)).X 0 ≅ K.X 0 :=
    (HomologicalComplex.homotopyCofiber.XIsoBiprod (𝟙 K) 0 1
      (by simp [ComplexShape.up])) ≪≫
      (Limits.isoZeroBiprod
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
          (⨁ fun _ : Fin (N - r₁ k) => SheafOfModules.unit Rk) 1 (by decide))).symm
  -- Rank of the free summand after restriction of scalars.
  have hfree : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Pk).inv).obj
        (K.X 0)) (N - r₁ k) := by
    rw [show K.X 0 = ⨁ fun _ : Fin (N - r₁ k) => SheafOfModules.unit Rk from
      HomologicalComplex.single_obj_X_self (ComplexShape.up ℤ) 0
        (⨁ fun _ : Fin (N - r₁ k) => SheafOfModules.unit Rk)]
    exact HodgeAtoms.Stack.pot_rank_free_biprod Pk (hPiece k).1 (N - r₁ k)
  -- Rank of `Gk` in degrees `-1` and `0`.
  have hG_minus : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Pk).inv).obj ((Gk).X (-1))) N := by
    let eX : (Gk).X (-1) ≅ (Ei k).resolution.X (-1) ⊞ K.X 0 :=
      (HomologicalComplex.biprodXIso (Ei k).resolution
        (CochainComplex.mappingCone (𝟙 K)) (-1)) ≪≫
        (biprod.mapIso (Iso.refl _) cone_iso_neg)
    have hrank := HodgeAtoms.Stack.pot_rank_biprod Pk ((Ei k).resolution.X (-1)) (K.X 0)
      (r₁ k) (N - r₁ k) (hRanks k).1 hfree
    have hr : r₁ k + (N - r₁ k) = N := by have := hN k; omega
    rw [hr] at hrank
    exact etaleModuleHasRank_of_iso ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison Pk).inv).mapIso eX.symm) hrank
  have hG_zero : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Pk).inv).obj ((Gk).X 0))
      (((N : ℤ) + R).toNat) := by
    by_cases hinh : Nonempty (GeometricPoint Pk)
    · let eX0 : (Gk).X 0 ≅ (Ei k).resolution.X 0 ⊞ K.X 0 :=
        (HomologicalComplex.biprodXIso (Ei k).resolution
          (CochainComplex.mappingCone (𝟙 K)) 0) ≪≫
          (biprod.mapIso (Iso.refl _) cone_iso_zero)
      have hrank := HodgeAtoms.Stack.pot_rank_biprod Pk ((Ei k).resolution.X 0) (K.X 0)
        (r₀ k) (N - r₁ k) (hRanks k).2 hfree
      have hdiff := hDiff k hinh
      have hnonneg : 0 ≤ (N : ℤ) + R := by
        have := abs_le.mp hNR
        omega
      have hr : r₀ k + (N - r₁ k) = ((N : ℤ) + R).toNat := by
        have hcast : ((r₀ k + (N - r₁ k) : ℕ) : ℤ) = (N : ℤ) + R := by
          rw [Nat.cast_add, Nat.cast_sub (hN k)]
          omega
        apply Int.ofNat.inj
        change ((r₀ k + (N - r₁ k) : ℕ) : ℤ) = (((N : ℤ) + R).toNat : ℤ)
        rw [hcast, Int.toNat_of_nonneg hnonneg]
      rw [hr] at hrank
      exact etaleModuleHasRank_of_iso ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison Pk).inv).mapIso eX0.symm) hrank
    · have hNo : ¬ Nonempty (GeometricPoint Pk) := hinh
      exact HodgeAtoms.Stack.pot_etaleModuleHasRank_of_not_nonempty_geometricPoint hNo _ _
  -- Transfer the rank from `Gk` to the pulled back complex in each degree.
  have htransfer : ∀ {n : ℤ} {r : ℕ},
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison Pk).inv).obj ((Gk).X n)) r →
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison Pk).inv).obj
          ((((potPiecePullback hX partition hPiece k).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj B).X n)) r := by
    intro n r h
    obtain ⟨e⟩ := hrestrict n
    exact etaleModuleHasRank_of_iso ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison Pk).inv).mapIso e.symm) h
  constructor
  · exact htransfer (n := -1) hG_minus
  · exact htransfer (n := 0) hG_zero

end HodgeAtoms.Stack
