module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_natural_iso
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_pullback_exact
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.HomologicalComplex.Biprod

import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_iso
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.orthogonal_pieces
import StacksFrontier.CategoryTheory.Preadditive.AdditiveFunctorTFAE

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

local notation "OS(" X ")" =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Φ(" h ", " hX ", " hY ")" =>
  inducedEtaleRingedToposMorphism h hX hY

set_option backward.isDefEq.respectTransparency false in
/-- The image in the derived category of the double (mapping cone of the identity) of any
cochain complex is a zero object. -/
theorem pot_resolution_biproduct_iso_mappingCone_isZero
    {C : Type v} [Category C] [Abelian C] [HasDerivedCategory C]
    (K : CochainComplex C ℤ) :
    IsZero (DerivedCategory.Q.obj (CochainComplex.mappingCone (𝟙 K))) := by
  rw [IsZero.iff_id_eq_zero]
  have h := DerivedCategory.Q_map_eq_of_homotopy _
    (CochainComplex.mappingCone.homotopyToZeroOfId K)
  calc 𝟙 (DerivedCategory.Q.obj (CochainComplex.mappingCone (𝟙 K)))
      = DerivedCategory.Q.map (𝟙 (CochainComplex.mappingCone (𝟙 K))) :=
        (CategoryTheory.Functor.map_id _ _).symm
    _ = DerivedCategory.Q.map 0 := h
    _ = 0 := CategoryTheory.Functor.map_zero _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The image in the derived category of a cochain complex biproduct with a doubled identity
is the image of the left summand. -/
noncomputable def pot_resolution_biproduct_iso_resolution_biprod
    {C : Type v} [Category C] [Abelian C] [HasDerivedCategory C]
    (A K : CochainComplex C ℤ) :
    DerivedCategory.Q.obj (A ⊞ CochainComplex.mappingCone (𝟙 K)) ≅
      DerivedCategory.Q.obj A := by
  haveI : HasFiniteBiproducts (DerivedCategory C) := HasFiniteBiproducts.of_hasFiniteProducts
  have hCzero := pot_resolution_biproduct_iso_mappingCone_isZero (C := C) K
  have h1 : DerivedCategory.Q.obj (A ⊞ CochainComplex.mappingCone (𝟙 K)) ≅
      DerivedCategory.Q.obj A ⊞ DerivedCategory.Q.obj (CochainComplex.mappingCone (𝟙 K)) :=
    { hom := (DerivedCategory.Q (C := C)).biprodComparison _ _
      inv := (DerivedCategory.Q (C := C)).biprodComparison' _ _
      hom_inv_id := Stacks.CategoryTheory.Functor.biprodComparison_comp_biprodComparison'
        _ _ _
      inv_hom_id := CategoryTheory.Functor.biprodComparison'_comp_biprodComparison _ _ _ }
  exact h1.trans ((biprod.mapIso (Iso.refl _) (IsZero.isoZero hCzero)).trans
    (Limits.isoBiprodZero (Limits.isZero_zero _)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The `comparison` field of a `RelativePerfectObstructionTheory.Pullback` datum, composed with
the projection off the contractible summand, identifies the piece resolution extended by the
double of the identity of the free sheaf with the derived pullback of `E.resolution`. -/
noncomputable def pot_resolution_biproduct_iso_pullback
    {S : Scheme.{u}} {X B : StackOver S} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    {ι : Type} [Finite ι]
    (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver X))
    (i : ι) [(potPiecePullback hX partition hPiece i).Additive]
    (Ei : ∀ i : ι, RelativePerfectObstructionTheory
      (((partition.piece i).inclusionOver X).left.vcomp p.left) (hPiece i).1 hB.1)
    (hPull : ∀ i : ι, ∃ e : ((((partition.piece i).inclusionOver X).left ≫ p.left :
        ((partition.piece i).toStackOver X).X.toSchPseudofunctor ⟶
          B.X.toSchPseudofunctor)) ≅
      (((partition.piece i).inclusionOver X).left.vcomp p.left) ≫ (𝟙 B.X),
      Nonempty (E.Pullback (Ei i)
        ((partition.piece i).inclusionOver X).left (𝟙 B.X) e))
    (r₁ : ι → ℕ) (N : ℕ) :
    DerivedCategory.Q.obj
        ((Ei i).resolution ⊞ CochainComplex.mappingCone (𝟙
          ((HomologicalComplex.single
              (SheafOfModules.{u + 1}
                (ringCatSheaf (OS(((partition.piece i).toStackOver X).X))))
              (ComplexShape.up ℤ) 0).obj
            (⨁ fun _ : Fin (N - r₁ i) =>
              SheafOfModules.unit (ringCatSheaf
                (OS(((partition.piece i).toStackOver X).X))))))) ≅
      DerivedCategory.Q.obj (((potPiecePullback hX partition hPiece i).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj E.resolution) := by
  classical
  haveI : PreservesFiniteLimits (potPiecePullback hX partition hPiece i) :=
    (pot_piece_pullback_exactData hX partition hPiece i).2.1
  haveI : PreservesFiniteColimits (potPiecePullback hX partition hPiece i) :=
    (pot_piece_pullback_exactData hX partition hPiece i).2.2
  let e := Classical.choose (hPull i)
  let P : E.Pullback (Ei i) ((partition.piece i).inclusionOver X).left (𝟙 B.X) e :=
    Classical.choice (Classical.choose_spec (hPull i))
  let e₁ := Classical.choice (pot_piece_pullback_derivedIso hX partition hPiece i
    (pot_piece_pullback_exactData hX partition hPiece i).1
    (pot_piece_pullback_exactData hX partition hPiece i).2.1
    (pot_piece_pullback_exactData hX partition hPiece i).2.2)
  exact (pot_resolution_biproduct_iso_resolution_biprod (C := SheafOfModules.{u + 1}
      (ringCatSheaf (OS(((partition.piece i).toStackOver X).X)))) (Ei i).resolution _) ≪≫
    P.comparison.symm ≪≫
      (e₁.app (DerivedCategory.Q.obj E.resolution)).symm ≪≫
        (potPiecePullback hX partition hPiece i).mapDerivedCategoryFactors.app E.resolution

set_option backward.isDefEq.respectTransparency false in
/-- The resolution of `E` as the finite biproduct, in cochain complexes, of the direct images
along the piece inclusions of the piece resolutions of `E`, each extended by the double of the
identity of the free sheaf of rank `N - r₁ i` on the piece. The double of an identity is
contractible, so feeding this biproduct to `OrthogonalPieces.nonempty_derived_iso`, together
with the `comparison` field of each `RelativePerfectObstructionTheory.Pullback`, produces the
derived isomorphism from the stabilized resolution to `E.resolution`. -/
theorem pot_resolution_biproduct_iso
    {S : Scheme.{u}} {X B : StackOver S} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    {ι : Type} [Finite ι] (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver X))
    [∀ i : ι, (potPieceDirectImage hX partition hPiece i).Additive]
    [∀ i : ι, (potPiecePullback hX partition hPiece i).Additive]
    (hReflect : JointlyReflectIsomorphisms (fun i : ι =>
      Sheaf.modulePullback (OS(X.X)) (OS(((partition.piece i).toStackOver X).X))
        (Φ(((partition.piece i).inclusionOver X).left, hX.1, (hPiece i).1))))
    (r₁ : ι → ℕ)
    (Ei : ∀ i : ι, RelativePerfectObstructionTheory
      (((partition.piece i).inclusionOver X).left.vcomp p.left) (hPiece i).1 hB.1)
    (hPull : ∀ i : ι, ∃ e : ((((partition.piece i).inclusionOver X).left ≫ p.left :
        ((partition.piece i).toStackOver X).X.toSchPseudofunctor ⟶
          B.X.toSchPseudofunctor)) ≅
      (((partition.piece i).inclusionOver X).left.vcomp p.left) ≫ (𝟙 B.X),
      Nonempty (E.Pullback (Ei i)
        ((partition.piece i).inclusionOver X).left (𝟙 B.X) e))
    (N : ℕ) (_hN : ∀ i : ι, r₁ i ≤ N) :
    Nonempty (DerivedCategory.Q.obj
        (⨁ fun i : ι => ((potPieceDirectImage hX partition hPiece i).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
          ((Ei i).resolution ⊞
            CochainComplex.mappingCone (𝟙
              ((HomologicalComplex.single
                  (SheafOfModules.{u + 1}
                    (ringCatSheaf (OS(((partition.piece i).toStackOver X).X))))
                  (ComplexShape.up ℤ) 0).obj
                (⨁ fun _ : Fin (N - r₁ i) =>
                  SheafOfModules.unit (ringCatSheaf
                    (OS(((partition.piece i).toStackOver X).X)))))))) ≅
      DerivedCategory.Q.obj E.resolution) := by
  classical
  letI := Fintype.ofFinite ι
  have hgi : ∀ i : ι,
      IsRepresentableWith (HoldsViaSome @Etale)
        ((partition.piece i).inclusionOver X).left :=
    fun i => pot_piece_etale_of_isOpenImmersion _ (partition.isOpen i)
  have hpull : ∀ i : ι, (potPiecePullback hX partition hPiece i).Additive :=
    fun i => (pot_piece_pullback_exactData hX partition hPiece i).1
  haveI : ∀ i : ι, PreservesFiniteLimits (potPiecePullback hX partition hPiece i) :=
    fun i => (pot_piece_pullback_exactData hX partition hPiece i).2.1
  haveI : ∀ i : ι, PreservesFiniteColimits (potPiecePullback hX partition hPiece i) :=
    fun i => (pot_piece_pullback_exactData hX partition hPiece i).2.2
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
  have hL : JointlyReflectIsomorphisms (fun i : ι => potPiecePullback hX partition hPiece i) :=
    hReflect
  exact HodgeAtoms.OrthogonalPieces.nonempty_derived_iso
    (L := fun i : ι => potPiecePullback hX partition hPiece i)
    (R := fun i : ι => potPieceDirectImage hX partition hPiece i)
    (adj := fun i : ι => potPieceAdjunction hX partition hPiece i)
    hcounit horth hL E.resolution
    (fun i : ι => ((Ei i).resolution ⊞
            CochainComplex.mappingCone (𝟙
              ((HomologicalComplex.single
                  (SheafOfModules.{u + 1}
                    (ringCatSheaf (OS(((partition.piece i).toStackOver X).X))))
                  (ComplexShape.up ℤ) 0).obj
                (⨁ fun _ : Fin (N - r₁ i) =>
                  SheafOfModules.unit (ringCatSheaf
                    (OS(((partition.piece i).toStackOver X).X))))))))
    (fun i : ι => pot_resolution_biproduct_iso_pullback hX hB p E partition hPiece i
      (Ei := Ei) (hPull := hPull) (r₁ := r₁) (N := N))

end HodgeAtoms.Stack

