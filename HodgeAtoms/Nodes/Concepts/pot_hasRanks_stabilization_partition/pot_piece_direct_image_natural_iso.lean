module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_decomposition
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_iso
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.abstract_biproduct

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts

local notation "OS(" X ")" =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Φ(" h ", " hX ", " hY ")" =>
  inducedEtaleRingedToposMorphism h hX hY

/-- Transparent renaming of the module pullback along a piece inclusion, with its codomain
category written out for typeclass inference. -/
noncomputable abbrev potPiecePullback
    {S : Scheme.{u}} {X : StackOver S} {ι : Type}
    (hX : IsSeparatedDMFiniteType X)
    (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver X))
    (i : ι) :
    SheafOfModules.{u + 1} (ringCatSheaf (OS(X.X))) ⥤
      SheafOfModules.{u + 1}
        (ringCatSheaf (OS(((partition.piece i).toStackOver X).X))) :=
  Sheaf.modulePullback (OS(X.X)) (OS(((partition.piece i).toStackOver X).X))
    (Φ(((partition.piece i).inclusionOver X).left, hX.1, (hPiece i).1))

/-- Transparent renaming of the module direct image along a piece inclusion, with its codomain
category written out for typeclass inference. -/
noncomputable abbrev potPieceDirectImage
    {S : Scheme.{u}} {X : StackOver S} {ι : Type}
    (hX : IsSeparatedDMFiniteType X)
    (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver X))
    (i : ι) :
    SheafOfModules.{u + 1}
      (ringCatSheaf (OS(((partition.piece i).toStackOver X).X))) ⥤
      SheafOfModules.{u + 1} (ringCatSheaf (OS(X.X))) :=
  Sheaf.moduleDirectImage
    (Φ(((partition.piece i).inclusionOver X).left, hX.1, (hPiece i).1))

/-- Transparent renaming of the pullback-direct image adjunction along a piece inclusion. -/
noncomputable abbrev potPieceAdjunction
    {S : Scheme.{u}} {X : StackOver S} {ι : Type}
    (hX : IsSeparatedDMFiniteType X)
    (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver X))
    (i : ι) :
    potPiecePullback hX partition hPiece i ⊣ potPieceDirectImage hX partition hPiece i :=
  Sheaf.modulePullbackDirectImageAdjunction (OS(X.X))
    (OS(((partition.piece i).toStackOver X).X))
    (Φ(((partition.piece i).inclusionOver X).left, hX.1, (hPiece i).1))

set_option backward.isDefEq.respectTransparency false in
/-- For every sheaf of modules `M` on `X`, the units of the pullback-direct image adjunctions
along the piece inclusions assemble into an isomorphism from `M` to the finite biproduct over
`i` of the direct image along the inclusion of `P_i` of the pullback of `M`, natural in `M`. -/
theorem pot_piece_direct_image_natural_iso
    {S : Scheme.{u}} {X : StackOver S} {ι : Type} [Finite ι]
    (hX : IsSeparatedDMFiniteType X)
    (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver X))
    (hReflect : JointlyReflectIsomorphisms (fun i : ι =>
      Sheaf.modulePullback (OS(X.X)) (OS(((partition.piece i).toStackOver X).X))
        (Φ(((partition.piece i).inclusionOver X).left, hX.1, (hPiece i).1)))) :
    ∃ (e : ∀ M : SheafOfModules.{u + 1} (ringCatSheaf (OS(X.X))),
        M ≅ ⨁ fun i : ι =>
          (potPieceDirectImage hX partition hPiece i).obj
            ((potPiecePullback hX partition hPiece i).obj M)),
      (∀ M : SheafOfModules.{u + 1} (ringCatSheaf (OS(X.X))),
        (e M).hom =
          biproduct.lift
            (f := fun i : ι =>
              (potPieceDirectImage hX partition hPiece i).obj
                ((potPiecePullback hX partition hPiece i).obj M))
            (fun i : ι => (potPieceAdjunction hX partition hPiece i).unit.app M)) ∧
      (∀ {M N : SheafOfModules.{u + 1} (ringCatSheaf (OS(X.X)))} (f : M ⟶ N),
        (e M).hom ≫ biproduct.map (fun i : ι =>
          (potPieceDirectImage hX partition hPiece i).map
            ((potPiecePullback hX partition hPiece i).map f))
          = f ≫ (e N).hom) := by
  classical
  have hgi : ∀ i : ι,
      IsRepresentableWith (HoldsViaSome @Etale)
        ((partition.piece i).inclusionOver X).left :=
    fun i => pot_piece_etale_of_isOpenImmersion _ (partition.isOpen i)
  have hpull : ∀ i : ι, (potPiecePullback hX partition hPiece i).Additive := by
    intro i
    simpa only [potPiecePullback] using
      (pot_piece_pullback_exactData hX partition hPiece i).1
  haveI : ∀ i : ι, (potPiecePullback hX partition hPiece i).Additive := hpull
  have hcounit : ∀ i : ι, ∀ N : SheafOfModules.{u + 1}
      (ringCatSheaf (OS(((partition.piece i).toStackOver X).X))),
      IsIso ((potPieceAdjunction hX partition hPiece i).counit.app N) := by
    intro i N
    simpa only [potPieceAdjunction] using
      pot_piece_counit_isIso_general hX.1 (hPiece i).1
        ((partition.piece i).inclusionOver X).left (hgi i)
        (fun U T => pot_piece_sectionPairId_cartesian hX.1 (partition.piece i)
          (hPiece i).1 (hgi i) U T) N
  have hcounitNat : ∀ i : ι, IsIso (potPieceAdjunction hX partition hPiece i).counit := by
    intro i
    rw [CategoryTheory.NatTrans.isIso_iff_isIso_app]
    intro N
    exact hcounit i N
  have horth : ∀ i k : ι, i ≠ k → ∀ Y : SheafOfModules.{u + 1}
      (ringCatSheaf (OS(((partition.piece i).toStackOver X).X))),
      IsZero ((potPiecePullback hX partition hPiece k).obj
        ((potPieceDirectImage hX partition hPiece i).obj Y)) := by
    intro i k hik Y
    simpa only [potPiecePullback, potPieceDirectImage] using
      pot_piece_cross_zero hX.1 partition (fun i => (hPiece i).1) i k hik Y
  have hL : JointlyReflectIsomorphisms (fun i : ι => potPiecePullback hX partition hPiece i) := by
    simpa only [potPiecePullback] using hReflect
  have hReflectL : ∀ {M N : SheafOfModules.{u + 1} (ringCatSheaf (OS(X.X)))}
      (f : M ⟶ N),
      (∀ i : ι, IsIso ((potPiecePullback hX partition hPiece i).map f)) → IsIso f := by
    intro M N f hf
    haveI : ∀ i : ι, IsIso
        ((Sheaf.modulePullback (OS(X.X)) (OS(((partition.piece i).toStackOver X).X))
          (Φ(((partition.piece i).inclusionOver X).left, hX.1, (hPiece i).1))).map f) := by
      simpa only [potPiecePullback] using hf
    exact hReflect.isIso f
  haveI hIso₀ : ∀ M : SheafOfModules.{u + 1} (ringCatSheaf (OS(X.X))),
      IsIso (biproduct.lift
        (f := fun i : ι =>
          (potPieceDirectImage hX partition hPiece i).obj
            ((potPiecePullback hX partition hPiece i).obj M))
        (fun i : ι => (potPieceAdjunction hX partition hPiece i).unit.app M)) := by
    letI := Fintype.ofFinite ι
    intro M
    exact HodgeAtoms.Stack.biproduct_unit_isIso
      (L := fun i => potPiecePullback hX partition hPiece i)
      (R := fun i => potPieceDirectImage hX partition hPiece i)
      (adj := fun i => potPieceAdjunction hX partition hPiece i)
      hcounitNat horth hReflectL M
  refine ⟨fun M => asIso (biproduct.lift
      (f := fun i : ι =>
        (potPieceDirectImage hX partition hPiece i).obj
          ((potPiecePullback hX partition hPiece i).obj M))
      (fun i : ι => (potPieceAdjunction hX partition hPiece i).unit.app M)), ?_, ?_⟩
  · intro M
    exact asIso_hom _
  · intro M N f
    simp only [asIso_hom]
    apply biproduct.hom_ext
    intro j
    calc
      (biproduct.lift
          (f := fun i : ι =>
            (potPieceDirectImage hX partition hPiece i).obj
              ((potPiecePullback hX partition hPiece i).obj M))
          (fun i : ι => (potPieceAdjunction hX partition hPiece i).unit.app M) ≫
          biproduct.map (fun i : ι =>
            (potPieceDirectImage hX partition hPiece i).map
              ((potPiecePullback hX partition hPiece i).map f))) ≫
          biproduct.π (fun i : ι =>
            (potPieceDirectImage hX partition hPiece i).obj
              ((potPiecePullback hX partition hPiece i).obj N)) j
          = biproduct.lift
              (f := fun i : ι =>
                (potPieceDirectImage hX partition hPiece i).obj
                  ((potPiecePullback hX partition hPiece i).obj M))
              (fun i : ι => (potPieceAdjunction hX partition hPiece i).unit.app M) ≫
              (biproduct.map (fun i : ι =>
                (potPieceDirectImage hX partition hPiece i).map
                  ((potPiecePullback hX partition hPiece i).map f)) ≫
                biproduct.π (fun i : ι =>
                  (potPieceDirectImage hX partition hPiece i).obj
                    ((potPiecePullback hX partition hPiece i).obj N)) j) := by
                rw [Category.assoc]
      _ = biproduct.lift
              (f := fun i : ι =>
                (potPieceDirectImage hX partition hPiece i).obj
                  ((potPiecePullback hX partition hPiece i).obj M))
              (fun i : ι => (potPieceAdjunction hX partition hPiece i).unit.app M) ≫
              (biproduct.π (fun i : ι =>
                (potPieceDirectImage hX partition hPiece i).obj
                  ((potPiecePullback hX partition hPiece i).obj M)) j ≫
                (potPieceDirectImage hX partition hPiece j).map
                  ((potPiecePullback hX partition hPiece j).map f)) := by
                rw [biproduct.map_π]
      _ = ((biproduct.lift
              (f := fun i : ι =>
                (potPieceDirectImage hX partition hPiece i).obj
                  ((potPiecePullback hX partition hPiece i).obj M))
              (fun i : ι => (potPieceAdjunction hX partition hPiece i).unit.app M)) ≫
              biproduct.π (fun i : ι =>
                (potPieceDirectImage hX partition hPiece i).obj
                  ((potPiecePullback hX partition hPiece i).obj M)) j) ≫
              (potPieceDirectImage hX partition hPiece j).map
                ((potPiecePullback hX partition hPiece j).map f) := by
                rw [← Category.assoc]
      _ = (potPieceAdjunction hX partition hPiece j).unit.app M ≫
            (potPieceDirectImage hX partition hPiece j).map
              ((potPiecePullback hX partition hPiece j).map f) := by
                rw [biproduct.lift_π]
      _ = f ≫ (potPieceAdjunction hX partition hPiece j).unit.app N := by
                simpa only [Functor.comp_map, Functor.id_map] using
                  ((potPieceAdjunction hX partition hPiece j).unit.naturality f).symm
      _ = f ≫ (biproduct.lift
              (f := fun i : ι =>
                (potPieceDirectImage hX partition hPiece i).obj
                  ((potPiecePullback hX partition hPiece i).obj N))
              (fun i : ι => (potPieceAdjunction hX partition hPiece i).unit.app N) ≫
              biproduct.π (fun i : ι =>
                (potPieceDirectImage hX partition hPiece i).obj
                  ((potPiecePullback hX partition hPiece i).obj N)) j) := by
                rw [biproduct.lift_π]
      _ = (f ≫ biproduct.lift
              (f := fun i : ι =>
                (potPieceDirectImage hX partition hPiece i).obj
                  ((potPiecePullback hX partition hPiece i).obj N))
              (fun i : ι => (potPieceAdjunction hX partition hPiece i).unit.app N)) ≫
              biproduct.π (fun i : ι =>
                (potPieceDirectImage hX partition hPiece i).obj
                  ((potPiecePullback hX partition hPiece i).obj N)) j := by
                rw [Category.assoc]

end HodgeAtoms.Stack

