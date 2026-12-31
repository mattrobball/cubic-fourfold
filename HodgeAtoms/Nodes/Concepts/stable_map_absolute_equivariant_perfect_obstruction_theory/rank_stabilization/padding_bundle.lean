module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_natural_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.linearization_laws.basic
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.piece_endomorphism
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_pullbacks_reflect
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_pullback_exact
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_direct_image_iso
import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_rank_free_biprod
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open MonoidalCategory HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- Let `U` be a finite direct sum decomposition of `A` and `L` an additive functor killing every
summand except the `j`-th. Then `L` sends the `j`-th projector of `A` to `1` and every other one
to `0`. -/
theorem map_biproduct_projector {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (L : C ⥤ D) [L.Additive] {k : ℕ} (U : Fin k → C) [HasBiproduct U] {A : C}
    (e : A ≅ ⨁ U) (j : Fin k) (h : ∀ i, i ≠ j → IsZero (L.obj (U i))) (i : Fin k) :
    L.map ((e.hom ≫ biproduct.π U i) ≫ biproduct.ι U i ≫ e.inv) = 𝟙 _ ∨
      L.map ((e.hom ≫ biproduct.π U i) ≫ biproduct.ι U i ≫ e.inv) = 0 := by
  have h0 : ∀ i, i ≠ j → L.map ((e.hom ≫ biproduct.π U i) ≫ biproduct.ι U i ≫ e.inv) = 0 := by
    intro i hi
    rw [L.map_comp, (h i hi).eq_of_src (L.map (biproduct.ι U i ≫ e.inv)) 0, comp_zero]
  by_cases hi : i = j
  · subst hi
    left
    have hs : ∑ l, (e.hom ≫ biproduct.π U l) ≫ biproduct.ι U l ≫ e.inv = 𝟙 A := by
      calc _ = e.hom ≫ (∑ l, biproduct.π U l ≫ biproduct.ι U l) ≫ e.inv := by
            simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
        _ = 𝟙 A := by rw [biproduct.total, Category.id_comp, e.hom_inv_id]
    have hs' := congrArg L.map hs
    rw [L.map_sum, L.map_id, Finset.sum_eq_single i (fun l _ hl => h0 l hl) (by simp)] at hs'
    exact hs'
  · exact Or.inr (h0 i hi)

set_option backward.isDefEq.respectTransparency false in
/-- A sum of free modules extended from the clopen pieces restricts to
the prescribed rank on each piece. -/
theorem verticalPaddingRank
    {S : Scheme.{0}} {M : StackOver S} (hM : IsSeparatedDMFiniteType M)
    {k : ℕ} (part : ConePresentationPartition M (Fin k))
    (hPiece : ∀ i : Fin k, IsSeparatedDMFiniteType ((part.piece i).toStackOver M))
    (r₁ : Fin k → ℕ) (N : ℕ) :
    let U : Fin k → DifferentialStackModules M.X := fun i =>
      (potPieceDirectImage hM part hPiece i).obj
        ((potPiecePullback hM part hPiece i).obj (𝟙_ (DifferentialStackModules M.X)))
    let F : DifferentialStackModules M.X := ⨁ fun i : Fin k => ⨁ fun _ : Fin (N - r₁ i) => U i
    ∀ j : Fin k,
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1}
          (structureSheafComparison ((part.piece j).toStackOver M).X).inv).obj
          ((potPiecePullback hM part hPiece j).obj F)) (N - r₁ j) := by
  classical
  intro U F
  have hU : ∀ i j : Fin k, i ≠ j → IsZero ((potPiecePullback hM part hPiece j).obj (U i)) := by
    intro i j hij
    simpa only [U, potPiecePullback, potPieceDirectImage] using
      pot_piece_cross_zero hM.1 part (fun t => (hPiece t).1) i j hij _
  intro j
  let Lj := potPiecePullback hM part hPiece j
  have : Lj.Additive := (pot_piece_pullback_exactData hM part hPiece j).1
  have hgj : IsRepresentableWith (HoldsViaSome @Etale) ((part.piece j).inclusionOver M).left :=
    pot_piece_etale_of_isOpenImmersion _ (part.isOpen j)
  have hcounit : IsIso ((potPieceAdjunction hM part hPiece j).counit.app
      (Lj.obj (𝟙_ (DifferentialStackModules M.X)))) := by
    simpa only [potPieceAdjunction] using
      pot_piece_counit_isIso_general hM.1 (hPiece j).1 ((part.piece j).inclusionOver M).left hgj
        (fun U0 T0 => pot_piece_sectionPairId_cartesian hM.1 (part.piece j) (hPiece j).1 hgj U0 T0) _
  let eSelf : Lj.obj (U j) ≅ SheafOfModules.unit (ringCatSheaf
      (structureSheafCommRing ((part.piece j).toStackOver M).X.toSchPseudofunctor)) := by
    letI : Lj.Monoidal := Sheaf.modulePullbackMonoidal
      (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing ((part.piece j).toStackOver M).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism ((part.piece j).inclusionOver M).left hM.1 (hPiece j).1)
    exact asIso ((potPieceAdjunction hM part hPiece j).counit.app _) ≪≫
      (Functor.Monoidal.εIso Lj).symm ≪≫
      eqToIso (TauCeti.SheafOfModules.tensorUnit_eq
        (R := structureSheafCommRing ((part.piece j).toStackOver M).X.toSchPseudofunctor))
  have hCross : ∀ i : Fin k, i ≠ j → IsZero (Lj.obj (⨁ fun _ : Fin (N - r₁ i) => U i)) := by
    intro i hij
    have hz : IsZero (Lj.obj (U i)) := hU i j hij
    let eB := Lj.mapBiproduct (fun _ : Fin (N - r₁ i) => U i)
    refine IsZero.of_iso ?_ eB
    refine Limits.IsZero.of_iso ?_ (Iso.refl _)
    rw [IsZero.iff_id_eq_zero]
    apply biproduct.hom_ext
    intro t
    rw [Category.id_comp, zero_comp]
    exact hz.eq_of_tgt _ _
  let eOuter : Lj.obj F ≅ ⨁ fun i : Fin k => Lj.obj (⨁ fun _ : Fin (N - r₁ i) => U i) :=
    Lj.mapBiproduct (fun i : Fin k => ⨁ fun _ : Fin (N - r₁ i) => U i)
  let ePick : Lj.obj (⨁ fun _ : Fin (N - r₁ j) => U j) ≅
      ⨁ fun i : Fin k => Lj.obj (⨁ fun _ : Fin (N - r₁ i) => U i) :=
    { hom := biproduct.ι (fun i : Fin k => Lj.obj (⨁ fun _ : Fin (N - r₁ i) => U i)) j
      inv := biproduct.π (fun i : Fin k => Lj.obj (⨁ fun _ : Fin (N - r₁ i) => U i)) j
      hom_inv_id := biproduct.ι_π_self _ j
      inv_hom_id := by
        apply biproduct.hom_ext'
        intro i
        by_cases hij : i = j
        · subst hij
          rw [biproduct.ι_π_self_assoc, Category.comp_id]
        · exact (hCross i hij).eq_of_src _ _ }
  let eInner : Lj.obj (⨁ fun _ : Fin (N - r₁ j) => U j) ≅
      ⨁ fun _ : Fin (N - r₁ j) => SheafOfModules.unit (ringCatSheaf
        (structureSheafCommRing ((part.piece j).toStackOver M).X.toSchPseudofunctor)) :=
    Lj.mapBiproduct (fun _ : Fin (N - r₁ j) => U j) ≪≫ biproduct.mapIso (fun _ => eSelf)
  let eTotal : Lj.obj F ≅
      ⨁ fun _ : Fin (N - r₁ j) => SheafOfModules.unit (ringCatSheaf
        (structureSheafCommRing ((part.piece j).toStackOver M).X.toSchPseudofunctor)) :=
    eOuter ≪≫ ePick.symm ≪≫ eInner
  have hFree := pot_rank_free_biprod ((part.piece j).toStackOver M).X (hPiece j).1 (N - r₁ j)
  exact etaleModuleHasRank_of_iso
    ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison ((part.piece j).toStackOver M).X).inv).mapIso eTotal.symm)
    hFree

set_option backward.isDefEq.respectTransparency false in
/-- On a separated finite-type Deligne-Mumford stack with an action of a group scheme with
geometrically connected fibres and a finite clopen partition, there is a linearized module whose
restriction to piece `j` has constant rank `N - r₁ j`. -/
theorem exists_padding_bundle_linearization
    {S : Scheme.{0}} (G : Over S) [GrpObj G] [GeometricallyConnected G.hom]
    {M : StackOver S} (hM : IsSeparatedDMFiniteType M)
    (act : DmStackGroupAction (G := G) M.X M.toBase)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G M).X)
    (hTriple : IsDeligneMumford (tripDom (G := G) M.toBase))
    {k : ℕ} (part : ConePresentationPartition M (Fin k))
    (hPiece : ∀ i : Fin k, IsSeparatedDMFiniteType ((part.piece i).toStackOver M))
    (r₁ : Fin k → ℕ) (N : ℕ) :
    ∃ (F : DifferentialStackModules M.X)
      (_linF : DmStackModuleLinearization S G hM.1 act hGX hTriple F),
      ∀ j : Fin k,
        EtaleModuleHasRank
          ((SheafOfModules.restrictScalars.{1}
            (structureSheafComparison ((part.piece j).toStackOver M).X).inv).obj
            ((potPiecePullback hM part hPiece j).obj F)) (N - r₁ j) := by
  classical
  let hReflect := pot_piece_pullbacks_jointlyReflectIsomorphisms hM part hPiece
  let eUnit := (pot_piece_direct_image_natural_iso hM part hPiece hReflect).choose
    (𝟙_ (DifferentialStackModules M.X))
  let U : Fin k → DifferentialStackModules M.X := fun i =>
    (potPieceDirectImage hM part hPiece i).obj
      ((potPiecePullback hM part hPiece i).obj (𝟙_ (DifferentialStackModules M.X)))
  have hU : ∀ i j : Fin k, i ≠ j → IsZero ((potPiecePullback hM part hPiece j).obj (U i)) := by
    intro i j hij
    simpa only [U, potPiecePullback, potPieceDirectImage] using
      pot_piece_cross_zero hM.1 part (fun t => (hPiece t).1) i j hij _
  let linU : ∀ i : Fin k, DmStackModuleLinearization S G hM.1 act hGX hTriple (U i) := fun i =>
    dmStackModuleLinearization_retract S G hM.1 act hGX hTriple
      (dmStackModuleLinearization_unit S G hM.1 act hGX hTriple)
      (biproduct.ι U i ≫ eUnit.inv) (eUnit.hom ≫ biproduct.π U i)
      (by simp only [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_π_self])
      (connectedGroup_piece_endomorphism_equivariant G hM act hGX part hPiece _ _ fun j =>
        have : (potPiecePullback hM part hPiece j).Additive :=
          (pot_piece_pullback_exactData hM part hPiece j).1
        map_biproduct_projector (potPiecePullback hM part hPiece j) U eUnit j
          (fun l hl => hU l j hl) i)
  let F : DifferentialStackModules M.X := ⨁ fun i : Fin k => ⨁ fun _ : Fin (N - r₁ i) => U i
  let linF : DmStackModuleLinearization S G hM.1 act hGX hTriple F :=
    dmStackModuleLinearization_biproduct S G hM.1 act hGX hTriple
      (fun i => ⨁ fun _ : Fin (N - r₁ i) => U i)
      (fun i => dmStackModuleLinearization_biproduct S G hM.1 act hGX hTriple
        (fun _ : Fin (N - r₁ i) => U i) (fun _ => linU i))
  refine ⟨F, linF, ?_⟩
  exact verticalPaddingRank hM part hPiece r₁ N

end HodgeAtoms
