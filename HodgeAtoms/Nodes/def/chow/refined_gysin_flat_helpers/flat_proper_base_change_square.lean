module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback commutes with proper pushforward in a 2-Cartesian square of separated
finite-type Deligne–Mumford stacks over a field, for an arbitrary apex of the square (not only
the canonical 2-fibre product). -/
theorem chowProperPushforward_flatPullback_of_isTwoCartesian {K : Type u} [Field K]
    {X Y Y' X' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hY' : IsSeparatedDMFiniteType Y') (hX' : IsSeparatedDMFiniteType X')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hgn : IsPureRelativeDimensionDMStacks g.left n)
    (g' : StackOver.Hom X' X) (hg' : IsFlatMorphismDMStacks g'.left)
    (hg'n : IsPureRelativeDimensionDMStacks g'.left n)
    (p' : StackOver.Hom X' Y') (hp' : IsProperMorphismDMStacks hX' hY' p')
    (hsq : IsTwoCartesian g'.left p'.left p.left g.left)
    (k : ℤ) :
    (rationalChowFlatPullback hY' hY g hg n hgn k).comp
        (chowProperPushforward K k hX hY p hp) =
      (chowProperPushforward K (k + (n : ℤ)) hX' hY' p' hp').comp
        (rationalChowFlatPullback hX' hX g' hg' n hg'n k) := by
  let Prod := StackOver.twoFibreProduct p g
  let fst := StackOver.twoFibreProductFst p g
  let snd := StackOver.twoFibreProductSnd p g
  obtain ⟨hfst_flat, hfst_dim⟩ :=
    twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hY hY' hX g p hg n hgn
  obtain ⟨hProd, hpS, hcanon⟩ :=
    flatProperBaseChange hX hY hY' p hp g hg n hgn hfst_flat hfst_dim k
  have hcanonSq : IsTwoCartesian fst.left snd.left p.left g.left :=
    stackTwoFibreProductCartesianCell_isTwoCartesian p.left g.left
  obtain ⟨e, he, ⟨iMod, hiMod⟩, ⟨jIso⟩⟩ :=
    exists_equiv_over_of_isTwoCartesian (S := Spec (CommRingCat.of K))
      (A := X') (P' := Prod) (W := Y') (P := X.X) (D := Y.X)
      g'.left p' fst.left snd (r := p.left) (b := g.left) hsq hcanonSq
  have hiIso : Nonempty (@Iso (X'.X.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (e.left.vcomp snd.left) p'.left) :=
    ⟨Pseudofunctor.StrongTrans.isoMk (fun a =>
        @asIso _ _ _ _ (iMod.app a) (hiMod a)) (fun f => iMod.naturality f)⟩
  have hjIso : @Iso (X'.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (e.left.vcomp fst.left) g'.left := jIso
  obtain ⟨heProp, heFlat, heDim0⟩ :=
    equiv_isProper_flat_pureDimensionZero hX' hProd e he
  let ef : StackOver.Hom X' X :=
    Over.homMk (e.left ≫ fst.left) (by rw [Category.assoc, Over.w fst, Over.w e])
  obtain ⟨hef_flat, hef_dim, hcomp⟩ :=
    rationalChowFlatPullback_comp hX' hProd hX e fst heFlat hfst_flat 0 n heDim0 hfst_dim k
  have hef_flat' : IsFlatMorphismDMStacks ef.left := hef_flat
  have hef_dim' : IsPureRelativeDimensionDMStacks ef.left n := hef_dim
  have hjIso' : @Iso (X'.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ef.left g'.left := hjIso
  have hPg' : rationalChowFlatPullback hX' hX g' hg' n hg'n k =
      rationalChowFlatPullback hX' hX ef hef_flat' n hef_dim' k :=
    (dmFlatPullbackIsoInvariance hX' hX ef g' hjIso' hef_flat' hg' n hef_dim' hg'n k).symm
  have hpush : chowProperPushforward K (k + (n : ℤ)) hX' hY' p' hp' =
      (chowProperPushforward K (k + (n : ℤ)) hProd hY' snd hpS).comp
        (chowProperPushforward K (k + (n : ℤ)) hX' hProd e heProp) :=
    chowProperPushforward_comp_eq_of_iso hX' hProd hY' e snd p' heProp hpS hp' hiIso (k + (n : ℤ))
  have hcancel := chowProperPushforward_flatPullback_of_equiv hX' hProd e he heProp heFlat
    heDim0 (k + (n : ℤ))
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  have hx0 := LinearMap.congr_fun hcanon x
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hx0
  rw [hx0, hpush, LinearMap.comp_apply]
  congr 1
  rw [LinearMap.congr_fun hPg' x]
  have hraw : rationalChowReindex (X := X'.X)
        (show k + (n : ℤ) = (k + (n : ℤ)) + (0 : ℤ) by omega)
        (rationalChowFlatPullback hX' hX ef hef_flat' n hef_dim' k x) =
      rationalChowFlatPullback hX' hProd e heFlat 0 heDim0 (k + (n : ℤ))
        (rationalChowFlatPullback hProd hX fst hfst_flat n hfst_dim k x) := by
    simpa using hcomp x
  have hmain : rationalChowFlatPullback hX' hX ef hef_flat' n hef_dim' k x =
      rationalChowReindex (X := X'.X) (Int.add_zero (k + (n : ℤ)))
        (rationalChowFlatPullback hX' hProd e heFlat 0 heDim0 (k + (n : ℤ))
          (rationalChowFlatPullback hProd hX fst hfst_flat n hfst_dim k x)) := by
    have h1 := congrArg (rationalChowReindex (X := X'.X) (Int.add_zero (k + (n : ℤ)))) hraw
    have hleft : rationalChowReindex (X := X'.X) (Int.add_zero (k + (n : ℤ)))
        (rationalChowReindex (X := X'.X)
          (show k + (n : ℤ) = (k + (n : ℤ)) + (0 : ℤ) by omega)
          (rationalChowFlatPullback hX' hX ef hef_flat' n hef_dim' k x)) =
        rationalChowFlatPullback hX' hX ef hef_flat' n hef_dim' k x := by
      rw [rationalChowReindex_trans]
      have hcomp_id : (show k + (n : ℤ) = (k + (n : ℤ)) + (0 : ℤ) by omega).trans
          (Int.add_zero (k + (n : ℤ))) = rfl := Subsingleton.elim _ _
      rw [hcomp_id, rationalChowReindex_rfl]
    exact hleft.symm.trans h1
  rw [hmain]
  exact (hcancel (rationalChowFlatPullback hProd hX fst hfst_flat n hfst_dim k x)).symm

end HodgeAtoms.Stack
