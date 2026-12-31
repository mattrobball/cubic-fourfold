module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension_equiv
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import Mathlib.AlgebraicGeometry.AffineSpace

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Pt" => Spec (CommRingCat.of k)

/-- The stack of the free open of a stable pair has pure dimension the dimension of the
representation. -/
theorem representedOpen_isPureRelativeDimension {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) (U : AffineEquivariantDMStack k r)
    (hU : letI := a.pair.action
      U.stack.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj a.pair.openTorsor.E)) :
    IsPureRelativeDimensionDMStacks U.toStackOver.toBase a.pair.dimension := by
  let := a.pair.action
  let V : Over Pt := a.pair.openTorsor.E
  let A := AffineSpace (ULift.{u} (Fin a.pair.dimension)) Pt
  have hV : V.hom = a.pair.openTorsor.eps.left ≫ (A ↘ Pt) := a.pair.openTorsor.eps.w.symm
  have : IsOpenImmersion a.pair.openTorsor.eps.left := a.pair.isOpen
  have hsm : SmoothOfRelativeDimension a.pair.dimension (A ↘ Pt) :=
    AffineSpace.smoothOfRelativeDimension_fin a.pair.dimension
  obtain ⟨_, _⟩ := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hsm
  have : PureRelativeDimension a.pair.dimension V.hom := by
    rw [hV]; exact PureRelativeDimension.isOpenImmersion_comp _ _
  have : LocallyOfFiniteType V.hom := by rw [hV]; infer_instance
  have : Flat V.hom := by rw [hV]; infer_instance
  obtain ⟨e, he⟩ := ofSlice_ofPresheaf_equiv_schemeStack V U.stack.property.1 U.stack.property.2 hU
  obtain ⟨e', he', -, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  have hw : e'.left.vcomp (schemeStackMap V.hom) = U.toStackOver.toBase := Over.w e'
  have hd : IsPureRelativeDimensionDMStacks (schemeStackMap V.hom) a.pair.dimension :=
    schemeStackMap_isPureRelativeDimensionDMStacks
  have hfl : IsFlatMorphismDMStacks (schemeStackMap V.hom) := schemeStackMap_isFlatMorphismDMStacks
  let I : StackInGroupoids.Hom (schemeStack Pt) (schemeStack Pt) :=
    Pseudofunctor.StrongTrans.id (schemeStack Pt).toSchPseudofunctor
  let i := (Bicategory.rightUnitor (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (e'.left.vcomp (schemeStackMap V.hom))).symm
  have hsq : IsTwoCartesian e'.left (e'.left.vcomp (schemeStackMap V.hom))
      (schemeStackMap V.hom) I :=
    isTwoCartesian_of_isFiberwiseEquiv he' (StackInGroupoids.Hom.isFiberwiseEquiv_id _)
      i.hom.as fun T => ⟨i.inv.as.app T, congrArg (fun z => z.as.app T) i.hom_inv_id,
        congrArg (fun z => z.as.app T) i.inv_hom_id⟩
  rw [← hw]
  exact (isFlat_and_pure_of_isTwoCartesian_left hsq hfl hd).2

end HodgeAtoms.Stack
