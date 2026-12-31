module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_cuts_flat
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

/-- Transport of a smoothing ambient along a fibrewise equivalence of universal curves over
the same stable-map stack. -/
noncomputable def trrAmbient_transport {Cp Cq M : StackOver (Spec (CommRingCat.of ℂ))}
    {πp : StackOver.Hom Cp M} {πq : StackOver.Hom Cq M}
    (eC : StackOver.Hom Cp Cq) (heC : eC.left.IsFiberwiseEquiv)
    (hcell : Nonempty (@Iso _
      (Pseudofunctor.StrongTrans.homCategory
        (F := Cp.X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
      (eC.left.vcomp πq.left) πp.left))
    (Ambq : GWSmoothingAmbient πq) : GWSmoothingAmbient πp where
  total := Ambq.total
  base := Ambq.base
  nodes := Ambq.nodes
  totalDM := Ambq.totalDM
  baseDM := Ambq.baseDM
  nodesDM := Ambq.nodesDM
  smoothTotal := Ambq.smoothTotal
  smoothBase := Ambq.smoothBase
  smoothNodes := Ambq.smoothNodes
  family := Ambq.family
  toTotal := (show Cp.toOver ⟶ Ambq.total.toOver from eC ≫ Ambq.toTotal)
  toBase := Ambq.toBase
  cartesian := by
    obtain ⟨cell⟩ := hcell
    have hsq1 : IsTwoCartesian eC.left πp.left πq.left
        (𝟙 (StackOver.toOver M) : StackOver.Hom M M).left := by
      let cell' := cell ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) πp.left).symm
      refine isTwoCartesian_of_isFiberwiseEquiv heC
        (StackInGroupoids.Hom.isFiberwiseEquiv_id M.X) cell'.hom.as ?_
      intro U
      simpa only [Pseudofunctor.StrongTrans.isoApp_hom] using
        (Pseudofunctor.StrongTrans.isoApp cell' U).isIso_hom
    have hpaste := isTwoCartesian_paste_left Ambq.cartesian hsq1 (top' :=
      (show Cp.toOver ⟶ Ambq.total.toOver from eC ≫ Ambq.toTotal).left)
      (bottom' := Ambq.toBase.left) rfl (Category.id_comp _).symm
    exact hpaste
  inc := Ambq.inc
  regular := Ambq.regular
  chart := Ambq.chart
  etale := Ambq.etale
  covers := Ambq.covers
  locus := Ambq.locus
  inclusion := Ambq.inclusion
  closed := Ambq.closed
  toNodes := Ambq.toNodes
  nodeSquare := Ambq.nodeSquare
  fp := Ambq.fp
  singular := Ambq.singular

/-- **A smoothing family and an equivalent universal curve.** A smoothing family that contains a universal curve
contains every equivalent one. The parts of the two curves in the nodes are equivalent, and this equivalence
matches the refined Gysin maps. -/
theorem exists_transported_ambient {Cp Cq M : StackOver (Spec (CommRingCat.of ℂ))}
    {πp : StackOver.Hom Cp M} {πq : StackOver.Hom Cq M} (hp : IsSeparatedDMFiniteType Cp)
    (hq : IsSeparatedDMFiniteType Cq) (eC : StackOver.Hom Cp Cq) (heC : eC.left.IsFiberwiseEquiv)
    (hcell : Nonempty (@Iso _
      (Pseudofunctor.StrongTrans.homCategory
        (F := Cp.X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
      (eC.left.vcomp πq.left) πp.left))
    (B : GWSmoothingAmbient πq) (a : ℤ) :
    ∃ (A : GWSmoothingAmbient πp)
      (q : StackOver.Hom (StackOver.twoFibreProduct A.toTotal A.inc) (StackOver.twoFibreProduct B.toTotal B.inc)),
      q.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (StackOver.twoFibreProduct A.toTotal A.inc).X.toSchPseudofunctor) (G := Cq.X.toSchPseudofunctor))
        (q.left.vcomp (StackOver.twoFibreProductFst B.toTotal B.inc).left)
        ((StackOver.twoFibreProductFst A.toTotal A.inc).left.vcomp eC.left)) ∧
      ∃ (f : IsFlatMorphismDMStacks q.left) (z : IsPureRelativeDimensionDMStacks q.left 0),
        ∀ (x' : rationalChowGroup Cq.X a) (x : rationalChowGroup Cp.X a),
          (∀ (f' : IsFlatMorphismDMStacks eC.left) (z' : IsPureRelativeDimensionDMStacks eC.left 0),
            HEq (rationalChowFlatPullback hp hq eC f' 0 z' a x') x) →
          HEq (rationalChowFlatPullback (twoFibreProduct_dmFiniteType A.nodesDM A.totalDM hp A.inc A.toTotal)
              (twoFibreProduct_dmFiniteType B.nodesDM B.totalDM hq B.inc B.toTotal) q f 0 z _
              (refinedGysin B.nodesDM B.totalDM hq B.inc B.toTotal 2 B.regular a x'))
            (refinedGysin A.nodesDM A.totalDM hp A.inc A.toTotal 2 A.regular a x) := by
  obtain ⟨-, f', z'⟩ := equiv_isProper_flat_pureDimensionZero hp hq eC heC
  obtain ⟨q, f, z, sq, E⟩ := refinedGysin_flat B.nodesDM B.totalDM hq hp B.inc B.toTotal 2 B.regular eC f' 0 z' a
  refine ⟨trrAmbient_transport eC heC hcell B, q, isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom sq heC,
    nonempty_iso_of_isTwoCartesian sq, f, z, fun x' x h => ?_⟩
  have h₂ := LinearMap.congr_fun E x'
  simp only [LinearMap.comp_apply] at h₂
  exact (rationalChowReindex_heq _ _).symm.trans ((heq_of_eq h₂.symm).trans
    (refinedGysin_heq B.nodesDM B.totalDM hp B.inc _ 2 B.regular (add_zero _) _ x (h f' z')))

end HodgeAtoms
