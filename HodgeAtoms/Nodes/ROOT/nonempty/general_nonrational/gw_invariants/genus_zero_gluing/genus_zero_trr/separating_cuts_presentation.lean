module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_presentation_equiv
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.«def».stack_layer.unlift_lift_iso
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans.lift_unlift_equivalence

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

/-- Change the form of the target pseudofunctor in a 2-cell `φ ≫ b ≅ a`. -/
private theorem trrIsoOfHeqTarget {P P' U V : SchPseudofunctor.{0}} (h : P = P')
    {a : U ⟶ P} {a' : U ⟶ P'} {b : V ⟶ P} {b' : V ⟶ P'} (ha : HEq a a') (hb : HEq b b')
    (φ : U ⟶ V) (e : Nonempty (φ ≫ b ≅ a)) : Nonempty (φ ≫ b' ≅ a') := by
  subst h
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  exact e

/-- Any two presentations of the tautological curve over the same stable-map stack are
equivalent over that stack: the comparison map is a fibrewise equivalence and commutes
with the projections to the stable-map stack up to a 2-isomorphism. -/
theorem trrPresentation_equiv (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (p q : StableMapMarkedCotangentPresentation Y n β hM) :
    ∃ φ : StackInGroupoids.Hom p.U q.U, φ.IsFiberwiseEquiv ∧
      Nonempty (@Iso _
        (Pseudofunctor.StrongTrans.homCategory
          (F := p.U.toSchPseudofunctor) (G := (stableMapDMRealization Y n β).X.toSchPseudofunctor))
        (φ.vcomp q.π) p.π) := by
  have := degreeStableMapProperty_isClosed Y n β
  have hMabs : sliceExtension (degreeStableMapProperty Y n β).fullsubcategory =
      (stableMapDMRealization Y n β).X.toSchPseudofunctor := rfl
  obtain ⟨πp, hπp, hPp⟩ := p.exists_projection_iso
  obtain ⟨πq, hπq, hPq⟩ := q.exists_projection_iso
  choose σp hσp hsp using p.exists_section_iso
  choose σq hσq hsq using q.exists_section_iso
  obtain ⟨eMp, hMp⟩ := p.exists_jM_iso_liftStrongTrans
  obtain ⟨eMq, hMq⟩ := q.exists_jM_iso_liftStrongTrans
  obtain ⟨φ, hφ, hπ, -⟩ := exists_equiv_of_slice_presentations
    (tautologicalCurve Y n β).2 (universalSections Y n β)
    p.isSliceInclusion_iM p.isSliceInclusion_iU p.jM eMp hMp p.eU
    (fun a => p.eU_isEquivalence a.as.unop) πp σp hPp hsp
    q.isSliceInclusion_iM q.isSliceInclusion_iU q.jM eMq hMq q.eU
    (fun a => q.eU_isEquivalence a.as.unop) πq σq hPq hsq
  have hφ' : StackInGroupoids.Hom.IsFiberwiseEquiv (X := p.U) (Y := q.U) φ :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 hφ
  exact ⟨φ, hφ', trrIsoOfHeqTarget hMabs hπp hπq φ hπ⟩

/-- A functor whose universe lift is isomorphic to an equivalence is an equivalence. -/
private theorem trrIsEquivalenceOfCatULiftMap {C D : Cat.{0, 1}} (F : C ⟶ D)
    (G : catULift.{1}.obj C ⟶ catULift.{1}.obj D) (e : catULift.{1}.map F ≅ G)
    (hG : G.toFunctor.IsEquivalence) : F.toFunctor.IsEquivalence := by
  have : (catULift.{1}.map F).toFunctor.IsEquivalence :=
    Functor.isEquivalence_of_iso (Cat.Hom.toNatIso e).symm
  have : (ULiftHom.up : C ⥤ ULiftHom.{1} C).IsEquivalence :=
    (ULiftHom.equiv (C := C)).isEquivalence_functor
  have : (ULiftHom.down : ULiftHom.{1} D ⥤ D).IsEquivalence :=
    (ULiftHom.equiv (C := D)).isEquivalence_inverse
  let L : ULiftHom.{1} C ⥤ ULiftHom.{1} D := (catULift.{1}.map F).toFunctor
  have : L.IsEquivalence := ‹(catULift.{1}.map F).toFunctor.IsEquivalence›
  change (ULiftHom.up ⋙ L ⋙ ULiftHom.down).IsEquivalence
  infer_instance

/-- The comparison between two presentations also identifies the slice comparisons:
`p.eU` followed by the lift of the comparison is isomorphic to `q.eU`. -/
theorem trrPresentation_equiv_eU (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (p q : StableMapMarkedCotangentPresentation Y n β hM) :
    ∃ φ : StackInGroupoids.Hom p.U q.U, φ.IsFiberwiseEquiv ∧
      Nonempty (@Iso _
        (Pseudofunctor.StrongTrans.homCategory
          (F := p.U.toSchPseudofunctor) (G := (stableMapDMRealization Y n β).X.toSchPseudofunctor))
        (φ.vcomp q.π) p.π) ∧
      Nonempty (@Iso _
        (Pseudofunctor.StrongTrans.homCategory
          (F := sliceExtension (tautologicalCurve Y n β).1)
          (G := q.U.toSchPseudofunctor.comp catULift.{1}))
        (p.eU ≫ liftStrongTrans.{1} φ) q.eU) := by
  have := degreeStableMapProperty_isClosed Y n β
  have hMabs : sliceExtension (degreeStableMapProperty Y n β).fullsubcategory =
      (stableMapDMRealization Y n β).X.toSchPseudofunctor := rfl
  obtain ⟨πp, hπp, hPp0⟩ := p.exists_projection_iso
  obtain ⟨πq, hπq, hPq0⟩ := q.exists_projection_iso
  obtain ⟨hPp⟩ := hPp0
  obtain ⟨hPq⟩ := hPq0
  obtain ⟨eMp, hMp⟩ := p.exists_jM_iso_liftStrongTrans
  obtain ⟨eMq, hMq⟩ := q.exists_jM_iso_liftStrongTrans
  let abs := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
  have wp : abs.whiskerLeft (p.eU ≫ liftStrongTrans.{1} πp) ≅
      abs.whiskerLeft p.eU ≫ abs.whiskerLeft (liftStrongTrans.{1} πp) := Iso.refl _
  have wq : abs.whiskerLeft (q.eU ≫ liftStrongTrans.{1} πq) ≅
      abs.whiskerLeft q.eU ≫ abs.whiskerLeft (liftStrongTrans.{1} πq) := Iso.refl _
  have heUp : ∀ a, (p.eU.app a).toFunctor.IsEquivalence := fun a => p.eU_isEquivalence a.as.unop
  have heUq : ∀ a, (q.eU.app a).toFunctor.IsEquivalence := fun a => q.eU_isEquivalence a.as.unop
  let E := p.eU.equivalenceOfIsEquivalence
  have hEhom : E.hom = p.eU := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom p.eU
  have h1 : ∀ a, ((Pseudofunctor.StrongTrans.id
      (q.U.toSchPseudofunctor.comp catULift.{1})).app a).toFunctor.IsEquivalence :=
    fun a => inferInstanceAs (𝟭 _).IsEquivalence
  obtain ⟨φ, ⟨κ⟩⟩ := exists_lift_of_pointwise_equivalence
    (Pseudofunctor.StrongTrans.id (q.U.toSchPseudofunctor.comp catULift.{1})) (E.inv ≫ q.eU)
  have κ' : liftStrongTrans.{1} φ ≅ E.inv ≫ q.eU := (ρ_ _).symm ≪≫ κ
  have hE : p.eU ≫ liftStrongTrans.{1} φ ≅ q.eU := by
    refine whiskerLeftIso p.eU κ' ≪≫ (α_ _ _ _).symm ≪≫ ?_ ≪≫ λ_ _
    refine whiskerRightIso ?_ q.eU
    exact hEhom ▸ E.unit.symm
  have hφ : ∀ T : Scheme.{0}, (φ.app ⟨op T⟩).toFunctor.IsEquivalence := by
    intro T
    let a : LocallyDiscrete Scheme.{0}ᵒᵖ := .mk (op T)
    have : (E.inv.app a).toFunctor.IsEquivalence := by
      rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
      exact inferInstanceAs ((p.eU.app a).toFunctor.inv).IsEquivalence
    have hG : ((E.inv ≫ q.eU).app a).toFunctor.IsEquivalence := by
      have := heUq a
      exact Functor.isEquivalence_trans (E.inv.app a).toFunctor (q.eU.app a).toFunctor
    refine trrIsEquivalenceOfCatULiftMap (φ.app a) ((E.inv ≫ q.eU).app a) ?_ hG
    exact
      { hom := κ'.hom.as.app a
        inv := κ'.inv.as.app a
        hom_inv_id := congrArg (fun m => m.as.app a) κ'.hom_inv_id
        inv_hom_id := congrArg (fun m => m.as.app a) κ'.inv_hom_id }
  have hφ' : StackInGroupoids.Hom.IsFiberwiseEquiv (X := p.U) (Y := q.U) φ :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 hφ
  let eIU : p.iU ≅ q.iU := isoOfIsSliceInclusion p.isSliceInclusion_iU q.isSliceInclusion_iU
  let eIM : p.iM ≅ q.iM := isoOfIsSliceInclusion p.isSliceInclusion_iM q.isSliceInclusion_iM
  obtain ⟨j⟩ := nonempty_iso_of_iso_liftStrongTrans abs eIM p.jM q.jM eMp hMp eMq hMq
  have hπslice : Nonempty (p.eU ≫ liftStrongTrans.{1} πp ≅ q.eU ≫ liftStrongTrans.{1} πq) := by
    refine ⟨strongTransIsoOfSliceRestriction p.isSliceInclusion_iU ?_⟩
    exact whiskerLeftIso p.iU wp ≪≫ (α_ _ _ _).symm ≪≫ hPp ≪≫
      whiskerLeftIso (tautologicalCurve Y n β).2 j ≪≫ hPq.symm ≪≫ α_ _ _ _ ≪≫
      whiskerRightIso eIU.symm _ ≪≫ whiskerLeftIso p.iU wq.symm
  obtain ⟨K⟩ := hπslice
  have hπφ : liftStrongTrans.{1} φ ≫ liftStrongTrans.{1} πq ≅ liftStrongTrans.{1} πp := by
    refine whiskerRightIso κ' _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso E.inv K.symm ≪≫
      (α_ _ _ _).symm ≪≫ ?_ ≪≫ λ_ _
    refine whiskerRightIso ?_ _
    exact hEhom ▸ E.counit
  obtain ⟨uφ⟩ := nonempty_unliftStrongTrans_liftStrongTrans_iso.{1} φ
  obtain ⟨uπ⟩ := nonempty_unliftStrongTrans_liftStrongTrans_iso.{1} πp
  obtain ⟨uπ'⟩ := nonempty_unliftStrongTrans_liftStrongTrans_iso.{1} πq
  have hπ' : φ ≫ πq ≅ πp := by
    have h := unliftStrongTransIso hπφ
    rw [unliftStrongTrans_vcomp] at h
    exact (whiskerRightIso uφ.symm _ ≪≫ whiskerLeftIso _ uπ'.symm) ≪≫ h ≪≫ uπ
  exact ⟨φ, hφ', trrIsoOfHeqTarget hMabs hπp hπq φ ⟨hπ'⟩, ⟨hE⟩⟩

end HodgeAtoms
