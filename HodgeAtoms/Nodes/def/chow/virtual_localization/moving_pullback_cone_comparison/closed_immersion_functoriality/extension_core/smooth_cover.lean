module
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.change_ambient
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.smooth_over_c_independence.smooth_of_comp_smooth_surjective
import TauCeti.CategoryTheory.MorphismProperty.Representable.Basic
import Mathlib.CategoryTheory.MorphismProperty.Representable

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
universe u

/-- Smoothness of a space over a scheme descends along a smooth surjection. -/
theorem coneSpecialization_smoothCover {Q R : SchemePresheaf.{u}} {T : Scheme.{u}}
    (hQ : IsAlgebraicSpace Q) (hR : IsAlgebraicSpace R) (φ : Q ⟶ R) (b : R ⟶ yoneda.obj T)
    (hφ : ∀ (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ R),
      ∃ (W : SchemePresheaf.{u}) (k : W ⟶ Q) (q : W ⟶ yoneda.obj Z), IsPullback k q φ z ∧
        (HoldsViaSome @Smooth q ∧ HoldsViaSome @Surjective q))
    (h : HoldsViaSome @Smooth (φ ≫ b)) :
    HoldsViaSome @Smooth b := by
  obtain ⟨E, z, hz⟩ := hR.exists_etaleAtlas
  obtain ⟨W, k, q, hpb, hqs, hqj⟩ := hφ E z
  have hW : IsAlgebraicSpace W := IsAlgebraicSpace.of_iso hpb.isoPullback.symm
    (isAlgebraicSpace_pullback φ z hQ (IsAlgebraicSpace.yoneda_obj E) hR)
  obtain ⟨πW, hπW⟩ := (holdsViaSome_iff_exists q).mp hqs
  have hπWj : Surjective (yoneda.preimage (πW.a ≫ q)) :=
    (holdsViaEvery_iff_forall q).mp
      ((holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) hW q).mp hqj) πW
  obtain ⟨πQ, hπQ⟩ := (holdsViaSome_iff_exists _).mp h
  have hst := MorphismProperty.relative_isStableUnderBaseChange (P := @Etale) (F := yoneda)
  have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
  have hg : MorphismProperty.presheaf @Etale (πW.a ≫ k) :=
    MorphismProperty.comp_mem _ _ _ πW.isEtaleAtlas.etale (hst.of_isPullback hpb.flip hz.etale)
  have hrep := πQ.isEtaleAtlas.relativelyRepresentable
  have hfst : Etale (hrep.fst' (πW.a ≫ k)) :=
    MorphismProperty.of_relative_map (hst.of_isPullback (hrep.isPullback' (πW.a ≫ k)).flip hg)
  have hsnd : Etale (hrep.snd (πW.a ≫ k)) := πQ.isEtaleAtlas.etale_snd _
  have hsndj : Surjective (hrep.snd (πW.a ≫ k)) := πQ.isEtaleAtlas.surjective_snd _
  have hπW' : Smooth (yoneda.preimage (πW.a ≫ q)) := hπW
  have hπQ' : Smooth (yoneda.preimage (πQ.a ≫ φ ≫ b)) := hπQ
  have heq : (hrep.snd (πW.a ≫ k) ≫ yoneda.preimage (πW.a ≫ q)) ≫ yoneda.preimage (z ≫ b) =
      hrep.fst' (πW.a ≫ k) ≫ yoneda.preimage (πQ.a ≫ φ ≫ b) := by
    apply yoneda.map_injective
    have h1 : yoneda.map (hrep.fst' (πW.a ≫ k)) ≫ πQ.a =
        yoneda.map (hrep.snd (πW.a ≫ k)) ≫ πW.a ≫ k := (hrep.isPullback' (πW.a ≫ k)).w
    simp only [yoneda.map_comp, yoneda.map_preimage, Category.assoc] at h1 ⊢
    refine Eq.trans ?_ ((congrArg (· ≫ φ ≫ b) h1.symm).trans (Category.assoc _ _ _))
    simp only [Category.assoc]
    exact congrArg (fun m => yoneda.map (hrep.snd (πW.a ≫ k)) ≫ πW.a ≫ m)
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) hpb.w.symm)).trans
        (Category.assoc _ _ _))
  have hcomp : Smooth
      ((hrep.snd (πW.a ≫ k) ≫ yoneda.preimage (πW.a ≫ q)) ≫ yoneda.preimage (z ≫ b)) := by
    rw [heq]
    infer_instance
  exact (holdsViaSome_iff_exists b).mpr ⟨⟨E, z, hz⟩,
    SmoothArtin.smooth_of_comp_smooth_surjective
      (hrep.snd (πW.a ≫ k) ≫ yoneda.preimage (πW.a ≫ q)) (yoneda.preimage (z ≫ b))
      inferInstance inferInstance hcomp⟩

end HodgeAtoms.Stack
