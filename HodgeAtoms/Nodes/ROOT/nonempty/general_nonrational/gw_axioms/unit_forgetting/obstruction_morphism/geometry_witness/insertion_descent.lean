module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.space_rep_transport_second
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.CategoryTheory.MorphismProperty.Representable.Basic
import Mathlib.CategoryTheory.MorphismProperty.Representable

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_test_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_smooth_collision
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A point lifting to a chart of an algebraic space lifts to a scheme smooth
of the same dimension over the presentation and the base. -/
@[blueprint "HodgeAtoms.Stack.insertion_smooth_lift"]
theorem insertion_smooth_lift {Q R W : SchemePresheaf.{u}} {T E V : Scheme.{u}}
    (φ : Q ⟶ R) (b : R ⟶ yoneda.obj T)
    (z : yoneda.obj E ⟶ R) (hz : EtaleAtlas z)
    (k : W ⟶ Q) (q : W ⟶ yoneda.obj E) (hpb : IsPullback k q φ z)
    (m : ℕ) (hqs : HoldsViaSome (@SmoothOfRelativeDimension m) q)
    (h : HoldsViaSome (@SmoothOfRelativeDimension m) (φ ≫ b))
    (x : V ⟶ E) (v : V) (w : yoneda.obj V ⟶ W) (hw : w ≫ q = yoneda.map x) :
    ∃ (X : Scheme.{u}) (g : X ⟶ E), x v ∈ Set.range g ∧ SmoothOfRelativeDimension m g ∧
      SmoothOfRelativeDimension m (g ≫ yoneda.preimage (z ≫ b)) := by
  obtain ⟨πW, hπW⟩ := (holdsViaSome_iff_exists q).mp hqs
  let a := πW.isEtaleAtlas.relativelyRepresentable
  have : Surjective (a.snd w) := πW.isEtaleAtlas.surjective_snd _
  obtain ⟨v',hv⟩ := (a.snd w).surjective v
  have hw' : a.fst' w ≫ yoneda.preimage (πW.a ≫ q) = a.snd w ≫ x := by
    apply yoneda.map_injective
    have h1 := (a.isPullback' w).w
    rw [yoneda.map_comp, yoneda.map_comp, yoneda.map_preimage (πW.a ≫ q),
      ← Category.assoc, h1, Category.assoc, hw]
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
  have hπW' : SmoothOfRelativeDimension m (yoneda.preimage (πW.a ≫ q)) := hπW
  have hπQ' : SmoothOfRelativeDimension m (yoneda.preimage (πQ.a ≫ φ ≫ b)) := hπQ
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
  obtain ⟨u,hu⟩ := (hrep.snd (πW.a ≫ k)).surjective (a.fst' w v')
  refine ⟨_, hrep.snd (πW.a ≫ k) ≫ yoneda.preimage (πW.a ≫ q), ⟨u, ?_⟩, ?_, ?_⟩
  · rw [Scheme.Hom.comp_apply, hu, ← Scheme.Hom.comp_apply, hw', Scheme.Hom.comp_apply, hv]
  · have := (Etale.iff_smoothOfRelativeDimension_zero _).mp hsnd
    have hdim : SmoothOfRelativeDimension (0 + m)
      (hrep.snd (πW.a ≫ k) ≫ yoneda.preimage (πW.a ≫ q)) := by infer_instance
    rw [Nat.zero_add] at hdim
    exact hdim
  · rw [heq]
    have := (Etale.iff_smoothOfRelativeDimension_zero _).mp hfst
    have hdim : SmoothOfRelativeDimension (0 + m)
      (hrep.fst' (πW.a ≫ k) ≫ yoneda.preimage (πQ.a ≫ φ ≫ b)) := by infer_instance
    rw [Nat.zero_add] at hdim
    exact hdim

/-- A representable map is étale if every geometric source object lifts to a chart
whose projections to source and target are smooth of the same relative dimension. -/
@[blueprint "HodgeAtoms.Stack.insertion_etale_of_charts"]
theorem insertion_etale_of_charts {B C : SchPseudofunctor.{u}} (g : B.StrongTrans C)
    (hg : IsRepresentableWith (fun _ _ _ => True) g)
    (hc : ∀ (K : Type u) [Field K] [IsAlgClosed K] (x : B.obj ⟨op (Spec (.of K))⟩),
      ∃ (U : Scheme.{u}) (f : (schemeStack U).toSchPseudofunctor.StrongTrans B) (m : ℕ),
        IsRepresentableWith (HoldsViaSome (@SmoothOfRelativeDimension m)) f ∧
        IsRepresentableWith (HoldsViaSome (@SmoothOfRelativeDimension m)) (f.vcomp g) ∧
        ∃ a, Nonempty ((f.app ⟨op (Spec (.of K))⟩).toFunctor.obj a ≅ x)) :
    IsRepresentableWith (HoldsViaSome @Etale) g := by
  refine ⟨hg.1, hg.2.1, fun T t => ?_⟩
  obtain ⟨R, -⟩ := hg.2.2 T t
  obtain ⟨E,z,hz⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  refine ⟨R, (holdsViaSome_iff_exists R.toBase).mpr ⟨⟨E,z,hz⟩, ?_⟩⟩
  apply insertion_smooth
  intro y
  obtain ⟨K,hK,hK',x,hx⟩ := exists_spec_isAlgClosed E y
  let r := yonedaEquiv (yoneda.map x ≫ z)
  obtain ⟨U,f,m,hf,hfg,a,⟨i⟩⟩ := hc K (R.objOf r).fst
  obtain ⟨Q,hQ⟩ := hfg.2.2 T t
  obtain ⟨φ,hφ,hbase,hlift⟩ := insertion_test_chart f g t hf R Q
  obtain ⟨W,k,q,hpb,-,hq⟩ := hbase E z
  obtain ⟨s,hs⟩ := hlift _ r a i
  have hw : yonedaEquiv.symm s ≫ φ = yoneda.map x ≫ z := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hs
  rw [hφ] at hQ
  obtain ⟨X,l,hl,h1,h2⟩ := insertion_smooth_lift φ R.toBase z hz k q hpb m hq hQ
    x (IsLocalRing.closedPoint K) (hpb.lift _ _ hw) (hpb.lift_snd _ _ hw)
  exact ⟨X,l,m,hx ▸ hl,h1,h2⟩

end HodgeAtoms.Stack
