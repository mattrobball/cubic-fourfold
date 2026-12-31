module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.smooth_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_diagonal_eq_locus
import HodgeAtoms.Nodes.«def».stack_layer.generate_singleton_mem_fppf
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- Two lifts into a separated presheaf coincide on a reduced flat scheme once
they agree after a base change meeting the generic point. -/
theorem separated_lifts_eq_of_generic {B K P Y : Scheme.{u}} [IrreducibleSpace B]
    (j : K ⟶ B) (hj : genericPoint B ∈ Set.range j)
    (p : Y ⟶ B) [Flat p] [IsReduced Y]
    {I : SchemePresheaf.{u}} (q : I ⟶ yoneda.obj P) (hsep : IsSeparatedHom q)
    (m n : yoneda.obj Y ⟶ I) (a : Y ⟶ P) (hm : m ≫ q = yoneda.map a)
    (hn : n ≫ q = yoneda.map a)
    (h : yoneda.map (pullback.fst p j) ≫ m = yoneda.map (pullback.fst p j) ≫ n) :
    m = n := by
  obtain ⟨E, e, he, heq⟩ := atlasCompositeDiagonalEqLocus q hsep m n a hm hn
  obtain ⟨l, hl⟩ := (heq _ _).mp h
  have hle : yoneda.preimage l ≫ e = pullback.fst p j := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage, hl]
  have hs : Surjective e := by
    refine ⟨Set.range_eq_univ.mp (eq_univ_of_isClosed_of_generic_fibre p
      (IsClosedImmersion.isClosedEmbedding e).isClosed_range ?_)⟩
    intro y hy
    obtain ⟨k, hk⟩ := hj
    obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := p) (g := j) y k (hy.trans hk.symm)
    exact ⟨yoneda.preimage l w, (congrArg (fun f : pullback p j ⟶ Y => f w) hle).trans hw⟩
  have hi := isIso_of_isClosedImmersion_of_surjective e
  have h' := (heq _ (𝟙 _)).mpr ⟨yoneda.map (inv e), by
    rw [← yoneda.map_comp, IsIso.inv_hom_id, yoneda.map_id]⟩
  simpa only [Category.id_comp] using h'

/-- A lift on a smooth cover of a smooth family over an irreducible normal
base descends if it is already the pullback of a section over the generic fibre. -/
theorem descend_lift_of_generic {B K P D : Scheme.{u}} [IrreducibleSpace B]
    [Stacks.AlgebraicGeometry.IsNormal B] (j : K ⟶ B) (hj : genericPoint B ∈ Set.range j)
    (p : P ⟶ B) [Smooth p] (d : D ⟶ P) [Smooth d] [Surjective d]
    {I : SchemePresheaf.{u}} (hI : Presieve.IsSheaf Scheme.fppfTopology I)
    (q : I ⟶ yoneda.obj P) (hsep : IsSeparatedHom q)
    (s : yoneda.obj (pullback p j) ⟶ I) (m : yoneda.obj D ⟶ I)
    (hm : m ≫ q = yoneda.map d)
    (h : ∀ (Y : Scheme.{u}) (u : Y ⟶ D) (v : Y ⟶ pullback p j),
      u ≫ d = v ≫ pullback.fst p j → yoneda.map u ≫ m = yoneda.map v ≫ s) :
    ∃ n : yoneda.obj P ⟶ I, n ≫ q = 𝟙 _ ∧ yoneda.map d ≫ n = m ∧
      yoneda.map (pullback.fst p j) ≫ n = s := by
  let a := pullback.fst d d
  let b := pullback.snd d d
  have hab : a ≫ d = b ≫ d := pullback.condition
  let t := (a ≫ d) ≫ p
  have ht : Smooth t := by unfold t a; infer_instance
  have hN := Stacks.AlgebraicGeometry.isNormal_of_smooth t
  have agree : yoneda.map a ≫ m = yoneda.map b ≫ m := by
    refine separated_lifts_eq_of_generic j hj t q hsep _ _ (a ≫ d)
      (by rw [Category.assoc, hm, yoneda.map_comp])
      (by rw [Category.assoc, hm, hab, yoneda.map_comp]) ?_
    let l := pullback.fst t j
    let v := pullback.lift (l ≫ a ≫ d) (pullback.snd t j)
      (show (l ≫ a ≫ d) ≫ p = pullback.snd t j ≫ j by
        rw [Category.assoc]
        exact pullback.condition (f := t) (g := j))
    have hv : v ≫ pullback.fst p j = l ≫ a ≫ d := pullback.lift_fst _ _ _
    rw [← Category.assoc, ← Category.assoc, ← yoneda.map_comp, ← yoneda.map_comp]
    exact (h _ (l ≫ a) v (by rw [Category.assoc, hv])).trans
      (h _ (l ≫ b) v (by rw [Category.assoc, hv, hab])).symm
  have hsh := hI.isSheafFor _ (generate_singleton_mem_fppf d)
  obtain ⟨z, hz, _⟩ := Presieve.isSheafFor_singleton.mp hsh (yonedaEquiv m) (by
    intro Y u v huv
    let l := pullback.lift u v huv
    have he := congrArg (fun f => yoneda.map l ≫ f) agree
    have hu : l ≫ a = u := pullback.lift_fst _ _ _
    have hv : l ≫ b = v := pullback.lift_snd _ _ _
    rw [← Category.assoc, ← Category.assoc, ← yoneda.map_comp, ← yoneda.map_comp, hu, hv] at he
    rw [yonedaEquiv_naturality, yonedaEquiv_naturality, he])
  let n : yoneda.obj P ⟶ I := yonedaEquiv.symm z
  have hn : yoneda.map d ≫ n = m := by
    apply yonedaEquiv.injective
    rw [← yonedaEquiv_naturality, show yonedaEquiv n = z from yonedaEquiv.apply_symm_apply z, hz]
  refine ⟨n, ?_, hn, ?_⟩
  · have hd := Flat.epi_of_flat_of_surjective d
    have he : yoneda.preimage (n ≫ q) = 𝟙 P := by
      apply (cancel_epi d).mp
      apply yoneda.map_injective
      rw [Category.comp_id, yoneda.map_comp, yoneda.map_preimage, ← Category.assoc, hn, hm]
    exact (yoneda.map_preimage (n ≫ q)).symm.trans
      ((congrArg yoneda.map he).trans (yoneda.map_id _))
  · let r := pullback.fst p j
    let w := pullback.snd d r
    have hw : Smooth w := by unfold w; infer_instance
    have hw' : Surjective w := by unfold w; infer_instance
    have inj := Presieve.isSeparatedFor_singleton.mp
      (hI.isSheafFor _ (generate_singleton_mem_fppf w)).isSeparatedFor
    apply yonedaEquiv.injective
    apply inj
    have eq := h _ (pullback.fst d r) w pullback.condition
    have e : w ≫ r = pullback.fst d r ≫ d := pullback.condition.symm
    rw [yonedaEquiv_naturality, yonedaEquiv_naturality]
    change yonedaEquiv (yoneda.map w ≫ yoneda.map r ≫ n) = _
    rw [← Category.assoc, ← yoneda.map_comp, e, yoneda.map_comp, Category.assoc, hn, eq]

end HodgeAtoms.Stack
