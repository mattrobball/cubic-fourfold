module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import Mathlib.AlgebraicGeometry.Normalization
public import StacksFrontier.Topology.Dimension.Equidimensional
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.component_normalization_iso»
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.intersection»
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.closed_glue»
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.conjugate_aut»
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.finite_projective_line_aut»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.tree_line_bundle_cohomology_structure_h1
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_smooth
import StacksFrontier.AlgebraicGeometry.GenericFlatness.ImageStratification
public import StacksFrontier.AlgebraicGeometry.Curves.ContractingRationalTails.RationalTail

/-!
# Gluing a normalization automorphism across the nodes (converse step)

For the converse direction of
`def.stack_layer.users.stable_maps.stability_iff_finite_automorphisms` (assessment #671):
an automorphism of the normalization of a contracted component, over `K` and fixing the
special points pointwise, is carried to the component subscheme along the isomorphism
`exists_normalizationIso_irreducibleComponent`, glued with the identity on the complementary
curve by `existsUnique_closedGlueAut`, and shown to preserve the structure map, the map to
the target and the markings. This produces a total-space automorphism of the source curve
compatible with the normalization automorphism.
-/

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

noncomputable section

universe u

/-- **The transported component automorphism fixes every point over a special point.** Let
`e` identify a normalization `N` with a closed subscheme `Z` of `X` over `X`, `σ` an
automorphism of `N` fixing the special set `T` (points over a non-smooth point of `X` or
over a marking) pointwise, and `α = e⁻¹ ≫ σ ≫ e` the transported automorphism of `Z`. Then
`α` fixes every point `y` of `Z` whose preimage `e⁻¹(y)` lies in `T`. -/
theorem isoConjugate_apply_eq_of_normalization_mem
    {K : Type u} [Field K] {X Z N : Scheme.{u}} {n : ℕ} {p : X ⟶ Spec (.of K)}
    [LocallyOfFinitePresentation p]
    {m : Fin n → (Spec (.of K) ⟶ X)} {ν : N ⟶ X}
    (e : N ≅ Z) (σ : N ≅ N)
    (hσ : ∀ x ∈ {x : N | ν x ∉ p.smoothLocus ∨ ∃ i : Fin n, ν x ∈ Set.range (m i)},
      σ.hom x = x)
    {y : Z}
    (hy : e.inv y ∈ {x : N | ν x ∉ p.smoothLocus ∨ ∃ i : Fin n, ν x ∈ Set.range (m i)}) :
    (e.symm ≪≫ σ ≪≫ e).hom y = y := by
  apply conjugateAut_apply_eq_of_mem_image e σ hσ
  refine ⟨e.inv y, hy, ?_⟩
  simp

/-- **An over-`K` automorphism of a proper reduced connected component fixes a contracted
map.** Let `I` cut out a reduced connected nonempty closed subscheme of `X`, universally
closed over `Spec K` with `K` algebraically closed, and let `g : X ⟶ W` have subsingleton
image on the subscheme. An automorphism `α` of the subscheme over `Spec K` then fixes the
restricted map: the map lifts to an affine open of `W` containing its constant value, and
morphisms into an affine scheme are determined by global sections, on which `α` acts
trivially since the structure map to `Spec K` induces a bijection on global sections
(`Scheme.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace`). -/
theorem hom_comp_subschemeι_comp_eq_of_subsingleton_image
    {K : Type u} [Field K] [IsAlgClosed K] {X W : Scheme.{u}} (p : X ⟶ Spec (.of K))
    (I : X.IdealSheafData) [AlgebraicGeometry.IsReduced I.subscheme] [ConnectedSpace I.subscheme]
    [Nonempty I.subscheme] [UniversallyClosed (I.subschemeι ≫ p)]
    (g : X ⟶ W) (hg : ((I.subschemeι ≫ g) '' Set.univ).Subsingleton)
    (α : Aut I.subscheme)
    (hα : α.asIso.hom ≫ I.subschemeι ≫ p = I.subschemeι ≫ p) :
    α.asIso.hom ≫ I.subschemeι ≫ g = I.subschemeι ≫ g := by
  classical
  -- The automorphism acts trivially on global sections of the subscheme.
  have hαtop : α.asIso.hom.appTop = 𝟙 _ := by
    letI : I.subscheme.Over (Spec (.of K)) := ⟨I.subschemeι ≫ p⟩
    haveI : UniversallyClosed (I.subscheme ↘ Spec (.of K)) :=
      inferInstanceAs (UniversallyClosed (I.subschemeι ≫ p))
    have hbij : Function.Bijective (I.subschemeι ≫ p).appTop :=
      Scheme.appTop_bijective_of_isAlgClosed_of_isReduced_of_connectedSpace I.subscheme K
    have hcomp : (I.subschemeι ≫ p).appTop ≫ α.asIso.hom.appTop =
        (I.subschemeι ≫ p).appTop := by
      have h := congrArg Scheme.Hom.appTop hα
      simpa only [← Category.assoc, Scheme.Hom.comp_appTop] using h
    haveI : IsIso (I.subschemeι ≫ p).appTop :=
      (ConcreteCategory.isIso_iff_bijective _).mpr hbij
    exact (cancel_epi (I.subschemeι ≫ p).appTop).mp (by rw [Category.comp_id]; exact hcomp)
  -- Lift the constant-value map to an affine open of the target.
  obtain ⟨z0⟩ := (inferInstance : Nonempty I.subscheme)
  set w0 := (I.subschemeι ≫ g) z0 with hw0def
  have hconst : ∀ z : I.subscheme, (I.subschemeι ≫ g) z = w0 := fun z =>
    hg (Set.mem_image_of_mem _ (Set.mem_univ z)) (Set.mem_image_of_mem _ (Set.mem_univ z0))
  let f0 := W.affineCover.f (W.affineCover.idx w0)
  have hw0range : w0 ∈ Set.range f0 := W.affineCover.covers w0
  have hsub : Set.range (I.subschemeι ≫ g) ⊆ Set.range f0 := by
    rintro w ⟨z, rfl⟩
    rw [hconst z]
    exact hw0range
  haveI : IsOpenImmersion f0 := inferInstance
  let gU : I.subscheme ⟶ W.affineCover.X (W.affineCover.idx w0) :=
    IsOpenImmersion.lift f0 (I.subschemeι ≫ g) hsub
  have hgU : gU ≫ f0 = I.subschemeι ≫ g :=
    IsOpenImmersion.lift_fac f0 (I.subschemeι ≫ g) hsub
  have hgu : α.asIso.hom ≫ gU = gU := by
    apply ext_of_isAffine
    rw [Scheme.Hom.comp_appTop, hαtop, Category.comp_id]
  calc α.asIso.hom ≫ I.subschemeι ≫ g = α.asIso.hom ≫ (gU ≫ f0) := by rw [hgU]
    _ = (α.asIso.hom ≫ gU) ≫ f0 := (Category.assoc _ _ _).symm
    _ = gU ≫ f0 := by rw [hgu]
    _ = I.subschemeι ≫ g := hgU

/-- **A glued automorphism preserves the markings.** Let `β` be an automorphism of `X`
restricting to `α` on a closed subscheme `I` and to the identity on its complementary
curve, over `Spec K`, where `α` fixes every point of `I.subscheme` lying over a special
point (through the identification `e` with a normalization `N`). Then `β` fixes each
marking: a marking point either lies on `I`, where its preimage in `N` is special (it lies
over a marking), or off `I`, hence on the complementary curve; in both cases `β` fixes the
point, and sections over `Spec K` are determined by their point
(`eq_of_apply_closedPoint_eq_of_comp_eq_id`). -/
theorem marking_comp_eq_of_glue
    {K : Type u} [Field K] {X N : Scheme.{u}} {n : ℕ} {p : X ⟶ Spec (.of K)}
    [LocallyOfFinitePresentation p]
    {m : Fin n → (Spec (.of K) ⟶ X)} (hm : ∀ i, m i ≫ p = 𝟙 _)
    (I : X.IdealSheafData) {ν : N ⟶ X} (e : N ≅ I.subscheme)
    (he : e.hom ≫ I.subschemeι = ν)
    (α : Aut I.subscheme)
    (hαfix : ∀ y : I.subscheme,
      e.inv y ∈ {x : N | ν x ∉ p.smoothLocus ∨ ∃ i : Fin n, ν x ∈ Set.range (m i)} →
      α.asIso.hom y = y)
    (β : Aut X)
    (hβI : I.subschemeι ≫ β.asIso.hom = α.asIso.hom ≫ I.subschemeι)
    (hβJ : (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι ≫ β.asIso.hom =
      (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι)
    (hβK : β.asIso.hom ≫ p = p) :
    ∀ i, m i ≫ β.asIso.hom = m i := by
  intro i
  have hfixpt : β.asIso.hom (m i (IsLocalRing.closedPoint K)) =
      m i (IsLocalRing.closedPoint K) := by
    by_cases hmem : m i (IsLocalRing.closedPoint K) ∈ (I.support : Set X)
    · have hrange : m i (IsLocalRing.closedPoint K) ∈ Set.range I.subschemeι := by
        rw [I.range_subschemeι]
        exact hmem
      obtain ⟨y, hy⟩ := hrange
      have hee : e.hom (e.inv y) = y := by simp
      have hν : ν (e.inv y) = m i (IsLocalRing.closedPoint K) := by
        have h := congrArg (fun φ : N ⟶ X => φ (e.inv y)) he
        simp only [Scheme.Hom.comp_apply] at h
        calc ν (e.inv y) = I.subschemeι (e.hom (e.inv y)) := h.symm
          _ = I.subschemeι y := by rw [hee]
          _ = m i (IsLocalRing.closedPoint K) := hy
      have hαy : α.asIso.hom y = y :=
        hαfix y (Or.inr ⟨i, IsLocalRing.closedPoint K, hν.symm⟩)
      have hβ := congrArg (fun φ : I.subscheme ⟶ X => φ y) hβI
      simp only [Scheme.Hom.comp_apply] at hβ
      rw [hαy] at hβ
      rw [← hy]
      exact hβ
    · have hrange : ((I.support.compl : X.Opens) : Set X) ⊆
          ((Stacks.AlgebraicGeometry.complementaryCurveIdeal I).support : Set X) := by
        rw [← Scheme.Opens.range_ι]
        exact Scheme.Hom.range_subset_ker_support _
      have hptJ : m i (IsLocalRing.closedPoint K) ∈
          ((Stacks.AlgebraicGeometry.complementaryCurveIdeal I).support : Set X) :=
        hrange (by simpa using hmem)
      have hrange2 : m i (IsLocalRing.closedPoint K) ∈
          Set.range (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subschemeι := by
        rw [(Stacks.AlgebraicGeometry.complementaryCurveIdeal I).range_subschemeι]
        exact hptJ
      obtain ⟨z, hz⟩ := hrange2
      have hβ := congrArg (fun φ : (Stacks.AlgebraicGeometry.complementaryCurveIdeal I).subscheme ⟶ X => φ z) hβJ
      simp only [Scheme.Hom.comp_apply] at hβ
      rw [← hz]
      exact hβ
  refine eq_of_apply_closedPoint_eq_of_comp_eq_id (p := p)
    (f := m i ≫ β.asIso.hom) (g := m i) ?_ ?_ ?_
  · rw [Category.assoc, hβK]
    exact hm i
  · exact hm i
  · simp only [Scheme.Hom.comp_apply]
    exact hfixpt

end

end HodgeAtoms.Stack
