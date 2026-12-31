module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.projective_resolution_of_integral_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

/-- A morphism that restricts to an isomorphism between dense opens sends generic point to generic
point, with trivial residue field extension. -/
private theorem genericPoint_and_residueDegree_of_partialIso {X Y : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] (r : X ⟶ Y)
    (p : Scheme.PartialIso X Y) (hp : p.iso.hom ≫ p.target.ι = p.source.ι ≫ r) :
    r (genericPoint X) = genericPoint Y ∧ r.residueDegree (genericPoint X) = 1 := by
  have : Nonempty (p.source : Scheme) := p.dense_source.nonempty.to_subtype
  have : IsDominant p.target.ι := ⟨by
    rw [denseRange_iff_closure_range, Scheme.Opens.range_ι]
    exact p.dense_target.closure_eq⟩
  have : IsDominant (p.source.ι ≫ r) := hp ▸ inferInstance
  have : IsDominant r := IsDominant.of_comp p.source.ι r
  refine ⟨isDominant_iff_genericPoint_eq.mp inferInstance, ?_⟩
  obtain ⟨x, hx⟩ : genericPoint X ∈ Set.range p.source.ι := by
    rw [Scheme.Opens.range_ι]
    exact Scheme.genericPoint_mem p.source
  have h1 : (p.source.ι ≫ r).residueDegree x = 1 := by
    rw [← hp]
    exact Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks _ _
  rw [Scheme.Hom.residueDegree_comp, hx,
    Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks p.source.ι x] at h1
  simpa using h1

/-- The reduced closure of a point of dimension `k`. -/
private theorem exists_closure_of_point (X : Over (Spec (CommRingCat.of ℂ)))
    [IsLocallyNoetherian X.left] [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (k : ℕ) (x : X.left) (hx : x ∈ pointsOfDimension X.left (k : ℤ)) :
    ∃ (V : Scheme.{0}) (i : V ⟶ X.left) (_ : AlgebraicGeometry.IsIntegral V)
      (_ : IsClosedImmersion i),
      i (genericPoint V) = x ∧ Set.range i = closure ({x} : Set X.left) ∧
        topologicalKrullDim V = (k : WithBot ℕ∞) := by
  let f : Spec (X.left.residueField x) ⟶ X.left := X.left.fromSpecResidueField x
  have : AlgebraicGeometry.IsIntegral (Spec (X.left.residueField x)) := inferInstance
  have : AlgebraicGeometry.IsIntegral f.image := Scheme.Hom.isIntegral_image f
  have hgen : f.imageι (genericPoint f.image) = x := by
    rw [← f.toImage.genericPoint_eq_of_isDominant]
    change (f.toImage ≫ f.imageι) (genericPoint (Spec (X.left.residueField x))) = x
    rw [f.toImage_imageι]
    have hmem : f (genericPoint (Spec (X.left.residueField x))) ∈ Set.range f := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecResidueField] at hmem
    exact Set.mem_singleton_iff.mp hmem
  refine ⟨f.image, f.imageι, inferInstance, inferInstance, hgen, by
    rw [Scheme.Hom.range_imageι, Scheme.range_fromSpecResidueField], ?_⟩
  let : f.image.Over (Spec (CommRingCat.of ℂ)) := ⟨f.imageι ≫ X.left ↘ Spec (CommRingCat.of ℂ)⟩
  have : LocallyOfFiniteType (f.image ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (f.imageι ≫ X.left ↘ Spec (CommRingCat.of ℂ)))
  have : IsLocallyNoetherian f.image :=
    LocallyOfFiniteType.isLocallyNoetherian (f.image ↘ Spec (CommRingCat.of ℂ))
  obtain ⟨n, hnx, hnk⟩ := mem_pointsOfDimension.mp hx
  have hn : n = k := Int.ofNat.inj hnk
  subst hn
  have h0 : Order.coheight (genericPoint f.image) = 0 :=
    Order.coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
  have hht : Order.height (genericPoint f.image) = n := by
    rw [← Scheme.Hom.height_apply_eq_height f.imageι (genericPoint f.image), hgen, hnx]
  have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ
    (genericPoint f.image)
  rw [h0, hht] at hsum
  simpa using hsum.symm

/-- Every point `x` of dimension `k` of a projective complex variety is the generic point of an
integral closed subvariety `V`, and `V` has a smooth connected projective birational model `Z`
of dimension `k`, whose generic point goes to `x` with trivial residue extension. -/
theorem exists_resolution_over_point (X : Over (Spec (CommRingCat.of ℂ)))
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (k : ℕ) (x : X.left) (hx : x ∈ pointsOfDimension X.left (k : ℤ)) :
    ∃ (V Z : Over (Spec (CommRingCat.of ℂ))) (i : V ⟶ X) (r : Z ⟶ V)
      (_ : AlgebraicGeometry.IsIntegral V.left) (_ : AlgebraicGeometry.IsIntegral Z.left),
      IsClosedImmersion i.left ∧ Set.range i.left = closure ({x} : Set X.left) ∧
      topologicalKrullDim V.left = (k : WithBot ℕ∞) ∧ IsProjective r.left ∧
      Scheme.BirationalOver r.left (𝟙 V.left) ∧
      IsProjective Z.hom ∧ SmoothOfRelativeDimension k Z.hom ∧ ConnectedSpace Z.left ∧
      topologicalKrullDim Z.left = (k : WithBot ℕ∞) ∧
      (r ≫ i).left (genericPoint Z.left) = x ∧
      (r ≫ i).left.residueDegree (genericPoint Z.left) = 1 := by
  obtain ⟨V, i, hVi, hicl, hgen, hrange, hdim⟩ := exists_closure_of_point X k x hx
  have hV : IsProjective (i ≫ X.hom) := closedSubscheme_isProjective ℂ X.hom i
  obtain ⟨Z, r, ⟨hZi, hZp⟩, hZs, hZc, hZd, hr, ⟨p, hp⟩, _⟩ :=
    projective_resolution_of_integral_variety V (i ≫ X.hom) ⟨hVi, hV⟩ k hdim
  obtain ⟨h1, h2⟩ := genericPoint_and_residueDegree_of_partialIso r p hp
  have hbir : Scheme.BirationalOver r (𝟙 V) := by
    refine ⟨p, ?_⟩
    change p.iso.hom ≫ p.target.ι ≫ 𝟙 V = p.source.ι ≫ r
    rw [Category.comp_id, hp]
  refine ⟨Over.mk (i ≫ X.hom), Over.mk (r ≫ i ≫ X.hom), Over.homMk i rfl, Over.homMk r rfl,
    hVi, hZi, hicl, hrange, hdim, hr, hbir, hZp, hZs, hZc, hZd, ?_, ?_⟩
  · change (r ≫ i) (genericPoint Z) = x
    rw [Scheme.Hom.comp_apply, h1, hgen]
  · change (r ≫ i).residueDegree (genericPoint Z) = 1
    rw [Scheme.Hom.residueDegree_comp, h2, Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks]

end HodgeAtoms
