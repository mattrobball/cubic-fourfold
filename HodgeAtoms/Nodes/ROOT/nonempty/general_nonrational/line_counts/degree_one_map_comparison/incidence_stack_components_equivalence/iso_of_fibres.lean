module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FibrewiseMorphism
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Facts
public import StacksFrontier.AlgebraicGeometry.Etale.GeometricallyIrreducibleFibres
public import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.CurveFamilyDivisorLiftLocal
public import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
public import TauCeti.AlgebraicGeometry.Fibers.Composition

public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

/-- The fibre map occurring in the flatness criterion agrees with the fibre map of a composite
morphism of schemes. -/
lemma fiberHom_eq_fiberCompMap {X Y S : Scheme.{0}} (g : X ⟶ Y) (q : Y ⟶ S) (s : S) :
    Stacks.Flatness.fiberHom g q s = Scheme.Hom.fiberCompMap g q s := by
  refine pullback.hom_ext ?_ ?_
  · change Stacks.Flatness.fiberHom g q s ≫ q.fiberι s =
      Scheme.Hom.fiberCompMap g q s ≫ q.fiberι s
    rw [Stacks.Flatness.fiberHom_fiberι, Scheme.Hom.fiberCompMap_fiberι]
  · change Stacks.Flatness.fiberHom g q s ≫ q.fiberToSpecResidueField s =
      Scheme.Hom.fiberCompMap g q s ≫ q.fiberToSpecResidueField s
    rw [Stacks.Flatness.fiberHom_fiberToSpecResidueField,
      Scheme.Hom.fiberCompMap_fiberToSpecResidueField]

/-- If every fibre map of a composite `X ⟶ Y ⟶ S` is an isomorphism, then the fibre of
`X ⟶ Y` over every point is the spectrum of the residue field of that point. -/
lemma isIso_fiberToSpecResidueField_of_isIso_fiberHom {X Y S : Scheme.{0}}
    (g : X ⟶ Y) (q : Y ⟶ S)
    (h : ∀ s : S, IsIso (Stacks.Flatness.fiberHom g q s)) :
    ∀ y : Y, IsIso (g.fiberToSpecResidueField y) := by
  intro y
  let a := Scheme.Hom.fiberCompMap g q (q y)
  let v := q.asFiberHom y
  have ha : IsIso a := by
    change IsIso (Scheme.Hom.fiberCompMap g q (q y))
    rw [← fiberHom_eq_fiberCompMap g q (q y)]
    exact h (q y)
  have hsq1 : IsPullback (pullback.fst a v) (pullback.snd a v) a v :=
    IsPullback.of_hasPullback a v
  have hsq2 : IsPullback ((g ≫ q).fiberι (q y)) a g (q.fiberι (q y)) :=
    (Scheme.Hom.isPullback_fiberCompMap g q (q y)).flip
  have houter : IsPullback
      (pullback.fst a v ≫ (g ≫ q).fiberι (q y))
      (pullback.snd a v) g (Y.fromSpecResidueField y) := by
    have h := hsq1.paste_horiz hsq2
    simpa only [v, Scheme.Hom.asFiberHom_fiberι q y] using h
  have hisoSnd : IsIso (pullback.snd a v) := by
    have : IsIso a := ha
    exact hsq1.isIso_snd_of_isIso
  have hcompIso : IsIso (houter.isoPullback.hom ≫
      pullback.snd g (Y.fromSpecResidueField y)) := by
    rw [houter.isoPullback_hom_snd]
    exact hisoSnd
  have : IsIso (houter.isoPullback.hom ≫
      pullback.snd g (Y.fromSpecResidueField y)) := hcompIso
  exact IsIso.of_isIso_comp_left houter.isoPullback.hom
    (pullback.snd g (Y.fromSpecResidueField y))

/-- If every fibre of a morphism is the spectrum of the residue field of its image point, then
the morphism is bijective and induces isomorphisms on all residue fields. -/
lemma bijective_and_isIso_residueFieldMap_of_isIso_fiberToSpecResidueField
    {X Y : Scheme.{0}} (g : X ⟶ Y)
    (hfib : ∀ y : Y, IsIso (g.fiberToSpecResidueField y)) :
    Function.Bijective g ∧ ∀ x : X, IsIso (g.residueFieldMap x) := by
  have hsub : ∀ y : Y, Subsingleton (g.fiber y) := fun y => by
    have : IsIso (g.fiberToSpecResidueField y) := hfib y
    exact ⟨fun a b => (g.fiberToSpecResidueField y).injective (Subsingleton.elim _ _)⟩
  have hinj : Function.Injective g := by
    intro x₁ x₂ hx
    obtain ⟨w₁, hw₁⟩ : x₁ ∈ Set.range (g.fiberι (g x₁)) := by
      rw [g.range_fiberι]
      rfl
    obtain ⟨w₂, hw₂⟩ : x₂ ∈ Set.range (g.fiberι (g x₁)) := by
      rw [g.range_fiberι]
      exact hx.symm
    have : Subsingleton (g.fiber (g x₁)) := hsub (g x₁)
    rw [← hw₁, ← hw₂, Subsingleton.elim w₁ w₂]
  have hsurj : Function.Surjective g := by
    intro y
    have : IsIso (g.fiberToSpecResidueField y) := hfib y
    let p : Spec (Y.residueField y) := IsLocalRing.closedPoint (Y.residueField y)
    let w : g.fiber y := (asIso (g.fiberToSpecResidueField y)).inv p
    refine ⟨g.fiberι y w, ?_⟩
    have hmem : g.fiberι y w ∈ g ⁻¹' {y} := by
      rw [← g.range_fiberι y]
      exact ⟨w, rfl⟩
    simpa using hmem
  refine ⟨⟨hinj, hsurj⟩, ?_⟩
  intro x
  have : IsIso (g.fiberToSpecResidueField (g x)) := hfib (g x)
  exact Stacks.AlgebraicGeometry.isIso_residueFieldMap_of_isIso_fiberToSpecResidueField g x

/-- If `X ⟶ Y ⟶ S` is flat and locally of finite presentation over `S`, `Y ⟶ S` is locally
of finite type, and every fibre map of `X ⟶ Y ⟶ S` is an isomorphism, then `X ⟶ Y` is an
isomorphism. -/
theorem isIso_of_isIso_fiberHom {X Y S : Scheme.{0}} (g : X ⟶ Y) (q : Y ⟶ S)
    [LocallyOfFinitePresentation (g ≫ q)] [Flat (g ≫ q)] [LocallyOfFiniteType q]
    (h : ∀ s : S, IsIso (Stacks.Flatness.fiberHom g q s)) : IsIso g := by
  have hflat : Flat g :=
    Stacks.Flatness.flat_of_flat_fiberHom g q fun s => by
      have := h s
      infer_instance
  have hlfp : LocallyOfFinitePresentation g :=
    locallyOfFinitePresentation_of_comp g q
  have hfib : ∀ y : Y, IsIso (g.fiberToSpecResidueField y) :=
    isIso_fiberToSpecResidueField_of_isIso_fiberHom g q h
  have hc := bijective_and_isIso_residueFieldMap_of_isIso_fiberToSpecResidueField g hfib
  have het : Etale g := by
    refine (Stacks.AlgebraicGeometry.etale_iff_locallyOfFinitePresentation_and_flat_and_fibers_etale g).2
      ⟨hlfp, hflat, ?_⟩
    intro y
    have := hfib y
    infer_instance
  exact Stacks.AlgebraicGeometry.isIso_of_etale_of_bijective_of_isIso_residueFieldMap g hc.1 hc.2

end HodgeAtoms
