module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.ResidueField
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.Gabber.ZariskiRiemann.CenterAbhyankarBound

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Algebraic residue field from algebraic generators: for `g : T ⟶ U ×_{Spec K} Spec F`
formally unramified and locally of finite type, if every element coming from
the residue field at the atlas point is algebraic over the residue field at
the image in `Spec F`, then the whole residue field at a point of `T` is
algebraic over that residue field: the residue field at `g t` is field-generated
by the two projection residue fields, and the formal unramifiedness makes the
residue field at `t` separable over the residue field at `g t`. Step of
`flat_proper_atlas_fibre_residue_algebraic`. -/
@[blueprint "flat_proper_atlas_fibre_residue_of_generators"]
theorem flatProperAtlasFibreResidueOfGenerators {K F : Type u} [Field K] [Field F]
    {U T : Scheme.{u}}
    (sU : U ⟶ Spec (CommRingCat.of K))
    (sF : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of K))
    (g : T ⟶ Limits.pullback sU sF)
    (hgFU : FormallyUnramified g) (hgLFT : LocallyOfFiniteType g)
    (t : T)
    (hgen : ∀ x : U.residueField (Limits.pullback.fst sU sF (g t)),
      letI := ((g ≫ Limits.pullback.snd sU sF).residueFieldMap t).hom.toAlgebra;
      IsAlgebraic
        ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd sU sF) t))
        (((g ≫ Limits.pullback.fst sU sF).residueFieldMap t).hom x)) :
    letI := ((g ≫ Limits.pullback.snd sU sF).residueFieldMap t).hom.toAlgebra;
    Algebra.IsAlgebraic
      ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd sU sF) t))
      (T.residueField t) := by
  classical
  haveI : FormallyUnramified g := hgFU
  haveI : LocallyOfFiniteType g := hgLFT
  -- The three residue-field algebras in the tower
  -- `F' ⟶ κ(g t) ⟶ κ(t)`, where `F'` is the residue field at the image point.
  letI : Algebra ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd sU sF) t))
      ((Limits.pullback sU sF).residueField (g t)) :=
    ((Limits.pullback.snd sU sF).residueFieldMap (g t)).hom.toAlgebra
  letI : Algebra ((Spec (CommRingCat.of F)).residueField (Limits.pullback.snd sU sF (g t)))
      ((Limits.pullback sU sF).residueField (g t)) :=
    ((Limits.pullback.snd sU sF).residueFieldMap (g t)).hom.toAlgebra
  letI : Algebra ((Limits.pullback sU sF).residueField (g t)) (T.residueField t) :=
    (g.residueFieldMap t).hom.toAlgebra
  letI : Algebra ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd sU sF) t))
      (T.residueField t) :=
    ((g ≫ Limits.pullback.snd sU sF).residueFieldMap t).hom.toAlgebra
  have hcompπ : (g ≫ Limits.pullback.snd sU sF).residueFieldMap t =
      (Limits.pullback.snd sU sF).residueFieldMap (g t) ≫ g.residueFieldMap t :=
    Scheme.residueFieldMap_comp g _ t
  have hcompfst : (g ≫ Limits.pullback.fst sU sF).residueFieldMap t =
      (Limits.pullback.fst sU sF).residueFieldMap (g t) ≫ g.residueFieldMap t :=
    Scheme.residueFieldMap_comp g _ t
  have htower : IsScalarTower
      ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd sU sF) t))
      ((Limits.pullback sU sF).residueField (g t)) (T.residueField t) :=
    .of_algebraMap_eq fun a => congr($hcompπ a)
  -- The residue field at `t` is separable, hence algebraic, over `κ(g t)`.
  haveI hsep : Algebra.IsSeparable ((Limits.pullback sU sF).residueField (g t))
      (T.residueField t) := inferInstance
  have halg2 : Algebra.IsAlgebraic ((Limits.pullback sU sF).residueField (g t))
      (T.residueField t) := by infer_instance
  -- The `F'`-algebra map `κ(g t) ⟶ κ(t)`.
  let φ : ((Limits.pullback sU sF).residueField (g t)) →ₐ[
      ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd sU sF) t))]
      (T.residueField t) :=
    { toRingHom := (g.residueFieldMap t).hom
      commutes' := fun a => by
        simp only [RingHom.algebraMap_toAlgebra]
        exact (congr($hcompπ a)).symm }
  have hφinj : Function.Injective φ :=
    (g.residueFieldMap t).hom.injective
  -- Every generator from the first projection is algebraic over `F'` in `κ(g t)`,
  -- by descent along `φ` from the hypothesis in `κ(t)`.
  have hgenp : ∀ x : U.residueField (Limits.pullback.fst sU sF (g t)),
      IsAlgebraic
        ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd sU sF) t))
        (((Limits.pullback.fst sU sF).residueFieldMap (g t)).hom x) := by
    intro x
    have hx := hgen x
    have hφx : φ (((Limits.pullback.fst sU sF).residueFieldMap (g t)).hom x) =
        (((g ≫ Limits.pullback.fst sU sF).residueFieldMap t).hom x) := by
      have h2 := congr($hcompfst x)
      rw [CommRingCat.comp_apply] at h2
      exact h2.symm
    rw [← hφx] at hx
    exact (isAlgebraic_algHom_iff φ hφinj).mp hx
  -- Hence `κ(g t)` is algebraic over `F'`: it is generated by the two projection
  -- residue fields, and the second projection lands in `F'`.
  have halg1 : Algebra.IsAlgebraic
      ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd sU sF) t))
      ((Limits.pullback sU sF).residueField (g t)) := by
    constructor
    intro z
    have hz : z ∈ Subfield.closure
        (Set.range ((Limits.pullback.fst sU sF).residueFieldMap (g t)).hom ∪
          Set.range ((Limits.pullback.snd sU sF).residueFieldMap (g t)).hom) := by
      rw [Stacks.AlgebraicGeometry.Scheme.closure_range_residueFieldMap_pullback_eq_top sU sF (g t)]
      trivial
    induction hz using Subfield.closure_induction with
    | mem x hx =>
      rcases hx with (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact hgenp a
      · exact isAlgebraic_algebraMap a
    | one => exact isAlgebraic_one
    | add x y _ _ hx hy => exact hx.add hy
    | neg x _ hx =>
      have hneg1 : IsAlgebraic
          ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd sU sF) t))
          (-1 : (Limits.pullback sU sF).residueField (g t)) := by
        have h : IsAlgebraic
            ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd sU sF) t))
            (algebraMap
              ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd sU sF) t))
              ((Limits.pullback sU sF).residueField (g t))
              (-1 : ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd sU sF) t)))) :=
          isAlgebraic_algebraMap _
        simpa only [map_neg, map_one] using h
      simpa using hneg1.mul hx
    | inv x _ hx => exact hx.inv
    | mul x y _ _ hx hy => exact hx.mul hy
  -- Transitivity of algebraicity in the tower, via transcendence degrees.
  have htr1 : Algebra.trdeg
      ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd sU sF) t))
      ((Limits.pullback sU sF).residueField (g t)) = 0 :=
    trdeg_eq_zero_iff.mpr halg1
  have htr2 : Algebra.trdeg ((Limits.pullback sU sF).residueField (g t))
      (T.residueField t) = 0 :=
    trdeg_eq_zero_iff.mpr halg2
  have hadd : Algebra.trdeg
        ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd sU sF) t))
        ((Limits.pullback sU sF).residueField (g t)) +
      Algebra.trdeg ((Limits.pullback sU sF).residueField (g t)) (T.residueField t) =
      Algebra.trdeg
        ((Spec (CommRingCat.of F)).residueField ((g ≫ Limits.pullback.snd sU sF) t))
        (T.residueField t) :=
    trdeg_add_eq _ _
  rw [htr1, htr2, zero_add] at hadd
  exact trdeg_eq_zero_iff.mp hadd.symm

end HodgeAtoms.Stack
