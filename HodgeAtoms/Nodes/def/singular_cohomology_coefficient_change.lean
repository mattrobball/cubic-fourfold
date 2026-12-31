module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.AlgebraicTopology.Cohomology.Basic

/-!
# Change of coefficient ring in singular cohomology

Let `φ : k →+* k'` be a homomorphism of commutative rings, for instance `ℤ → ℚ → ℂ`.  The
singular cochain complexes of a space `T` with coefficients in `k` and in `k'` are those of
Tau Ceti, `TopCat.singularCochainComplex`, with chains and values in the ring itself (lifted to
the universe of `T`).  A `k`-valued `n`-cochain is determined by its values on the singular
`n`-simplices; the change of coefficients sends it to the `k'`-valued cochain whose value on
each simplex `σ` is `φ` of its value on `σ`.  This commutes with the alternating-face
coboundary, so it is a map of cochain complexes of `k`-modules into the restriction of scalars
along `φ` of the `k'`-cochains.  Restriction of scalars preserves homology, so it induces
`k`-linear maps `Hⁿ(T; k) → Hⁿ(T; k')` on singular cohomology.

Tau Ceti provides change of coefficients in the value module for a fixed ring
(`ChainComplex.linearYonedaObjMap`) and the comparison with integral chains
(`TauCeti.singularCohomologyIntegralIso`, in universe `0` only); it has no change of the
coefficient ring for ordinary singular cohomology, which is what this definition provides.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe u

namespace HodgeAtoms

/-- Change of coefficient ring in singular cohomology along a ring homomorphism
`φ : k →+* k'`: the map of singular cochain complexes (Tau Ceti `TopCat.singularCochainComplex`)
from `k`-valued to `k'`-valued cochains of `T`, viewed as `k`-modules through `φ`, that applies
`φ` to the value of a cochain on every singular simplex, together with the `k`-linear maps
`Hⁿ(T; k) → Hⁿ(T; k')` it induces on singular cohomology. -/
@[blueprint "def.singular_cohomology_coefficient_change"]
noncomputable def singularCoefficientChange {k k' : Type} [CommRing k] [CommRing k']
    (φ : k →+* k') (T : TopCat.{u}) :
    let R := ModuleCat.restrictScalars.{u} φ
    let B := ModuleCat.of k (ULift.{u} k)
    let B' := ModuleCat.of k' (ULift.{u} k')
    let D := T.singularCochainComplex B k B
    let D' := T.singularCochainComplex B' k' B'
    { p : (D ⟶ (R.mapHomologicalComplex (ComplexShape.up ℕ)).obj D') ×
        (∀ n, T.singularCohomology B k B n ⟶ R.obj (T.singularCohomology B' k' B' n)) //
      (∀ (n : ℕ) (f : ((TopCat.toSSet.obj T).chainComplex B).X n ⟶ B)
          (σ : (TopCat.toSSet.obj T) _⦋n⦌),
        ((SSet.ιChainComplex (R := B') (TopCat.toSSet.obj T) σ ≫
            ((p.1.f n).hom f : ((TopCat.toSSet.obj T).chainComplex B').X n ⟶ B')).hom
              (ULift.up 1)).down =
          φ ((SSet.ιChainComplex (R := B) (TopCat.toSSet.obj T) σ ≫ f).hom (ULift.up 1)).down) ∧
      (∀ n, p.2 n = HomologicalComplex.homologyMap p.1 n ≫ ((D'.sc n).mapHomologyIso R).hom) } := by
  intro R B B' D D'
  let C := (TopCat.toSSet.obj T).chainComplex B
  let C' := (TopCat.toSSet.obj T).chainComplex B'
  let ι : ∀ {n : ℕ}, (TopCat.toSSet.obj T) _⦋n⦌ → (B ⟶ C.X n) :=
    fun σ => SSet.ιChainComplex (R := B) (TopCat.toSSet.obj T) σ
  let ι' : ∀ {n : ℕ}, (TopCat.toSSet.obj T) _⦋n⦌ → (B' ⟶ C'.X n) :=
    fun σ => SSet.ιChainComplex (R := B') (TopCat.toSSet.obj T) σ
  -- a `k'`-cochain is determined by its values on the basis simplices
  have ext' : ∀ (n : ℕ) (h h' : C'.X n ⟶ B'),
      (∀ σ, (ι' σ ≫ h).hom (ULift.up 1) = (ι' σ ≫ h').hom (ULift.up 1)) → h = h' := by
    intro n h h' H
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx : x = x.down • (ULift.up 1 : ULift.{u} k') := by
      apply ULift.ext
      exact (mul_one x.down).symm
    rw [hx, map_smul, map_smul]
    exact congrArg _ (H σ)
  -- the cochain map on basis values
  let hom0 : ∀ n : ℕ, (C.X n ⟶ B) → (C'.X n ⟶ B') := fun n f =>
    Sigma.desc (fun σ : (TopCat.toSSet.obj T) _⦋n⦌ =>
      ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
        LinearMap.mulRight k' (φ ((ι σ ≫ f).hom (ULift.up 1)).down) ∘ₗ
        ULift.moduleEquiv.toLinearMap))
  have hom0_val : ∀ (n : ℕ) (f : C.X n ⟶ B) (σ : (TopCat.toSSet.obj T) _⦋n⦌),
      ((ι' σ ≫ hom0 n f).hom (ULift.up 1)).down = φ ((ι σ ≫ f).hom (ULift.up 1)).down := by
    intro n f σ
    have h : ι' σ ≫ hom0 n f =
        ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
          LinearMap.mulRight k' (φ ((ι σ ≫ f).hom (ULift.up 1)).down) ∘ₗ
          ULift.moduleEquiv.toLinearMap) := Sigma.ι_comp_desc _ _
    rw [h]
    exact one_mul _
  have hom0_add : ∀ (n : ℕ) (f f' : C.X n ⟶ B), hom0 n (f + f') = hom0 n f + hom0 n f' := by
    intro n f f'
    apply ext'
    intro σ
    apply ULift.ext
    simp only [Preadditive.comp_add, ModuleCat.hom_add, LinearMap.add_apply, hom0_val]
    change φ (((ι σ ≫ f).hom (ULift.up 1)).down + ((ι σ ≫ f').hom (ULift.up 1)).down) =
      ((ι' σ ≫ hom0 n f).hom (ULift.up 1)).down + ((ι' σ ≫ hom0 n f').hom (ULift.up 1)).down
    rw [hom0_val, hom0_val, map_add]
  have hom0_smul : ∀ (n : ℕ) (q : k) (f : C.X n ⟶ B), hom0 n (q • f) = φ q • hom0 n f := by
    intro n q f
    apply ext'
    intro σ
    apply ULift.ext
    rw [hom0_val]
    simp only [Linear.comp_smul, ModuleCat.hom_smul, LinearMap.smul_apply]
    change φ (q * ((ι σ ≫ f).hom (ULift.up 1)).down) =
      φ q * ((ι' σ ≫ hom0 n f).hom (ULift.up 1)).down
    rw [hom0_val, map_mul]
  have key : ∀ (i : ℕ) (f : C.X i ⟶ B),
      C'.d (i + 1) i ≫ hom0 i f = hom0 (i + 1) (C.d (i + 1) i ≫ f) := by
    intro i f
    apply ext'
    intro σ
    have d : ι σ ≫ C.d (i + 1) i =
        ∑ j : Fin (i + 2), ((-1 : ℤ) ^ j.val) • ι ((TopCat.toSSet.obj T).δ j σ) :=
      SSet.ιChainComplex_d (TopCat.toSSet.obj T) B σ
    have d' : ι' σ ≫ C'.d (i + 1) i =
        ∑ j : Fin (i + 2), ((-1 : ℤ) ^ j.val) • ι' ((TopCat.toSSet.obj T).δ j σ) :=
      SSet.ιChainComplex_d (TopCat.toSSet.obj T) B' σ
    apply ULift.ext
    rw [← Category.assoc, hom0_val, ← Category.assoc, d, d',
      Preadditive.sum_comp, Preadditive.sum_comp]
    simp only [Preadditive.zsmul_comp, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
      LinearMap.sum_apply, LinearMap.smul_apply]
    symm
    change φ (ULift.moduleEquiv (R := k) (∑ x : Fin (i + 2),
        (-1 : ℤ) ^ x.val • (ι ((TopCat.toSSet.obj T).δ x σ) ≫ f).hom (ULift.up 1))) =
      ULift.moduleEquiv (R := k') (∑ x : Fin (i + 2),
        (-1 : ℤ) ^ x.val • (ι' ((TopCat.toSSet.obj T).δ x σ) ≫ hom0 i f).hom (ULift.up 1))
    simp only [map_sum, map_zsmul, ULift.moduleEquiv_apply, hom0_val]
  let comp : ∀ n : ℕ, D.X n ⟶ R.obj (D'.X n) := fun n =>
    letI : Module k (D'.X n) := Module.compHom _ φ
    let L : (C.X n ⟶ B) →ₗ[k] D'.X n :=
      { toFun := hom0 n
        map_add' := hom0_add n
        map_smul' := fun q f => by rw [hom0_smul]; rfl }
    ModuleCat.ofHom L
  let c : D ⟶ (R.mapHomologicalComplex (ComplexShape.up ℕ)).obj D' :=
    { f := comp
      comm' := by
        intro i j hij
        have hij' : i + 1 = j := hij
        subst hij'
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro f
        change C'.d (i + 1) i ≫ hom0 i f = hom0 (i + 1) (C.d (i + 1) i ≫ f)
        exact key i f }
  exact ⟨(c, fun n => HomologicalComplex.homologyMap c n ≫ ((D'.sc n).mapHomologyIso R).hom),
    fun n f σ => hom0_val n f σ, fun n => rfl⟩

end HodgeAtoms
