module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.affine_section_basis_gives_immersion.section_trivialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.reduced_dimension_one_affine_section_basis.stacks_ampleness_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.affine_section_basis_gives_immersion.projective_chart_construction.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1
import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.ample_section_basis_criterion
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExtensionByZero
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.stacks_h_quasi_projective_bridge

/-!
# Separated schemes of finite type and dimension at most one are H-quasi-projective

Stacks Project, Tag 0A25. Mathlib has no notion of quasi-projective morphism, so the
statement is written out through its definition: an immersion into `ℙⁿ_k = Proj k[T₀, …, Tₙ]`
over `Spec k`.

* `ℙⁿ_k` is `Proj 𝒜` for the standard grading `𝒜 = MvPolynomial.homogeneousSubmodule`
  of `k[T₀, …, Tₙ]` (variables indexed by `Fin (n + 1)`).
* Its structure morphism to `Spec k` is `Proj.toSpecZero 𝒜` followed by
  `Spec.map (algebraMap k (𝒜 0))`; the degree-zero part `𝒜 0` is the constants.
* An immersion is Mathlib's `IsImmersion`, which is equivalent to a factorisation as a closed
  immersion followed by an open immersion (`AlgebraicGeometry.IsImmersion.isImmersion_iff_exists`).
* "Separated and of finite type over `Spec k`" is `IsSeparated f` together with
  `LocallyOfFiniteType f` and `QuasiCompact f` for the structure morphism `f`.
* "Krull dimension at most one" is `topologicalKrullDim` of the underlying topological space.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A quasi-compact scheme locally of finite type over a field and of dimension at most zero
has an invertible sheaf with the affine global-section basis described by
`HasAffineSectionBasis`. Stacks Tag 06LZ supplies affineness; distinguished opens of the
structure sheaf give the basis, including the vacuous basis condition on the empty scheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.zero_dimensional"]
theorem HodgeAtoms.curve_has_affine_section_basis_zero_dimensional
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f]
    (hdim : topologicalKrullDim X ≤ 0) :
    ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
      HodgeAtoms.HasAffineSectionBasis X L := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : AlgebraicGeometry.IsLocallyArtinian X :=
    AlgebraicGeometry.IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  have : DiscreteTopology X := inferInstance
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let : Finite X := finite_of_compact_of_discrete
  have : IsAffine X := inferInstance
  let L : TauCeti.AlgebraicGeometry.InvertibleSheaf X :=
    ⟨_root_.SheafOfModules.free (R := X.ringCatSheaf) PUnit,
      inferInstance⟩
  refine ⟨L, ?_⟩
  intro W x hx
  obtain ⟨r, hrW, hxr⟩ := (isAffineOpen_top X).exists_basicOpen_le ⟨x, hx⟩ (by simp)
  let U : X.Opens := X.basicOpen r
  have hU : IsAffineOpen U := (isAffineOpen_top X).basicOpen r
  let s : Γ(L.obj, ⊤) :=
    ((TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf).inv).val.app
      (Opposite.op ⊤) r
  have hprincipal : ∀ y : X, y ∈ U ↔
      ∃ (V : X.Opens), y ∈ V ∧
        ∃ (e : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V),
          L.obj.presheaf.map V.leTop.op s =
            Scheme.Modules.trivializationGenerator L.obj e := by
    intro y
    have hlocus : L.obj.nonvanishingLocus s = U :=
      (Scheme.Modules.nonvanishingLocus_hom_app (M := SheafOfModules.unit X.ringCatSheaf)
        (N := L.obj) (TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf).symm
        (show Γ(SheafOfModules.unit X.ringCatSheaf, ⊤) from r)).trans
        (Scheme.Modules.nonvanishingLocus_unit r)
    rw [← hlocus]
    exact HodgeAtoms.mem_nonvanishingLocus_iff_exists_trivialization L.obj s y
  refine ⟨1, L, s, U, by norm_num, ?_, hU, hxr, hrW, hprincipal⟩
  simp [L]

/-- A Noetherian separated scheme over a field with positive dimension at most one has an
invertible sheaf with the affine global-section basis described by `HasAffineSectionBasis`.
This is Stacks Tag 09NZ followed by the affine distinguished-open criterion of Tag 01Q3. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis"]
theorem HodgeAtoms.noetherian_curve_has_affine_section_basis
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsSeparated f] [IsNoetherian X]
    (hpositive : 0 < topologicalKrullDim X)
    (hdim : topologicalKrullDim X ≤ 1) :
    ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
      HodgeAtoms.HasAffineSectionBasis X L := by
  let S : TopologicalSpace.Closeds X := ⊤
  let Z : Scheme.{u} := AlgebraicGeometry.reducedClosedSubscheme S
  let i : Z ⟶ X := AlgebraicGeometry.reducedClosedSubschemeι S
  have hsurj : Function.Surjective i := by
    intro x
    have h : (⊤ : TopologicalSpace.Closeds X) ≤ (Scheme.IdealSheafData.vanishingIdeal S).support :=
      Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mpr le_rfl
    have hx : x ∈ ((Scheme.IdealSheafData.vanishingIdeal S).support : Set X) := h trivial
    rw [← Scheme.IdealSheafData.range_subschemeι] at hx
    exact hx
  have hhomeo : IsHomeomorph i.base :=
    isHomeomorph_iff_isEmbedding_surjective.mpr ⟨i.isClosedEmbedding.isEmbedding, hsurj⟩
  have hZnoeth : IsNoetherian Z :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian i
      __ := i.isClosedEmbedding.compactSpace }
  have hZsep : Z.IsSeparated := by
    refine ⟨?_⟩
    rw [Limits.terminal.hom_ext (Limits.terminal.from Z)
      ((i ≫ f) ≫ Limits.terminal.from (Spec (.of k)))]
    infer_instance
  have hdimZ : topologicalKrullDim Z = 1 := by
    rw [IsHomeomorph.topologicalKrullDim_eq i.base hhomeo]
    refine le_antisymm hdim ?_
    obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hpositive)
    rw [← hd] at hpositive ⊢
    have hd0 : (0 : ℕ∞) < d := by exact_mod_cast hpositive
    have hd1 : (1 : ℕ∞) ≤ d := Order.one_le_iff_pos.mpr hd0
    exact_mod_cast hd1
  obtain ⟨M, hM⟩ := HodgeAtoms.reduced_dimension_one_affine_section_basis_stacks_step Z hdimZ
  obtain ⟨n, -, -, Lpow, hLpow, -, -⟩ :=
    HodgeAtoms.affine_section_basis_lifts_across_reduction i hhomeo hdim M hM
  exact ⟨Lpow, hLpow⟩

/-- A positive-dimensional separated finite-type scheme over a field whose dimension is at most
one has an invertible sheaf with the affine global-section basis described by
`HasAffineSectionBasis`. This is the one-dimensional ample-sheaf conclusion of Stacks Tag 09NZ
together with the affine distinguished-open criterion of Tag 01Q3. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional"]
theorem HodgeAtoms.curve_has_affine_section_basis_one_dimensional
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hpositive : 0 < topologicalKrullDim X)
    (hdim : topologicalKrullDim X ≤ 1) :
    ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
      HodgeAtoms.HasAffineSectionBasis X L := by
  let : IsNoetherian X := {
    __ := LocallyOfFiniteType.isLocallyNoetherian f
    __ := QuasiCompact.compactSpace_of_compactSpace f
  }
  exact HodgeAtoms.noetherian_curve_has_affine_section_basis k X f hpositive hdim

/-- A separated finite-type scheme over a field of dimension at most one has an invertible
sheaf whose positive tensor powers have affine nonvanishing loci forming a topological basis.
This is the affine distinguished-open criterion for the ample sheaf supplied by the curve argument. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis"]
theorem HodgeAtoms.curve_has_affine_section_basis
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hdim : topologicalKrullDim X ≤ 1) :
    ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
      HodgeAtoms.HasAffineSectionBasis X L := by
  by_cases hzero : topologicalKrullDim X ≤ 0
  · exact HodgeAtoms.curve_has_affine_section_basis_zero_dimensional k X f hzero
  · exact HodgeAtoms.curve_has_affine_section_basis_one_dimensional k X f
      (lt_of_not_ge hzero) hdim

/-- A quasi-compact scheme with an affine nonvanishing-section cover has a finite affine
nonvanishing-section cover using the same global sections and the same local-basis equalities. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.affine_section_basis_gives_immersion.finite_affine_section_cover"]
theorem HodgeAtoms.affine_section_basis_finite_cover
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [QuasiCompact f] (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (ι : Type u) (U : ι → X.Opens) (s : ι → Γ(L.obj, ⊤))
    (hcover : TopologicalSpace.IsOpenCover U)
    (hdata : ∀ i, IsAffineOpen (U i) ∧
      ∀ x : X, x ∈ U i ↔
        ∃ (V : X.Opens) (_ : x ∈ V)
          (e : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V),
            L.obj.presheaf.map V.leTop.op (s i) =
              Scheme.Modules.trivializationGenerator L.obj e) :
    ∃ (n : ℕ) (φ : Fin n → ι),
      TopologicalSpace.IsOpenCover (fun j => U (φ j)) ∧
        ∀ j, IsAffineOpen (U (φ j)) ∧
          ∀ x : X, x ∈ U (φ j) ↔
            ∃ (V : X.Opens) (_ : x ∈ V)
              (e : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V),
                L.obj.presheaf.map V.leTop.op (s (φ j)) =
                  Scheme.Modules.trivializationGenerator L.obj e := by
  classical
  let hCompact : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨S, hS⟩ :=
    @TopologicalSpace.IsOpenCover.exists_finite_of_compactSpace ι X inferInstance U hcover hCompact
  let n := Fintype.card S
  let e : Fin n ≃ S := (Fintype.equivFin S).symm
  refine ⟨n, fun i => (e i).val, ?_, ?_⟩
  · apply TopologicalSpace.IsOpenCover.mk
    ext x
    constructor
    · intro _
      trivial
    · intro _
      obtain ⟨i, hi⟩ := hS.exists_mem x
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨e.symm i, by simpa using hi⟩
  · intro j
    exact hdata ((e j).val)

/-- An invertible sheaf with an affine nonvanishing-section basis on a finite-type scheme over a
field yields an immersion into a finite-dimensional projective space over that field. This is
the ample-invertible-sheaf immersion criterion. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.affine_section_basis_gives_immersion"]
theorem HodgeAtoms.affine_section_basis_gives_immersion
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X)
    (hL : HodgeAtoms.HasAffineSectionBasis X L) :
    ∃ (n : ℕ) (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)),
      IsImmersion j ∧
        j ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0))) = f := by
  classical
  choose a K s U ha hclass hAff hxU _ hU using
    fun x : X ↦ hL ⊤ x (TopologicalSpace.Opens.mem_top x)
  have hlocus : ∀ x, (K x).obj.nonvanishingLocus (s x) = U x := fun x ↦
    TopologicalSpace.Opens.ext (Set.ext fun y ↦
      (HodgeAtoms.mem_nonvanishingLocus_iff_exists_trivialization (K x).obj (s x) y).trans
        (hU x y).symm)
  have hcompact : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (U x : Set X))
    (fun x ↦ (U x).isOpen) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  let N : ℕ := ∏ x ∈ T, a x
  have hN : 0 < N := Finset.prod_pos fun x _ ↦ ha x
  obtain ⟨P, hP⟩ : ∃ P : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
      P = TauCeti.tensorPow L N := ⟨_, rfl⟩
  have key : ∀ x : T, ∃ t : Γ(P.obj, ⊤), P.obj.nonvanishingLocus t = U x := by
    rintro ⟨x, hx⟩
    obtain ⟨d, hd⟩ : a x ∣ N := Finset.dvd_prod_of_mem _ hx
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (by rintro rfl; simp [hd] at hN)
    obtain ⟨K', s', hc, hl⟩ :=
      HodgeAtoms.exists_tensorPower_section_same_locus (K x) (s x) d hd1
    have hcP : TauCeti.AlgebraicGeometry.LineBundleClass.mk K' =
        TauCeti.AlgebraicGeometry.LineBundleClass.mk P := by
      rw [hc, hclass x, ← pow_mul, ← hd, hP, TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow]
    obtain ⟨φ⟩ := TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff.mp hcP
    exact ⟨φ.hom.app ⊤ s', by rw [Scheme.Modules.nonvanishingLocus_hom_app, hl, hlocus]⟩
  choose t ht using key
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  have hcover : TopologicalSpace.IsOpenCover (fun i ↦ U (e i : X)) := by
    refine TopologicalSpace.IsOpenCover.mk (top_unique fun y _ ↦ ?_)
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ y))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨e.symm ⟨z, hz⟩, by simpa using hyz⟩
  have hbasis : ∀ i, ∀ y : X, y ∈ U (e i : X) ↔
      ∃ (V : X.Opens) (_ : y ∈ V)
        (g : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ P.obj.over V),
          P.obj.presheaf.map V.leTop.op (t (e i)) =
            Scheme.Modules.trivializationGenerator P.obj g := by
    intro i y
    rw [← ht (e i), HodgeAtoms.mem_nonvanishingLocus_iff_exists_trivialization]
    exact ⟨fun ⟨V, hy, g, hg⟩ ↦ ⟨V, hy, g, hg⟩, fun ⟨V, hy, g, hg⟩ ↦ ⟨V, hy, g, hg⟩⟩
  exact HodgeAtoms.affine_section_basis_projective_map_is_immersion k X f P (Fintype.card T)
    (fun i ↦ U (e i : X)) (fun i ↦ t (e i)) hcover (fun i ↦ hAff _) hbasis

/-- Let `k` be a field and `X` a scheme with a separated, finite type structure morphism
`f : X ⟶ Spec k` whose underlying topological space has Krull dimension at most `1`. Then there
are `n : ℕ` and an immersion `j : X ⟶ ℙⁿ_k = Proj k[T₀, …, Tₙ]` (a closed immersion followed by an
open immersion) whose composite with the structure morphism `ℙⁿ_k ⟶ Spec k` is `f`; that is, `X`
is H-quasi-projective over `k`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective"]
theorem HodgeAtoms.separated_curve_h_quasi_projective
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
    (hdim : topologicalKrullDim X ≤ 1) :
    ∃ (n : ℕ) (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)),
      IsImmersion j ∧
      j ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0))) = f :=
  HodgeAtoms.stacks_separated_curve_h_quasi_projective k X f hdim
