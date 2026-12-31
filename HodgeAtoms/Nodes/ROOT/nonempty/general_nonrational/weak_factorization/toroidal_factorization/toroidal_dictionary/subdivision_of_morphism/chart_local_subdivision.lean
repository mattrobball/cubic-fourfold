module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.nonsingular
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.local_subdivision_chart
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.Geometry.Toric.Algebraic.Regular


import HodgeAtoms.Nodes.over_tensor_is_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.local_subdivision_face_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.chart_local_subdivision_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.chart_local_subdivision_private.helpers_1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_boundary_is_snc_at_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_local_snc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.toroidal_morphism_preimage_eq
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.NoetherianSpace
import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent
import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesBertiniStalks
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleStalkDimension
import StacksFrontier.AlgebraicGeometry.Descent.LocalProperties.RegularGerm
import StacksFrontier.AlgebraicGeometry.Intersection.ProperIntersections.PreimageDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.AtPoint
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Composition
import StacksFrontier.AlgebraicGeometry.SmoothAtFiber.Locality
import StacksFrontier.RingTheory.MvPolynomial.HypersurfaceDimension
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Equiv
import TauCeti.Algebra.MonoidAlgebra.Units
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Scheme.Regular.Descent
import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import TauCeti.Geometry.Toric.Algebraic.AffineScheme
import TauCeti.Geometry.Toric.Algebraic.Boundary
import TauCeti.Geometry.Toric.Algebraic.Cone.Basic
import TauCeti.Geometry.Toric.Algebraic.Cone.Inf
import TauCeti.Geometry.Toric.Algebraic.DenseTorus
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Regular
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation
import TauCeti.Geometry.Toric.Algebraic.FaceLocalization
import TauCeti.Geometry.Toric.Algebraic.Fan.AffineSpace.Scheme
import TauCeti.Geometry.Toric.Algebraic.Fan.Equiv
import TauCeti.Geometry.Toric.Algebraic.Fan.Over
import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Isomorphism
import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Scheme
import TauCeti.Geometry.Toric.Algebraic.Fan.Scheme
import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import TauCeti.Geometry.Toric.Algebraic.Normal
import TauCeti.LinearAlgebra.FreeModule.PID
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Chart-local subdivision of a toroidal morphism

At a single closed point of a cell of the target boundary complex, a proper birational toroidal
morphism between complete nonsingular toroidal embeddings without self-intersection is locally
the pullback of a regular toric subdivision of the cell orthant times a split torus.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory Multiplicative TopologicalSpace
open scoped TensorProduct

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

open ChartLocalSubdivision

/-! ### Helper 6: Torus-invariant open subscheme of a `ToricVarietyOver` -/

/-- A `T`-invariant quasi-compact open subscheme `j : Y ⟶ X` of a toric variety `X` over `Spec ℂ`
that contains the dense torus inherits a `ToricVarietyOver (Spec ℂ)` structure. -/
private noncomputable def toricVarietyOverOfOpenImmersion
    (X : ToricVarietyOver 𝐒) (Y : Scheme)
    (j : Y ⟶ X.X.left) [IsOpenImmersion j] [QuasiCompact (j ≫ X.X.hom)]
    (hT : Set.range X.embedding.left ⊆ Set.range j)
    (actionY : ModObj (splitTorusOver 𝐒 (ULift (Fin X.rank))).X (Over.mk (j ≫ X.X.hom)))
    (hmod : letI := actionY; letI := X.action;
      IsModHom (splitTorusOver 𝐒 (ULift (Fin X.rank))).X (Over.homMk j rfl : Over.mk (j ≫ X.X.hom) ⟶ X.X)) :
    ToricVarietyOver 𝐒 := by
  letI : IsIntegral X.X.left := X.integral
  letI : TauCeti.AlgebraicGeometry.IsNormalScheme X.X.left := X.normal
  haveI : Nonempty Y := by
    have : Nonempty X.X.left := inferInstance
    have : Nonempty (splitTorusOver 𝐒 (ULift (Fin X.rank))).X.left :=
      ⟨((Grp.forget (Over 𝐒)).map (splitTorusOverSpecIso ℂ (ULift (Fin X.rank))).inv).left
        ((eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (ULift (Fin X.rank))))).inv ⟨⊥, Ideal.isPrime_bot⟩)⟩
    obtain ⟨y, hy⟩ := Set.range_nonempty X.embedding.left
    obtain ⟨y', -⟩ := hT hy
    exact ⟨y'⟩
  haveI : IsIntegral Y := isIntegral_of_isOpenImmersion j
  haveI : TauCeti.AlgebraicGeometry.IsNormalScheme Y :=
    TauCeti.AlgebraicGeometry.IsNormalScheme.of_isOpenImmersion j
  haveI : IsSeparated X.X.hom := X.separated
  haveI : LocallyOfFiniteType X.X.hom := X.locallyOfFiniteType
  let embLeft := IsOpenImmersion.lift j X.embedding.left hT
  have hemb_comp : embLeft ≫ j = X.embedding.left := IsOpenImmersion.lift_fac j X.embedding.left hT
  have hemb_over : embLeft ≫ (j ≫ X.X.hom) = (splitTorusOver 𝐒 (ULift (Fin X.rank))).X.hom := by
    rw [← Category.assoc, hemb_comp, Over.w X.embedding]
  let emb : (splitTorusOver 𝐒 (ULift (Fin X.rank))).X ⟶ Over.mk (j ≫ X.X.hom) :=
    Over.homMk embLeft hemb_over
  haveI : IsOpenImmersion embLeft := by
    have : IsOpenImmersion (embLeft ≫ j) := hemb_comp.symm ▸ X.embedding_isOpenImmersion
    exact IsOpenImmersion.of_comp embLeft j
  have hdense : DenseRange embLeft := by
    intro y
    rw [mem_closure_iff]
    intro o ho hyo
    have hopenX : IsOpen (j '' o) := j.isOpenEmbedding.isOpenMap o ho
    obtain ⟨t, y', hy'o, hy'eq⟩ := X.embedding_dense.exists_mem_open hopenX ⟨j y, y, hyo, rfl⟩
    refine ⟨embLeft t, ?_, ⟨t, rfl⟩⟩
    have hj : j (embLeft t) = j y' := by
      have h1 := congrFun (congrArg (fun m => m.base) hemb_comp) t
      exact h1.trans hy'eq.symm
    exact j.isOpenEmbedding.injective hj ▸ hy'o
  refine
    { rank := X.rank
      X := Over.mk (j ≫ X.X.hom)
      integral := show IsIntegral Y from inferInstance
      separated := show IsSeparated (j ≫ X.X.hom) from inferInstance
      locallyOfFiniteType := show LocallyOfFiniteType (j ≫ X.X.hom) from inferInstance
      quasiCompact := show QuasiCompact (j ≫ X.X.hom) from inferInstance
      normal := show TauCeti.AlgebraicGeometry.IsNormalScheme Y from inferInstance
      embedding := emb
      embedding_isOpenImmersion := show IsOpenImmersion embLeft from inferInstance
      embedding_dense := hdense
      action := actionY
      action_extends_multiplication := ?_ }
  let : ModObj (splitTorusOver 𝐒 (ULift (Fin X.rank))).X (Over.mk (j ≫ X.X.hom)) := actionY
  let : ModObj (splitTorusOver 𝐒 (ULift (Fin X.rank))).X X.X := X.action
  have : IsModHom (splitTorusOver 𝐒 (ULift (Fin X.rank))).X
      (Over.homMk j rfl : Over.mk (j ≫ X.X.hom) ⟶ X.X) := hmod
  apply Over.OverMorphism.ext
  apply (inferInstance : Mono j).right_cancellation
  have hemb_ov : emb ≫ (Over.homMk j rfl : Over.mk (j ≫ X.X.hom) ⟶ X.X) = X.embedding :=
    Over.OverMorphism.ext hemb_comp
  have h2 : (((splitTorusOver 𝐒 (ULift (Fin X.rank))).X ◁ emb) ≫ actionY.smul) ≫
      (Over.homMk j rfl : Over.mk (j ≫ X.X.hom) ⟶ X.X) =
      CategoryTheory.MonObj.mul ≫ X.embedding := by
    rw [Category.assoc, IsModHom.smul_hom, ← Category.assoc]
    change (((splitTorusOver 𝐒 (ULift (Fin X.rank))).X ◁ emb) ≫
        ((splitTorusOver 𝐒 (ULift (Fin X.rank))).X ◁
          (Over.homMk j rfl : Over.mk (j ≫ X.X.hom) ⟶ X.X))) ≫ X.action.smul = _
    rw [← whiskerLeft_comp, hemb_ov, X.action_extends_multiplication]
  have h3 := congrArg Over.Hom.left h2
  simp only [Over.comp_left, Over.homMk_left] at h3 ⊢
  change _ ≫ _ ≫ j = (Over.Hom.left (CategoryTheory.MonObj.mul (X := (splitTorusOver 𝐒 (ULift (Fin X.rank))).X)) ≫ embLeft) ≫ j
  rw [← Category.assoc, Category.assoc _ embLeft j, hemb_comp]
  exact h3

/-- Shrink a toroidal chart at a closed point of a cell to a regular affine-by-torus toric
chart. The base is `𝐒 = Spec ℂ`, as in the nonsingular toroidal embedding, toroidal chart,
boundary incidence complex, and regularity providers for this step; no general-base claim
is made. The conclusion gives a torus-invariant open toric subvariety of the chart variety
isomorphic to affine space on the rays of the cell times a split torus, matching boundary
components with coordinate hyperplanes, the dimension formula, and a finite torus-translate
cover. -/
private theorem shrink_regular_toric_chart_for_cell
    {W₂ : Over 𝐒} [IsIntegral W₂.left] [IsProper W₂.hom]
    {U₂ : W₂.left.Opens} (h₂ : IsNonsingularToroidalEmbedding W₂ U₂)
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (c : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Cell)
    [Fintype ((ConeComplex.mk _ hK).rays c)]
    (p : W₂.left) (hp : IsClosed ({p} : Set W₂.left))
    (hpc : p ∈ toroidalBoundaryComplex.carrier c)
    (c_p : ToroidalChartAtPoint W₂ U₂ p) :
    ∃ (m : ℕ) (Y_sch : Scheme)
      (j₂ : Y_sch ⟶ c_p.chart.X.X.left) (_hj₂ : IsOpenImmersion j₂)
      (_hqc : QuasiCompact (j₂ ≫ c_p.chart.X.X.hom))
      (hT_sub : Set.range c_p.chart.X.embedding.left ⊆ Set.range j₂)
      (actionY : ModObj (splitTorusOver 𝐒 (ULift (Fin c_p.chart.X.rank))).X
        (Over.mk (j₂ ≫ c_p.chart.X.X.hom)))
      (hmod : letI := actionY; letI := c_p.chart.X.action;
        IsModHom (splitTorusOver 𝐒 (ULift (Fin c_p.chart.X.rank))).X
          (Over.homMk j₂ rfl : Over.mk (j₂ ≫ c_p.chart.X.X.hom) ⟶ c_p.chart.X.X)),
      let Y₂ : ToricVarietyOver 𝐒 :=
        toricVarietyOverOfOpenImmersion c_p.chart.X Y_sch j₂ hT_sub actionY hmod
      ∃ (V_new : W₂.left.Opens) (hV_le : V_new ≤ c_p.chart.V) (_hp_V : p ∈ V_new)
        (η_new : V_new.toScheme ⟶ Y₂.X.left),
        Etale η_new ∧
        η_new ≫ j₂ = W₂.left.homOfLE hV_le ≫ c_p.chart.eta ∧
        η_new ≫ Y₂.X.hom = V_new.ι ≫ W₂.hom ∧
        (∀ x : V_new.toScheme, V_new.ι x ∈ U₂ ↔ η_new x ∈ Set.range Y₂.embedding.left) ∧
        topologicalKrullDim W₂.left = (Nat.card ((ConeComplex.mk _ hK).rays c) + m : ℕ) ∧
        ∃ (e : Y₂.X ≅ 𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X),
          (∀ y : Y₂.X.left, y ∈ Set.range Y₂.embedding.left ↔
            ∀ r : (ConeComplex.mk _ hK).rays c, (e.hom ≫ fst _ _).left y ∉
              (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) ∧
          (∀ (r : (ConeComplex.mk _ hK).rays c) (x : V_new.toScheme),
            (e.hom ≫ fst _ _).left (η_new x) ∈
              (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
            V_new.ι x ∈ toroidalBoundaryComplex.component r.1) ∧
          ∃ (N_cov : ℕ)
            (t_cov : Fin N_cov → (𝟙_ (Over 𝐒) ⟶ (splitTorusOver 𝐒 (ULift (Fin Y₂.rank))).X)),
            ∀ y : Y₂.X.left, ∃ (k : Fin N_cov) (x : V_new.toScheme),
              (CartesianMonoidalCategory.lift
                (SemiCartesianMonoidalCategory.toUnit Y₂.X ≫ t_cov k) (𝟙 Y₂.X) ≫
                Y₂.action.smul).left (η_new x) = y := by
  classical
  let idx := (ConeComplex.mk _ hK).rays c
  have : Smooth W₂.hom := h₂.2
  have : Etale c_p.chart.eta := c_p.chart.eta_etale
  have : NoetherianSpace W₂.left :=
    Stacks.AlgebraicGeometry.noetherianSpace_of_locallyOfFiniteType W₂.hom
  have hfinRay : Finite (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Ray := hK.finite_ray
  let pV : c_p.chart.V.toScheme := ⟨p, c_p.chart.p_mem_V⟩
  let q : c_p.chart.X.X.left := c_p.chart.eta pV
  have : IsRegularLocalRing (c_p.chart.V.toScheme.presheaf.stalk pV) :=
    Stacks.Chow.isRegularLocalRing_stalk_of_smooth (c_p.chart.V.ι ≫ W₂.hom) pV
  have : IsRegularLocalRing (c_p.chart.X.X.left.presheaf.stalk q) :=
    (Stacks.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_etale c_p.chart.eta pV).mp inferInstance
  -- Step 1: Apply Sumihiro's theorem at `q` to get a regular affine toric chart `j : Y ⟶ X`.
  obtain ⟨N, V, aN, aV, aM, i, hi, σ, hσ, Y, j, hj, yq, hjq, φ, hcompat, horbit, hreg,
    hφover, actionY, hmod⟩ := toricVarietyOver_exists_toricChartAt c_p.chart.X q
  let : AddCommGroup N := aN
  let : AddCommGroup V := aV
  let : Module ℝ V := aM
  have : IsOpenImmersion j := hj
  have hσreg : TauCeti.Toric.IsRegularCone i σ := hreg inferInstance
  have : Finite (TauCeti.Toric.ToricRay σ) := TauCeti.Toric.ToricRay.finite_of_fg hσreg.fg
  let : Fintype (TauCeti.Toric.ToricRay σ) := Fintype.ofFinite _
  have : IsAffine Y := isAffine_of_isAffineHom φ.hom
  have hqc : QuasiCompact (j ≫ c_p.chart.X.X.hom) := inferInstance
  have hT_sub : Set.range c_p.chart.X.embedding.left ⊆ Set.range j :=
    range_embedding_subset_of_modHom c_p.chart.X Y j ⟨yq⟩ actionY hmod
  let Y₂ : ToricVarietyOver 𝐒 :=
    toricVarietyOverOfOpenImmersion c_p.chart.X Y j hT_sub actionY hmod
  -- Step 2: Identify `Y₂ ≅ Spec (MvPolynomial (ToricRay σ) ℂ ⊗ AddMonoidAlgebra ℂ (Fin m →₀ ℤ))`.
  obtain ⟨m, E, hE_torus, hE_orbit⟩ :=
    regular_affine_toric_algEquiv_mvPolynomial_tensor_torus hi hσreg
  let T_alg := AddMonoidAlgebra ℂ (Fin m →₀ ℤ)
  let R_ray := MvPolynomial (TauCeti.Toric.ToricRay σ) ℂ ⊗[ℂ] T_alg
  let Spec_E : Spec (CommRingCat.of R_ray) ≅ TauCeti.Toric.affineToricScheme hi σ :=
    { hom := Spec.map (CommRingCat.ofHom E.toRingHom)
      inv := Spec.map (CommRingCat.ofHom E.symm.toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp]
        have : E.toRingHom.comp E.symm.toRingHom = RingHom.id _ :=
          RingHom.ext fun x => E.apply_symm_apply x
        rw [show CommRingCat.ofHom E.symm.toRingHom ≫ CommRingCat.ofHom E.toRingHom =
            CommRingCat.ofHom (E.toRingHom.comp E.symm.toRingHom) from rfl, this]
        exact Spec.map_id _
      inv_hom_id := by
        rw [← Spec.map_comp]
        have : E.symm.toRingHom.comp E.toRingHom = RingHom.id _ :=
          RingHom.ext fun x => E.symm_apply_apply x
        rw [show CommRingCat.ofHom E.toRingHom ≫ CommRingCat.ofHom E.symm.toRingHom =
            CommRingCat.ofHom (E.symm.toRingHom.comp E.toRingHom) from rfl, this]
        exact Spec.map_id _ }
  let ψ_ray : Y ≅ Spec (CommRingCat.of R_ray) := φ ≪≫ Spec_E.symm
  have hψ_ray_over : ψ_ray.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R_ray)) = j ≫ c_p.chart.X.X.hom := by
    change (φ.hom ≫ Spec.map (CommRingCat.ofHom E.symm.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ R_ray)) = j ≫ c_p.chart.X.X.hom
    rw [Category.assoc, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (algebraMap ℂ R_ray) ≫ CommRingCat.ofHom E.symm.toRingHom =
        CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi σ)) := by
      apply CommRingCat.hom_ext; apply RingHom.ext; exact E.symm.commutes
    rw [hcomp, hφover]
  have hψ_ray_torus : ∀ y : Y, y ∈ Set.range Y₂.embedding.left ↔
      ∀ ρ : TauCeti.Toric.ToricRay σ, MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∉ (ψ_ray.hom y).asIdeal := by
    intro y
    have hy_emb : y ∈ Set.range Y₂.embedding.left ↔ j y ∈ Set.range c_p.chart.X.embedding.left := by
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t, (congrFun (congrArg (fun k => k.base)
          (IsOpenImmersion.lift_fac j c_p.chart.X.embedding.left hT_sub)) t).symm⟩
      · rintro ⟨t, ht⟩
        refine ⟨t, j.isOpenEmbedding.injective ?_⟩
        have h1 := congrFun (congrArg (fun k => k.base)
          (IsOpenImmersion.lift_fac j c_p.chart.X.embedding.left hT_sub)) t
        exact h1.trans ht
    rw [hy_emb, hcompat y]
    have hSpecE : Spec.map (CommRingCat.ofHom E.toRingHom) (ψ_ray.hom y) = φ.hom y := by
      change (φ.hom ≫ Spec_E.inv ≫ Spec_E.hom) y = φ.hom y
      simp
    rw [← hSpecE]
    exact hE_torus (ψ_ray.hom y)
  have hyq'_zero : ∀ ρ : TauCeti.Toric.ToricRay σ,
      MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∈ (ψ_ray.hom yq).asIdeal :=
    hE_orbit (φ.hom yq) horbit
  -- Step 3: Shrink `c_p.chart.V` to `V₁` inside `η⁻¹(range j)` avoiding boundary components not in `rays c`.
  let V₀ : W₂.left.Opens := c_p.chart.V.ι ''ᵁ (c_p.chart.eta ⁻¹ᵁ j.opensRange)
  have hV₀_le : V₀ ≤ c_p.chart.V := by
    rintro x ⟨y, -, rfl⟩; exact y.2
  have hp_V₀ : p ∈ V₀ := ⟨pV, ⟨yq, hjq⟩, rfl⟩
  let badRays : Set (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Ray :=
    {r | r ∉ (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).rays c}
  have hbad_closed : IsClosed (⋃ r ∈ badRays, (toroidalBoundaryComplex.component r : Set W₂.left)) :=
    (Set.toFinite badRays).isClosed_biUnion fun r _ => (toroidalBoundaryComplex.component r).isClosed
  have hp_not_bad : p ∉ ⋃ r ∈ badRays, (toroidalBoundaryComplex.component r : Set W₂.left) := by
    simp only [Set.mem_iUnion]
    rintro ⟨r, hr_bad, hpr⟩
    exact hr_bad ((toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier c hpc r).mpr hpr)
  let V₁ : W₂.left.Opens := V₀ ⊓ ⟨(⋃ r ∈ badRays, (toroidalBoundaryComplex.component r : Set W₂.left))ᶜ,
    hbad_closed.isOpen_compl⟩
  have hV₁_le : V₁ ≤ c_p.chart.V := inf_le_left.trans hV₀_le
  have hp_V₁ : p ∈ V₁ := ⟨hp_V₀, hp_not_bad⟩
  have hη₁_range : Set.range (W₂.left.homOfLE hV₁_le ≫ c_p.chart.eta) ⊆ Set.range j := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy_j, hy_eq⟩ := x.2.1
    have hxy : W₂.left.homOfLE hV₁_le x = y := by
      apply c_p.chart.V.ι.isOpenEmbedding.injective
      have hcomp := congrFun (congrArg (fun k => k.base) (W₂.left.homOfLE_ι hV₁_le)) x
      exact hcomp.trans hy_eq.symm
    change c_p.chart.eta (W₂.left.homOfLE hV₁_le x) ∈ Set.range j
    rw [hxy]
    exact hy_j
  let η₁_Y : V₁.toScheme ⟶ Y :=
    IsOpenImmersion.lift j (W₂.left.homOfLE hV₁_le ≫ c_p.chart.eta) hη₁_range
  have hη₁_Y_fac : η₁_Y ≫ j = W₂.left.homOfLE hV₁_le ≫ c_p.chart.eta :=
    IsOpenImmersion.lift_fac _ _ _
  have : Etale η₁_Y := by
    have : Etale (η₁_Y ≫ j) := by rw [hη₁_Y_fac]; infer_instance
    exact Etale.of_comp η₁_Y j
  let η₁ : V₁.toScheme ⟶ Spec (CommRingCat.of R_ray) := η₁_Y ≫ ψ_ray.hom
  have : Etale η₁ := inferInstance
  have hle₁_p : W₂.left.homOfLE hV₁_le ⟨p, hp_V₁⟩ = pV :=
    c_p.chart.V.ι.isOpenEmbedding.injective
      (congrFun (congrArg (fun k => k.base) (W₂.left.homOfLE_ι hV₁_le)) ⟨p, hp_V₁⟩)
  have hη₁_p : η₁ ⟨p, hp_V₁⟩ = ψ_ray.hom yq := by
    have h1 : j (η₁_Y ⟨p, hp_V₁⟩) = j yq := by
      have h2 := congrFun (congrArg (fun k => k.base) hη₁_Y_fac) ⟨p, hp_V₁⟩
      change j (η₁_Y ⟨p, hp_V₁⟩) = c_p.chart.eta (W₂.left.homOfLE hV₁_le ⟨p, hp_V₁⟩) at h2
      rw [h2, hle₁_p]; exact hjq.symm
    exact congrArg ψ_ray.hom.base (j.isOpenEmbedding.injective h1)
  have : NoetherianSpace V₁.toScheme := V₁.ι.isOpenEmbedding.isInducing.noetherianSpace
  -- Step 4: Shrink `V₁` further to `V_new` so that every `η_new⁻¹(H_ρ)` is irreducible!
  have hirr_near_p : ∀ ρ : TauCeti.Toric.ToricRay σ,
      ∃ F_ρ : Set V₁.toScheme, IsClosed F_ρ ∧ (⟨p, hp_V₁⟩ : V₁.toScheme) ∉ F_ρ ∧
        ∀ W : Set V₁.toScheme, IsOpen W → (⟨p, hp_V₁⟩ : V₁.toScheme) ∈ W → W ⊆ F_ρᶜ →
          IsIrreducible ({x : V₁.toScheme | MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∈ (η₁ x).asIdeal} ∩ W) :=
    fun ρ => shrink_toric_chart_irred_divisor m η₁ ⟨p, hp_V₁⟩ ρ (hη₁_p.symm ▸ hyq'_zero ρ)
  choose F_ρ hF_closed hp_not_F hF_irr using hirr_near_p
  let F_all : Set V₁.toScheme := ⋃ ρ : TauCeti.Toric.ToricRay σ, F_ρ ρ
  have hF_all_closed : IsClosed F_all := isClosed_iUnion_of_finite hF_closed
  have hp_not_Fall : (⟨p, hp_V₁⟩ : V₁.toScheme) ∉ F_all := by
    intro h
    obtain ⟨ρ, hρ⟩ := Set.mem_iUnion.mp h
    exact hp_not_F ρ hρ
  let W_open : V₁.toScheme.Opens := ⟨F_allᶜ, hF_all_closed.isOpen_compl⟩
  let V_new : W₂.left.Opens := V₁.ι ''ᵁ W_open
  have hV_new_le_V₁ : V_new ≤ V₁ := by rintro x ⟨y, -, rfl⟩; exact y.2
  have hV_new_le : V_new ≤ c_p.chart.V := hV_new_le_V₁.trans hV₁_le
  have hp_Vnew : p ∈ V_new := ⟨⟨p, hp_V₁⟩, hp_not_Fall, rfl⟩
  let η_new : V_new.toScheme ⟶ Y := W₂.left.homOfLE hV_new_le_V₁ ≫ η₁_Y
  have : Etale η_new := inferInstance
  have hη_new_fac : η_new ≫ j = W₂.left.homOfLE hV_new_le ≫ c_p.chart.eta := by
    change (W₂.left.homOfLE hV_new_le_V₁ ≫ η₁_Y) ≫ j = _
    rw [Category.assoc, hη₁_Y_fac, ← Category.assoc]
    congr 1
    apply (inferInstance : Mono c_p.chart.V.ι).right_cancellation
    rw [Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  have hle_new_V₁_p : W₂.left.homOfLE hV_new_le_V₁ ⟨p, hp_Vnew⟩ = ⟨p, hp_V₁⟩ :=
    V₁.ι.isOpenEmbedding.injective
      (congrFun (congrArg (fun k => k.base) (W₂.left.homOfLE_ι hV_new_le_V₁)) ⟨p, hp_Vnew⟩)
  have hη_new_p : η_new ⟨p, hp_Vnew⟩ = yq := by
    apply j.isOpenEmbedding.injective
    have h1 : (η_new ≫ ψ_ray.hom) ⟨p, hp_Vnew⟩ = ψ_ray.hom yq := by
      change η₁ (W₂.left.homOfLE hV_new_le_V₁ ⟨p, hp_Vnew⟩) = ψ_ray.hom yq
      rw [hle_new_V₁_p, hη₁_p]
    exact congrArg j.base (ψ_ray.hom.isOpenEmbedding.injective h1)
  have hη_new_over : η_new ≫ Y₂.X.hom = V_new.ι ≫ W₂.hom := by
    calc η_new ≫ j ≫ c_p.chart.X.X.hom
        = (η_new ≫ j) ≫ c_p.chart.X.X.hom := (Category.assoc _ _ _).symm
      _ = (W₂.left.homOfLE hV_new_le ≫ c_p.chart.eta) ≫ c_p.chart.X.X.hom := by rw [hη_new_fac]
      _ = W₂.left.homOfLE hV_new_le ≫ c_p.chart.V.ι ≫ W₂.hom := by
          rw [Category.assoc, c_p.chart.eta_over_base]
      _ = V_new.ι ≫ W₂.hom := by rw [← Category.assoc, Scheme.homOfLE_ι]
  have hη_new_torus : ∀ x : V_new.toScheme, V_new.ι x ∈ U₂ ↔ η_new x ∈ Set.range Y₂.embedding.left := by
    intro x
    let xV : c_p.chart.V.toScheme := W₂.left.homOfLE hV_new_le x
    have hx_eq : V_new.ι x = c_p.chart.V.ι xV :=
      (congrFun (congrArg (fun k => k.base) (W₂.left.homOfLE_ι hV_new_le)) x).symm
    rw [hx_eq, c_p.torus_preimage xV]
    have h1 : j (η_new x) = c_p.chart.eta xV :=
      congrFun (congrArg (fun k => k.base) hη_new_fac) x
    constructor
    · intro hx
      obtain ⟨t, ht⟩ := hx
      refine ⟨t, j.isOpenEmbedding.injective ?_⟩
      have h2 := congrFun (congrArg (fun k => k.base)
        (IsOpenImmersion.lift_fac j c_p.chart.X.embedding.left hT_sub)) t
      exact h2.trans (ht.trans h1.symm)
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      have h2 := congrFun (congrArg (fun k => k.base)
        (IsOpenImmersion.lift_fac j c_p.chart.X.embedding.left hT_sub)) t
      exact h2.symm.trans ((congrArg j.base ht).trans h1)
  -- Step 5: Match the two pairwise-incomparable irreducible closed covers of `V_new \ U₂`!
  let A_set : idx → Set V_new.toScheme := fun r => {x | V_new.ι x ∈ toroidalBoundaryComplex.component r.1}
  let B_set : TauCeti.Toric.ToricRay σ → Set V_new.toScheme :=
    fun ρ => {x | MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∈ ((η_new ≫ ψ_ray.hom) x).asIdeal}
  have hA_closed : ∀ r : idx, IsClosed (A_set r) := fun r =>
    (toroidalBoundaryComplex.component r.1).isClosed.preimage V_new.ι.continuous
  have hB_closed : ∀ ρ : TauCeti.Toric.ToricRay σ, IsClosed (B_set ρ) := fun ρ => by
    have hcl : IsClosed {y : PrimeSpectrum R_ray | MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∈ y.asIdeal} := by
      have : {y : PrimeSpectrum R_ray | MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∈ y.asIdeal} =
          PrimeSpectrum.zeroLocus {MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg)} := by
        ext y
        rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
        rfl
      rw [this]; exact PrimeSpectrum.isClosed_zeroLocus _
    exact hcl.preimage (η_new ≫ ψ_ray.hom).continuous
  have hA_irr : ∀ r : idx, IsIrreducible (A_set r) := fun r => by
    have hp_r : p ∈ toroidalBoundaryComplex.component r.1 :=
      (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier c hpc r.1).mp r.2
    refine ⟨⟨⟨p, hp_Vnew⟩, hp_r⟩, fun U₁ U₂ hU₁ hU₂ h₁ h₂ => ?_⟩
    obtain ⟨a, haA, haU₁⟩ := h₁
    obtain ⟨b, hbA, hbU₂⟩ := h₂
    obtain ⟨z, hzC, ⟨a', ha'U₁, rfl⟩, ⟨b', hb'U₂, hzb⟩⟩ :=
      (toroidalBoundaryComplex.component r.1).isIrreducible.isPreirreducible
        (V_new.ι '' U₁) (V_new.ι '' U₂)
        (V_new.ι.isOpenEmbedding.isOpenMap U₁ hU₁) (V_new.ι.isOpenEmbedding.isOpenMap U₂ hU₂)
        ⟨V_new.ι a, haA, a, haU₁, rfl⟩ ⟨V_new.ι b, hbA, b, hbU₂, rfl⟩
    have ha'b' : a' = b' := V_new.ι.isOpenEmbedding.injective hzb.symm
    exact ⟨a', hzC, ha'U₁, ha'b' ▸ hb'U₂⟩
  have hB_irr : ∀ ρ : TauCeti.Toric.ToricRay σ, IsIrreducible (B_set ρ) := fun ρ => by
    have hirr := hF_irr ρ W_open W_open.isOpen hp_not_Fall (fun x hx => fun h => hx (Set.mem_iUnion.mpr ⟨ρ, h⟩))
    have himg : W₂.left.homOfLE hV_new_le_V₁ '' B_set ρ =
        {x : V₁.toScheme | MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∈ (η₁ x).asIdeal} ∩ (W_open : Set V₁.toScheme) := by
      ext y
      constructor
      · rintro ⟨x, hxB, rfl⟩
        refine ⟨hxB, ?_⟩
        obtain ⟨y', hy'W, hy'eq⟩ := x.2
        have hyy : W₂.left.homOfLE hV_new_le_V₁ x = y' :=
          V₁.ι.isOpenEmbedding.injective
            ((congrFun (congrArg (fun k => k.base) (W₂.left.homOfLE_ι hV_new_le_V₁)) x).trans hy'eq.symm)
        rwa [hyy]
      · rintro ⟨hyH, hyW⟩
        let x' : V_new.toScheme := ⟨V₁.ι y, ⟨y, hyW, rfl⟩⟩
        have hx'y : W₂.left.homOfLE hV_new_le_V₁ x' = y :=
          V₁.ι.isOpenEmbedding.injective
            (congrFun (congrArg (fun k => k.base) (W₂.left.homOfLE_ι hV_new_le_V₁)) x')
        refine ⟨x', ?_, hx'y⟩
        change MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∈ (η₁ (W₂.left.homOfLE hV_new_le_V₁ x')).asIdeal
        rw [hx'y]; exact hyH
    have hpre : B_set ρ = W₂.left.homOfLE hV_new_le_V₁ ⁻¹'
        ({x : V₁.toScheme | MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∈ (η₁ x).asIdeal} ∩ (W_open : Set V₁.toScheme)) := by
      ext x
      constructor
      · intro hx; exact himg ▸ ⟨x, hx, rfl⟩
      · intro hx; rw [← himg] at hx
        obtain ⟨x', hx', hxx⟩ := hx
        have : x' = x := (W₂.left.homOfLE hV_new_le_V₁).isOpenEmbedding.injective hxx
        exact this ▸ hx'
    refine ⟨⟨⟨p, hp_Vnew⟩, by
      change MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∈ (ψ_ray.hom (η_new ⟨p, hp_Vnew⟩)).asIdeal
      rw [hη_new_p]; exact hyq'_zero ρ⟩, fun U₁ U₂ hU₁ hU₂ h₁ h₂ => ?_⟩
    obtain ⟨a, haB, haU₁⟩ := h₁
    obtain ⟨b, hbB, hbU₂⟩ := h₂
    let f_le := W₂.left.homOfLE hV_new_le_V₁
    have ha' : f_le a ∈ {x : V₁.toScheme | MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∈ (η₁ x).asIdeal} ∩ (W_open : Set V₁.toScheme) := by
      rwa [hpre] at haB
    have hb' : f_le b ∈ {x : V₁.toScheme | MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∈ (η₁ x).asIdeal} ∩ (W_open : Set V₁.toScheme) := by
      rwa [hpre] at hbB
    obtain ⟨z, hzH, ⟨a', ha'U₁, rfl⟩, ⟨b', hb'U₂, hzb⟩⟩ := hirr.isPreirreducible
      (f_le '' U₁) (f_le '' U₂)
      (f_le.isOpenEmbedding.isOpenMap U₁ hU₁) (f_le.isOpenEmbedding.isOpenMap U₂ hU₂)
      ⟨f_le a, ha', a, haU₁, rfl⟩ ⟨f_le b, hb', b, hbU₂, rfl⟩
    have ha'b' : a' = b' := f_le.isOpenEmbedding.injective hzb.symm
    have ha'_B : a' ∈ B_set ρ := by rw [hpre]; exact hzH
    exact ⟨a', ha'_B, ha'U₁, ha'b' ▸ hb'U₂⟩
  have hA_incomp : ∀ r₁ r₂ : idx, A_set r₁ ⊆ A_set r₂ → r₁ = r₂ := fun r₁ r₂ hsub => by
    by_contra hne
    have hne' : r₂.1 ≠ r₁.1 := fun h => hne (Subtype.ext h.symm)
    apply toroidalBoundaryComplex.component_not_subset_of_ne hne'
    have hcl_eq : closure (V_new.ι '' A_set r₁) = (toroidalBoundaryComplex.component r₁.1 : Set W₂.left) := by
      apply Set.Subset.antisymm
      · exact closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact hx)
          (toroidalBoundaryComplex.component r₁.1).isClosed
      · intro w hw
        rw [mem_closure_iff]
        intro O hO hwO
        have hp_r₁ : p ∈ toroidalBoundaryComplex.component r₁.1 :=
          (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier c hpc r₁.1).mp r₁.2
        obtain ⟨z, hzC, hzO, hzV⟩ := (toroidalBoundaryComplex.component r₁.1).isIrreducible.isPreirreducible
          O (V_new : Set W₂.left) hO V_new.isOpen ⟨w, hw, hwO⟩ ⟨p, hp_r₁, hp_Vnew⟩
        exact ⟨z, hzO, ⟨⟨z, hzV⟩, hzC, rfl⟩⟩
    rw [← hcl_eq]
    exact closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact hsub hx)
      (toroidalBoundaryComplex.component r₂.1).isClosed
  have hB_incomp : ∀ ρ₁ ρ₂ : TauCeti.Toric.ToricRay σ, B_set ρ₁ ⊆ B_set ρ₂ → ρ₁ = ρ₂ := by
    intro ρ₁ ρ₂ hsub
    by_contra hne
    let W_im : Set (Spec (CommRingCat.of R_ray)) := Set.range (η_new ≫ ψ_ray.hom)
    have hW_open : IsOpen W_im := by
      have : Etale (η_new ≫ ψ_ray.hom) := inferInstance
      have hopen : IsOpenMap (η_new ≫ ψ_ray.hom).base :=
        Stacks.AlgebraicGeometry.isOpenMap_of_etale (η_new ≫ ψ_ray.hom) inferInstance
      simpa [W_im] using hopen Set.univ isOpen_univ
    have hyq'_W : ψ_ray.hom yq ∈ W_im :=
      ⟨⟨p, hp_Vnew⟩, congrArg ψ_ray.hom.base hη_new_p⟩
    let q₁ : R_ray →ₐ[ℂ] MvPolynomial {ρ' : TauCeti.Toric.ToricRay σ // ρ' ≠ ρ₁} ℂ ⊗[ℂ] T_alg :=
      Algebra.TensorProduct.map
        (MvPolynomial.aeval (fun ρ' => if h : ρ' = ρ₁ then 0 else MvPolynomial.X ⟨ρ', h⟩))
        (AlgHom.id ℂ T_alg)
    have hP₁_prime : (RingHom.ker q₁.toRingHom).IsPrime := by
      have : IsDomain (MvPolynomial {ρ' : TauCeti.Toric.ToricRay σ // ρ' ≠ ρ₁} ℂ ⊗[ℂ] T_alg) :=
        (spec_mvPolynomial_tensor_torus_data {ρ' : TauCeti.Toric.ToricRay σ // ρ' ≠ ρ₁} m).choose_spec.2.2.2.2
      exact RingHom.ker_isPrime q₁.toRingHom
    let P_ker : Spec (CommRingCat.of R_ray) := ⟨RingHom.ker q₁.toRingHom, hP₁_prime⟩
    have hPker_le : P_ker.asIdeal ≤ (ψ_ray.hom yq).asIdeal := by
      intro z hz
      let i₁ : MvPolynomial {ρ' : TauCeti.Toric.ToricRay σ // ρ' ≠ ρ₁} ℂ ⊗[ℂ] T_alg →ₐ[ℂ] R_ray :=
        Algebra.TensorProduct.map (MvPolynomial.aeval (fun ρ' => MvPolynomial.X ρ'.1)) (AlgHom.id ℂ T_alg)
      have hdiff : ∀ w : R_ray, w - i₁ (q₁ w) ∈ Ideal.span {MvPolynomial.X ρ₁ ⊗ₜ[ℂ] (1 : T_alg)} := by
        intro w
        refine TensorProduct.inductionOn w (fun P Q => ?_) (fun w₁ w₂ h₁ h₂ => ?_)
        · let f1 : MvPolynomial {ρ' : TauCeti.Toric.ToricRay σ // ρ' ≠ ρ₁} ℂ →ₐ[ℂ]
              MvPolynomial (TauCeti.Toric.ToricRay σ) ℂ :=
            MvPolynomial.aeval (fun ρ' => MvPolynomial.X ρ'.1)
          let f2 : MvPolynomial (TauCeti.Toric.ToricRay σ) ℂ →ₐ[ℂ]
              MvPolynomial {ρ' : TauCeti.Toric.ToricRay σ // ρ' ≠ ρ₁} ℂ :=
            MvPolynomial.aeval (fun ρ' => if h : ρ' = ρ₁ then 0 else MvPolynomial.X ⟨ρ', h⟩)
          have hP : P - f1 (f2 P) ∈ Ideal.span {MvPolynomial.X ρ₁} := by
            induction P using MvPolynomial.induction_on with
            | C a => simp [f1, f2]
            | add P₁ P₂ h₁ h₂ =>
              have : (P₁ + P₂) - f1 (f2 (P₁ + P₂)) =
                  (P₁ - f1 (f2 P₁)) + (P₂ - f1 (f2 P₂)) := by simp only [map_add]; ring
              rw [this]; exact Ideal.add_mem _ h₁ h₂
            | mul_X P₁ ρ' h₁ =>
              by_cases hρ' : ρ' = ρ₁
              · subst hρ'
                simp only [f2, map_mul, MvPolynomial.aeval_X, ↓reduceDIte, mul_zero, map_zero, sub_zero]
                exact Ideal.mul_mem_left _ P₁ (Ideal.subset_span (Set.mem_singleton _))
              · have hX : f1 (f2 (MvPolynomial.X ρ')) = MvPolynomial.X ρ' := by
                  simp [f1, f2, hρ']
                have : P₁ * MvPolynomial.X ρ' - f1 (f2 (P₁ * MvPolynomial.X ρ')) =
                    (P₁ - f1 (f2 P₁)) * MvPolynomial.X ρ' := by
                  rw [map_mul, map_mul, hX]; ring
                rw [this]; exact Ideal.mul_mem_right _ _ h₁
          obtain ⟨A, hA⟩ := Ideal.mem_span_singleton.mp hP
          change P ⊗ₜ[ℂ] Q - (f1 (f2 P)) ⊗ₜ[ℂ] Q ∈ _
          rw [← TensorProduct.sub_tmul, hA]
          have : (MvPolynomial.X ρ₁ * A) ⊗ₜ[ℂ] Q = (MvPolynomial.X ρ₁ ⊗ₜ[ℂ] (1 : T_alg)) * (A ⊗ₜ[ℂ] Q) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
        · have : (w₁ + w₂) - i₁ (q₁ (w₁ + w₂)) = (w₁ - i₁ (q₁ w₁)) + (w₂ - i₁ (q₁ w₂)) := by
            simp only [map_add]; ring
          rw [this]; exact Ideal.add_mem _ h₁ h₂
      have hz0 : q₁ z = 0 := hz
      have h1 := hdiff z
      rw [hz0, map_zero, sub_zero] at h1
      exact (Ideal.span_singleton_le_iff_mem _).mpr (hyq'_zero ρ₁) h1
    have hPker_W : P_ker ∈ W_im :=
      ((PrimeSpectrum.le_iff_specializes P_ker (ψ_ray.hom yq)).mp hPker_le).mem_open hW_open hyq'_W
    obtain ⟨x₁, hx₁⟩ := hPker_W
    have hx₁_B₁ : x₁ ∈ B_set ρ₁ := by
      show MvPolynomial.X ρ₁ ⊗ₜ[ℂ] (1 : T_alg) ∈ ((η_new ≫ ψ_ray.hom) x₁).asIdeal
      rw [hx₁]; change q₁ (MvPolynomial.X ρ₁ ⊗ₜ[ℂ] (1 : T_alg)) = 0
      dsimp only [q₁]
      rw [Algebra.TensorProduct.map_tmul, MvPolynomial.aeval_X]
      simp only [↓reduceDIte, TensorProduct.zero_tmul]
    have hx₁_B₂ : x₁ ∈ B_set ρ₂ := hsub hx₁_B₁
    have hq₁_X₂ : q₁ (MvPolynomial.X ρ₂ ⊗ₜ[ℂ] (1 : T_alg)) = 0 := by
      have : MvPolynomial.X ρ₂ ⊗ₜ[ℂ] (1 : T_alg) ∈ P_ker.asIdeal := hx₁ ▸ hx₁_B₂
      exact this
    have hne_val : MvPolynomial.X (⟨ρ₂, Ne.symm hne⟩ : {ρ' // ρ' ≠ ρ₁}) ⊗ₜ[ℂ] (1 : T_alg) =
        (0 : MvPolynomial {ρ' : TauCeti.Toric.ToricRay σ // ρ' ≠ ρ₁} ℂ ⊗[ℂ] T_alg) := by
      dsimp only [q₁] at hq₁_X₂
      rw [Algebra.TensorProduct.map_tmul, MvPolynomial.aeval_X, AlgHom.id_apply] at hq₁_X₂
      simpa [Ne.symm hne] using hq₁_X₂
    let ev_zero : (MvPolynomial {ρ' : TauCeti.Toric.ToricRay σ // ρ' ≠ ρ₁} ℂ ⊗[ℂ] T_alg) →ₐ[ℂ] ℂ :=
      Algebra.TensorProduct.lift (MvPolynomial.aeval (fun _ => (1 : ℂ)))
        (AddMonoidAlgebra.lift ℂ ℂ (Fin m →₀ ℤ) { toFun := fun _ => 1, map_one' := rfl, map_mul' := fun _ _ => (mul_one 1).symm })
        (fun _ _ => Commute.all _ _)
    have h10 := congrArg ev_zero hne_val
    simp [ev_zero] at h10
  have hunion_eq : (⋃ r : idx, A_set r) = ⋃ ρ : TauCeti.Toric.ToricRay σ, B_set ρ := by
    ext x
    simp only [Set.mem_iUnion, A_set, B_set, Set.mem_ofPred_eq]
    have hA_iff : (∃ r : idx, V_new.ι x ∈ toroidalBoundaryComplex.component r.1) ↔ V_new.ι x ∉ U₂ := by
      constructor
      · rintro ⟨r, hr⟩; exact toroidalBoundaryComplex.component_subset_compl r.1 hr
      · intro hxU
        let Uc : Set W₂.left := (U₂ : Set W₂.left)ᶜ
        have hx_mem : (⟨V_new.ι x, hxU⟩ : Uc) ∈ ⋃₀ irreducibleComponents Uc := by
          rw [sUnion_irreducibleComponents]; exact Set.mem_univ _
        obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx_mem
        let D : IrreducibleCloseds W₂.left :=
          ⟨Subtype.val '' C, hC.1.image Subtype.val continuous_subtypeVal.continuousOn,
            U₂.isOpen.isClosed_compl.isClosedEmbedding_subtypeVal.isClosedMap C
              (isClosed_of_mem_irreducibleComponents C hC)⟩
        have hD_max : D ∈ Set.range (toroidalBoundaryComplex.component (T := W₂.left) (U := (U₂ : Set W₂.left))) := by
          rw [toroidalBoundaryComplex.range_component]
          refine ⟨by rintro _ ⟨y, -, rfl⟩; exact y.2, fun E hE hDE => ?_⟩
          have hpre_irr : IsIrreducible (Subtype.val ⁻¹' (E : Set W₂.left) : Set Uc) := by
            refine ⟨⟨⟨V_new.ι x, hxU⟩, hDE ⟨⟨V_new.ι x, hxU⟩, hxC, rfl⟩⟩, fun O₁ O₂ hO₁ hO₂ h₁ h₂ => ?_⟩
            obtain ⟨U₁', hU₁', rfl⟩ := isOpen_induced_iff.mp hO₁
            obtain ⟨U₂', hU₂', rfl⟩ := isOpen_induced_iff.mp hO₂
            obtain ⟨a, haE, haU₁⟩ := h₁
            obtain ⟨b, hbE, hbU₂⟩ := h₂
            obtain ⟨z, hzE, hzU₁, hzU₂⟩ := E.isIrreducible.isPreirreducible U₁' U₂' hU₁' hU₂'
              ⟨a.1, haE, haU₁⟩ ⟨b.1, hbE, hbU₂⟩
            exact ⟨⟨z, hE hzE⟩, hzE, hzU₁, hzU₂⟩
          have hC_sub : C ⊆ Subtype.val ⁻¹' (E : Set W₂.left) := fun y hy => hDE ⟨y, hy, rfl⟩
          have hE_sub : Subtype.val ⁻¹' (E : Set W₂.left) ⊆ C := hC.2 hpre_irr hC_sub
          intro w hw
          exact ⟨⟨w, hE hw⟩, hE_sub hw, rfl⟩
        obtain ⟨r, hr⟩ := hD_max
        have hx_r : V_new.ι x ∈ toroidalBoundaryComplex.component r := hr.symm ▸ ⟨⟨V_new.ι x, hxU⟩, hxC, rfl⟩
        have hr_in : r ∈ (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).rays c := by
          by_contra hbad
          have hx_not_bad : V_new.ι x ∉ ⋃ r' ∈ badRays, (toroidalBoundaryComplex.component r' : Set W₂.left) :=
            (hV_new_le_V₁ x.2).2
          exact hx_not_bad (Set.mem_biUnion hbad hx_r)
        exact ⟨⟨r, hr_in⟩, hx_r⟩
    have hB_iff : (∃ ρ : TauCeti.Toric.ToricRay σ,
        MvPolynomial.X ρ ⊗ₜ[ℂ] (1 : T_alg) ∈ ((η_new ≫ ψ_ray.hom) x).asIdeal) ↔ V_new.ι x ∉ U₂ := by
      rw [hη_new_torus x, hψ_ray_torus (η_new x), not_forall]
      simp only [not_not]
      rfl
    exact hA_iff.trans hB_iff.symm
  -- Build the bijection `eRay : ToricRay σ ≃ idx` with `B_set ρ = A_set (eRay ρ)`!
  have hB_in_A : ∀ ρ : TauCeti.Toric.ToricRay σ, ∃ r : idx, B_set ρ ⊆ A_set r := fun ρ => by
    have hcov : B_set ρ ⊆ ⋃ r ∈ (Finset.univ : Finset idx), A_set r := by
      intro x hx
      have : x ∈ ⋃ r : idx, A_set r := hunion_eq.symm ▸ Set.mem_iUnion.mpr ⟨ρ, hx⟩
      simpa using this
    have hsub := (isIrreducible_iff_sUnion_isClosed.mp (hB_irr ρ))
      (Finset.univ.image A_set) (by rintro _ h; obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp h; exact hA_closed r)
      (by intro x hx; obtain ⟨r, -, hxr⟩ := Set.mem_iUnion₂.mp (hcov hx)
          exact Set.mem_sUnion.mpr ⟨A_set r, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ r)), hxr⟩)
    obtain ⟨_, hmem, hle⟩ := hsub
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨r, hle⟩
  have hA_in_B : ∀ r : idx, ∃ ρ : TauCeti.Toric.ToricRay σ, A_set r ⊆ B_set ρ := fun r => by
    have hcov : A_set r ⊆ ⋃ ρ ∈ (Finset.univ : Finset (TauCeti.Toric.ToricRay σ)), B_set ρ := by
      intro x hx
      have : x ∈ ⋃ ρ : TauCeti.Toric.ToricRay σ, B_set ρ := hunion_eq ▸ Set.mem_iUnion.mpr ⟨r, hx⟩
      simpa using this
    have hsub := (isIrreducible_iff_sUnion_isClosed.mp (hA_irr r))
      (Finset.univ.image B_set) (by rintro _ h; obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp h; exact hB_closed ρ)
      (by intro x hx; obtain ⟨ρ, -, hxρ⟩ := Set.mem_iUnion₂.mp (hcov hx)
          exact Set.mem_sUnion.mpr ⟨B_set ρ, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ ρ)), hxρ⟩)
    obtain ⟨_, hmem, hle⟩ := hsub
    obtain ⟨ρ, -, rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨ρ, hle⟩
  choose f_ray hf_ray using hB_in_A
  choose g_ray hg_ray using hA_in_B
  let eRay : TauCeti.Toric.ToricRay σ ≃ idx :=
    { toFun := f_ray
      invFun := g_ray
      left_inv := fun ρ => (hB_incomp _ _ ((hf_ray ρ).trans (hg_ray (f_ray ρ)))).symm
      right_inv := fun r => (hA_incomp _ _ ((hg_ray r).trans (hf_ray (g_ray r)))).symm }
  have hAB_eq : ∀ r : idx, B_set (eRay.symm r) = A_set r := fun r =>
    Set.Subset.antisymm (by
      have h1 := hf_ray (g_ray r)
      have h2 : f_ray (g_ray r) = r := eRay.apply_symm_apply r
      rwa [h2] at h1) (hg_ray r)
  -- Step 6: Reindex `R_ray` along `eRay : ToricRay σ ≃ idx` and compose with Helper 7a!
  let R_idx := MvPolynomial idx ℂ ⊗[ℂ] T_alg
  let eRename : R_ray ≃ₐ[ℂ] R_idx :=
    Algebra.TensorProduct.congr (MvPolynomial.renameEquiv ℂ eRay) (AlgEquiv.refl : T_alg ≃ₐ[ℂ] T_alg)
  let Spec_ren : Spec (CommRingCat.of R_idx) ≅ Spec (CommRingCat.of R_ray) :=
    { hom := Spec.map (CommRingCat.ofHom eRename.toRingHom)
      inv := Spec.map (CommRingCat.ofHom eRename.symm.toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp]
        have : eRename.toRingHom.comp eRename.symm.toRingHom = RingHom.id _ :=
          RingHom.ext fun x => eRename.apply_symm_apply x
        rw [show CommRingCat.ofHom eRename.symm.toRingHom ≫ CommRingCat.ofHom eRename.toRingHom =
            CommRingCat.ofHom (eRename.toRingHom.comp eRename.symm.toRingHom) from rfl, this]
        exact Spec.map_id _
      inv_hom_id := by
        rw [← Spec.map_comp]
        have : eRename.symm.toRingHom.comp eRename.toRingHom = RingHom.id _ :=
          RingHom.ext fun x => eRename.symm_apply_apply x
        rw [show CommRingCat.ofHom eRename.toRingHom ≫ CommRingCat.ofHom eRename.symm.toRingHom =
            CommRingCat.ofHom (eRename.symm.toRingHom.comp eRename.toRingHom) from rfl, this]
        exact Spec.map_id _ }
  let ψ_idx : Y ≅ Spec (CommRingCat.of R_idx) := ψ_ray ≪≫ Spec_ren.symm
  have hψ_idx_over : ψ_idx.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R_idx)) = j ≫ c_p.chart.X.X.hom := by
    change (ψ_ray.hom ≫ Spec.map (CommRingCat.ofHom eRename.symm.toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ R_idx)) = j ≫ c_p.chart.X.X.hom
    rw [Category.assoc, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom (algebraMap ℂ R_idx) ≫ CommRingCat.ofHom eRename.symm.toRingHom =
        CommRingCat.ofHom (algebraMap ℂ R_ray) := by
      apply CommRingCat.hom_ext; apply RingHom.ext; exact eRename.symm.commutes
    rw [hcomp, hψ_ray_over]
  have hψ_idx_X : ∀ (r : idx) (y : Y),
      MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg) ∈ (ψ_idx.hom y).asIdeal ↔
      MvPolynomial.X (eRay.symm r) ⊗ₜ[ℂ] (1 : T_alg) ∈ (ψ_ray.hom y).asIdeal := by
    intro r y
    change eRename.symm (MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg)) ∈ (ψ_ray.hom y).asIdeal ↔ _
    have h1 : eRename.symm (MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg)) =
        MvPolynomial.X (eRay.symm r) ⊗ₜ[ℂ] (1 : T_alg) := by
      apply eRename.injective
      rw [eRename.apply_symm_apply]
      symm
      change MvPolynomial.rename eRay (MvPolynomial.X (eRay.symm r)) ⊗ₜ[ℂ] (1 : T_alg) = _
      rw [MvPolynomial.rename_X, Equiv.apply_symm_apply]
    rw [h1]
  have hψ_idx_torus : ∀ y : Y, y ∈ Set.range Y₂.embedding.left ↔
      ∀ r : idx, MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg) ∉ (ψ_idx.hom y).asIdeal := fun y => by
    rw [hψ_ray_torus y]
    constructor
    · intro h r hr; exact h (eRay.symm r) ((hψ_idx_X r y).mp hr)
    · intro h ρ hρ; exact h (eRay ρ) ((hψ_idx_X (eRay ρ) y).mpr (by simpa using hρ))
  obtain ⟨eP, heP_over, heP_zeroLocus, _, heP_dim, _⟩ := spec_mvPolynomial_tensor_torus_data idx m
  let e : Y₂.X ≅ 𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X :=
    Over.isoMk (ψ_idx ≪≫ eP) (by
      change (ψ_idx.hom ≫ eP.hom) ≫ _ = j ≫ c_p.chart.X.X.hom
      rw [Category.assoc, heP_over, hψ_idx_over])
  have htorus_iff : ∀ y : Y₂.X.left, y ∈ Set.range Y₂.embedding.left ↔
      ∀ r : idx, (e.hom ≫ fst _ _).left y ∉
        (𝔸(idx; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} := fun y => by
    refine (hψ_idx_torus y).trans (forall_congr' fun r => ?_)
    change MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg) ∉ (ψ_idx.hom y).asIdeal ↔
      (eP.hom ≫ (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left) (ψ_idx.hom y) ∉
        (𝔸(idx; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}
    exact (heP_zeroLocus r (ψ_idx.hom y)).not.symm
  have hcoord_iff : ∀ (r : idx) (x : V_new.toScheme),
      (e.hom ≫ fst _ _).left (η_new x) ∈
        (𝔸(idx; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
      V_new.ι x ∈ toroidalBoundaryComplex.component r.1 := fun r x => by
    change (eP.hom ≫ (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left) (ψ_idx.hom (η_new x)) ∈ _ ↔ _
    rw [heP_zeroLocus r (ψ_idx.hom (η_new x)), hψ_idx_X r (η_new x)]
    have hmem : x ∈ B_set (eRay.symm r) ↔ x ∈ A_set r := by rw [hAB_eq r]
    exact hmem
  -- Step 7: `dim_eq` and `htrans_cover` via Helper 5 + `exists_torus_point_realizing_diagonal_scale`!
  let yq_idx : Spec (CommRingCat.of R_idx) := ψ_idx.hom yq
  have hyq_idx_cl : IsClosed ({yq_idx} : Set _) := by
    let ptW := (AlgebraicGeometry.pointEquivClosedPoint W₂.hom).symm ⟨p, hp⟩
    have hptW_p : ptW.val (IsLocalRing.closedPoint ℂ) = p :=
      Subtype.ext_iff.mp ((AlgebraicGeometry.pointEquivClosedPoint W₂.hom).apply_symm_apply ⟨p, hp⟩)
    have hptW_in : Set.range ptW.val ⊆ Set.range V_new.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨s, rfl⟩
      have := s.isPrime
      have := (IsLocalRing.closedPoint ℂ).isPrime
      have hs : s = IsLocalRing.closedPoint ℂ := by
        apply PrimeSpectrum.ext
        rw [Ideal.eq_bot_of_prime s.asIdeal, Ideal.eq_bot_of_prime (IsLocalRing.closedPoint ℂ).asIdeal]
      rw [hs, hptW_p]; exact hp_Vnew
    let ptV : 𝐒 ⟶ V_new.toScheme := IsOpenImmersion.lift V_new.ι ptW.val hptW_in
    have hptV_fac : ptV ≫ V_new.ι = ptW.val := IsOpenImmersion.lift_fac _ _ _
    let ptR : {g : 𝐒 ⟶ Spec (CommRingCat.of R_idx) //
        g ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ R_idx)) = 𝟙 𝐒} :=
      ⟨ptV ≫ η_new ≫ ψ_idx.hom, by
        rw [Category.assoc, Category.assoc, hψ_idx_over]
        change ptV ≫ η_new ≫ Y₂.X.hom = 𝟙 𝐒
        rw [hη_new_over, ← Category.assoc, hptV_fac]
        exact ptW.property⟩
    have hcl := ((AlgebraicGeometry.pointEquivClosedPoint
      (Spec.map (CommRingCat.ofHom (algebraMap ℂ R_idx)))) ptR).2
    have hptR_eq : ptR.val (IsLocalRing.closedPoint ℂ) = yq_idx := by
      have h1 : ptV (IsLocalRing.closedPoint ℂ) = ⟨p, hp_Vnew⟩ :=
        V_new.ι.isOpenEmbedding.injective (by
          have := congrFun (congrArg (fun k => k.base) hptV_fac) (IsLocalRing.closedPoint ℂ)
          exact this.trans hptW_p)
      change (η_new ≫ ψ_idx.hom) (ptV (IsLocalRing.closedPoint ℂ)) = yq_idx
      rw [h1]
      exact congrArg ψ_idx.hom.base hη_new_p
    exact hptR_eq ▸ hcl
  have hdim_eq : topologicalKrullDim W₂.left = (Nat.card idx + m : ℕ) := by
    have h1 := Stacks.AlgebraicGeometry.topologicalKrullDim_eq_ringKrullDim_stalk_of_isIntegral
      ℂ W₂.left W₂.hom p hp
    have h2 : ringKrullDim (W₂.left.presheaf.stalk p) =
        ringKrullDim (V_new.toScheme.presheaf.stalk ⟨p, hp_Vnew⟩) :=
      (Stacks.AlgebraicGeometry.ringKrullDim_stalk_eq_of_etale V_new.ι ⟨p, hp_Vnew⟩).symm
    have h3 : ringKrullDim (V_new.toScheme.presheaf.stalk ⟨p, hp_Vnew⟩) =
        ringKrullDim ((Spec (CommRingCat.of R_idx)).presheaf.stalk yq_idx) := by
      have : Etale (η_new ≫ ψ_idx.hom) := inferInstance
      have hηp : (η_new ≫ ψ_idx.hom) ⟨p, hp_Vnew⟩ = yq_idx :=
        congrArg ψ_idx.hom.base hη_new_p
      rw [← hηp]
      exact Stacks.AlgebraicGeometry.ringKrullDim_stalk_eq_of_etale (η_new ≫ ψ_idx.hom) ⟨p, hp_Vnew⟩
    rw [h1, h2, h3, heP_dim yq_idx hyq_idx_cl]
  -- Step 8: Finite torus-translate cover of `Y₂` via `exists_finite_torus_translate_cover_of_open_nhd`!
  have hyq_zero : ∀ r : idx, MvPolynomial.X r ⊗ₜ[ℂ] (1 : T_alg) ∈
      (ψ_idx.hom (η_new ⟨p, hp_Vnew⟩)).asIdeal := fun r => by
    rw [hη_new_p]
    exact (hψ_idx_X r yq).mpr (hyq'_zero (eRay.symm r))
  have hyq_cl' : IsClosed ({ψ_idx.hom (η_new ⟨p, hp_Vnew⟩)} : Set _) := by
    rw [hη_new_p]; exact hyq_idx_cl
  let η_Y₂ : V_new.toScheme ⟶ Y₂.X.left := η_new
  have : Etale η_Y₂ := ‹Etale η_new›
  have htrans_cover := exists_finite_torus_translate_cover_of_open_nhd
    Y₂ idx m ψ_idx hψ_idx_over hψ_idx_torus η_Y₂ ⟨p, hp_Vnew⟩ hyq_cl' hyq_zero
  exact ⟨m, Y, j, hj, hqc, hT_sub, actionY, hmod, V_new, hV_new_le, hp_Vnew, η_new,
    ‹Etale η_new›, hη_new_fac, hη_new_over, hη_new_torus, hdim_eq, e, htorus_iff, hcoord_iff,
    htrans_cover⟩

/-- The product fan `Φ_A.prod Φ_T` for `𝔸(idx; 𝐒) ×_𝐒 𝔾ₘ^m` on the product lattice `i₁ × i₂` is
the single-cone fan of the regular cone `σ₀ = (ℝ≥0)^idx × {0}`, its realization is isomorphic over
`Spec ℂ` to `𝔸(idx; 𝐒) ×_𝐒 𝔾ₘ^m` compatibly with both projections, and the open torus chart
`U_⊥ ⟶ U_{σ₀}` maps onto the complement of the affine coordinate hyperplanes. -/
private theorem affineSpace_prod_torus_toric_model (idx : Type) [Fintype idx] (m : ℕ) :
    let i₁ : (idx → ℤ) →+ (idx → ℝ) := (Int.castAddHom ℝ).compLeft idx
    let i₂ : (Fin m → ℤ) →+ (Fin m → ℝ) := (Int.castAddHom ℝ).compLeft (Fin m)
    let hi₁ : TauCeti.Toric.IsIntegralLattice i₁ := TauCeti.Toric.isIntegralLattice_intCast_compLeft idx
    let hi₂ : TauCeti.Toric.IsIntegralLattice i₂ := TauCeti.Toric.isIntegralLattice_intCast_compLeft (Fin m)
    let i₀ := i₁.prodMap i₂
    let hi₀ : TauCeti.Toric.IsIntegralLattice i₀ := hi₁.prod hi₂
    let Φ_A := TauCeti.Toric.Fan.affineSpace (Pi.basisFun ℤ idx) hi₁
    let Φ_T := TauCeti.Toric.Fan.ofCone hi₂ (TauCeti.Toric.isToricCone_bot i₂)
    let σ₁_cone := TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ idx) hi₁
    let bot_cone : Φ_T.cones :=
      ⟨⊥, (TauCeti.Toric.Fan.mem_ofCone_cones hi₂ _).mpr (PointedCone.IsFaceOf.refl _)⟩
    let σ₀ : PointedCone ℝ ((idx → ℝ) × (Fin m → ℝ)) :=
      σ₁_cone.val.prod (⊥ : PointedCone ℝ (Fin m → ℝ))
    let σ₀_cone : (Φ_A.prod Φ_T).cones := Φ_A.prodCone Φ_T σ₁_cone bot_cone
    ∃ (hσ₀_reg : TauCeti.Toric.IsRegularCone i₀ σ₀)
      (e_ΦT : Φ_T.algebraicRealization ≅ (splitTorusOver 𝐒 (Fin m)).X.left)
      (eY₂_prod : (Φ_A.prod Φ_T).algebraicRealization ≅
        (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).left)
      (eChart_σ₀ : TauCeti.Toric.affineToricScheme hi₀ σ₀ ≅ (Φ_A.prod Φ_T).algebraicRealization),
      (Φ_A.prod Φ_T = TauCeti.Toric.Fan.ofCone hi₀ hσ₀_reg.toIsToricCone) ∧
      (e_ΦT.hom ≫ (splitTorusOver 𝐒 (Fin m)).X.hom = Φ_T.algebraicRealizationStructureMap) ∧
      (eChart_σ₀.hom = (Φ_A.prod Φ_T).affineToricChartι σ₀_cone) ∧
      (eY₂_prod.hom ≫ (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).hom =
        (Φ_A.prod Φ_T).algebraicRealizationStructureMap) ∧
      (eY₂_prod.hom ≫ (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left =
        (Φ_A.algebraicProdComparison Φ_T) ≫ pullback.fst _ _ ≫
          (TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ idx) hi₁).hom) ∧
      (eY₂_prod.hom ≫ (snd (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left =
        (Φ_A.algebraicProdComparison Φ_T) ≫ pullback.snd _ _ ≫ e_ΦT.hom) ∧
      (Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi₀
          (bot_isFaceOf_toric hσ₀_reg.toIsToricCone) ≫ eChart_σ₀.hom ≫ eY₂_prod.hom) =
        {w : (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).left |
          ∀ r : idx, (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left w ∉
            (𝔸(idx; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}}) := by
  classical
  intro i₁ i₂ hi₁ hi₂ i₀ hi₀ Φ_A Φ_T σ₁_cone bot_cone σ₀ σ₀_cone
  let fst_AT : (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).left ⟶ (𝔸(idx; 𝐒).asOver 𝐒).left :=
    (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left
  let snd_AT : (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).left ⟶
      (splitTorusOver 𝐒 (Fin m)).X.left :=
    (snd (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left
  have hσ₁_eq : σ₁_cone.val = PointedCone.positive ℝ (idx → ℝ) := by
    change TauCeti.Toric.projectiveSpaceCone (Pi.basisFun ℤ idx) i₁ {none}ᶜ = _
    rw [TauCeti.Toric.projectiveSpaceCone_compl_none]
    exact hull_range_basisFun_eq_positive
  let hσ₁_reg : TauCeti.Toric.IsRegularCone i₁ σ₁_cone.val :=
    TauCeti.Toric.isRegularCone_projectiveSpaceCone (Pi.basisFun ℤ idx) hi₁ (S := {none}ᶜ) (by simp)
  have hσ₀_reg : TauCeti.Toric.IsRegularCone i₀ σ₀ := by
    have hbot_reg : TauCeti.Toric.IsRegularCone i₂ (⊥ : PointedCone ℝ (Fin m → ℝ)) := by
      refine ⟨TauCeti.Toric.isToricCone_bot i₂, m, Pi.basisFun ℤ (Fin m),
        ⟨fun ρ => absurd (show False from by
          have hprim := TauCeti.Toric.isPrimitiveGenerator_primitiveGenerator hi₂ (TauCeti.Toric.isToricCone_bot i₂) ρ
          have hmem : i₂ (TauCeti.Toric.primitiveGenerator hi₂ (TauCeti.Toric.isToricCone_bot i₂) ρ) ∈ (⊥ : PointedCone ℝ (Fin m → ℝ)) :=
            ρ.val.isFaceOf.le hprim.mem
          have h0 : i₂ (TauCeti.Toric.primitiveGenerator hi₂ (TauCeti.Toric.isToricCone_bot i₂) ρ) = 0 := by simpa using hmem
          exact hprim.ne_zero (hi₂.injective (h0.trans (map_zero i₂).symm))) False.elim,
          fun ρ => by
            exfalso
            have hprim := TauCeti.Toric.isPrimitiveGenerator_primitiveGenerator hi₂ (TauCeti.Toric.isToricCone_bot i₂) ρ
            have hmem : i₂ (TauCeti.Toric.primitiveGenerator hi₂ (TauCeti.Toric.isToricCone_bot i₂) ρ) ∈ (⊥ : PointedCone ℝ (Fin m → ℝ)) :=
              ρ.val.isFaceOf.le hprim.mem
            have h0 : i₂ (TauCeti.Toric.primitiveGenerator hi₂ (TauCeti.Toric.isToricCone_bot i₂) ρ) = 0 := by simpa using hmem
            exact hprim.ne_zero (hi₂.injective (h0.trans (map_zero i₂).symm))⟩,
        ⟨fun ρ => by
          exfalso
          have hprim := TauCeti.Toric.isPrimitiveGenerator_primitiveGenerator hi₂ (TauCeti.Toric.isToricCone_bot i₂) ρ
          have hmem : i₂ (TauCeti.Toric.primitiveGenerator hi₂ (TauCeti.Toric.isToricCone_bot i₂) ρ) ∈ (⊥ : PointedCone ℝ (Fin m → ℝ)) :=
            ρ.val.isFaceOf.le hprim.mem
          have h0 : i₂ (TauCeti.Toric.primitiveGenerator hi₂ (TauCeti.Toric.isToricCone_bot i₂) ρ) = 0 := by simpa using hmem
          exact hprim.ne_zero (hi₂.injective (h0.trans (map_zero i₂).symm))⟩⟩
    exact hσ₁_reg.prod hbot_reg
  have hprod_eq_ofCone : Φ_A.prod Φ_T = TauCeti.Toric.Fan.ofCone hi₀ hσ₀_reg.toIsToricCone := by
    apply TauCeti.Toric.Fan.ext; ext τ
    rw [TauCeti.Toric.Fan.mem_prod_cones, TauCeti.Toric.Fan.mem_ofCone_cones]
    constructor
    · rintro ⟨τ₁, hτ₁, τ₂, hτ₂, rfl⟩
      have h1 : τ₁.IsFaceOf σ₁_cone.val := (TauCeti.Toric.Fan.mem_ofCone_cones hi₁ _).mp hτ₁
      have h2 : τ₂ = ⊥ := le_bot_iff.mp ((TauCeti.Toric.Fan.mem_ofCone_cones hi₂ _).mp hτ₂).le
      subst h2
      refine ⟨fun p hp => ⟨h1.le hp.1, hp.2⟩, fun {x y a} hx hy ha hxy =>
        ⟨h1.2 hx.1 hy.1 ha hxy.1, by simp [show x.2 = 0 by simpa using hx.2]⟩⟩
    · intro hτ
      have hτ_prod : τ = (PointedCone.map (LinearMap.fst ℝ (idx → ℝ) (Fin m → ℝ)) τ).prod
          (⊥ : PointedCone ℝ (Fin m → ℝ)) := by
        ext ⟨v₁, v₂⟩
        simp only [Submodule.mem_prod, PointedCone.mem_map, LinearMap.fst_apply, Submodule.mem_bot]
        constructor
        · intro hv
          have hv2 : v₂ = 0 := by simpa using (hτ.le hv).2
          exact ⟨⟨(v₁, v₂), hv, rfl⟩, hv2⟩
        · rintro ⟨⟨⟨u₁, u₂⟩, hu, rfl⟩, rfl⟩
          have hu2 : u₂ = 0 := by simpa using (hτ.le hu).2
          simpa [hu2] using hu
      refine ⟨PointedCone.map (LinearMap.fst ℝ (idx → ℝ) (Fin m → ℝ)) τ,
        (TauCeti.Toric.Fan.mem_ofCone_cones hi₁ _).mpr
          ⟨fun v hv => (hτ.le (x := (v, 0)) (by rw [hτ_prod]; exact ⟨hv, zero_mem _⟩)).1,
           fun {x y a} hx hy ha hxy => by
             have hmem : (x, (0 : Fin m → ℝ)) ∈ τ :=
               hτ.2 (x := (x, 0)) (y := (y, 0)) ⟨hx, zero_mem _⟩ ⟨hy, zero_mem _⟩ ha
                 (by rw [hτ_prod]; exact ⟨hxy, by simp⟩)
             rw [hτ_prod] at hmem
             exact hmem.1⟩,
        ⊥, (TauCeti.Toric.Fan.mem_ofCone_cones hi₂ _).mpr (PointedCone.IsFaceOf.refl _),
        hτ_prod⟩
  have hchart_σ₀_iso : IsIso ((Φ_A.prod Φ_T).affineToricChartι σ₀_cone) := by
    have haux : ∀ (Ψ : TauCeti.Toric.Fan i₀) (heq : Ψ = TauCeti.Toric.Fan.ofCone hi₀ hσ₀_reg.toIsToricCone)
        (τ : Ψ.cones) (hτ : τ.val = σ₀), IsIso (Ψ.affineToricChartι τ) := by
      rintro Ψ rfl ⟨τ, hτmem⟩ rfl
      exact TauCeti.Toric.Fan.isIso_affineToricChartι_ofCone hi₀ hσ₀_reg.toIsToricCone
    exact haux (Φ_A.prod Φ_T) hprod_eq_ofCone σ₀_cone rfl
  let eChart_σ₀ : TauCeti.Toric.affineToricScheme hi₀ σ₀ ≅ (Φ_A.prod Φ_T).algebraicRealization :=
    asIso ((Φ_A.prod Φ_T).affineToricChartι σ₀_cone)
  let eΦT_chart : TauCeti.Toric.affineToricScheme hi₂ ⊥ ≅ Φ_T.algebraicRealization :=
    asIso (Φ_T.affineToricChartι bot_cone)
  let eDual_m : TauCeti.Toric.dualSemigroup hi₂ (⊥ : PointedCone ℝ (Fin m → ℝ)) ≃+ (Fin m →₀ ℤ) :=
    { toFun := fun k => Finsupp.equivFunOnFinite.symm (fun j => k.1 (Pi.basisFun ℤ (Fin m) j))
      invFun := fun g => ⟨∑ j : Fin m, g j • (Pi.basisFun ℤ (Fin m) |>.coord j).toAddMonoidHom,
        by rw [TauCeti.Toric.dualSemigroup_bot]; exact AddSubmonoid.mem_top _⟩
      left_inv := fun k => Subtype.ext (AddMonoidHom.ext fun v => by
        rw [AddMonoidHom.finsetSum_apply]
        conv_rhs => rw [← (Pi.basisFun ℤ (Fin m)).sum_repr v]
        rw [map_sum]
        apply Finset.sum_congr rfl; intro j _
        simp only [AddMonoidHom.smul_apply, map_zsmul, smul_eq_mul,
          Finsupp.equivFunOnFinite_symm_apply_apply]
        rw [mul_comm]; rfl)
      right_inv := fun g => by
        ext j
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, AddMonoidHom.finsetSum_apply,
          AddMonoidHom.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      map_add' := fun k₁ k₂ => by ext j; simp }
  let eRing_m : TauCeti.Toric.affineCoordinateRing hi₂ ⊥ ≃ₐ[ℂ]
      MonoidAlgebra ℂ (Multiplicative (Fin m →₀ ℤ)) :=
    MonoidAlgebra.domCongr ℂ ℂ eDual_m.toMultiplicative
  let eSpec_m : TauCeti.Toric.affineToricScheme hi₂ ⊥ ≅
      Spec (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative (Fin m →₀ ℤ)))) :=
    { hom := Spec.map (CommRingCat.ofHom eRing_m.symm.toRingHom)
      inv := Spec.map (CommRingCat.ofHom eRing_m.toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp]
        have : eRing_m.symm.toRingHom.comp eRing_m.toRingHom = RingHom.id _ :=
          RingHom.ext fun x => eRing_m.symm_apply_apply x
        rw [show CommRingCat.ofHom eRing_m.toRingHom ≫ CommRingCat.ofHom eRing_m.symm.toRingHom =
            CommRingCat.ofHom (eRing_m.symm.toRingHom.comp eRing_m.toRingHom) from rfl, this]
        exact Spec.map_id _
      inv_hom_id := by
        rw [← Spec.map_comp]
        have : eRing_m.toRingHom.comp eRing_m.symm.toRingHom = RingHom.id _ :=
          RingHom.ext fun x => eRing_m.apply_symm_apply x
        rw [show CommRingCat.ofHom eRing_m.symm.toRingHom ≫ CommRingCat.ofHom eRing_m.toRingHom =
            CommRingCat.ofHom (eRing_m.toRingHom.comp eRing_m.symm.toRingHom) from rfl, this]
        exact Spec.map_id _ }
  let eT_grp_m : (splitTorusOver 𝐒 (Fin m)).X.left ≅
      Spec (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative (Fin m →₀ ℤ)))) :=
    ((Over.forget 𝐒).mapIso ((Grp.forget (Over 𝐒)).mapIso (splitTorusOverSpecIso ℂ (Fin m)))) ≪≫
      eqToIso (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ (TauCeti.SplitTorus.characterGroup (Fin m)))
  let e_ΦT : Φ_T.algebraicRealization ≅ (splitTorusOver 𝐒 (Fin m)).X.left :=
    eΦT_chart.symm ≪≫ eSpec_m ≪≫ eT_grp_m.symm
  have he_ΦT_over : e_ΦT.hom ≫ (splitTorusOver 𝐒 (Fin m)).X.hom = Φ_T.algebraicRealizationStructureMap := by
    have heT_m_over : eT_grp_m.inv ≫ (splitTorusOver 𝐒 (Fin m)).X.hom =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative (Fin m →₀ ℤ))))) := by
      have haux : ∀ (H₁ H₂ : Grp (Over 𝐒)) (_ : H₁ = H₂)
          (A : CommRingCat) (pf : H₁.X.left = Spec A) (pf' : H₂.X.left = Spec A)
          (f : Spec A ⟶ 𝐒),
          eqToHom pf' ≫ f = H₂.X.hom → eqToHom pf ≫ f = H₁.X.hom := by
        rintro H₁ _ rfl A pf pf' f hf; exact hf
      have he2 : eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin m))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative (Fin m →₀ ℤ))))) =
          (TauCeti.SplitTorus.groupScheme ℂ (Fin m)).X.hom :=
        haux _ _ (TauCeti.DiagonalizableGroup.groupScheme_def ℂ (TauCeti.SplitTorus.characterGroup (Fin m)))
          _ _ _ _ (TauCeti.hopfSpec_obj_X_hom ℂ (TauCeti.DiagonalizableGroup.coordinateRing ℂ
            (TauCeti.SplitTorus.characterGroup (Fin m))).obj).symm
      calc eT_grp_m.inv ≫ (splitTorusOver 𝐒 (Fin m)).X.hom
          = eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
              (TauCeti.SplitTorus.characterGroup (Fin m))).symm ≫
            (((Over.forget 𝐒).mapIso ((Grp.forget (Over 𝐒)).mapIso (splitTorusOverSpecIso ℂ (Fin m)))).inv ≫
              (splitTorusOver 𝐒 (Fin m)).X.hom) := by
            exact Category.assoc _ _ _
        _ = eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
              (TauCeti.SplitTorus.characterGroup (Fin m))).symm ≫
            (TauCeti.SplitTorus.groupScheme ℂ (Fin m)).X.hom := by
            congr 1; exact Over.w ((Grp.forget (Over 𝐒)).map (splitTorusOverSpecIso ℂ (Fin m)).inv)
        _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ (MonoidAlgebra ℂ (Multiplicative (Fin m →₀ ℤ))))) := by
            rw [← he2, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    apply (cancel_epi eΦT_chart.hom).mp
    calc eΦT_chart.hom ≫ e_ΦT.hom ≫ (splitTorusOver 𝐒 (Fin m)).X.hom
        = eSpec_m.hom ≫ eT_grp_m.inv ≫ (splitTorusOver 𝐒 (Fin m)).X.hom := by
          simp only [e_ΦT, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
      _ = eSpec_m.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ _)) := by rw [heT_m_over]
      _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₂ ⊥))) := by
          simp only [eSpec_m, ← Spec.map_comp]; congr 1; apply CommRingCat.hom_ext
          apply RingHom.ext; exact eRing_m.symm.commutes
      _ = eΦT_chart.hom ≫ Φ_T.algebraicRealizationStructureMap :=
          (Φ_T.affineToricChartι_comp_algebraicRealizationStructureMap bot_cone).symm
  let e_ΦA₀ : Φ_A.algebraicRealization ≅ 𝔸(idx; 𝐒) :=
    TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ idx) hi₁
  have he_ΦA_over₀ : e_ΦA₀.hom ≫ (𝔸(idx; 𝐒).asOver 𝐒).hom = Φ_A.algebraicRealizationStructureMap :=
    (Scheme.Hom.isOver_iff (S := 𝐒) (f := e_ΦA₀.hom)).mp inferInstance
  let e_ΦA : Φ_A.algebraicRealization ≅ (𝔸(idx; 𝐒).asOver 𝐒).left := e_ΦA₀
  have he_ΦA_over : e_ΦA.hom ≫ (𝔸(idx; 𝐒).asOver 𝐒).hom = Φ_A.algebraicRealizationStructureMap :=
    he_ΦA_over₀
  have he_ΦA_inv : e_ΦA.inv ≫ Φ_A.algebraicRealizationStructureMap = (𝔸(idx; 𝐒).asOver 𝐒).hom := by
    rw [← he_ΦA_over, Iso.inv_hom_id_assoc]
  have he_ΦT_inv : e_ΦT.inv ≫ Φ_T.algebraicRealizationStructureMap = (splitTorusOver 𝐒 (Fin m)).X.hom := by
    rw [← he_ΦT_over, Iso.inv_hom_id_assoc]
  have hpb_AT := isPullback_overTensor (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X
  let pbIso_AT : pullback Φ_A.algebraicRealizationStructureMap Φ_T.algebraicRealizationStructureMap ≅
      pullback (𝔸(idx; 𝐒).asOver 𝐒).hom (splitTorusOver 𝐒 (Fin m)).X.hom :=
    { hom := pullback.lift (pullback.fst _ _ ≫ e_ΦA.hom) (pullback.snd _ _ ≫ e_ΦT.hom) (by
        calc (pullback.fst _ _ ≫ e_ΦA.hom) ≫ (𝔸(idx; 𝐒).asOver 𝐒).hom
            = pullback.fst _ _ ≫ (e_ΦA.hom ≫ (𝔸(idx; 𝐒).asOver 𝐒).hom) := Category.assoc _ _ _
          _ = pullback.fst _ _ ≫ Φ_A.algebraicRealizationStructureMap := by rw [he_ΦA_over]
          _ = pullback.snd _ _ ≫ Φ_T.algebraicRealizationStructureMap := pullback.condition
          _ = pullback.snd _ _ ≫ (e_ΦT.hom ≫ (splitTorusOver 𝐒 (Fin m)).X.hom) := by rw [← he_ΦT_over]
          _ = (pullback.snd _ _ ≫ e_ΦT.hom) ≫ (splitTorusOver 𝐒 (Fin m)).X.hom := (Category.assoc _ _ _).symm)
      inv := pullback.lift (pullback.fst _ _ ≫ e_ΦA.inv) (pullback.snd _ _ ≫ e_ΦT.inv) (by
        rw [Category.assoc, Category.assoc, he_ΦA_inv, he_ΦT_inv, pullback.condition])
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp, pullback.lift_fst_assoc,
            Category.assoc, Iso.hom_inv_id, Category.comp_id]
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp, pullback.lift_snd_assoc,
            Category.assoc, Iso.hom_inv_id, Category.comp_id]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp, pullback.lift_fst_assoc,
            Category.assoc, Iso.inv_hom_id, Category.comp_id]
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp, pullback.lift_snd_assoc,
            Category.assoc, Iso.inv_hom_id, Category.comp_id] }
  let eY₂_prod : (Φ_A.prod Φ_T).algebraicRealization ≅
      (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).left :=
    (Φ_A.algebraicProdIso Φ_T) ≪≫ pbIso_AT ≪≫ hpb_AT.isoPullback.symm
  have hprod_fst : eY₂_prod.hom ≫ fst_AT =
      (Φ_A.algebraicProdComparison Φ_T) ≫ pullback.fst _ _ ≫ e_ΦA.hom := by
    simp only [eY₂_prod, Iso.trans_hom, Iso.symm_hom, TauCeti.Toric.Fan.algebraicProdIso_hom, Category.assoc]
    rw [show hpb_AT.isoPullback.inv ≫ fst_AT = pullback.fst _ _ from
      (Iso.inv_comp_eq hpb_AT.isoPullback).mpr (IsPullback.isoPullback_hom_fst hpb_AT).symm]
    exact congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)
  have hprod_snd : eY₂_prod.hom ≫ snd_AT =
      (Φ_A.algebraicProdComparison Φ_T) ≫ pullback.snd _ _ ≫ e_ΦT.hom := by
    simp only [eY₂_prod, Iso.trans_hom, Iso.symm_hom, TauCeti.Toric.Fan.algebraicProdIso_hom, Category.assoc]
    rw [show hpb_AT.isoPullback.inv ≫ snd_AT = pullback.snd _ _ from
      (Iso.inv_comp_eq hpb_AT.isoPullback).mpr (IsPullback.isoPullback_hom_snd hpb_AT).symm]
    exact congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)
  have hprod_over : eY₂_prod.hom ≫ (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).hom =
      (Φ_A.prod Φ_T).algebraicRealizationStructureMap := by
    have hhom : (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).hom =
        fst_AT ≫ (𝔸(idx; 𝐒).asOver 𝐒).hom :=
      (Over.w (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X)).symm
    rw [hhom]
    calc eY₂_prod.hom ≫ fst_AT ≫ (𝔸(idx; 𝐒).asOver 𝐒).hom
        = (eY₂_prod.hom ≫ fst_AT) ≫ (𝔸(idx; 𝐒).asOver 𝐒).hom := (Category.assoc _ _ _).symm
      _ = ((Φ_A.algebraicProdComparison Φ_T) ≫ pullback.fst _ _ ≫ e_ΦA.hom) ≫
            (𝔸(idx; 𝐒).asOver 𝐒).hom := congrArg (· ≫ (𝔸(idx; 𝐒).asOver 𝐒).hom) hprod_fst
      _ = (Φ_A.algebraicProdComparison Φ_T) ≫ pullback.fst _ _ ≫
            (e_ΦA.hom ≫ (𝔸(idx; 𝐒).asOver 𝐒).hom) := by simp only [Category.assoc]
      _ = ((Φ_A.algebraicProdComparison Φ_T) ≫ pullback.fst _ _) ≫
            Φ_A.algebraicRealizationStructureMap := by rw [he_ΦA_over, Category.assoc]
      _ = (TauCeti.Toric.FanHom.fst Φ_A Φ_T).algebraicMap ≫ Φ_A.algebraicRealizationStructureMap := by
            rw [TauCeti.Toric.Fan.algebraicProdComparison_fst]
      _ = (Φ_A.prod Φ_T).algebraicRealizationStructureMap :=
            TauCeti.Toric.FanHom.algebraicMap_comp_algebraicRealizationStructureMap
              (TauCeti.Toric.FanHom.fst Φ_A Φ_T)
  have hbot_range_model : Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi₀
      (bot_isFaceOf_toric hσ₀_reg.toIsToricCone) ≫ eChart_σ₀.hom ≫ eY₂_prod.hom) =
      {w : (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).left |
        ∀ r : idx, fst_AT w ∉ (𝔸(idx; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}} := by
    let f_bot₀ := TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₀_reg.toIsToricCone)
    let bA := Pi.basisFun ℤ idx
    let c_char : idx → TauCeti.Toric.dualSemigroup hi₀ σ₀ := fun r =>
      ⟨(bA.coord r).toAddMonoidHom.comp (AddMonoidHom.fst (idx → ℤ) (Fin m → ℤ)),
        (TauCeti.Toric.mem_dualSemigroup hi₀ _).mpr fun v hv => by
          have hv1 : v.1 ∈ PointedCone.positive ℝ (idx → ℝ) := hσ₁_eq ▸ hv.1
          have hval : hi₀.realCharacter ((bA.coord r).toAddMonoidHom.comp
              (AddMonoidHom.fst (idx → ℤ) (Fin m → ℤ))) v = v.1 r := by
            let B₀ := hi₀.isBaseChange.basis ((Pi.basisFun ℤ idx).prod (Pi.basisFun ℤ (Fin m)))
            have hlin : hi₀.realCharacter ((bA.coord r).toAddMonoidHom.comp
                (AddMonoidHom.fst (idx → ℤ) (Fin m → ℤ))) =
                (LinearMap.proj r).comp (LinearMap.fst ℝ (idx → ℝ) (Fin m → ℝ)) := by
              apply B₀.ext; intro k
              rw [hi₀.isBaseChange.basis_apply, Module.Basis.prod_apply]
              cases k with
              | inl r' =>
                change hi₀.realCharacter _ (i₀ (bA r', 0)) =
                  (LinearMap.proj (R := ℝ) r) ((LinearMap.fst ℝ (idx → ℝ) (Fin m → ℝ)) (i₀ (bA r', 0)))
                rw [hi₀.realCharacter_apply]
                simp [bA, Pi.basisFun_apply, i₀, i₁]
              | inr j =>
                change hi₀.realCharacter _ (i₀ (0, Pi.basisFun ℤ (Fin m) j)) =
                  (LinearMap.proj (R := ℝ) r) ((LinearMap.fst ℝ (idx → ℝ) (Fin m → ℝ)) (i₀ (0, Pi.basisFun ℤ (Fin m) j)))
                rw [hi₀.realCharacter_apply]
                simp [i₀, i₁]
            exact LinearMap.congr_fun hlin v
          rw [hval]
          exact (PointedCone.mem_positive ℝ (idx → ℝ)).mp hv1 r⟩
    have hcoord_pull : ∀ r : idx,
        (eChart_σ₀.hom ≫ eY₂_prod.hom ≫ fst_AT).appTop (AffineSpace.coord 𝐒 r) =
        (Scheme.ΓSpecIso (CommRingCat.of (TauCeti.Toric.affineCoordinateRing hi₀ σ₀))).inv
          (MonoidAlgebra.single (ofAdd (c_char r)) (1 : ℂ)) := by
      intro r
      let ψ_fst := TauCeti.Toric.FanHom.fst Φ_A Φ_T
      have hmaps_fst : Set.MapsTo ψ_fst.realMap (σ₀_cone.val : Set _) (σ₁_cone.val : Set _) :=
        fun _ hv => by rw [TauCeti.Toric.FanHom.fst_realMap]; exact hv.1
      have hcomp_fst : eChart_σ₀.hom ≫ eY₂_prod.hom ≫ fst_AT =
          TauCeti.Toric.affineToricSchemeMap hi₀ hi₁ ψ_fst.latticeMap ψ_fst.realMap
            ψ_fst.map_lattice hmaps_fst ≫ (Φ_A.affineToricChartι σ₁_cone ≫ e_ΦA.hom) := by
        have h1 : eY₂_prod.hom ≫ fst_AT = ψ_fst.algebraicMap ≫ e_ΦA.hom := by
          rw [hprod_fst, ← Category.assoc, TauCeti.Toric.Fan.algebraicProdComparison_fst]
        rw [h1, ← Category.assoc]
        have h2 := TauCeti.Toric.FanHom.affineToricChartι_comp_algebraicMap_of_mapsTo
          ψ_fst σ₀_cone σ₁_cone hmaps_fst
        exact congrArg (· ≫ e_ΦA.hom) h2
      rw [hcomp_fst, Scheme.Hom.comp_appTop]
      change (TauCeti.Toric.affineToricSchemeMap hi₀ hi₁ ψ_fst.latticeMap ψ_fst.realMap
          ψ_fst.map_lattice hmaps_fst).appTop
        ((Φ_A.affineToricChartι σ₁_cone ≫ e_ΦA.hom).appTop (AffineSpace.coord 𝐒 r)) = _
      rw [show (Φ_A.affineToricChartι σ₁_cone ≫ e_ΦA.hom).appTop (AffineSpace.coord 𝐒 r) =
            (Scheme.ΓSpecIso (CommRingCat.of (TauCeti.Toric.affineCoordinateRing hi₁ σ₁_cone.val))).inv
              (MonoidAlgebra.single (ofAdd ⟨(bA.coord r).toAddMonoidHom,
                TauCeti.Toric.Fan.coord_mem_dualSemigroup_affineSpace bA hi₁ r σ₁_cone⟩) (1 : ℂ)) from
            TauCeti.Toric.Fan.affineToricChartι_comp_affineSpaceAlgebraicIso_hom_appTop_coord
              (Pi.basisFun ℤ idx) hi₁ r,
        TauCeti.Toric.affineToricSchemeMap_def]
      have hnat := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (TauCeti.Toric.affineCoordinateRingMap hi₀ hi₁
          ψ_fst.latticeMap ψ_fst.realMap ψ_fst.map_lattice hmaps_fst).toRingHom))
        (MonoidAlgebra.single (ofAdd ⟨(bA.coord r).toAddMonoidHom,
          TauCeti.Toric.Fan.coord_mem_dualSemigroup_affineSpace bA hi₁ r σ₁_cone⟩) (1 : ℂ))
      refine hnat.symm.trans ?_
      change (Scheme.ΓSpecIso (CommRingCat.of (TauCeti.Toric.affineCoordinateRing hi₀ σ₀))).inv
        ((TauCeti.Toric.affineCoordinateRingMap hi₀ hi₁ ψ_fst.latticeMap ψ_fst.realMap
          ψ_fst.map_lattice hmaps_fst) _) = _
      congr 1
      rw [TauCeti.Toric.affineCoordinateRingMap_single]
      congr 2
      apply Subtype.ext; ext x
      rw [TauCeti.Toric.dualSemigroupMap_apply]
      change (bA.coord r) (ψ_fst.latticeMap x) = (bA.coord r) x.1
      rw [TauCeti.Toric.FanHom.fst_latticeMap]; rfl
    have hzl_σ₀ : ∀ (r : idx) (z : TauCeti.Toric.affineToricScheme hi₀ σ₀),
        (eChart_σ₀.hom ≫ eY₂_prod.hom ≫ fst_AT) z ∈
          (𝔸(idx; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
        MonoidAlgebra.single (ofAdd (c_char r)) (1 : ℂ) ∈ z.asIdeal := fun r z => by
      let φ : TauCeti.Toric.affineToricScheme hi₀ σ₀ ⟶ 𝔸(idx; 𝐒) :=
        eChart_σ₀.hom ≫ eY₂_prod.hom ≫ fst_AT
      change φ z ∈ (𝔸(idx; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔ _
      rw [Scheme.mem_zeroLocus_iff]
      simp only [Set.mem_singleton_iff, forall_eq]
      rw [Scheme.mem_basicOpen (𝔸(idx; 𝐒)) _ (φ z) trivial]
      have hger : (TauCeti.Toric.affineToricScheme hi₀ σ₀).presheaf.germ ⊤ z trivial (φ.appTop (AffineSpace.coord 𝐒 r)) =
          (φ.stalkMap z).hom ((𝔸(idx; 𝐒)).presheaf.germ ⊤ (φ z) trivial (AffineSpace.coord 𝐒 r)) :=
        (Scheme.Hom.germ_stalkMap_apply φ ⊤ z trivial (AffineSpace.coord 𝐒 r)).symm
      rw [← isUnit_map_iff (φ.stalkMap z).hom, ← hger,
        show φ.appTop (AffineSpace.coord 𝐒 r) = _ from hcoord_pull r,
        ← Scheme.mem_basicOpen (TauCeti.Toric.affineToricScheme hi₀ σ₀) _ z trivial,
        mem_basicOpen_spec_ΓSpecIso_inv_iff, not_not]
    have hbot_range : Set.range f_bot₀ =
        {z : TauCeti.Toric.affineToricScheme hi₀ σ₀ |
          ∀ r : idx, MonoidAlgebra.single (ofAdd (c_char r)) (1 : ℂ) ∉ z.asIdeal} := by
      let m_sum : TauCeti.Toric.dualSemigroup hi₀ σ₀ := ∑ r : idx, c_char r
      have hprod_c : MonoidAlgebra.single (ofAdd m_sum) (1 : ℂ) =
          ∏ r : idx, MonoidAlgebra.single (ofAdd (c_char r)) (1 : ℂ) := by
        have hpr : ∀ s : Finset idx,
            MonoidAlgebra.single (ofAdd (∑ r ∈ s, c_char r)) (1 : ℂ) =
            ∏ r ∈ s, MonoidAlgebra.single (ofAdd (c_char r)) (1 : ℂ) := by
          intro s
          induction s using Finset.induction with
          | empty => simp [MonoidAlgebra.one_def]
          | insert r s hr ih =>
            rw [Finset.sum_insert hr, Finset.prod_insert hr, ← ih, ofAdd_add,
              MonoidAlgebra.single_mul_single, one_mul]
        exact hpr Finset.univ
      let faceMap := TauCeti.Toric.faceAffineCoordinateRingMap hi₀ (bot_isFaceOf_toric hσ₀_reg.toIsToricCone)
      let : Algebra (TauCeti.Toric.affineCoordinateRing hi₀ σ₀)
          (TauCeti.Toric.affineCoordinateRing hi₀ ⊥) := faceMap.toRingHom.toAlgebra
      have hface_inj : Function.Injective faceMap := by
        intro x y hxy; ext g; obtain ⟨k, rfl⟩ := ofAdd.surjective g
        let k_bot : TauCeti.Toric.dualSemigroup hi₀ ⊥ :=
          ⟨k.1, TauCeti.Toric.dualSemigroup_anti hi₀ (bot_isFaceOf_toric hσ₀_reg.toIsToricCone).le k.2⟩
        have hcoeff_eq : ∀ q : TauCeti.Toric.affineCoordinateRing hi₀ σ₀,
            (faceMap q).coeff (ofAdd k_bot) = q.coeff (ofAdd k) := fun q => by
          induction q using MonoidAlgebra.induction_linear with
          | zero => simp
          | add a b ha hb => simp [map_add, ha, hb]
          | single g' a =>
            obtain ⟨k', rfl⟩ := ofAdd.surjective g'
            rw [TauCeti.Toric.faceAffineCoordinateRingMap_single, MonoidAlgebra.coeff_single,
              MonoidAlgebra.coeff_single]
            by_cases hkk : k' = k
            · subst hkk; simp [k_bot]
            · have hne1 : ofAdd k ≠ ofAdd k' := fun h => hkk (ofAdd.injective h).symm
              have hne2 : ofAdd k_bot ≠ ofAdd (⟨k'.1, TauCeti.Toric.dualSemigroup_anti hi₀
                  (bot_isFaceOf_toric hσ₀_reg.toIsToricCone).le k'.2⟩ :
                  TauCeti.Toric.dualSemigroup hi₀ ⊥) :=
                fun h => hkk (Subtype.ext (congrArg Subtype.val (ofAdd.injective h)).symm)
              rw [Finsupp.single_eq_of_ne hne2, Finsupp.single_eq_of_ne hne1]
        have hc := congrArg (fun q : TauCeti.Toric.affineCoordinateRing hi₀ ⊥ => q.coeff (ofAdd k_bot)) hxy
        rwa [hcoeff_eq, hcoeff_eq] at hc
      have hloc : IsLocalization.Away (MonoidAlgebra.single (ofAdd m_sum) (1 : ℂ))
          (TauCeti.Toric.affineCoordinateRing hi₀ ⊥) := by
        refine IsLocalization.Away.mk (MonoidAlgebra.single (ofAdd m_sum) (1 : ℂ)) ?_ ?_
          (fun a b hab => ⟨0, by simp [hface_inj hab]⟩)
        · change IsUnit (faceMap (MonoidAlgebra.single (ofAdd m_sum) (1 : ℂ)))
          rw [TauCeti.Toric.faceAffineCoordinateRingMap_single]
          exact isUnit_iff_exists_inv.mpr
            ⟨MonoidAlgebra.single (ofAdd (⟨-m_sum.1, by rw [TauCeti.Toric.dualSemigroup_bot]; exact AddSubmonoid.mem_top _⟩ :
              TauCeti.Toric.dualSemigroup hi₀ ⊥)) (1 : ℂ), by
              rw [MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add]
              convert MonoidAlgebra.one_def.symm
              rw [← ofAdd_zero]
              exact congrArg ofAdd (Subtype.ext (add_neg_cancel m_sum.1))⟩
        · intro s
          induction s using MonoidAlgebra.induction_linear with
          | zero => exact ⟨0, 0, by simp⟩
          | add s₁ s₂ ih₁ ih₂ =>
            obtain ⟨k₁, a₁, h₁⟩ := ih₁; obtain ⟨k₂, a₂, h₂⟩ := ih₂
            refine ⟨k₁ + k₂, a₁ * (MonoidAlgebra.single (ofAdd m_sum) 1) ^ k₂ +
                a₂ * (MonoidAlgebra.single (ofAdd m_sum) 1) ^ k₁, ?_⟩
            rw [add_mul, map_add, map_mul, map_mul, map_pow, map_pow, pow_add, ← mul_assoc, h₁,
              mul_comm ((algebraMap _ _ (MonoidAlgebra.single (ofAdd m_sum) 1)) ^ k₁), ← mul_assoc, h₂]
          | single g a =>
            obtain ⟨k, rfl⟩ := ofAdd.surjective g
            let n : ℕ := ∑ r : idx, (- k.1 (bA r, 0)).toNat
            have hmem : k.1 + n • m_sum.1 ∈ TauCeti.Toric.dualSemigroup hi₀ σ₀ := by
              rw [TauCeti.Toric.mem_dualSemigroup]
              intro v hv
              have hv1 : v.1 ∈ PointedCone.positive ℝ (idx → ℝ) := hσ₁_eq ▸ hv.1
              have hv2 : v.2 = 0 := by simpa using hv.2
              have hv_eq : v = ∑ r : idx, v.1 r • i₀ (bA r, 0) := by
                apply Prod.ext
                · rw [Prod.fst_sum]; ext r'
                  simp [Finset.sum_apply, bA, Pi.basisFun_apply, Pi.single_apply, i₀, i₁]
                · rw [hv2, Prod.snd_sum]; simp [i₀, i₂]
              rw [hv_eq, map_sum]
              refine Finset.sum_nonneg fun r _ => ?_
              rw [map_smul, smul_eq_mul, hi₀.realCharacter_apply]
              refine mul_nonneg ((PointedCone.mem_positive ℝ (idx → ℝ)).mp hv1 r) ?_
              have hm_r : m_sum.1 (bA r, 0) = 1 := by
                rw [show m_sum.1 = ∑ r' : idx, (c_char r').1 from AddSubmonoid.coe_finsetSum _ _ _]
                rw [AddMonoidHom.finsetSum_apply, Finset.sum_eq_single r]
                · simp [c_char]
                · intro r' _ hne; simp [c_char, hne]
                · intro h; exact absurd (Finset.mem_univ r) h
              rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, hm_r, nsmul_eq_mul, mul_one]
              have hle : (- k.1 (bA r, 0)).toNat ≤ n :=
                Finset.single_le_sum (f := fun r => (- k.1 (bA r, 0)).toNat)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
              have : (0 : ℤ) ≤ k.1 (bA r, 0) + (n : ℤ) := by omega
              exact_mod_cast this
            refine ⟨n, MonoidAlgebra.single (ofAdd ⟨k.1 + n • m_sum.1, hmem⟩) a, ?_⟩
            have hpow : (MonoidAlgebra.single (ofAdd m_sum) (1 : ℂ)) ^ n =
                MonoidAlgebra.single (ofAdd (n • m_sum)) (1 : ℂ) := by
              induction n with
              | zero => simp [MonoidAlgebra.one_def]
              | succ r ihr =>
                rw [pow_succ, ihr, MonoidAlgebra.single_mul_single, one_mul, ← ofAdd_add, succ_nsmul]
            change MonoidAlgebra.single (ofAdd k) a * (faceMap (MonoidAlgebra.single (ofAdd m_sum) 1)) ^ n =
                faceMap (MonoidAlgebra.single (ofAdd ⟨k.1 + n • m_sum.1, hmem⟩) a)
            rw [← map_pow, hpow, TauCeti.Toric.faceAffineCoordinateRingMap_single,
              TauCeti.Toric.faceAffineCoordinateRingMap_single,
              MonoidAlgebra.single_mul_single, mul_one, ← ofAdd_add]
            rfl
      rw [show f_bot₀ = Spec.map (CommRingCat.ofHom faceMap.toRingHom) from
        TauCeti.Toric.faceAffineToricSchemeMap_def hi₀ _]
      change Set.range (PrimeSpectrum.comap (algebraMap _ _)) = _
      rw [PrimeSpectrum.localization_away_comap_range _ (MonoidAlgebra.single (ofAdd m_sum) (1 : ℂ))]
      ext z
      change MonoidAlgebra.single (ofAdd m_sum) (1 : ℂ) ∉ z.asIdeal ↔
        ∀ r : idx, MonoidAlgebra.single (ofAdd (c_char r)) (1 : ℂ) ∉ z.asIdeal
      rw [hprod_c, z.isPrime.prod_mem_iff]
      simp
    ext w
    constructor
    · rintro ⟨t, rfl⟩ r hr
      have hr' : (eChart_σ₀.hom ≫ eY₂_prod.hom ≫ fst_AT) (f_bot₀ t) ∈
          (𝔸(idx; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} := hr
      rw [hzl_σ₀ r] at hr'
      have ht_mem : f_bot₀ t ∈ Set.range f_bot₀ := ⟨t, rfl⟩
      rw [hbot_range] at ht_mem
      exact ht_mem r hr'
    · intro hw
      let z : TauCeti.Toric.affineToricScheme hi₀ σ₀ := (eChart_σ₀ ≪≫ eY₂_prod).inv w
      have hz_mem : z ∈ Set.range f_bot₀ := by
        rw [hbot_range]
        intro r hr
        have h1 : (eChart_σ₀.hom ≫ eY₂_prod.hom ≫ fst_AT) z = fst_AT w := by
          have h2 := congrFun (congrArg (fun k => k.base) (eChart_σ₀ ≪≫ eY₂_prod).inv_hom_id) w
          exact congrArg fst_AT.base h2
        exact hw r (h1 ▸ (hzl_σ₀ r z).mpr hr)
      obtain ⟨t, ht⟩ := hz_mem
      refine ⟨t, ?_⟩
      change (eChart_σ₀ ≪≫ eY₂_prod).hom (f_bot₀ t) = w
      rw [ht]
      exact congrFun (congrArg (fun k => k.base) (eChart_σ₀ ≪≫ eY₂_prod).inv_hom_id) w
  exact ⟨hσ₀_reg, e_ΦT, eY₂_prod, eChart_σ₀, hprod_eq_ofCone, he_ΦT_over, rfl, hprod_over, hprod_fst, hprod_snd,
    hbot_range_model⟩

/-- Pulling back a toric morphism `τ : X₁ ⟶ X₂` along a `T₂`-invariant open subscheme `j₂ : Y₂ ⟶ X₂`
that is covered by finitely many torus translates of an étale chart `η_new : V_new ⟶ Y₂` yields a
`T₁`-invariant open toric subvariety `Z₁ = τ⁻¹(Y₂)` with proper toric morphism `τ_Y : Z₁ ⟶ Y₂`,
regular local stalks on `Z₁`, and a pullback square with `f ∣_ V_new`. -/
private theorem pullback_toric_chart_proper_and_regular
    {W₁ W₂ : Over 𝐒} [Smooth W₁.hom]
    (f : W₁ ⟶ W₂) [IsProper f.left]
    (V₁ : W₁.left.Opens) (V₂ : W₂.left.Opens)
    (hV_pre : (V₁ : Set W₁.left) = f.left ⁻¹' (V₂ : Set W₂.left))
    (f_restrict : V₁.toScheme ⟶ V₂.toScheme)
    (hf_res : V₁.ι ≫ f.left = f_restrict ≫ V₂.ι)
    (X₁ X₂ : ToricVarietyOver 𝐒)
    (τ : X₁.X ⟶ X₂.X)
    (gX : (splitTorusOver 𝐒 (ULift (Fin X₁.rank))).X ≅
      (splitTorusOver 𝐒 (ULift (Fin X₂.rank))).X)
    (hgX_emb : X₁.embedding ≫ τ = gX.hom ≫ X₂.embedding)
    (hgX_act : (gX.hom ⊗ₘ τ) ≫ X₂.action.smul = X₁.action.smul ≫ τ)
    (η₁ : V₁.toScheme ⟶ X₁.X.left) (η₂ : V₂.toScheme ⟶ X₂.X.left)
    (hpb : IsPullback η₁ f_restrict τ.left η₂)
    (Y_sch : Scheme) (j₂ : Y_sch ⟶ X₂.X.left) [IsOpenImmersion j₂]
    [QuasiCompact (j₂ ≫ X₂.X.hom)]
    (hT₂_sub : Set.range X₂.embedding.left ⊆ Set.range j₂)
    (actionY₂ : ModObj (splitTorusOver 𝐒 (ULift (Fin X₂.rank))).X (Over.mk (j₂ ≫ X₂.X.hom)))
    (hmod₂ : letI := actionY₂; letI := X₂.action;
      IsModHom (splitTorusOver 𝐒 (ULift (Fin X₂.rank))).X
        (Over.homMk j₂ rfl : Over.mk (j₂ ≫ X₂.X.hom) ⟶ X₂.X))
    (V_new : W₂.left.Opens) (hV_le : V_new ≤ V₂)
    (η_new : V_new.toScheme ⟶ (toricVarietyOverOfOpenImmersion X₂ Y_sch j₂ hT₂_sub actionY₂ hmod₂).X.left)
    (hη_new_etale : Etale η_new)
    (hη_new_fac : η_new ≫ j₂ = W₂.left.homOfLE hV_le ≫ η₂)
    (N_cov : ℕ)
    (t_cov : Fin N_cov → (𝟙_ (Over 𝐒) ⟶ (splitTorusOver 𝐒 (ULift (Fin X₂.rank))).X))
    (ht_cov : ∀ y : (toricVarietyOverOfOpenImmersion X₂ Y_sch j₂ hT₂_sub actionY₂ hmod₂).X.left,
      ∃ (k : Fin N_cov) (x : V_new.toScheme),
        (CartesianMonoidalCategory.lift
          (SemiCartesianMonoidalCategory.toUnit (toricVarietyOverOfOpenImmersion X₂ Y_sch j₂ hT₂_sub actionY₂ hmod₂).X ≫ t_cov k)
          (𝟙 (toricVarietyOverOfOpenImmersion X₂ Y_sch j₂ hT₂_sub actionY₂ hmod₂).X) ≫
          (toricVarietyOverOfOpenImmersion X₂ Y_sch j₂ hT₂_sub actionY₂ hmod₂).action.smul).left (η_new x) = y) :
    let Y₂ : ToricVarietyOver 𝐒 :=
      toricVarietyOverOfOpenImmersion X₂ Y_sch j₂ hT₂_sub actionY₂ hmod₂
    ∃ (Z₁_sch : Scheme) (j₁ : Z₁_sch ⟶ X₁.X.left) (hj₁ : IsOpenImmersion j₁)
      (hqc₁ : QuasiCompact (j₁ ≫ X₁.X.hom))
      (hT₁_sub : Set.range X₁.embedding.left ⊆ Set.range j₁)
      (actionZ₁ : ModObj (splitTorusOver 𝐒 (ULift (Fin X₁.rank))).X (Over.mk (j₁ ≫ X₁.X.hom)))
      (hmodZ₁ : letI := actionZ₁; letI := X₁.action;
        IsModHom (splitTorusOver 𝐒 (ULift (Fin X₁.rank))).X
          (Over.homMk j₁ rfl : Over.mk (j₁ ≫ X₁.X.hom) ⟶ X₁.X)),
      let Z₁ : ToricVarietyOver 𝐒 :=
        @toricVarietyOverOfOpenImmersion X₁ Z₁_sch j₁ hj₁ hqc₁ hT₁_sub actionZ₁ hmodZ₁
      ∃ (τ_Y_ov : Z₁.X ⟶ Y₂.X)
        (η₁_new : (f.left ⁻¹ᵁ V_new).toScheme ⟶ Z₁.X.left),
        IsPullback j₁ τ_Y_ov.left τ.left j₂ ∧
        (Z₁.embedding ≫ τ_Y_ov = gX.hom ≫ Y₂.embedding) ∧
        ((gX.hom ⊗ₘ τ_Y_ov) ≫ Y₂.action.smul = Z₁.action.smul ≫ τ_Y_ov) ∧
        (η₁_new ≫ j₁ = W₁.left.homOfLE (by
          intro x hx; change x ∈ (V₁ : Set W₁.left); rw [hV_pre]; exact hV_le hx) ≫ η₁) ∧
        IsProper τ_Y_ov.left ∧
        (∀ z : Z₁.X.left, IsRegularLocalRing (Z₁.X.left.presheaf.stalk z)) ∧
        IsPullback η₁_new (f.left ∣_ V_new) τ_Y_ov.left η_new := by
  classical
  let Y₂ : ToricVarietyOver 𝐒 :=
    toricVarietyOverOfOpenImmersion X₂ Y_sch j₂ hT₂_sub actionY₂ hmod₂
  let U₁_op : X₁.X.left.Opens := τ.left ⁻¹ᵁ j₂.opensRange
  let Z₁_sch : Scheme := U₁_op.toScheme
  let j₁ : Z₁_sch ⟶ X₁.X.left := U₁_op.ι
  have hτ_in_j₂ : Set.range (j₁ ≫ τ.left) ⊆ Set.range j₂ := by
    rintro _ ⟨z, rfl⟩; exact z.2
  let τ_Y : Z₁_sch ⟶ Y_sch := IsOpenImmersion.lift j₂ (j₁ ≫ τ.left) hτ_in_j₂
  have hτ_Y_fac : τ_Y ≫ j₂ = j₁ ≫ τ.left := IsOpenImmersion.lift_fac _ _ _
  have hpb_j : IsPullback j₁ τ_Y τ.left j₂ := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk j₁ τ_Y hτ_Y_fac.symm) fun s => ?_)
    have hs_in : Set.range s.fst ⊆ Set.range j₁ := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      have h1 := congrFun (congrArg (fun k => k.base) s.condition) x
      exact ⟨s.snd x, h1.symm⟩
    refine ⟨IsOpenImmersion.lift j₁ s.fst hs_in, IsOpenImmersion.lift_fac _ _ _, ?_, ?_⟩
    · apply (inferInstance : Mono j₂).right_cancellation
      dsimp only [PullbackCone.mk_snd]
      exact (Category.assoc _ _ _).trans
        ((congrArg (IsOpenImmersion.lift j₁ s.fst hs_in ≫ ·) hτ_Y_fac).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ τ.left) (IsOpenImmersion.lift_fac j₁ s.fst hs_in)).trans s.condition)))
    · intro k hk₁ _
      apply (inferInstance : Mono j₁).right_cancellation
      dsimp only [PullbackCone.mk_fst] at hk₁
      rw [hk₁, IsOpenImmersion.lift_fac]
  have hqc₁ : QuasiCompact (j₁ ≫ X₁.X.hom) := by
    have : LocallyOfFiniteType X₁.X.hom := X₁.locallyOfFiniteType
    have : QuasiCompact X₁.X.hom := X₁.quasiCompact
    have : NoetherianSpace X₁.X.left :=
      Stacks.AlgebraicGeometry.noetherianSpace_of_locallyOfFiniteType X₁.X.hom
    have : NoetherianSpace Z₁_sch := j₁.isOpenEmbedding.isInducing.noetherianSpace
    exact ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have hT₁_sub : Set.range X₁.embedding.left ⊆ Set.range j₁ := by
    rintro _ ⟨t, rfl⟩
    have hmem : X₁.embedding.left t ∈ U₁_op := by
      change τ.left (X₁.embedding.left t) ∈ Set.range j₂
      have h1 := congrFun (congrArg (fun k => k.base) (congrArg Over.Hom.left hgX_emb)) t
      change τ.left (X₁.embedding.left t) = X₂.embedding.left (gX.hom.left t) at h1
      rw [h1]
      exact hT₂_sub ⟨gX.hom.left t, rfl⟩
    exact ⟨⟨X₁.embedding.left t, hmem⟩, rfl⟩
  let T₁ := (splitTorusOver 𝐒 (ULift (Fin X₁.rank))).X
  let T₂ := (splitTorusOver 𝐒 (ULift (Fin X₂.rank))).X
  let Z₁_ov : Over 𝐒 := Over.mk (j₁ ≫ X₁.X.hom)
  let j₁_ov : Z₁_ov ⟶ X₁.X := Over.homMk j₁ rfl
  let j₂_ov : Y₂.X ⟶ X₂.X := Over.homMk j₂ rfl
  let τ_Y_ov0 : Z₁_ov ⟶ Y₂.X := Over.homMk τ_Y (by
    change τ_Y ≫ j₂ ≫ X₂.X.hom = j₁ ≫ X₁.X.hom
    rw [← Category.assoc, hτ_Y_fac, Category.assoc, Over.w τ])
  have hact₁_in : Set.range (((T₁ ◁ j₁_ov) ≫ X₁.action.smul).left) ⊆ Set.range j₁ := by
    rintro _ ⟨w, rfl⟩
    have hmem : ((T₁ ◁ j₁_ov) ≫ X₁.action.smul).left w ∈ U₁_op := by
      change τ.left (((T₁ ◁ j₁_ov) ≫ X₁.action.smul).left w) ∈ Set.range j₂
      have h1 : (T₁ ◁ j₁_ov) ≫ X₁.action.smul ≫ τ =
          (gX.hom ⊗ₘ τ_Y_ov0) ≫ Y₂.action.smul ≫ j₂_ov := by
        have hsmul : Y₂.action.smul ≫ j₂_ov = (T₂ ◁ j₂_ov) ≫ X₂.action.smul :=
          hmod₂.smul_hom
        have hτ0_j : τ_Y_ov0 ≫ j₂_ov = j₁_ov ≫ τ :=
          Over.OverMorphism.ext (show τ_Y_ov0.left ≫ j₂_ov.left = j₁_ov.left ≫ τ.left from hτ_Y_fac)
        calc (T₁ ◁ j₁_ov) ≫ X₁.action.smul ≫ τ
            = (T₁ ◁ j₁_ov) ≫ (gX.hom ⊗ₘ τ) ≫ X₂.action.smul := congrArg _ hgX_act.symm
          _ = ((T₁ ◁ j₁_ov) ≫ (gX.hom ⊗ₘ τ)) ≫ X₂.action.smul := (Category.assoc _ _ _).symm
          _ = ((gX.hom ⊗ₘ τ_Y_ov0) ≫ (T₂ ◁ j₂_ov)) ≫ X₂.action.smul := by
                congr 1
                apply CartesianMonoidalCategory.hom_ext
                · rw [Category.assoc, Category.assoc,
                    CartesianMonoidalCategory.tensorHom_fst,
                    CartesianMonoidalCategory.whiskerLeft_fst_assoc,
                    CartesianMonoidalCategory.whiskerLeft_fst,
                    CartesianMonoidalCategory.tensorHom_fst]
                · rw [Category.assoc, Category.assoc,
                    CartesianMonoidalCategory.tensorHom_snd,
                    CartesianMonoidalCategory.whiskerLeft_snd_assoc,
                    CartesianMonoidalCategory.whiskerLeft_snd,
                    CartesianMonoidalCategory.tensorHom_snd_assoc, hτ0_j]
          _ = (gX.hom ⊗ₘ τ_Y_ov0) ≫ (T₂ ◁ j₂_ov) ≫ X₂.action.smul := Category.assoc _ _ _
          _ = (gX.hom ⊗ₘ τ_Y_ov0) ≫ Y₂.action.smul ≫ j₂_ov := congrArg _ hsmul.symm
      have h2 := congrFun (congrArg (fun k => k.base) (congrArg Over.Hom.left h1)) w
      exact ⟨((gX.hom ⊗ₘ τ_Y_ov0) ≫ Y₂.action.smul).left w, h2.symm⟩
    exact ⟨⟨_, hmem⟩, rfl⟩
  let smul₁_left : (T₁ ⊗ Z₁_ov).left ⟶ Z₁_sch :=
    IsOpenImmersion.lift j₁ (((T₁ ◁ j₁_ov) ≫ X₁.action.smul).left) hact₁_in
  have hsmul₁_fac : smul₁_left ≫ j₁ = ((T₁ ◁ j₁_ov) ≫ X₁.action.smul).left :=
    IsOpenImmersion.lift_fac _ _ _
  let smul₁ : T₁ ⊗ Z₁_ov ⟶ Z₁_ov := Over.homMk smul₁_left (by
    change smul₁_left ≫ j₁ ≫ X₁.X.hom = (T₁ ⊗ Z₁_ov).hom
    rw [← Category.assoc, hsmul₁_fac, Over.w ((T₁ ◁ j₁_ov) ≫ X₁.action.smul)])
  have hsmul₁_ov : smul₁ ≫ j₁_ov = (T₁ ◁ j₁_ov) ≫ X₁.action.smul :=
    Over.OverMorphism.ext hsmul₁_fac
  have hj₁_ov_mono : Mono j₁_ov := ⟨fun {A} f₁ f₂ hf => Over.OverMorphism.ext
    ((inferInstance : Mono j₁).right_cancellation _ _ (congrArg Over.Hom.left hf))⟩
  let : ModObj T₁ X₁.X := X₁.action
  let actionZ₁ : ModObj T₁ Z₁_ov :=
    { smul := smul₁
      one_smul := hj₁_ov_mono.right_cancellation _ _ (by
        change ((MonObj.one (X := T₁) ▷ Z₁_ov) ≫ smul₁) ≫ j₁_ov = (λ_ Z₁_ov).hom ≫ j₁_ov
        rw [Category.assoc, hsmul₁_ov, ← Category.assoc, ← whisker_exchange,
          Category.assoc, ModObj.one_smul_self, leftUnitor_naturality])
      mul_smul := hj₁_ov_mono.right_cancellation _ _ (by
        change ((MonObj.mul ▷ Z₁_ov) ≫ smul₁) ≫ j₁_ov =
          ((α_ T₁ T₁ Z₁_ov).hom ≫ (T₁ ◁ smul₁) ≫ smul₁) ≫ j₁_ov
        calc ((MonObj.mul ▷ Z₁_ov) ≫ smul₁) ≫ j₁_ov
            = (MonObj.mul ▷ Z₁_ov) ≫ (T₁ ◁ j₁_ov) ≫ X₁.action.smul := by
                rw [Category.assoc, hsmul₁_ov]
          _ = ((T₁ ⊗ T₁) ◁ j₁_ov) ≫ (MonObj.mul ▷ X₁.X) ≫ X₁.action.smul := by
                rw [← Category.assoc, ← whisker_exchange, Category.assoc]
          _ = ((T₁ ⊗ T₁) ◁ j₁_ov) ≫ (α_ T₁ T₁ X₁.X).hom ≫
                (T₁ ◁ X₁.action.smul) ≫ X₁.action.smul := by
                rw [ModObj.mul_smul_self]
          _ = ((α_ T₁ T₁ Z₁_ov).hom ≫ (T₁ ◁ (T₁ ◁ j₁_ov))) ≫
                (T₁ ◁ X₁.action.smul) ≫ X₁.action.smul := by
                rw [← Category.assoc]
                congr 1
                apply CartesianMonoidalCategory.hom_ext
                · simp [Category.assoc]
                · apply CartesianMonoidalCategory.hom_ext <;> simp [Category.assoc]
          _ = ((α_ T₁ T₁ Z₁_ov).hom ≫ (T₁ ◁ smul₁) ≫ smul₁) ≫ j₁_ov := by
                rw [Category.assoc, ← Category.assoc (T₁ ◁ (T₁ ◁ j₁_ov)), ← whiskerLeft_comp,
                  ← hsmul₁_ov, whiskerLeft_comp, Category.assoc, ← hsmul₁_ov]
                simp only [Category.assoc]) }
  have hmodZ₁ : letI := actionZ₁; letI := X₁.action; IsModHom T₁ j₁_ov :=
    { smul_hom := hsmul₁_ov }
  let Z₁ : ToricVarietyOver 𝐒 :=
    toricVarietyOverOfOpenImmersion X₁ Z₁_sch j₁ hT₁_sub actionZ₁ hmodZ₁
  let τ_Y_ov : Z₁.X ⟶ Y₂.X := Over.homMk τ_Y (by
    change τ_Y ≫ j₂ ≫ X₂.X.hom = j₁ ≫ X₁.X.hom
    rw [← Category.assoc, hτ_Y_fac, Category.assoc, Over.w τ])
  let τ_Y_Z : Z₁.X.left ⟶ Y₂.X.left := τ_Y_ov.left
  have hτ_Y_Z_fac : τ_Y_Z ≫ j₂ = j₁ ≫ τ.left := hτ_Y_fac
  have hj₂_ov_mono : Mono j₂_ov := ⟨fun {A} f₁ f₂ hf => Over.OverMorphism.ext
    ((inferInstance : Mono j₂).right_cancellation _ _ (congrArg Over.Hom.left hf))⟩
  let hj₁_ov' : Z₁.X ⟶ X₁.X := Over.homMk j₁ rfl
  have hτ_j : τ_Y_ov ≫ j₂_ov = hj₁_ov' ≫ τ :=
    Over.OverMorphism.ext (show τ_Y_ov.left ≫ j₂_ov.left = hj₁_ov'.left ≫ τ.left from hτ_Y_Z_fac)
  have hτ_Y_emb : Z₁.embedding ≫ τ_Y_ov = gX.hom ≫ Y₂.embedding := by
    let emb₁ : T₁ ⟶ Z₁.X := Z₁.embedding
    let emb₂ : T₂ ⟶ Y₂.X := Y₂.embedding
    change emb₁ ≫ τ_Y_ov = gX.hom ≫ emb₂
    apply hj₂_ov_mono.right_cancellation
    have hZ₁_emb_ov : emb₁ ≫ hj₁_ov' = X₁.embedding :=
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac j₁ X₁.embedding.left hT₁_sub)
    have hY₂_emb_ov : emb₂ ≫ j₂_ov = X₂.embedding :=
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac j₂ X₂.embedding.left hT₂_sub)
    rw [Category.assoc, Category.assoc, hτ_j, ← Category.assoc emb₁, hZ₁_emb_ov, hY₂_emb_ov]
    exact hgX_emb
  have hτ_Y_act : (gX.hom ⊗ₘ τ_Y_ov) ≫ Y₂.action.smul = Z₁.action.smul ≫ τ_Y_ov := by
    let act₁ : T₁ ⊗ Z₁.X ⟶ Z₁.X := Z₁.action.smul
    let act₂ : T₂ ⊗ Y₂.X ⟶ Y₂.X := Y₂.action.smul
    change (gX.hom ⊗ₘ τ_Y_ov) ≫ act₂ = act₁ ≫ τ_Y_ov
    apply hj₂_ov_mono.right_cancellation
    have hsmul₂ : act₂ ≫ j₂_ov = (T₂ ◁ j₂_ov) ≫ X₂.action.smul :=
      hmod₂.smul_hom
    have hsmul₁' : act₁ ≫ hj₁_ov' = (T₁ ◁ hj₁_ov') ≫ X₁.action.smul :=
      hmodZ₁.smul_hom
    have hcomm_prod : (gX.hom ⊗ₘ τ_Y_ov) ≫ (T₂ ◁ j₂_ov) = (T₁ ◁ hj₁_ov') ≫ (gX.hom ⊗ₘ τ) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc,
          CartesianMonoidalCategory.whiskerLeft_fst,
          CartesianMonoidalCategory.tensorHom_fst,
          CartesianMonoidalCategory.tensorHom_fst,
          CartesianMonoidalCategory.whiskerLeft_fst_assoc]
      · rw [Category.assoc, Category.assoc,
          CartesianMonoidalCategory.whiskerLeft_snd,
          CartesianMonoidalCategory.tensorHom_snd_assoc,
          CartesianMonoidalCategory.tensorHom_snd,
          CartesianMonoidalCategory.whiskerLeft_snd_assoc, hτ_j]
    rw [Category.assoc, hsmul₂, ← Category.assoc (gX.hom ⊗ₘ τ_Y_ov), hcomm_prod,
      Category.assoc, hgX_act, ← Category.assoc (T₁ ◁ hj₁_ov'), ← hsmul₁',
      Category.assoc, ← hτ_j, Category.assoc]
  let V₁_new : W₁.left.Opens := f.left ⁻¹ᵁ V_new
  have hV₁_le_cp : V₁_new ≤ V₁ := by
    intro x hx
    change x ∈ (V₁ : Set W₁.left)
    rw [hV_pre]
    exact hV_le hx
  let f_new : V₁_new.toScheme ⟶ V_new.toScheme := f.left ∣_ V_new
  have hf_new_comm : W₁.left.homOfLE hV₁_le_cp ≫ f_restrict = f_new ≫ W₂.left.homOfLE hV_le := by
    apply (inferInstance : Mono V₂.ι).right_cancellation
    rw [Category.assoc, ← hf_res, ← Category.assoc, Scheme.homOfLE_ι,
      Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι]
  have hpb_res : IsPullback (W₁.left.homOfLE hV₁_le_cp) f_new f_restrict (W₂.left.homOfLE hV_le) := by
    refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
      (PullbackCone.mk (W₁.left.homOfLE hV₁_le_cp) f_new hf_new_comm) fun s => ?_)
    have hs_in : Set.range (s.fst ≫ V₁.ι) ⊆ Set.range V₁_new.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      change f.left (V₁.ι (s.fst x)) ∈ V_new
      have h1 := congrFun (congrArg (fun k => k.base) hf_res) (s.fst x)
      change f.left (V₁.ι (s.fst x)) = V₂.ι (f_restrict (s.fst x)) at h1
      have h2 := congrFun (congrArg (fun k => k.base) s.condition) x
      rw [h1]
      change V₂.ι ((s.fst ≫ f_restrict) x) ∈ V_new
      rw [h2]
      have h3 := congrFun (congrArg (fun k => k.base) (W₂.left.homOfLE_ι hV_le)) (s.snd x)
      change V₂.ι ((s.snd ≫ W₂.left.homOfLE hV_le) x) = V_new.ι (s.snd x) at h3
      rw [h3]
      exact (s.snd x).2
    let lift_s := IsOpenImmersion.lift V₁_new.ι (s.fst ≫ V₁.ι) hs_in
    refine ⟨lift_s, ?_, ?_, ?_⟩
    · apply (inferInstance : Mono V₁.ι).right_cancellation
      dsimp only [PullbackCone.mk_fst]
      rw [Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac]
    · apply (inferInstance : Mono V_new.ι).right_cancellation
      dsimp only [PullbackCone.mk_snd]
      rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, IsOpenImmersion.lift_fac,
        Category.assoc, hf_res, ← Category.assoc, s.condition, Category.assoc, Scheme.homOfLE_ι]
    · intro k hk₁ _
      apply (inferInstance : Mono V₁_new.ι).right_cancellation
      dsimp only [PullbackCone.mk_fst] at hk₁
      rw [← W₁.left.homOfLE_ι hV₁_le_cp, ← Category.assoc, hk₁, W₁.left.homOfLE_ι hV₁_le_cp]
      exact (IsOpenImmersion.lift_fac V₁_new.ι (s.fst ≫ V₁.ι) hs_in).symm
  have hpb_outer : IsPullback (W₁.left.homOfLE hV₁_le_cp ≫ η₁) f_new τ.left (η_new ≫ j₂) := by
    rw [hη_new_fac]
    exact IsPullback.paste_horiz hpb_res hpb
  let η₁_new : V₁_new.toScheme ⟶ Z₁.X.left :=
    hpb_j.lift (W₁.left.homOfLE hV₁_le_cp ≫ η₁) (f_new ≫ η_new)
      (hpb_outer.w.trans (Category.assoc _ _ _).symm)
  have hη₁_j₁ : η₁_new ≫ j₁ = W₁.left.homOfLE hV₁_le_cp ≫ η₁ := hpb_j.lift_fst _ _ _
  have hη₁_τY : η₁_new ≫ τ_Y_Z = f_new ≫ η_new := hpb_j.lift_snd _ _ _
  have hpb_Z₁ : IsPullback η₁_new f_new τ_Y_Z η_new := by
    have hpb_outer' : IsPullback (η₁_new ≫ j₁) f_new τ.left (η_new ≫ j₂) := by
      rw [hη₁_j₁]; exact hpb_outer
    exact IsPullback.of_right hpb_outer' hη₁_τY hpb_j
  let L₂ : Fin N_cov → (Y₂.X ≅ Y₂.X) := fun k =>
    { hom := CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit Y₂.X ≫ t_cov k) (𝟙 Y₂.X) ≫ Y₂.action.smul
      inv := CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit Y₂.X ≫ t_cov k ≫ GrpObj.inv) (𝟙 Y₂.X) ≫ Y₂.action.smul
      hom_inv_id := @modObj_left_translate_comp_inv _ _ _ T₂ Y₂.X _ Y₂.action (t_cov k)
      inv_hom_id := @modObj_left_translate_inv_comp _ _ _ T₂ Y₂.X _ Y₂.action (t_cov k) }
  let s_cov : Fin N_cov → (𝟙_ (Over 𝐒) ⟶ T₁) := fun k => t_cov k ≫ gX.inv
  let L₁ : Fin N_cov → (Z₁.X ≅ Z₁.X) := fun k =>
    { hom := CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit Z₁.X ≫ s_cov k) (𝟙 Z₁.X) ≫ Z₁.action.smul
      inv := CartesianMonoidalCategory.lift
        (SemiCartesianMonoidalCategory.toUnit Z₁.X ≫ s_cov k ≫ GrpObj.inv) (𝟙 Z₁.X) ≫ Z₁.action.smul
      hom_inv_id := @modObj_left_translate_comp_inv _ _ _ T₁ Z₁.X _ Z₁.action (s_cov k)
      inv_hom_id := @modObj_left_translate_inv_comp _ _ _ T₁ Z₁.X _ Z₁.action (s_cov k) }
  have hL_comm : ∀ k : Fin N_cov, (L₁ k).hom ≫ τ_Y_ov = τ_Y_ov ≫ (L₂ k).hom := fun k => by
    calc (L₁ k).hom ≫ τ_Y_ov
        = CartesianMonoidalCategory.lift
            (SemiCartesianMonoidalCategory.toUnit Z₁.X ≫ s_cov k) (𝟙 Z₁.X) ≫
            (Z₁.action.smul ≫ τ_Y_ov) := Category.assoc _ _ _
      _ = CartesianMonoidalCategory.lift
            (SemiCartesianMonoidalCategory.toUnit Z₁.X ≫ s_cov k) (𝟙 Z₁.X) ≫
            (gX.hom ⊗ₘ τ_Y_ov) ≫ Y₂.action.smul := congrArg _ hτ_Y_act.symm
      _ = (CartesianMonoidalCategory.lift
            (SemiCartesianMonoidalCategory.toUnit Z₁.X ≫ s_cov k) (𝟙 Z₁.X) ≫
            (gX.hom ⊗ₘ τ_Y_ov)) ≫ Y₂.action.smul := (Category.assoc _ _ _).symm
      _ = (τ_Y_ov ≫ CartesianMonoidalCategory.lift
            (SemiCartesianMonoidalCategory.toUnit Y₂.X ≫ t_cov k) (𝟙 Y₂.X)) ≫ Y₂.action.smul := by
            congr 1
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, Category.assoc,
                CartesianMonoidalCategory.tensorHom_fst,
                CartesianMonoidalCategory.lift_fst_assoc,
                CartesianMonoidalCategory.lift_fst]
              dsimp only [s_cov]
              rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Category.assoc τ_Y_ov]
              exact congrArg (· ≫ t_cov k) (Subsingleton.elim _ _)
            · rw [Category.assoc, Category.assoc,
                CartesianMonoidalCategory.tensorHom_snd,
                CartesianMonoidalCategory.lift_snd_assoc,
                CartesianMonoidalCategory.lift_snd,
                Category.id_comp, Category.comp_id]
      _ = τ_Y_ov ≫ (L₂ k).hom := Category.assoc _ _ _
  have hpb_k : ∀ k : Fin N_cov,
      IsPullback (η₁_new ≫ (L₁ k).hom.left) f_new τ_Y_Z (η_new ≫ (L₂ k).hom.left) := fun k => by
    have hsq : IsPullback ((L₁ k).hom.left) τ_Y_Z τ_Y_Z ((L₂ k).hom.left) := by
      have h1 : (L₁ k).hom.left ≫ τ_Y_Z = τ_Y_Z ≫ (L₂ k).hom.left := congrArg Over.Hom.left (hL_comm k)
      have : IsIso (L₁ k).hom.left := show IsIso ((Over.forget 𝐒).mapIso (L₁ k)).hom from inferInstance
      have : IsIso (L₂ k).hom.left := show IsIso ((Over.forget 𝐒).mapIso (L₂ k)).hom from inferInstance
      exact IsPullback.of_horiz_isIso ⟨h1⟩
    exact IsPullback.paste_horiz hpb_Z₁ hsq
  have hη_cov_etale : ∀ k : Fin N_cov, Etale (η_new ≫ (L₂ k).hom.left) := fun k => by
    have : IsIso (L₂ k).hom.left := show IsIso ((Over.forget 𝐒).mapIso (L₂ k)).hom from inferInstance
    have : Etale η_new := hη_new_etale
    infer_instance
  have : ∀ k : Fin N_cov, Etale (η_new ≫ (L₂ k).hom.left) := hη_cov_etale
  have : UniversallyClosed f_new := inferInstance
  have : UniversallyClosed τ_Y_Z :=
    universallyClosed_of_etale_cover_pullback τ_Y_Z (fun _ => V_new.toScheme) (fun _ => V₁_new.toScheme)
      (fun k => η_new ≫ (L₂ k).hom.left) ht_cov
      (fun k => η₁_new ≫ (L₁ k).hom.left) (fun _ => f_new) hpb_k
  have : IsSeparated Z₁.X.hom := Z₁.separated
  have : LocallyOfFiniteType Z₁.X.hom := Z₁.locallyOfFiniteType
  have : IsSeparated Y₂.X.hom := Y₂.separated
  have : LocallyOfFiniteType Y₂.X.hom := Y₂.locallyOfFiniteType
  have : IsSeparated (τ_Y_Z ≫ Y₂.X.hom) := by rw [Over.w τ_Y_ov]; infer_instance
  have : IsSeparated τ_Y_Z := IsSeparated.of_comp τ_Y_Z Y₂.X.hom
  have : LocallyOfFiniteType (τ_Y_Z ≫ Y₂.X.hom) := by rw [Over.w τ_Y_ov]; infer_instance
  have : LocallyOfFiniteType τ_Y_Z := locallyOfFiniteType_of_comp τ_Y_Z Y₂.X.hom
  have hproper : IsProper τ_Y_Z := {}
  have hregZ₁ : ∀ z : Z₁.X.left, IsRegularLocalRing (Z₁.X.left.presheaf.stalk z) := fun z => by
    obtain ⟨k, x, hx⟩ := ht_cov (τ_Y_Z z)
    let hpb_iso := (hpb_k k).isoPullback
    obtain ⟨w₀, hw₁, _⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := τ_Y_Z) (g := η_new ≫ (L₂ k).hom.left) z x hx.symm
    let w : V₁_new.toScheme := hpb_iso.inv w₀
    have hw_z : (η₁_new ≫ (L₁ k).hom.left) w = z := by
      have h1 : hpb_iso.inv ≫ (η₁_new ≫ (L₁ k).hom.left) = pullback.fst τ_Y_Z (η_new ≫ (L₂ k).hom.left) :=
        (Iso.inv_comp_eq hpb_iso).mpr (IsPullback.isoPullback_hom_fst (hpb_k k)).symm
      have h2 := congrFun (congrArg (fun m => m.base) h1) w₀
      exact h2.trans hw₁
    have : Etale (η_new ≫ (L₂ k).hom.left) := hη_cov_etale k
    have : Etale (η₁_new ≫ (L₁ k).hom.left) :=
      MorphismProperty.of_isPullback (hpb_k k).flip inferInstance
    have : IsRegularLocalRing (V₁_new.toScheme.presheaf.stalk w) :=
      Stacks.Chow.isRegularLocalRing_stalk_of_smooth (V₁_new.ι ≫ W₁.hom) w
    rw [← hw_z]
    exact (Stacks.AlgebraicGeometry.isRegularLocalRing_stalk_iff_of_etale
      (η₁_new ≫ (L₁ k).hom.left) w).mp inferInstance
  exact ⟨Z₁_sch, j₁, inferInstance, hqc₁, hT₁_sub, actionZ₁, hmodZ₁, τ_Y_ov, η₁_new,
    hpb_j, hτ_Y_emb, hτ_Y_act, hη₁_j₁, hproper, hregZ₁, hpb_Z₁⟩

/-- In a toroidal morphism chart for a birational morphism `f : W₁ ⟶ W₂` between integral separated
`Spec ℂ`-schemes, the underlying torus homomorphism of `τ : X₁ ⟶ X₂` is an isomorphism, yielding an
isomorphism `gX` of the `splitTorusOver` tori intertwining both embeddings and actions. -/
theorem exists_torusIso_of_birational_toric_chart
    {W₁ W₂ : Over 𝐒} [IsIntegral W₁.left] [IsSeparated W₁.hom]
    [IsIntegral W₂.left] [IsSeparated W₂.hom]
    (f : W₁ ⟶ W₂)
    (i_bir : Scheme.PartialIso W₁.left W₂.left)
    (hi_over : i_bir.IsOver W₁.hom W₂.hom)
    (hi_rat : f.left.toRationalMap = i_bir.toRationalMap)
    (V₁ : W₁.left.Opens) (V₂ : W₂.left.Opens)
    [Nonempty V₁.toScheme] [Nonempty V₂.toScheme]
    (f_restrict : V₁.toScheme ⟶ V₂.toScheme)
    (hf_res : V₁.ι ≫ f.left = f_restrict ≫ V₂.ι)
    (X₁ X₂ : ToricVarietyOver 𝐒) (τ : X₁.X ⟶ X₂.X)
    (η₁ : V₁.toScheme ⟶ X₁.X.left) (η₂ : V₂.toScheme ⟶ X₂.X.left)
    [Etale η₁] [Etale η₂]
    (hpb : IsPullback η₁ f_restrict τ.left η₂)
    (g : TauCeti.SplitTorus.groupScheme ℂ (Fin X₁.rank) ⟶
      TauCeti.SplitTorus.groupScheme ℂ (Fin X₂.rank))
    (hg_emb : X₁.toComplex.embedding ≫ τ =
      (Grp.forget (Over 𝐒)).map g ≫ X₂.toComplex.embedding)
    (hg_act : ((Grp.forget (Over 𝐒)).map g ⊗ₘ τ) ≫ X₂.toComplex.action.smul =
      X₁.toComplex.action.smul ≫ τ) :
    ∃ (gX : (splitTorusOver 𝐒 (ULift (Fin X₁.rank))).X ≅
        (splitTorusOver 𝐒 (ULift (Fin X₂.rank))).X),
      X₁.embedding ≫ τ = gX.hom ≫ X₂.embedding ∧
      (gX.hom ⊗ₘ τ) ≫ X₂.action.smul = X₁.action.smul ≫ τ := by
  classical
  have : IsIntegral V₁.toScheme := isIntegral_of_isOpenImmersion V₁.ι
  have : IsIntegral V₂.toScheme := isIntegral_of_isOpenImmersion V₂.ι
  have hbir_eq : i_bir.iso.hom ≫ i_bir.target.ι = i_bir.source.ι ≫ f.left := by
    have : i_bir.toPartialMap.IsOver W₁.hom W₂.hom := ⟨(Category.assoc _ _ _).trans hi_over⟩
    exact (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated
      W₁.hom W₂.hom (Over.w f)).mp (Scheme.PartialMap.equiv.symm (Quotient.eq.mp hi_rat))
  have hfr_gen_and_iso : f_restrict (genericPoint V₁.toScheme) = genericPoint V₂.toScheme ∧
      IsIso (f_restrict.stalkMap (genericPoint V₁.toScheme)) := by
    have hgen_open : ∀ {X : Scheme} [IsIntegral X] (U : X.Opens) [Nonempty U.toScheme],
        U.ι (genericPoint U.toScheme) = genericPoint X := by
      intro X _ U _
      have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
      obtain ⟨⟨u₀, hu₀⟩⟩ := ‹Nonempty U.toScheme›
      have hξU : genericPoint X ∈ U := (genericPoint_specializes u₀).mem_open U.isOpen hu₀
      let u_gen : U.toScheme := ⟨genericPoint X, hξU⟩
      have h1 : U.ι (genericPoint U.toScheme) ⤳ genericPoint X := by
        have hs := (genericPoint_specializes u_gen).map U.ι.continuous
        simpa [u_gen] using hs
      exact (h1.antisymm (genericPoint_specializes _)).eq
    have hst_oi : ∀ {A B : Scheme} (h : A ⟶ B) [IsOpenImmersion h] (a : A),
        IsIso (h.stalkMap a) := fun h _ a =>
      ((IsOpenImmersion.iff_isIso_stalkMap (f := h)).mp inferInstance).2 a
    obtain ⟨x₀, hx₀⟩ := i_bir.dense_source.nonempty
    have hξ₁_in_src : genericPoint W₁.left ∈ i_bir.source :=
      (genericPoint_specializes x₀).mem_open i_bir.source.isOpen hx₀
    have : Nonempty i_bir.source.toScheme := ⟨⟨x₀, hx₀⟩⟩
    have : IsIntegral i_bir.source.toScheme := isIntegral_of_isOpenImmersion i_bir.source.ι
    have : Nonempty i_bir.target.toScheme := ⟨i_bir.iso.hom ⟨x₀, hx₀⟩⟩
    have : IsIntegral i_bir.target.toScheme := isIntegral_of_isOpenImmersion i_bir.target.ι
    have hξV₁ : V₁.ι (genericPoint V₁.toScheme) = genericPoint W₁.left := hgen_open V₁
    have hξV₂ : V₂.ι (genericPoint V₂.toScheme) = genericPoint W₂.left := hgen_open V₂
    let ξ_src : i_bir.source.toScheme := ⟨genericPoint W₁.left, hξ₁_in_src⟩
    have hf_ξ : f.left (genericPoint W₁.left) = genericPoint W₂.left := by
      have h1 : f.left (genericPoint W₁.left) = i_bir.target.ι (i_bir.iso.hom ξ_src) := by
        have := congrFun (congrArg (fun k => k.base) hbir_eq) ξ_src
        exact this.symm
      rw [h1]
      have hsrc_gen : ξ_src = genericPoint i_bir.source.toScheme := by
        apply i_bir.source.ι.isOpenEmbedding.injective
        exact (hgen_open i_bir.source).symm
      have h2 : i_bir.iso.hom ξ_src = genericPoint i_bir.target.toScheme := by
        rw [hsrc_gen]
        have hs1 : i_bir.iso.hom (genericPoint i_bir.source.toScheme) ⤳ genericPoint i_bir.target.toScheme := by
          have hinv := (genericPoint_specializes
            (i_bir.iso.inv (genericPoint i_bir.target.toScheme))).map i_bir.iso.hom.continuous
          have hcancel : i_bir.iso.hom (i_bir.iso.inv (genericPoint i_bir.target.toScheme)) =
              genericPoint i_bir.target.toScheme :=
            congrFun (congrArg (fun k => k.base) i_bir.iso.inv_hom_id)
              (genericPoint i_bir.target.toScheme)
          rw [← hcancel]
          exact hinv
        exact (hs1.antisymm (genericPoint_specializes _)).eq
      rw [h2]
      exact hgen_open i_bir.target
    have hfr_gen : f_restrict (genericPoint V₁.toScheme) = genericPoint V₂.toScheme := by
      apply V₂.ι.isOpenEmbedding.injective
      have h1 := congrFun (congrArg (fun k => k.base) hf_res) (genericPoint V₁.toScheme)
      change (f_restrict ≫ V₂.ι) (genericPoint V₁.toScheme) = _
      rw [← h1]
      change f.left (V₁.ι (genericPoint V₁.toScheme)) = _
      rw [hξV₁, hf_ξ, hξV₂]
    have hst_f : IsIso (f.left.stalkMap (genericPoint W₁.left)) := by
      have h1 := Scheme.Hom.stalkMap_comp i_bir.source.ι f.left ξ_src
      have hcomp : i_bir.source.ι ≫ f.left = i_bir.iso.hom ≫ i_bir.target.ι := hbir_eq.symm
      have : IsIso (i_bir.source.ι.stalkMap ξ_src) := hst_oi i_bir.source.ι ξ_src
      have : IsOpenImmersion (i_bir.iso.hom ≫ i_bir.target.ι) := inferInstance
      have hcomp_iso : IsIso ((i_bir.source.ι ≫ f.left).stalkMap ξ_src) := by
        rw [hcomp]
        exact hst_oi (i_bir.iso.hom ≫ i_bir.target.ι) ξ_src
      have : IsIso (f.left.stalkMap (i_bir.source.ι ξ_src) ≫
          i_bir.source.ι.stalkMap ξ_src) := by
        rw [← h1]; exact hcomp_iso
      exact IsIso.of_isIso_comp_right (f.left.stalkMap (i_bir.source.ι ξ_src))
        (i_bir.source.ι.stalkMap ξ_src)
    have hst_fr : IsIso (f_restrict.stalkMap (genericPoint V₁.toScheme)) := by
      have h1 := Scheme.Hom.stalkMap_comp V₁.ι f.left (genericPoint V₁.toScheme)
      have h2 := Scheme.Hom.stalkMap_comp f_restrict V₂.ι (genericPoint V₁.toScheme)
      have hst_fV : IsIso (f.left.stalkMap (V₁.ι (genericPoint V₁.toScheme))) := by
        rw [hξV₁]; exact hst_f
      have hst_Vι : IsIso (V₁.ι.stalkMap (genericPoint V₁.toScheme)) :=
        hst_oi V₁.ι (genericPoint V₁.toScheme)
      have : IsIso (V₂.ι.stalkMap (f_restrict (genericPoint V₁.toScheme))) :=
        hst_oi V₂.ι (f_restrict (genericPoint V₁.toScheme))
      have hst_comp : IsIso ((V₁.ι ≫ f.left).stalkMap (genericPoint V₁.toScheme)) := by
        rw [h1]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hst_fV hst_Vι
      have hst_comp2 : IsIso ((f_restrict ≫ V₂.ι).stalkMap (genericPoint V₁.toScheme)) := by
        rw [← hf_res]; exact hst_comp
      have : IsIso (V₂.ι.stalkMap (f_restrict (genericPoint V₁.toScheme)) ≫
          f_restrict.stalkMap (genericPoint V₁.toScheme)) := by
        rw [← h2]; exact hst_comp2
      exact IsIso.of_isIso_comp_left
        (V₂.ι.stalkMap (f_restrict (genericPoint V₁.toScheme)))
        (f_restrict.stalkMap (genericPoint V₁.toScheme))
    exact ⟨hfr_gen, hst_fr⟩
  have hg_iso : IsIso g :=
    isIso_splitTorus_of_birational_pullback τ hg_emb f_restrict η₁ η₂ hpb
      hfr_gen_and_iso.1 hfr_gen_and_iso.2
  let mkTorIso : ∀ r : ℕ, TauCeti.SplitTorus.groupScheme ℂ (Fin r) ≅
      splitTorusOver 𝐒 (ULift (Fin r)) := fun r =>
    let fl : (ULift.{0} (Fin r) → ℤ) ≃ₗ[ℤ] (Fin r → ℤ) :=
      LinearEquiv.funCongrLeft ℤ ℤ Equiv.ulift.symm
    let eUL : TauCeti.SplitTorus.groupScheme ℂ (Fin r) ≅
        TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r)) :=
      { hom := TauCeti.SplitTorus.ofLinearMap ℂ fl.toLinearMap
        inv := TauCeti.SplitTorus.ofLinearMap ℂ fl.symm.toLinearMap
        hom_inv_id := by
          rw [TauCeti.SplitTorus.ofLinearMap_comp, LinearEquiv.comp_coe,
            LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
            TauCeti.SplitTorus.ofLinearMap_id]
        inv_hom_id := by
          rw [TauCeti.SplitTorus.ofLinearMap_comp, LinearEquiv.comp_coe,
            LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
            TauCeti.SplitTorus.ofLinearMap_id] }
    eUL ≪≫ (splitTorusOverSpecIso ℂ (ULift.{0} (Fin r))).symm
  let g_iso : TauCeti.SplitTorus.groupScheme ℂ (Fin X₁.rank) ≅
      TauCeti.SplitTorus.groupScheme ℂ (Fin X₂.rank) :=
    @asIso _ _ _ _ g hg_iso
  let g_ov : splitTorusOver 𝐒 (ULift (Fin X₁.rank)) ≅
      splitTorusOver 𝐒 (ULift (Fin X₂.rank)) :=
    (mkTorIso X₁.rank).symm ≪≫ g_iso ≪≫ mkTorIso X₂.rank
  let gX : (splitTorusOver 𝐒 (ULift (Fin X₁.rank))).X ≅
      (splitTorusOver 𝐒 (ULift (Fin X₂.rank))).X :=
    (Grp.forget (Over 𝐒)).mapIso g_ov
  let e₁X : (TauCeti.SplitTorus.groupScheme ℂ (Fin X₁.rank)).X ≅
      (splitTorusOver 𝐒 (ULift (Fin X₁.rank))).X :=
    (Grp.forget (Over 𝐒)).mapIso (mkTorIso X₁.rank)
  let e₂X : (TauCeti.SplitTorus.groupScheme ℂ (Fin X₂.rank)).X ≅
      (splitTorusOver 𝐒 (ULift (Fin X₂.rank))).X :=
    (Grp.forget (Over 𝐒)).mapIso (mkTorIso X₂.rank)
  let gMap : (TauCeti.SplitTorus.groupScheme ℂ (Fin X₁.rank)).X ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (Fin X₂.rank)).X :=
    (Grp.forget (Over 𝐒)).map g
  have hgX_hom : gX.hom = e₁X.inv ≫ gMap ≫ e₂X.hom := by
    simp only [gX, g_ov, e₁X, e₂X, gMap, g_iso, Functor.mapIso_trans, Functor.mapIso_symm,
      Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom]
    rfl
  have hgX_emb : X₁.embedding ≫ τ = gX.hom ≫ X₂.embedding := by
    have h1 : (e₁X.hom ≫ X₁.embedding) ≫ τ = gMap ≫ e₂X.hom ≫ X₂.embedding := hg_emb
    rw [hgX_hom]
    calc X₁.embedding ≫ τ
        = (e₁X.inv ≫ e₁X.hom) ≫ X₁.embedding ≫ τ := by simp
      _ = e₁X.inv ≫ (e₁X.hom ≫ X₁.embedding) ≫ τ := by simp [Category.assoc]
      _ = e₁X.inv ≫ gMap ≫ e₂X.hom ≫ X₂.embedding := by rw [h1]
      _ = (e₁X.inv ≫ gMap ≫ e₂X.hom) ≫ X₂.embedding := by simp [Category.assoc]
  have hgX_act : (gX.hom ⊗ₘ τ) ≫ X₂.action.smul = X₁.action.smul ≫ τ := by
    have h1 : (gMap ⊗ₘ τ) ≫ (e₂X.hom ▷ X₂.X) ≫ X₂.action.smul =
        ((e₁X.hom ▷ X₁.X) ≫ X₁.action.smul) ≫ τ := hg_act
    have h2 := congrArg ((e₁X.inv ▷ X₁.X) ≫ ·) h1
    have hlhs : (e₁X.inv ▷ X₁.X) ≫ (gMap ⊗ₘ τ) ≫
        (e₂X.hom ▷ X₂.X) = gX.hom ⊗ₘ τ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [hgX_hom, Category.assoc]
      · simp [Category.assoc]
    have hrhs : (e₁X.inv ▷ X₁.X) ≫ (e₁X.hom ▷ X₁.X) = 𝟙 _ := by
      rw [← comp_whiskerRight, e₁X.inv_hom_id, id_whiskerRight]
    calc (gX.hom ⊗ₘ τ) ≫ X₂.action.smul
        = ((e₁X.inv ▷ X₁.X) ≫ (gMap ⊗ₘ τ) ≫
            (e₂X.hom ▷ X₂.X)) ≫ X₂.action.smul := by rw [hlhs]
      _ = (e₁X.inv ▷ X₁.X) ≫ (gMap ⊗ₘ τ) ≫
            (e₂X.hom ▷ X₂.X) ≫ X₂.action.smul := by simp [Category.assoc]
      _ = (e₁X.inv ▷ X₁.X) ≫ ((e₁X.hom ▷ X₁.X) ≫ X₁.action.smul) ≫ τ := h2
      _ = ((e₁X.inv ▷ X₁.X) ≫ (e₁X.hom ▷ X₁.X)) ≫ X₁.action.smul ≫ τ := by
          simp [Category.assoc]
      _ = X₁.action.smul ≫ τ := by rw [hrhs, Category.id_comp]
  exact ⟨gX, hgX_emb, hgX_act⟩

/-! ### Main Theorem -/

/-- At any closed point `p` in a cell `c` of `K(W₂, U₂)`, a proper birational toroidal morphism
`f : W₁ ⟶ W₂` between complete nonsingular toroidal embeddings without self-intersection admits
a regular fan `Φ` subdividing the positive orthant of `c` and a chart-local subdivision model
realizing `Φ` at `p`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.chart_local_subdivision"]
theorem chartLocalSubdivision {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom] [IsIntegral W₂.left] [IsProper W₂.hom]
    {U₁ : W₁.left.Opens} {U₂ : W₂.left.Opens}
    (h₁ : IsNonsingularToroidalEmbedding W₁ U₁) (h₂ : IsNonsingularToroidalEmbedding W₂ U₂)
    (_hD₁ : ∀ r : (toroidalBoundaryComplex W₁.left (U₁ : Set W₁.left)).Ray,
      Smooth (reducedClosedSubschemeι
        ⟨toroidalBoundaryComplex.component r, (toroidalBoundaryComplex.component r).isClosed⟩ ≫ W₁.hom))
    (_hD₂ : ∀ r : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Ray,
      Smooth (reducedClosedSubschemeι
        ⟨toroidalBoundaryComplex.component r, (toroidalBoundaryComplex.component r).isClosed⟩ ≫ W₂.hom))
    (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
    (f : W₁ ⟶ W₂) (hf : IsToroidalMorphism U₁ U₂ f)
    (c : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Cell)
    [Fintype ((ConeComplex.mk _ hK).rays c)]
    (p : W₂.left) (hp : IsClosed ({p} : Set W₂.left))
    (hpc : p ∈ toroidalBoundaryComplex.carrier c) :
    ∃ (Φ : TauCeti.Toric.Fan ((ConeComplex.mk _ hK).cellLattice c)),
      Φ.support = (PointedCone.positive ℝ ((ConeComplex.mk _ hK).rays c → ℝ) : Set _) ∧
      Φ.IsRegular ∧
      Nonempty (LocalSubdivisionChart W₂ W₁ U₂ hK c p Φ f) := by
  classical
  let idx := (ConeComplex.mk _ hK).rays c
  have : Smooth W₁.hom := h₁.2
  have : Smooth W₂.hom := h₂.2
  have : IsProper f.left := hf.2.2.1
  -- Step 1: Pick a closed point `p₁ ∈ f⁻¹(p)` (Helper 1) and extract a toroidal morphism chart.
  obtain ⟨p₁, hp₁, hfp₁⟩ := exists_closedPoint_fiber f hf p hp
  obtain ⟨i_bir, hi_over, hi_rat, hcharts⟩ := hf.2.2.2
  obtain ⟨c_q, c_p, τ, f_restrict, hV_pre, hf_res, hτ_toric, hcomm, hpb⟩ :=
    hcharts p hp p₁ hp₁ hfp₁
  obtain ⟨g, hg_emb, hg_act⟩ := hτ_toric
  have : Etale c_p.chart.eta := c_p.chart.eta_etale
  have : Etale c_q.chart.eta := c_q.chart.eta_etale
  -- Step 2: Prove `IsIso g` using birationality (`i_bir`) and Helper 3!
  have : Nonempty c_p.chart.V.toScheme := ⟨⟨p₁, c_p.chart.p_mem_V⟩⟩
  have : Nonempty c_q.chart.V.toScheme := ⟨⟨p, c_q.chart.p_mem_V⟩⟩
  obtain ⟨gX, hgX_emb, hgX_act⟩ :=
    exists_torusIso_of_birational_toric_chart f i_bir hi_over hi_rat c_p.chart.V c_q.chart.V
      f_restrict hf_res c_p.chart.X c_q.chart.X τ c_p.chart.eta c_q.chart.eta hpb
      g hg_emb hg_act
  -- Step 3: Shrink `c_q` via Helper 7c!
  obtain ⟨m, Y_sch, j₂, hj₂, hqc₂, hT₂_sub, actionY₂, hmod₂,
      V_new, hV_le, hp_Vnew, η_new, hη_new_etale, hη_new_fac, hη_new_over, hη_new_torus,
      dim_eq, e, torus_iff, coord_iff, N_cov, t_cov, ht_cov⟩ :=
    shrink_regular_toric_chart_for_cell h₂ hK c p hp hpc c_q
  have : IsOpenImmersion j₂ := hj₂
  have : QuasiCompact (j₂ ≫ c_q.chart.X.X.hom) := hqc₂
  let Y₂ : ToricVarietyOver 𝐒 :=
    toricVarietyOverOfOpenImmersion c_q.chart.X Y_sch j₂ hT₂_sub actionY₂ hmod₂
  -- Steps 4–5: Pull back `τ` along `j₂` to `Z₁ := τ⁻¹(Y₂)`, descend `IsProper τ_Y_Z` & regularity of `Z₁`!
  obtain ⟨Z₁_sch, j₁, hj₁, hqc₁, hT₁_sub, actionZ₁, hmodZ₁, τ_Y_ov, η₁_new,
      _, hτ_Y_emb, _, _, hproper_τY, hregZ₁, hpb_Z₁⟩ :=
    pullback_toric_chart_proper_and_regular f c_p.chart.V c_q.chart.V hV_pre f_restrict hf_res
      c_p.chart.X c_q.chart.X τ gX hgX_emb hgX_act c_p.chart.eta c_q.chart.eta hpb
      Y_sch j₂ hT₂_sub actionY₂ hmod₂ V_new hV_le η_new hη_new_etale hη_new_fac N_cov t_cov ht_cov
  let Z₁ : ToricVarietyOver 𝐒 :=
    @toricVarietyOverOfOpenImmersion c_p.chart.X Z₁_sch j₁ hj₁ hqc₁ hT₁_sub actionZ₁ hmodZ₁
  let T₂ := (splitTorusOver 𝐒 (ULift (Fin c_q.chart.X.rank))).X
  let τ_Y_Z : Z₁.X.left ⟶ Y₂.X.left := τ_Y_ov.left
  let f_new : (f.left ⁻¹ᵁ V_new).toScheme ⟶ V_new.toScheme := f.left ∣_ V_new
  have : IsProper τ_Y_Z := hproper_τY
  -- Step 6: Identify `Y₂.X.left ≅ affineToricScheme hi₀ σ₀` via `affineSpace_prod_torus_toric_model` and run Helpers 9 & 10!
  let i₁ : (idx → ℤ) →+ (idx → ℝ) := (ConeComplex.mk _ hK).cellLattice c
  let i₂ : (Fin m → ℤ) →+ (Fin m → ℝ) := (Int.castAddHom ℝ).compLeft (Fin m)
  let i₀ := i₁.prodMap i₂
  have hi₁ : TauCeti.Toric.IsIntegralLattice i₁ := TauCeti.Toric.isIntegralLattice_intCast_compLeft idx
  have hi₂ : TauCeti.Toric.IsIntegralLattice i₂ := TauCeti.Toric.isIntegralLattice_intCast_compLeft (Fin m)
  have hi₀ : TauCeti.Toric.IsIntegralLattice i₀ := hi₁.prod hi₂
  let Φ_A := TauCeti.Toric.Fan.affineSpace (Pi.basisFun ℤ idx) hi₁
  let Φ_T := TauCeti.Toric.Fan.ofCone hi₂ (TauCeti.Toric.isToricCone_bot i₂)
  let σ₁_cone := TauCeti.Toric.Fan.affineSpaceMaximalCone (Pi.basisFun ℤ idx) hi₁
  let bot_cone : Φ_T.cones :=
    ⟨⊥, (TauCeti.Toric.Fan.mem_ofCone_cones hi₂ _).mpr (PointedCone.IsFaceOf.refl _)⟩
  let σ₀ : PointedCone ℝ ((idx → ℝ) × (Fin m → ℝ)) :=
    σ₁_cone.val.prod (⊥ : PointedCone ℝ (Fin m → ℝ))
  let σ₀_cone : (Φ_A.prod Φ_T).cones := Φ_A.prodCone Φ_T σ₁_cone bot_cone
  have hσ₁_eq : σ₁_cone.val = PointedCone.positive ℝ (idx → ℝ) := by
    change TauCeti.Toric.projectiveSpaceCone (Pi.basisFun ℤ idx) i₁ {none}ᶜ = _
    rw [TauCeti.Toric.projectiveSpaceCone_compl_none]
    exact hull_range_basisFun_eq_positive
  obtain ⟨hσ₀_reg₀, e_ΦT₀, eY₂_prod₀, eChart_σ₀₀, _, he_ΦT_over₀, heChart_σ₀_hom₀, hprod_over₀,
      hprod_fst₀, hprod_snd₀, hbot_range_model₀⟩ :=
    affineSpace_prod_torus_toric_model idx m
  have hσ₀_reg : TauCeti.Toric.IsRegularCone i₀ σ₀ := hσ₀_reg₀
  let e_ΦT : Φ_T.algebraicRealization ≅ (splitTorusOver 𝐒 (Fin m)).X.left := e_ΦT₀
  let eY₂_prod : (Φ_A.prod Φ_T).algebraicRealization ≅
      (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).left := eY₂_prod₀
  let eChart_σ₀ : TauCeti.Toric.affineToricScheme hi₀ σ₀ ≅ (Φ_A.prod Φ_T).algebraicRealization :=
    eChart_σ₀₀
  have he_ΦT_over : e_ΦT.hom ≫ (splitTorusOver 𝐒 (Fin m)).X.hom = Φ_T.algebraicRealizationStructureMap :=
    he_ΦT_over₀
  have heChart_σ₀_hom : eChart_σ₀.hom = (Φ_A.prod Φ_T).affineToricChartι σ₀_cone := heChart_σ₀_hom₀
  have hprod_over : eY₂_prod.hom ≫ (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).hom =
      (Φ_A.prod Φ_T).algebraicRealizationStructureMap := hprod_over₀
  have hbot_range_model : Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi₀
      (bot_isFaceOf_toric hσ₀_reg.toIsToricCone) ≫ eChart_σ₀.hom ≫ eY₂_prod.hom) =
      {w : (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).left |
        ∀ r : idx, (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left w ∉
          (𝔸(idx; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}} := hbot_range_model₀
  let e_ΦA : Φ_A.algebraicRealization ≅ 𝔸(idx; 𝐒) :=
    TauCeti.Toric.Fan.affineSpaceAlgebraicIso (Pi.basisFun ℤ idx) hi₁
  let e_ΦA_ov : Φ_A.algebraicRealization ≅ (𝔸(idx; 𝐒).asOver 𝐒).left := e_ΦA
  have hprod_fst : eY₂_prod.hom ≫ (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left =
      (Φ_A.algebraicProdComparison Φ_T) ≫ pullback.fst _ _ ≫ e_ΦA_ov.hom := hprod_fst₀
  have hprod_snd : eY₂_prod.hom ≫ (snd (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left =
      (Φ_A.algebraicProdComparison Φ_T) ≫ pullback.snd _ _ ≫ e_ΦT.hom := hprod_snd₀
  have hpb_AT := isPullback_overTensor (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X
  let eY₂_toric : Y₂.X.left ≅ TauCeti.Toric.affineToricScheme hi₀ σ₀ :=
    ((Over.forget 𝐒).mapIso e) ≪≫ eY₂_prod.symm ≪≫ eChart_σ₀.symm
  have heY₂_toric_over : eY₂_toric.inv ≫ Y₂.X.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₀ σ₀))) := by
    calc eY₂_toric.inv ≫ Y₂.X.hom
        = eChart_σ₀.hom ≫ eY₂_prod.hom ≫ (e.inv.left ≫ Y₂.X.hom) := by
          simp only [eY₂_toric, Iso.trans_inv, Iso.symm_inv, Category.assoc]; rfl
      _ = eChart_σ₀.hom ≫ eY₂_prod.hom ≫ (𝔸(idx; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).hom := by
          rw [Over.w e.inv]
      _ = eChart_σ₀.hom ≫ (Φ_A.prod Φ_T).algebraicRealizationStructureMap := by rw [hprod_over]
      _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₀ σ₀))) := by
          rw [heChart_σ₀_hom]
          exact (Φ_A.prod Φ_T).affineToricChartι_comp_algebraicRealizationStructureMap σ₀_cone
  have htorus_range_eq : Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi₀
      (bot_isFaceOf_toric hσ₀_reg.toIsToricCone) ≫ eY₂_toric.inv) = Set.range Y₂.embedding.left := by
    ext y
    have hcomp_inv : eY₂_toric.inv = eChart_σ₀.hom ≫ eY₂_prod.hom ≫ e.inv.left := by
      simp only [eY₂_toric, Iso.trans_inv, Iso.symm_inv, Category.assoc]; rfl
    rw [torus_iff]
    constructor
    · rintro ⟨w, rfl⟩
      have hmem : (eChart_σ₀.hom ≫ eY₂_prod.hom)
          (TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₀_reg.toIsToricCone) w) ∈
          Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi₀
            (bot_isFaceOf_toric hσ₀_reg.toIsToricCone) ≫ eChart_σ₀.hom ≫ eY₂_prod.hom) := ⟨w, rfl⟩
      rw [hbot_range_model] at hmem
      intro r
      have h1 : (e.hom ≫ fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left
            ((TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₀_reg.toIsToricCone) ≫
              eY₂_toric.inv) w) =
          (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left
            ((eChart_σ₀.hom ≫ eY₂_prod.hom)
              (TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₀_reg.toIsToricCone) w)) := by
        have h2 : eY₂_toric.inv ≫ e.hom.left = eChart_σ₀.hom ≫ eY₂_prod.hom := by
          rw [hcomp_inv, Category.assoc, Category.assoc,
            show e.inv.left ≫ e.hom.left = 𝟙 _ from by rw [← Over.comp_left, e.inv_hom_id]; rfl,
            Category.comp_id]
        exact congrArg (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left.base
          (congrFun (congrArg (fun k => k.base) h2) _)
      rw [h1]
      exact hmem r
    · intro hy
      have hmem : e.hom.left y ∈ Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi₀
          (bot_isFaceOf_toric hσ₀_reg.toIsToricCone) ≫ eChart_σ₀.hom ≫ eY₂_prod.hom) := by
        rw [hbot_range_model]
        exact hy
      obtain ⟨w, hw⟩ := hmem
      refine ⟨w, ?_⟩
      change eY₂_toric.inv (TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₀_reg.toIsToricCone) w) = y
      rw [hcomp_inv]
      change e.inv.left ((TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₀_reg.toIsToricCone) ≫
        eChart_σ₀.hom ≫ eY₂_prod.hom) w) = y
      rw [hw]
      exact congrFun (congrArg (fun k => k.base) (congrArg Over.Hom.left e.hom_inv_id)) y
  -- Build `π := τ_Y_Z ≫ eY₂_toric.hom` and `ι₀ : affineToricScheme hi₀ ⊥ ⟶ Z₁.X.left`!
  let π : Z₁.X.left ⟶ TauCeti.Toric.affineToricScheme hi₀ σ₀ := τ_Y_Z ≫ eY₂_toric.hom
  have : IsProper π := inferInstance
  have hπ_over : π ≫ Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi₀ σ₀))) = Z₁.X.hom := by
    rw [← heY₂_toric_over]
    dsimp only [π]
    rw [Category.assoc, Iso.hom_inv_id_assoc, Over.w τ_Y_ov]
  let T₁ := (splitTorusOver 𝐒 (ULift (Fin c_p.chart.X.rank))).X
  let embY₂ : T₂.left ⟶ Y₂.X.left := Y₂.embedding.left
  let embZ₁ : T₁.left ⟶ Z₁.X.left := Z₁.embedding.left
  have : IsOpenImmersion embY₂ := Y₂.embedding_isOpenImmersion
  have : IsOpenImmersion embZ₁ := Z₁.embedding_isOpenImmersion
  let lift_Y₂ : TauCeti.Toric.affineToricScheme hi₀ ⊥ ⟶ T₂.left :=
    IsOpenImmersion.lift embY₂
      (TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₀_reg.toIsToricCone) ≫ eY₂_toric.inv)
      htorus_range_eq.subset
  have hlift_Y₂_fac : lift_Y₂ ≫ embY₂ =
      TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₀_reg.toIsToricCone) ≫ eY₂_toric.inv :=
    IsOpenImmersion.lift_fac embY₂ _ _
  have : IsOpenImmersion lift_Y₂ := by
    have : IsOpenImmersion (TauCeti.Toric.faceAffineToricSchemeMap hi₀
        (bot_isFaceOf_toric hσ₀_reg.toIsToricCone)) :=
      hσ₀_reg.toIsToricCone.rational.isOpenImmersion_faceAffineToricSchemeMap hi₀ _
    have : IsOpenImmersion (lift_Y₂ ≫ embY₂) := by rw [hlift_Y₂_fac]; infer_instance
    exact IsOpenImmersion.of_comp lift_Y₂ embY₂
  let ι₀ : TauCeti.Toric.affineToricScheme hi₀ ⊥ ⟶ Z₁.X.left :=
    lift_Y₂ ≫ gX.inv.left ≫ embZ₁
  have : IsOpenImmersion ι₀ := by
    have : IsIso gX.inv.left := show IsIso ((Over.forget 𝐒).mapIso gX).inv from inferInstance
    infer_instance
  have hι₀_range : Set.range ι₀ = Set.range Z₁.embedding.left := by
    have hlift_surj : Function.Surjective lift_Y₂ := fun t₂ => by
      have ht_in : Y₂.embedding.left t₂ ∈ Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi₀
          (bot_isFaceOf_toric hσ₀_reg.toIsToricCone) ≫ eY₂_toric.inv) :=
        htorus_range_eq.symm.subset ⟨t₂, rfl⟩
      obtain ⟨w, hw⟩ := ht_in
      refine ⟨w, Y₂.embedding_isOpenImmersion.base_open.injective ?_⟩
      exact (congrFun (congrArg (fun k => k.base) hlift_Y₂_fac) w).trans hw
    have hgX_surj : Function.Surjective gX.inv.left := fun t₁ =>
      ⟨gX.hom.left t₁, congrFun (congrArg (fun k => k.base) (congrArg Over.Hom.left gX.hom_inv_id)) t₁⟩
    ext z
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨gX.inv.left (lift_Y₂ w), rfl⟩
    · rintro ⟨t₁, rfl⟩
      obtain ⟨t₂, rfl⟩ := hgX_surj t₁
      obtain ⟨w, rfl⟩ := hlift_surj t₂
      exact ⟨w, rfl⟩
  have hι₀_π : ι₀ ≫ π =
      TauCeti.Toric.faceAffineToricSchemeMap hi₀ (bot_isFaceOf_toric hσ₀_reg.toIsToricCone) := by
    have hτ_emb_left : embZ₁ ≫ τ_Y_Z = gX.hom.left ≫ embY₂ :=
      congrArg Over.Hom.left hτ_Y_emb
    have hginv : gX.inv.left ≫ gX.hom.left = 𝟙 T₂.left := by
      rw [← Over.comp_left, gX.inv_hom_id]; rfl
    dsimp only [ι₀, π]
    rw [Category.assoc, Category.assoc, ← Category.assoc embZ₁, hτ_emb_left, Category.assoc,
      ← Category.assoc gX.inv.left, hginv, Category.id_comp, ← Category.assoc lift_Y₂,
      hlift_Y₂_fac, Category.assoc, eY₂_toric.inv_hom_id, Category.comp_id]
  -- Apply Helper 9 and Helper 10!
  obtain ⟨Φ₀, hΦ₀_le, eZ, hΦ₀_reg, hΦ₀_supp, hΦ₀_pi⟩ :=
    reconstruct_regular_fan_over_cone Z₁ hregZ₁ hi₀ hσ₀_reg π hπ_over ι₀ hι₀_range hι₀_π
  obtain ⟨Φ, hΦ_reg, hΦ_supp, hΦ_prod⟩ :=
    split_fan_prod_bot hi₁ hi₂ Φ₀ hΦ₀_reg hΦ₀_supp
  -- Step 7: Build `isSubdivision` and `pullback_iso` to assemble `LocalSubdivisionChart`!
  have hΦ_supp' : Φ.support = (σ₁_cone.val : Set (idx → ℝ)) := hΦ_supp
  have hΦ_supp_pos : Φ.support = (PointedCone.positive ℝ (idx → ℝ) : Set _) := by
    rw [hΦ_supp', hσ₁_eq]
  have hSub : Φ.IsSubdivision Φ_A :=
    { exists_cone_le := fun τ hτ => ⟨σ₁_cone.val, σ₁_cone.property, fun x hx => by
        change x ∈ (σ₁_cone.val : Set (idx → ℝ))
        rw [← hΦ_supp']
        exact Φ.mem_support.mpr ⟨τ, hτ, hx⟩⟩
      support_eq := by
        rw [hΦ_supp']
        ext x
        rw [Φ_A.mem_support]
        constructor
        · intro hx; exact ⟨σ₁_cone.val, σ₁_cone.property, hx⟩
        · rintro ⟨τ, hτ, hxτ⟩
          exact ((TauCeti.Toric.Fan.mem_ofCone_cones hi₁ _).mp hτ).le hxτ }
  have hpb_ΦT := isPullback_overTensor (Φ.algebraicRealization.asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X
  let idΦ : Φ.algebraicRealization ≅ (Φ.algebraicRealization.asOver 𝐒).left := eqToIso rfl
  have hidΦ_hom : idΦ.hom ≫ (Φ.algebraicRealization.asOver 𝐒).hom = Φ.algebraicRealizationStructureMap :=
    Category.id_comp _
  have hidΦ_inv : idΦ.inv ≫ Φ.algebraicRealizationStructureMap = (Φ.algebraicRealization.asOver 𝐒).hom :=
    Category.id_comp _
  let pbIso_ΦT : pullback Φ.algebraicRealizationStructureMap Φ_T.algebraicRealizationStructureMap ≅
      pullback (Φ.algebraicRealization.asOver 𝐒).hom (splitTorusOver 𝐒 (Fin m)).X.hom :=
    { hom := pullback.lift (pullback.fst _ _ ≫ idΦ.hom) (pullback.snd _ _ ≫ e_ΦT.hom) (by
        rw [Category.assoc, hidΦ_hom, Category.assoc, he_ΦT_over, pullback.condition])
      inv := pullback.lift (pullback.fst _ _ ≫ idΦ.inv) (pullback.snd _ _ ≫ e_ΦT.inv) (by
        rw [Category.assoc, hidΦ_inv, Category.assoc, ← he_ΦT_over, Iso.inv_hom_id_assoc,
          pullback.condition])
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp, pullback.lift_fst_assoc,
            Category.assoc, Iso.hom_inv_id, Category.comp_id]
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp, pullback.lift_snd_assoc,
            Category.assoc, Iso.hom_inv_id, Category.comp_id]
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp, pullback.lift_fst_assoc,
            Category.assoc, Iso.inv_hom_id, Category.comp_id]
        · rw [Category.assoc, pullback.lift_snd, Category.id_comp, pullback.lift_snd_assoc,
            Category.assoc, Iso.inv_hom_id, Category.comp_id] }
  let eΦ_prod : (Φ.prod Φ_T).algebraicRealization ≅
      (Φ.algebraicRealization.asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).left :=
    (Φ.algebraicProdIso Φ_T) ≪≫ pbIso_ΦT ≪≫ hpb_ΦT.isoPullback.symm
  let eFan_eq : Φ₀.algebraicRealization ≅ (Φ.prod Φ_T).algebraicRealization :=
    eqToIso (congrArg TauCeti.Toric.Fan.algebraicRealization hΦ_prod.symm)
  let eZ_prod : Z₁.X.left ≅ (Φ.algebraicRealization.asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).left :=
    eZ.symm ≪≫ eFan_eq ≪≫ eΦ_prod
  let q_map := (((hSub.toFanHom.algebraicMap.asOver 𝐒 ≫ e_ΦA.hom.asOver 𝐒) ▷
      (splitTorusOver 𝐒 (Fin m)).X).left)
  have hprod_intertwine :
      ((hSub.toFanHom).prodMap (TauCeti.Toric.FanHom.id Φ_T)).algebraicMap ≫ eY₂_prod.hom =
      eΦ_prod.hom ≫ q_map := by
    have hcomp_pb := TauCeti.Toric.FanHom.algebraicMap_prodMap_comp_algebraicProdComparison
      hSub.toFanHom (TauCeti.Toric.FanHom.id Φ_T)
    let fst_AT := (fst (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left
    let snd_AT := (snd (𝔸(idx; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left
    let fst_ΦT := (fst (Φ.algebraicRealization.asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left
    let snd_ΦT := (snd (Φ.algebraicRealization.asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left
    have hfst : ((hSub.toFanHom).prodMap (TauCeti.Toric.FanHom.id Φ_T)).algebraicMap ≫
          eY₂_prod.hom ≫ fst_AT = eΦ_prod.hom ≫ q_map ≫ fst_AT := by
      have h2 : eΦ_prod.hom ≫ fst_ΦT =
          (Φ.algebraicProdComparison Φ_T) ≫ pullback.fst _ _ ≫ idΦ.hom := by
        simp only [eΦ_prod, Iso.trans_hom, Iso.symm_hom, TauCeti.Toric.Fan.algebraicProdIso_hom, Category.assoc]
        rw [show hpb_ΦT.isoPullback.inv ≫ fst_ΦT = pullback.fst _ _ from
          (Iso.inv_comp_eq hpb_ΦT.isoPullback).mpr (IsPullback.isoPullback_hom_fst hpb_ΦT).symm]
        exact congrArg ((Φ.algebraicProdComparison Φ_T) ≫ ·) (pullback.lift_fst _ _ _)
      let alg_sub : (Φ.algebraicRealization.asOver 𝐒).left ⟶ Φ_A.algebraicRealization :=
        idΦ.inv ≫ hSub.toFanHom.algebraicMap
      have hq_fst : q_map ≫ fst_AT = fst_ΦT ≫ alg_sub ≫ e_ΦA_ov.hom :=
        congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerRight_fst
          (hSub.toFanHom.algebraicMap.asOver 𝐒 ≫ e_ΦA.hom.asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X)
      rw [hprod_fst, ← Category.assoc, hcomp_pb, Category.assoc, pullback.lift_fst_assoc,
        hq_fst, ← Category.assoc eΦ_prod.hom fst_ΦT, h2]
      dsimp only [alg_sub]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have hsnd : ((hSub.toFanHom).prodMap (TauCeti.Toric.FanHom.id Φ_T)).algebraicMap ≫
          eY₂_prod.hom ≫ snd_AT = eΦ_prod.hom ≫ q_map ≫ snd_AT := by
      have h2 : eΦ_prod.hom ≫ snd_ΦT = (Φ.algebraicProdComparison Φ_T) ≫ pullback.snd _ _ ≫ e_ΦT.hom := by
        simp only [eΦ_prod, Iso.trans_hom, Iso.symm_hom, TauCeti.Toric.Fan.algebraicProdIso_hom, Category.assoc]
        rw [show hpb_ΦT.isoPullback.inv ≫ snd_ΦT = pullback.snd _ _ from
          (Iso.inv_comp_eq hpb_ΦT.isoPullback).mpr (IsPullback.isoPullback_hom_snd hpb_ΦT).symm]
        exact congrArg ((Φ.algebraicProdComparison Φ_T) ≫ ·) (pullback.lift_snd _ _ _)
      have hq_snd : q_map ≫ snd_AT = snd_ΦT :=
        congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerRight_snd
          (hSub.toFanHom.algebraicMap.asOver 𝐒 ≫ e_ΦA.hom.asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X)
      rw [hprod_snd, ← Category.assoc, hcomp_pb, Category.assoc, pullback.lift_snd_assoc,
        TauCeti.Toric.FanHom.algebraicMap_id, Category.comp_id, hq_snd, h2]
    exact hpb_AT.hom_ext (by simpa only [Category.assoc] using hfst)
      (by simpa only [Category.assoc] using hsnd)
  have heZ_intertwine : eZ.hom ≫ π ≫ eChart_σ₀.hom =
      eFan_eq.hom ≫ ((hSub.toFanHom).prodMap (TauCeti.Toric.FanHom.id Φ_T)).algebraicMap := by
    apply Φ₀.isColimitAffineToricCocone.hom_ext
    intro τ
    rw [TauCeti.Toric.Fan.affineToricCocone_ι_app]
    change Φ₀.affineToricChartι τ ≫ eZ.hom ≫ π ≫ eChart_σ₀.hom =
      Φ₀.affineToricChartι τ ≫ eFan_eq.hom ≫ ((hSub.toFanHom).prodMap (TauCeti.Toric.FanHom.id Φ_T)).algebraicMap
    rw [← Category.assoc eZ.hom π, ← Category.assoc (Φ₀.affineToricChartι τ),
      hΦ₀_pi τ, heChart_σ₀_hom]
    have haux : ∀ (Ψ : TauCeti.Toric.Fan i₀) (heq : Ψ = Φ.prod Φ_T) (τ' : Ψ.cones)
        (hle : τ'.val ≤ σ₀),
        TauCeti.Toric.affineToricSchemeMap hi₀ hi₀ (AddMonoidHom.id _) LinearMap.id
          (fun _ => rfl) (fun _ hx => hle hx) ≫ (Φ_A.prod Φ_T).affineToricChartι σ₀_cone =
        Ψ.affineToricChartι τ' ≫ eqToHom (congrArg TauCeti.Toric.Fan.algebraicRealization heq) ≫
          ((hSub.toFanHom).prodMap (TauCeti.Toric.FanHom.id Φ_T)).algebraicMap := by
      rintro Ψ rfl τ' hle
      simp only [eqToHom_refl, Category.id_comp]
      let ψ_prod := (hSub.toFanHom).prodMap (TauCeti.Toric.FanHom.id Φ_T)
      have hψ_lat : ψ_prod.latticeMap = AddMonoidHom.id _ := by
        rw [TauCeti.Toric.FanHom.prodMap_latticeMap, hSub.toFanHom_latticeMap,
          TauCeti.Toric.FanHom.id_latticeMap]
        exact AddMonoidHom.ext fun ⟨_, _⟩ => rfl
      have hψ_real : ψ_prod.realMap = LinearMap.id := by
        rw [TauCeti.Toric.FanHom.prodMap_realMap, hSub.toFanHom_realMap,
          TauCeti.Toric.FanHom.id_realMap]
        exact LinearMap.ext fun ⟨_, _⟩ => rfl
      have hmaps : Set.MapsTo ψ_prod.realMap (τ'.val : Set _) (σ₀_cone.val : Set _) :=
        fun _ hx => by rw [hψ_real]; exact hle hx
      have hcongr : TauCeti.Toric.affineToricSchemeMap hi₀ hi₀ (AddMonoidHom.id _) LinearMap.id
          (fun _ => rfl) (fun _ hx => hle hx) =
        TauCeti.Toric.affineToricSchemeMap hi₀ hi₀ ψ_prod.latticeMap ψ_prod.realMap
          ψ_prod.map_lattice hmaps :=
        TauCeti.Toric.affineToricSchemeMap.congr_simp hi₀ hi₀ _ _ hψ_lat.symm _ _ hψ_real.symm _ _
      rw [hcongr]
      exact (TauCeti.Toric.FanHom.affineToricChartι_comp_algebraicMap_of_mapsTo
        ψ_prod τ' σ₀_cone hmaps).symm
    exact haux Φ₀ hΦ_prod.symm τ (hΦ₀_le τ.val τ.property)
  have heZ_prod_comm : eZ_prod.hom ≫ q_map = τ_Y_Z ≫ e.hom.left := by
    apply (cancel_epi eZ.hom).mp
    calc eZ.hom ≫ eZ_prod.hom ≫ q_map
        = eFan_eq.hom ≫ eΦ_prod.hom ≫ q_map := by
          simp only [eZ_prod, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
      _ = eFan_eq.hom ≫ ((hSub.toFanHom).prodMap (TauCeti.Toric.FanHom.id Φ_T)).algebraicMap ≫
            eY₂_prod.hom := by rw [← hprod_intertwine]
      _ = eZ.hom ≫ π ≫ eChart_σ₀.hom ≫ eY₂_prod.hom := by
          rw [← Category.assoc, ← heZ_intertwine, Category.assoc, Category.assoc]
      _ = eZ.hom ≫ τ_Y_Z ≫ e.hom.left := by
          have h1 : eY₂_toric.hom ≫ eChart_σ₀.hom ≫ eY₂_prod.hom = e.hom.left := by
            simp only [eY₂_toric, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
              Iso.inv_hom_id, Category.comp_id]
            rfl
          rw [show π ≫ eChart_σ₀.hom ≫ eY₂_prod.hom = τ_Y_Z ≫ eY₂_toric.hom ≫ eChart_σ₀.hom ≫ eY₂_prod.hom
            from Category.assoc _ _ _, h1]
  have hpb_final : IsPullback f_new (η₁_new ≫ eZ_prod.hom) (η_new ≫ e.hom.left) q_map := by
    have hsq_iso : IsPullback eZ_prod.hom τ_Y_Z q_map e.hom.left := by
      have : IsIso eZ_prod.hom := inferInstance
      have : IsIso e.hom.left := show IsIso ((Over.forget 𝐒).mapIso e).hom from inferInstance
      exact IsPullback.of_horiz_isIso ⟨heZ_prod_comm⟩
    exact (IsPullback.paste_horiz hpb_Z₁ hsq_iso).flip
  let η_chart : ToroidalChartAtPoint W₂ U₂ p :=
    { chart :=
        { V := V_new
          p_mem_V := hp_Vnew
          X := Y₂
          eta := η_new
          eta_over_base := hη_new_over
          eta_etale := hη_new_etale }
      torus_preimage := hη_new_torus }
  refine ⟨Φ, hΦ_supp_pos, hΦ_reg, ⟨{
    η := η_chart
    m := m
    dim_eq := dim_eq
    e := e
    torus_iff := torus_iff
    coord_iff := coord_iff
    isSubdivision := hSub
    pullback_iso := ⟨Over.isoMk hpb_final.isoPullback hpb_final.isoPullback_hom_fst⟩ }⟩⟩

end HodgeAtoms
