module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.pullback_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.toric_equivariance
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import TauCeti.Geometry.Toric.Algebraic.Fan.TorusAction.Action

/-!
# The pullback of a toric subdivision morphism depends on the coordinates only up to units

Let `Δ` be a subdivision of a cone complex, `c` a cell, and `a`, `a'` two morphisms from a scheme
`V` to the affine space on the rays of `c` whose coordinates differ by units. Then the pullbacks
of the toric morphism of `Δ` at `c` along `a` and `a'` agree over `V`: the units define a morphism
from `V` to the dense torus, and the toric morphism is equivariant.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory TauCeti.Toric Multiplicative
open scoped MonObj TensorProduct

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

section Functions

variable {V : Scheme.{0}}

/-- The pullback of a function on a spectrum along a morphism to the spectrum. -/
private noncomputable def specPullback {R : CommRingCat.{0}} (g : V ⟶ Spec R) : R →+* Γ(V, ⊤) :=
  ((Scheme.ΓSpecIso R).inv ≫ g.appTop).hom

private lemma specPullback_apply {R : CommRingCat.{0}} (g : V ⟶ Spec R) (r : R) :
    specPullback g r = g.appTop ((Scheme.ΓSpecIso R).inv r) := rfl

private lemma specPullback_comp {R S : CommRingCat.{0}} (g : V ⟶ Spec S) (φ : R ⟶ S) (r : R) :
    specPullback (g ≫ Spec.map φ) r = specPullback g (φ r) := by
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) r
  simp only [CommRingCat.comp_apply] at h
  rw [specPullback_apply, specPullback_apply, h, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

private lemma specPullback_toSpecΓ (r : Γ(V, ⊤)) : specPullback V.toSpecΓ r = r := by
  rw [specPullback_apply, Scheme.toSpecΓ_appTop, ← CommRingCat.comp_apply, Iso.inv_hom_id]
  rfl

private lemma toSpecΓ_specMap_specPullback {R : CommRingCat.{0}} (g : V ⟶ Spec R) :
    V.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (specPullback g)) = g := by
  show V.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop) = g
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

end Functions

section Fan

variable {N M J : Type} [AddCommGroup N] [AddCommGroup M] [Module ℝ M] {i : N →+ M}
  (hi : IsIntegralLattice i)

/-- The pullback of a monomial along the affine torus action is the product of the pullbacks. -/
private lemma specPullback_affineToricSchemeAction {V : Scheme.{0}} (σ : PointedCone ℝ M)
    (t : V ⟶ affineToricScheme hi (⊥ : PointedCone ℝ M)) (y : V ⟶ affineToricScheme hi σ)
    (h : t ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing hi ⊥))) =
      y ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing hi σ))))
    (m : dualSemigroup hi σ) :
    specPullback (pullback.lift t y h ≫ affineToricSchemeAction hi σ)
        (MonoidAlgebra.single (ofAdd m) (1 : ℂ) : affineCoordinateRing hi σ) =
      specPullback t (MonoidAlgebra.single (ofAdd (⟨m, by simp⟩ : dualSemigroup hi ⊥)) (1 : ℂ) :
          affineCoordinateRing hi ⊥) *
        specPullback y (MonoidAlgebra.single (ofAdd m) (1 : ℂ) : affineCoordinateRing hi σ) := by
  let s := pullback.lift t y h ≫ (pullbackSpecIso ℂ (affineCoordinateRing hi ⊥)
    (affineCoordinateRing hi σ)).hom
  have h1 : pullback.lift t y h ≫ affineToricSchemeAction hi σ =
      s ≫ Spec.map (CommRingCat.ofHom (affineCoordinateRingCoaction hi σ).toRingHom) := by
    rw [(Iso.inv_comp_eq _).1 (pullbackSpecIso_inv_comp_affineToricSchemeAction hi σ),
      Category.assoc]
  have h2 : s ≫ Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) = t := by
    simp [s]
  have h3 : s ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight (R := ℂ) (A := affineCoordinateRing hi ⊥)
        (B := affineCoordinateRing hi σ)).toRingHom) = y := by
    simp [s]
  rw [h1, specPullback_comp]
  conv_rhs => rw [← h2, ← h3, specPullback_comp, specPullback_comp, ← map_mul]
  congr 1
  refine (affineCoordinateRingCoaction_single hi σ m 1).trans ?_
  show _ = (_ ⊗ₜ[ℂ] 1) * (1 ⊗ₜ[ℂ] _)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

variable [Fintype J] (b : Module.Basis J ℤ N)

/-- Two morphisms over `Spec ℂ` to the dense torus agree when all characters pull back to the same
functions. -/
private lemma torusPoint_ext {V : Over 𝐒}
    {t t' : V ⟶ (affineToricScheme hi (⊥ : PointedCone ℝ M)).asOver 𝐒}
    (h : ∀ m : dualSemigroup hi (⊥ : PointedCone ℝ M),
      specPullback t.left (MonoidAlgebra.single (ofAdd m) (1 : ℂ) :
          affineCoordinateRing hi (⊥ : PointedCone ℝ M)) =
        specPullback t'.left (MonoidAlgebra.single (ofAdd m) (1 : ℂ) :
          affineCoordinateRing hi (⊥ : PointedCone ℝ M))) : t = t' := by
  have halg : ∀ s : V ⟶ (affineToricScheme hi (⊥ : PointedCone ℝ M)).asOver 𝐒, ∀ z : ℂ,
      specPullback s.left (algebraMap ℂ (affineCoordinateRing hi (⊥ : PointedCone ℝ M)) z) =
        specPullback V.hom z := by
    intro s z
    refine (specPullback_comp s.left (CommRingCat.ofHom (algebraMap ℂ _)) z).symm.trans ?_
    exact congrArg (fun g : V.left ⟶ 𝐒 => specPullback g z) (Over.w s)
  apply Over.OverMorphism.ext
  rw [← toSpecΓ_specMap_specPullback t.left, ← toSpecΓ_specMap_specPullback t'.left]
  congr 3
  refine MonoidAlgebra.ringHom_ext (fun z => ?_) (fun m => h (toAdd m))
  exact (halg t z).trans (halg t' z).symm

/-- A character pulls back along a product of torus points to the product of its pullbacks. -/
private lemma specPullback_torusPoint_mul {V : Over 𝐒}
    (t t' : V ⟶ (affineToricScheme hi (⊥ : PointedCone ℝ M)).asOver 𝐒)
    (m : dualSemigroup hi (⊥ : PointedCone ℝ M)) :
    specPullback (t * t').left (MonoidAlgebra.single (ofAdd m) (1 : ℂ) :
        affineCoordinateRing hi (⊥ : PointedCone ℝ M)) =
      specPullback t.left (MonoidAlgebra.single (ofAdd m) (1 : ℂ) :
          affineCoordinateRing hi (⊥ : PointedCone ℝ M)) *
        specPullback t'.left (MonoidAlgebra.single (ofAdd m) (1 : ℂ) :
          affineCoordinateRing hi (⊥ : PointedCone ℝ M)) := by
  have hover := (Over.w t).trans (Over.w t').symm
  refine Eq.trans ?_ (specPullback_affineToricSchemeAction hi ⊥ t.left t'.left hover m)
  congr 2
  rw [(Iso.inv_comp_eq _).1 (pullbackSpecIso_inv_comp_affineToricSchemeAction hi ⊥),
    affineCoordinateRingCoaction_bot]
  exact congrArg (pullback.lift t.left t'.left hover ≫ ·) mul_spec_asOver_spec_left

/-- Every character pulls back along the identity torus point to `1`. -/
private lemma specPullback_torusPoint_one {V : Over 𝐒}
    (m : dualSemigroup hi (⊥ : PointedCone ℝ M)) :
    specPullback (1 : V ⟶ (affineToricScheme hi (⊥ : PointedCone ℝ M)).asOver 𝐒).left
      (MonoidAlgebra.single (ofAdd m) (1 : ℂ) :
        affineCoordinateRing hi (⊥ : PointedCone ℝ M)) = 1 := by
  have h1 : (1 : V ⟶ (affineToricScheme hi (⊥ : PointedCone ℝ M)).asOver 𝐒).left =
      (toUnit V).left ≫ Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom ℂ
        (affineCoordinateRing hi (⊥ : PointedCone ℝ M))).toRingHom) :=
    congrArg ((toUnit V).left ≫ ·) one_spec_asOver_spec_left
  rw [h1]
  refine (specPullback_comp _ _ _).trans ?_
  have h2 : (Bialgebra.counitAlgHom ℂ (affineCoordinateRing hi (⊥ : PointedCone ℝ M)))
      (MonoidAlgebra.single (ofAdd m) (1 : ℂ)) = 1 := by simp
  exact (congrArg _ h2).trans (map_one _)

/-- The torus point of a family of units: a character `m` pulls back to the product of the powers
`u j ^ m (b j)`. -/
private lemma exists_torusPoint (V : Over 𝐒) (u : J → Γ(V.left, ⊤)ˣ) :
    ∃ t : V ⟶ (affineToricScheme hi (⊥ : PointedCone ℝ M)).asOver 𝐒,
      ∀ m : dualSemigroup hi (⊥ : PointedCone ℝ M),
        specPullback t.left (MonoidAlgebra.single (ofAdd m) (1 : ℂ) :
          affineCoordinateRing hi (⊥ : PointedCone ℝ M)) =
            ((∏ j, u j ^ ((m : N →+ ℤ) (b j)) : Γ(V.left, ⊤)ˣ) : Γ(V.left, ⊤)) := by
  let := (specPullback V.hom).toAlgebra
  let F : Multiplicative (dualSemigroup hi (⊥ : PointedCone ℝ M)) →* Γ(V.left, ⊤)ˣ :=
    { toFun m := ∏ j, u j ^ (((toAdd m : dualSemigroup hi (⊥ : PointedCone ℝ M)) : N →+ ℤ) (b j))
      map_one' := by simp
      map_mul' m m' := by simp [zpow_add, Finset.prod_mul_distrib] }
  let φ : affineCoordinateRing hi (⊥ : PointedCone ℝ M) →ₐ[ℂ] Γ(V.left, ⊤) :=
    MonoidAlgebra.lift _ _ _ ((Units.coeHom _).comp F)
  have hφ : V.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing hi ⊥))) = V.hom := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : φ.toRingHom.comp (algebraMap ℂ (affineCoordinateRing hi ⊥)) = specPullback V.hom :=
      φ.comp_algebraMap
    rw [this]
    exact toSpecΓ_specMap_specPullback V.hom
  refine ⟨Over.homMk (V.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.toRingHom))
    ((Category.assoc _ _ _).trans hφ), fun m => ?_⟩
  refine (specPullback_comp _ _ _).trans ((specPullback_toSpecΓ _).trans ?_)
  show φ _ = _
  rw [MonoidAlgebra.lift_single, one_smul]
  rfl

/-- The glued torus action on a point of an affine chart is the affine torus action. -/
private lemma lift_algebraicRealizationAction {Φ : TauCeti.Toric.Fan i} (σ : Φ.cones)
    {V : Scheme.{0}} (t : V ⟶ affineToricScheme Φ.lattice (⊥ : PointedCone ℝ M))
    (y : V ⟶ affineToricScheme Φ.lattice σ.val) (x : V ⟶ Φ.algebraicRealization)
    (hx : y ≫ Φ.affineToricChartι σ = x)
    (h : t ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing Φ.lattice ⊥))) =
      y ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing Φ.lattice σ.val))))
    (h' : t ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing Φ.lattice ⊥))) =
      x ≫ Φ.algebraicRealizationStructureMap) :
    pullback.lift t x h' ≫ Φ.algebraicRealizationAction =
      (pullback.lift t y h ≫ affineToricSchemeAction Φ.lattice σ.val) ≫
        Φ.affineToricChartι σ := by
  have hlift : pullback.lift t x h' =
      pullback.lift t y h ≫ TauCeti.Toric.Fan.algebraicRealizationActionChartMap σ := by
    apply pullback.hom_ext
    · rw [Category.assoc, TauCeti.Toric.Fan.algebraicRealizationActionChartMap_comp_fst,
        pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, TauCeti.Toric.Fan.algebraicRealizationActionChartMap_comp_snd,
        pullback.lift_snd, pullback.lift_snd_assoc, hx]
  rw [hlift, Category.assoc, Category.assoc,
    TauCeti.Toric.Fan.algebraicRealizationActionChartMap_comp_algebraicRealizationAction]

/-- On underlying schemes, a torus point acts through the glued torus action. -/
private lemma smul_left_eq {Φ : TauCeti.Toric.Fan i} {V : Over 𝐒}
    (t : V ⟶ (affineToricScheme Φ.lattice (⊥ : PointedCone ℝ M)).asOver 𝐒)
    (x : V ⟶ Φ.algebraicRealization.asOver 𝐒) :
    (t • x).left = pullback.lift t.left x.left ((Over.w t).trans (Over.w x).symm) ≫
      Φ.algebraicRealizationAction :=
  congrArg (pullback.lift t.left x.left ((Over.w t).trans (Over.w x).symm) ≫ ·)
    ((congrArg (fun f => f.left) Φ.algebraicRealizationModObj_smul).trans
      Φ.algebraicRealizationActionOver_left)

/-- Precomposing a morphism into a pullback precomposes its two components. -/
private lemma comp_pullback_lift {O P X Y S : Scheme.{0}} (j : O ⟶ P) (a : P ⟶ X) (b : P ⟶ Y)
    {f : X ⟶ S} {g : Y ⟶ S} (w : a ≫ f = b ≫ g) (w' : (j ≫ a) ≫ f = (j ≫ b) ≫ g) :
    j ≫ pullback.lift a b w = pullback.lift (j ≫ a) (j ≫ b) w' := by
  apply pullback.hom_ext <;> simp

/-- Acting by an invertible point and then by its inverse changes nothing. -/
private lemma smul_smul_of_mul_eq_one {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G W V Z : C} [MonObj G] [ModObj G W] {u u' : V ⟶ G} (hu : u' * u = 1) (g : Z ⟶ V)
    (x : Z ⟶ W) : (g ≫ u') • (g ≫ u) • x = x := by
  rw [smul_smul, ← MonObj.comp_mul, hu, MonObj.comp_one, one_smul]

/-- Acting by a torus point keeps the points of an affine chart in the chart. -/
private lemma smul_mem_range_affineToricChartι {Φ : TauCeti.Toric.Fan i} (σ : Φ.cones) {P : Over 𝐒}
    (t : P ⟶ (affineToricScheme Φ.lattice (⊥ : PointedCone ℝ M)).asOver 𝐒)
    (x : P ⟶ Φ.algebraicRealization.asOver 𝐒) {z : P.left}
    (hz : x.left z ∈ Set.range (Φ.affineToricChartι σ)) :
    (t • x).left z ∈ Set.range (Φ.affineToricChartι σ) := by
  let O : P.left.Opens := x.left ⁻¹ᵁ (Φ.affineToricChartι σ).opensRange
  have hO : Set.range (O.ι ≫ x.left) ⊆ Set.range (Φ.affineToricChartι σ) := by
    rintro _ ⟨w, rfl⟩
    exact w.2
  let y : O.toScheme ⟶ affineToricScheme Φ.lattice σ.val :=
    IsOpenImmersion.lift (Φ.affineToricChartι σ) (O.ι ≫ x.left) hO
  have hy : y ≫ Φ.affineToricChartι σ = O.ι ≫ x.left := IsOpenImmersion.lift_fac _ _ _
  have ht : t.left ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing Φ.lattice ⊥))) =
      P.hom := Over.w t
  have hx : x.left ≫ Φ.algebraicRealizationStructureMap = P.hom := Over.w x
  have h' : (O.ι ≫ t.left) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ
      (affineCoordinateRing Φ.lattice ⊥))) = (O.ι ≫ x.left) ≫ Φ.algebraicRealizationStructureMap :=
    (Category.assoc _ _ _).trans ((congrArg (O.ι ≫ ·) (ht.trans hx.symm)).trans
      (Category.assoc _ _ _).symm)
  have h : (O.ι ≫ t.left) ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ
      (affineCoordinateRing Φ.lattice ⊥))) =
        y ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing Φ.lattice σ.val))) := by
    exact h'.trans ((congrArg (· ≫ Φ.algebraicRealizationStructureMap) hy.symm).trans
      ((Category.assoc _ _ _).trans
        (congrArg (y ≫ ·) (Φ.affineToricChartι_comp_algebraicRealizationStructureMap σ))))
  have key := lift_algebraicRealizationAction σ (O.ι ≫ t.left) y (O.ι ≫ x.left) hy h h'
  have hl : O.ι ≫ pullback.lift t.left x.left ((Over.w t).trans (Over.w x).symm) =
      pullback.lift (O.ι ≫ t.left) (O.ι ≫ x.left) h' :=
    comp_pullback_lift _ _ _ _ _
  have h3 : O.ι ≫ (t • x).left = (pullback.lift (O.ι ≫ t.left) y h ≫
      affineToricSchemeAction Φ.lattice σ.val) ≫ Φ.affineToricChartι σ :=
    (congrArg (O.ι ≫ ·) (smul_left_eq t x)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Φ.algebraicRealizationAction) hl).trans key))
  exact ⟨_, (congrArg (fun k : O.toScheme ⟶ Φ.algebraicRealization => k ⟨z, hz⟩) h3).symm⟩

/-- Acting by a torus point multiplies the coordinates of a point of affine space by the values of
the coordinate characters. -/
private lemma smul_appTop_coord {V : Over 𝐒}
    (t : V ⟶ (affineToricScheme hi (⊥ : PointedCone ℝ M)).asOver 𝐒)
    (x : V ⟶ (TauCeti.Toric.Fan.affineSpace b hi).algebraicRealization.asOver 𝐒) (j : J) :
    ((t • x).left ≫ (TauCeti.Toric.Fan.affineSpaceAlgebraicIso b hi).hom).appTop
        (AffineSpace.coord _ j) =
      specPullback t.left (MonoidAlgebra.single
          (ofAdd (⟨(b.coord j).toAddMonoidHom, by simp⟩ : dualSemigroup hi ⊥)) (1 : ℂ) :
            affineCoordinateRing hi (⊥ : PointedCone ℝ M)) *
        (x.left ≫ (TauCeti.Toric.Fan.affineSpaceAlgebraicIso b hi).hom).appTop
          (AffineSpace.coord _ j) := by
  let σ := TauCeti.Toric.Fan.affineSpaceMaximalCone b hi
  let e := (TauCeti.Toric.Fan.affineSpace b hi).affineToricChartι σ
  have : IsIso e := inferInstanceAs (IsIso ((TauCeti.Toric.Fan.affineSpace b hi).affineToricChartι
    (TauCeti.Toric.Fan.affineSpaceMaximalCone b hi)))
  let e' := CategoryTheory.inv e
  let y := x.left ≫ e'
  have hy : y ≫ e = x.left := (Category.assoc _ _ _).trans
    ((congrArg (x.left ≫ ·) (IsIso.inv_hom_id e)).trans (Category.comp_id _))
  have hcoord : ∀ z : V.left ⟶ (TauCeti.Toric.Fan.affineSpace b hi).affineToricChart σ,
      (z ≫ e ≫ (TauCeti.Toric.Fan.affineSpaceAlgebraicIso b hi).hom).appTop
          (AffineSpace.coord _ j) =
        specPullback z (MonoidAlgebra.single (ofAdd ⟨(b.coord j).toAddMonoidHom,
          TauCeti.Toric.Fan.coord_mem_dualSemigroup_affineSpace b hi j σ⟩) (1 : ℂ)) := by
    intro z
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      TauCeti.Toric.Fan.affineToricChartι_comp_affineSpaceAlgebraicIso_hom_appTop_coord,
      specPullback_apply]
  have hyover : t.left ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing hi ⊥))) =
      y ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (affineCoordinateRing hi σ.val))) := by
    refine (Over.w t).trans ((Over.w x).symm.trans ?_)
    rw [← TauCeti.Toric.Fan.affineToricChartι_comp_algebraicRealizationStructureMap _ σ,
      ← Category.assoc]
    exact congrArg (· ≫ _) hy.symm
  have hsmul : (t • x).left =
      (pullback.lift t.left y hyover ≫ affineToricSchemeAction hi σ.val) ≫ e :=
    (smul_left_eq t x).trans (lift_algebraicRealizationAction σ t.left y x.left hy hyover _)
  have h1 : (t • x).left ≫ (TauCeti.Toric.Fan.affineSpaceAlgebraicIso b hi).hom =
      (pullback.lift t.left y hyover ≫ affineToricSchemeAction hi σ.val) ≫ e ≫
        (TauCeti.Toric.Fan.affineSpaceAlgebraicIso b hi).hom :=
    (congrArg (· ≫ (TauCeti.Toric.Fan.affineSpaceAlgebraicIso b hi).hom) hsmul).trans
      (Category.assoc _ _ _)
  have h2 : x.left ≫ (TauCeti.Toric.Fan.affineSpaceAlgebraicIso b hi).hom =
      y ≫ e ≫ (TauCeti.Toric.Fan.affineSpaceAlgebraicIso b hi).hom :=
    (congrArg (· ≫ (TauCeti.Toric.Fan.affineSpaceAlgebraicIso b hi).hom) hy.symm).trans
      (Category.assoc _ _ _)
  refine (congrArg (fun g => g.appTop (AffineSpace.coord _ j)) h1).trans ?_
  refine Eq.trans ?_ (congrArg (fun g => _ * g.appTop (AffineSpace.coord _ j)) h2).symm
  exact (hcoord _).trans ((specPullback_affineToricSchemeAction hi σ.val t.left y hyover _).trans
    (congrArg (_ * ·) (hcoord y).symm))

end Fan

/-- If the coordinates of two morphisms `a`, `a'` from `V` to the affine space on the rays of `c`
differ by units, then a pullback over `V` of the toric morphism of a subdivision at `c` along `a`
is also a pullback along `a'`, and the new projection carries the same points into each affine toric
chart. -/
theorem exists_isPullback_toricMap_of_units {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell)
    [Fintype (K.rays c)] {V P : Scheme.{0}} {p : P ⟶ V} {q : P ⟶ (Δ.fan c).algebraicRealization}
    {a a' : V ⟶ 𝔸(K.rays c; 𝐒)} (hS : a ≫ (𝔸(K.rays c; 𝐒) ↘ 𝐒) = a' ≫ (𝔸(K.rays c; 𝐒) ↘ 𝐒))
    (u : K.rays c → Γ(V, ⊤)ˣ)
    (hu : ∀ r, a'.appTop (AffineSpace.coord _ r) = u r * a.appTop (AffineSpace.coord _ r))
    (h : IsPullback p q a (Δ.toricMap c).left) :
    ∃ q' : P ⟶ (Δ.fan c).algebraicRealization, IsPullback p q' a' (Δ.toricMap c).left ∧
      ∀ (σ : (Δ.fan c).cones) (x : P), q' x ∈ Set.range ((Δ.fan c).affineToricChartι σ) ↔
        q x ∈ Set.range ((Δ.fan c).affineToricChartι σ) := by
  let b := Pi.basisFun ℤ (K.rays c)
  let hi := (Δ.fan c).lattice
  let hsub := Δ.isSubdivision_affineSpace c
  let I := TauCeti.Toric.Fan.affineSpaceAlgebraicIso b hi
  let π := hsub.toFanHom.algebraicMap
  let : ModObj ((affineToricScheme hi ⊥).asOver 𝐒) ((Δ.fan c).algebraicRealization.asOver 𝐒) :=
    (Δ.fan c).algebraicRealizationModObj
  let : ModObj ((affineToricScheme hi ⊥).asOver 𝐒)
    ((TauCeti.Toric.Fan.affineSpace b hi).algebraicRealization.asOver 𝐒) :=
    (TauCeti.Toric.Fan.affineSpace b hi).algebraicRealizationModObj
  have : IsModHom ((affineToricScheme hi ⊥).asOver 𝐒) (π.asOver 𝐒) := isModHom_toFanHom hi hsub
  have hI : I.inv ≫ (TauCeti.Toric.Fan.affineSpace b hi).algebraicRealizationStructureMap =
      𝔸(K.rays c; 𝐒) ↘ 𝐒 := by
    rw [Iso.inv_comp_eq]
    exact (comp_over I.hom 𝐒).symm
  have hT : (Δ.toricMap c).left = π ≫ I.hom := Δ.toricMap_left c
  let Vo : Over 𝐒 := Over.mk (a ≫ (𝔸(K.rays c; 𝐒) ↘ 𝐒))
  let Po : Over 𝐒 := Over.mk (p ≫ Vo.hom)
  let ao : Vo ⟶ (TauCeti.Toric.Fan.affineSpace b hi).algebraicRealization.asOver 𝐒 :=
    Over.homMk (a ≫ I.inv) ((Category.assoc _ _ _).trans (congrArg (a ≫ ·) hI))
  let po : Po ⟶ Vo := Over.homMk p rfl
  have hq : q ≫ (Δ.fan c).algebraicRealizationStructureMap = p ≫ Vo.hom := by
    have h1 := Over.w (Δ.toricMap c)
    have h2 : (Δ.toricMap c).left ≫ (𝔸(K.rays c; 𝐒) ↘ 𝐒) =
      (Δ.fan c).algebraicRealizationStructureMap := h1
    rw [← h2]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h.w.symm)).trans (Category.assoc _ _ _)
  let qo : Po ⟶ (Δ.fan c).algebraicRealization.asOver 𝐒 := Over.homMk q hq
  have h0 : IsPullback p q (a ≫ I.inv) π := by
    refine IsPullback.of_iso h (Iso.refl _) (Iso.refl _) (Iso.refl _) I.symm ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp [hT]
  have ho : IsPullback po qo ao (π.asOver 𝐒) :=
    IsPullback.of_map_of_faithful (Over.forget 𝐒) h0
  obtain ⟨t, ht⟩ := exists_torusPoint hi b Vo u
  obtain ⟨t', ht'⟩ := exists_torusPoint hi b Vo (fun r => (u r)⁻¹)
  have htt : t' * t = 1 := torusPoint_ext hi fun m => by
    rw [specPullback_torusPoint_mul, specPullback_torusPoint_one, ht, ht', ← Units.val_mul,
      ← Finset.prod_mul_distrib]
    simp
  have htt' : t * t' = 1 := torusPoint_ext hi fun m => by
    rw [specPullback_torusPoint_mul, specPullback_torusPoint_one, ht, ht', ← Units.val_mul,
      ← Finset.prod_mul_distrib]
    simp
  have h1 := (isPullback_smul ho t t' htt htt').map (Over.forget 𝐒)
  have hchar : ∀ r, ((∏ k, u k ^ (b.coord r (b k)) : Γ(V, ⊤)ˣ) : Γ(V, ⊤)) = u r := by
    intro r
    rw [Finset.prod_eq_single r]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  have ha' : (t • ao).left ≫ I.hom = a' := by
    apply AffineSpace.hom_ext
    · refine ((Category.assoc _ _ _).trans ?_).trans hS
      exact (congrArg ((t • ao).left ≫ ·) (comp_over I.hom 𝐒)).trans (Over.w (t • ao))
    · intro r
      rw [smul_appTop_coord hi b t ao r, ht, hu r]
      refine congrArg₂ (· * ·) (hchar r) ?_
      show ((a ≫ I.inv) ≫ I.hom).appTop _ = _
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hback : (po ≫ t') • ((po ≫ t) • qo) = qo := smul_smul_of_mul_eq_one htt po qo
  refine ⟨((po ≫ t) • qo).left, ?_, fun σ x => ⟨fun hx => ?_,
    fun hx => smul_mem_range_affineToricChartι σ (po ≫ t) qo hx⟩⟩
  swap
  · have h2 := smul_mem_range_affineToricChartι σ (po ≫ t') ((po ≫ t) • qo) hx
    rw [hback] at h2
    exact h2
  refine IsPullback.of_iso h1 (Iso.refl _) (Iso.refl _) (Iso.refl _) I ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact ha'.trans (Category.id_comp _).symm
  · exact hT.symm.trans (Category.id_comp _).symm

end HodgeAtoms
