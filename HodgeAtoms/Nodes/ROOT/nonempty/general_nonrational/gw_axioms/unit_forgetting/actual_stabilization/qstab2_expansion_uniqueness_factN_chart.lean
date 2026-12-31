module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_factN
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

open HomogeneousLocalization

/-- The polynomial affine chart `D₊(Xᵢ)` of the projective line, as an open of the projective
line in the form used by `chartSectionsEquiv`. -/
abbrev chartOpen (K : Type u) [Field K] (i : Fin 2) : (projectiveLine K).Opens :=
  projectiveLine.awayι K i ''ᵁ
    (⊤ : (Spec (.of (HomogeneousLocalization.Away
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
      (projectiveLine.coord K i)))).Opens)

/-- The preimage of the chart `D₊(Xᵢ)` under its own chart immersion is the whole chart source. -/
lemma preimage_chartOpen_awayι (K : Type u) [Field K] (i : Fin 2) :
    (projectiveLine.awayι K i) ⁻¹ᵁ (chartOpen K i) = ⊤ := by
  rw [chartOpen, Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.preimage_opensRange]

/-- The whole source of the chart immersion maps into the chart. -/
lemma top_le_awayι_preimage_chartOpen (K : Type u) [Field K] (i : Fin 2) :
    (⊤ : (Spec (.of (HomogeneousLocalization.Away
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
      (projectiveLine.coord K i)))).Opens) ≤
      (projectiveLine.awayι K i) ⁻¹ᵁ (chartOpen K i) := by
  rw [preimage_chartOpen_awayι]

/-- A point of the affine chart is the preimage of the whole chart. -/
lemma top_le_polynomialPoint_preimage_chartOpen (K : Type u) [Field K] (i : Fin 2) (t : K) :
    (⊤ : (Spec (.of K)).Opens) ≤
      (projectiveLine.polynomialPoint K (RingHom.id K) i t) ⁻¹ᵁ (chartOpen K i) := by
  rw [projectiveLine.polynomialPoint_eq_awayLift, Scheme.Hom.comp_preimage,
    preimage_chartOpen_awayι, Scheme.Hom.preimage_top]

/-- The pullback map of a chart immersion on all sections is the chart trivialization. -/
lemma awayι_appLE_eq_appIso (K : Type u) [Field K] (i : Fin 2)
    (s : Γ(projectiveLine K, chartOpen K i)) :
    (projectiveLine.awayι K i).appLE (chartOpen K i)
        (⊤ : (Spec (.of (HomogeneousLocalization.Away
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
          (projectiveLine.coord K i)))).Opens)
        (top_le_awayι_preimage_chartOpen K i) s
      = (Scheme.Hom.appIso (projectiveLine.awayι K i) ⊤).hom s := by
  rw [Scheme.Hom.appIso_hom']

/-- Two pullback maps with equal underlying scheme morphisms are equal. -/
lemma appLE_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (h1 : V ≤ f ⁻¹ᵁ U) (h2 : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V h1 = g.appLE U V h2 := by
  cases h
  rfl

/-- On the form `Spec R[X]` of a chart, the coordinate evaluation takes a polynomial `p` to its
value at `t`. -/
lemma awayLift_eval (K : Type u) [Field K] (i : Fin 2) (t : K) (p : Polynomial K) :
    (HomogeneousLocalization.Away.lift (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
      (projectiveLine.pointCoordinates K (RingHom.id K) i t)
      (by
        rw [projectiveLine.pointCoordinates_coord_self]
        exact isUnit_one))
      ((projectiveLine.awayEquivPolynomial K i).symm p) = p.eval t := by
  let φ := HomogeneousLocalization.Away.lift (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
      (projectiveLine.pointCoordinates K (RingHom.id K) i t)
      (by
        rw [projectiveLine.pointCoordinates_coord_self]
        exact isUnit_one)
  have hcomp : φ.comp (projectiveLine.awayEquivPolynomial K i).symm.toRingHom =
      Polynomial.eval₂RingHom (RingHom.id K) t := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        RingHom.id_apply]
      have hC : (projectiveLine.awayEquivPolynomial K i).symm.toRingHom (Polynomial.C c) =
          algebraMap K (Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
            (projectiveLine.coord K i)) c := by
        rw [← Polynomial.algebraMap_eq, ← (projectiveLine.awayEquivPolynomial K i).symm.commutes]
        rfl
      rw [hC]
      rw [← HomogeneousLocalization.Away.mk_zero_eq_algebraMap (f := projectiveLine.coord K i)
        (projectiveLine.coord_mem K i) c]
      change (HomogeneousLocalization.Away.lift (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
        (projectiveLine.pointCoordinates K (RingHom.id K) i t) _) _ = c
      rw [HomogeneousLocalization.Away.lift_mk]
      simp only [pow_zero, mul_one, Units.val_one, inv_one]
      simpa only [RingHom.id_apply] using
        projectiveLine.pointCoordinates_algebraMap K (RingHom.id K) i t c
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      have hX : (projectiveLine.awayEquivPolynomial K i).symm.toRingHom Polynomial.X =
          (projectiveLine.awayEquivPolynomial K i).symm Polynomial.X := rfl
      rw [hX, projectiveLine.awayEquivPolynomial_symm_X]
      change (HomogeneousLocalization.Away.lift (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
        (projectiveLine.pointCoordinates K (RingHom.id K) i t) _)
        (Away.mk (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
          (projectiveLine.coord_mem K i) 1 (projectiveLine.coord K i.rev) (by
            simpa using projectiveLine.coord_mem K i.rev)) = t
      rw [HomogeneousLocalization.Away.lift_mk]
      have hunit : (by
          rw [projectiveLine.pointCoordinates_coord_self]
          exact isUnit_one :
            IsUnit ((projectiveLine.pointCoordinates K (RingHom.id K) i t)
              (projectiveLine.coord K i))).unit = 1 := by
        apply Units.ext
        rw [IsUnit.unit_spec]
        rw [projectiveLine.pointCoordinates_coord_self]
        rfl
      simp only [pow_one, mul_one, hunit, Units.val_one, inv_one]
      exact projectiveLine.pointCoordinates_coord_rev K (RingHom.id K) i t
  have := congrArg (fun ψ : Polynomial K →+* K => ψ p) hcomp
  simpa [Polynomial.coe_eval₂RingHom] using this

/-- Naturality of `Γ(Spec -)` for the ring map of a morphism of affine spectra. -/
lemma ΓSpecIso_appTop_apply {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (x : Γ(Spec A, (⊤ : (Spec A).Opens))) :
    (Scheme.ΓSpecIso B).hom ((Spec.map φ).appTop x) =
      φ.hom ((Scheme.ΓSpecIso A).hom x) := by
  have h := Scheme.ΓSpecIso_naturality φ
  have h2 := congrArg (fun ψ : Γ(Spec A, (⊤ : (Spec A).Opens)) ⟶ B =>
    (ConcreteCategory.hom ψ) x) h
  exact h2

/-- The value of a polynomial section on a chart at the point with coordinate `t`. -/
lemma chartSectionsEquiv_symm_eval (K : Type u) [Field K] (i : Fin 2) (t : K)
    (p : Polynomial K) :
    (Scheme.ΓSpecIso (.of K)).hom
      ((projectiveLine.polynomialPoint K (RingHom.id K) i t).appLE (chartOpen K i) ⊤
        (top_le_polynomialPoint_preimage_chartOpen K i t)
        ((projectiveLine.chartSectionsEquiv K i).symm p))
    = p.eval t := by
  let φ : Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
      (projectiveLine.coord K i) →+* K :=
    HomogeneousLocalization.Away.lift (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
      (projectiveLine.pointCoordinates K (RingHom.id K) i t)
      (by
        rw [projectiveLine.pointCoordinates_coord_self]
        exact isUnit_one)
  have hpt : projectiveLine.polynomialPoint K (RingHom.id K) i t =
      Spec.map (CommRingCat.ofHom φ) ≫ projectiveLine.awayι K i := by
    rw [projectiveLine.polynomialPoint_eq_awayLift]
  have h₂ : (⊤ : (Spec (.of K)).Opens) ≤
      (Spec.map (CommRingCat.ofHom φ)) ⁻¹ᵁ (⊤ : (Spec (.of (Away
        (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
        (projectiveLine.coord K i)))).Opens) := by
    exact le_of_eq (Scheme.Hom.preimage_top _).symm
  have hcomp := Scheme.Hom.appLE_comp_appLE
    (Spec.map (CommRingCat.ofHom φ)) (projectiveLine.awayι K i)
    (chartOpen K i)
    (⊤ : (Spec (.of (Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
      (projectiveLine.coord K i)))).Opens)
    (⊤ : (Spec (.of K)).Opens)
    (top_le_awayι_preimage_chartOpen K i) h₂
  have happ : (projectiveLine.polynomialPoint K (RingHom.id K) i t).appLE (chartOpen K i) ⊤
      (top_le_polynomialPoint_preimage_chartOpen K i t)
      ((projectiveLine.chartSectionsEquiv K i).symm p)
      = (Spec.map (CommRingCat.ofHom φ)).appLE
          (⊤ : (Spec (.of (Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
            (projectiveLine.coord K i)))).Opens)
          (⊤ : (Spec (.of K)).Opens) h₂
          ((projectiveLine.awayι K i).appLE (chartOpen K i) ⊤
            (top_le_awayι_preimage_chartOpen K i)
            ((projectiveLine.chartSectionsEquiv K i).symm p)) := by
    have h1 := congrArg (fun ψ =>
      ψ ((projectiveLine.chartSectionsEquiv K i).symm p)) hcomp.symm
    have hcomp_le : (⊤ : (Spec (.of K)).Opens) ≤
        (Spec.map (CommRingCat.ofHom φ) ≫ projectiveLine.awayι K i) ⁻¹ᵁ (chartOpen K i) := by
      rw [Scheme.Hom.comp_preimage, preimage_chartOpen_awayι, Scheme.Hom.preimage_top]
    have hcongr := appLE_congr hpt (chartOpen K i) (⊤ : (Spec (.of K)).Opens)
      (top_le_polynomialPoint_preimage_chartOpen K i t) hcomp_le
    rw [hcongr]
    exact h1
  rw [happ]
  have htop : (Spec.map (CommRingCat.ofHom φ)).appLE
      (⊤ : (Spec (.of (Away (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
        (projectiveLine.coord K i)))).Opens)
      (⊤ : (Spec (.of K)).Opens) h₂
      = (Spec.map (CommRingCat.ofHom φ)).appTop := by
    rfl
  rw [htop]
  rw [ΓSpecIso_appTop_apply (CommRingCat.ofHom φ)]
  rw [awayι_appLE_eq_appIso K i]
  have hcs : (projectiveLine.chartSectionsEquiv K i)
      ((projectiveLine.chartSectionsEquiv K i).symm p) = p :=
    (projectiveLine.chartSectionsEquiv K i).apply_symm_apply p
  rw [projectiveLine.chartSectionsEquiv_apply K i] at hcs
  have hinv : (Scheme.ΓSpecIso (.of (Away
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K))
      (projectiveLine.coord K i)))).hom
      ((Scheme.Hom.appIso (projectiveLine.awayι K i) ⊤).hom
      ((projectiveLine.chartSectionsEquiv K i).symm p))
      = (projectiveLine.awayEquivPolynomial K i).symm p := by
    apply (projectiveLine.awayEquivPolynomial K i).injective
    rw [AlgEquiv.apply_symm_apply]
    exact hcs
  rw [hinv]
  exact awayLift_eval K i t p

/-- Evaluation of an arbitrary chart section at the point with coordinate `t`. -/
lemma chartSection_eval (K : Type u) [Field K] (i : Fin 2) (t : K)
    (s : Γ(projectiveLine K, chartOpen K i)) :
    (Scheme.ΓSpecIso (.of K)).hom
      ((projectiveLine.polynomialPoint K (RingHom.id K) i t).appLE (chartOpen K i) ⊤
        (top_le_polynomialPoint_preimage_chartOpen K i t) s)
    = ((projectiveLine.chartSectionsEquiv K i) s).eval t := by
  let p := (projectiveLine.chartSectionsEquiv K i) s
  have hs : s = (projectiveLine.chartSectionsEquiv K i).symm p := by
    simp [p]
  conv_lhs => rw [hs]
  have h := chartSectionsEquiv_symm_eval K i t p
  simpa [p] using h

/-- Restriction of a section does not change the value along a point landing in the subopen. -/
lemma appLE_restrict_eq {X Y : Scheme.{u}} (f : X ⟶ Y) {U W : Y.Opens} (h : W ≤ U)
    {V : X.Opens} (hVW : V ≤ f ⁻¹ᵁ W) (hVU : V ≤ f ⁻¹ᵁ U)
    (s : Γ(Y, U)) :
    f.appLE W V hVW (Y.presheaf.map (homOfLE h).op s) = f.appLE U V hVU s := by
  have hnat : f.app W (Y.presheaf.map (homOfLE h).op s) =
      X.presheaf.map ((TopologicalSpace.Opens.map f.base).map (homOfLE h)).op (f.app U s) :=
    ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) s
  simp only [Scheme.Hom.appLE]
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hnat]
  rw [← Functor.map_comp_apply, ← op_comp]
  have hmor : homOfLE hVW ≫ (TopologicalSpace.Opens.map f.base).map (homOfLE h) =
      homOfLE hVU := rfl
  simp only [hmor]

/-- **N3 (chart form).** If two regular functions on the two standard affine charts of `ℙ¹`
satisfy `g = f · X₁/X₀` on their overlap, then the polynomial of `f` on the first chart has
degree at most one. -/
lemma natDegree_le_one_of_chart_relation (K : Type u) [Field K] [Infinite K]
    (f : Γ(projectiveLine K, chartOpen K 0))
    (g : Γ(projectiveLine K, chartOpen K 1))
    (hrel :
      (projectiveLine K).presheaf.map
          (homOfLE (inf_le_right : chartOpen K 0 ⊓ chartOpen K 1 ≤ chartOpen K 1)).op g =
        (projectiveLine K).presheaf.map
            (homOfLE (inf_le_left : chartOpen K 0 ⊓ chartOpen K 1 ≤ chartOpen K 0)).op f *
          (projectiveLine K).presheaf.map
            (homOfLE (inf_le_right : chartOpen K 0 ⊓ chartOpen K 1 ≤ chartOpen K 1)).op
            ((projectiveLine.chartSectionsEquiv K 1).symm Polynomial.X)) :
    ((projectiveLine.chartSectionsEquiv K 0) f).natDegree ≤ 1 := by
  let p : Polynomial K := (projectiveLine.chartSectionsEquiv K 0) f
  let q : Polynomial K := (projectiveLine.chartSectionsEquiv K 1) g
  have hmain : ∀ t : K, t ≠ 0 → q.eval t⁻¹ = p.eval t * t⁻¹ := by
    intro t ht
    let xp := projectiveLine.polynomialPoint K (RingHom.id K) 1 t⁻¹
    have hrev : projectiveLine.polynomialPoint K (RingHom.id K) 0 t = xp := by
      simpa [xp] using projectiveLine.polynomialPoint_rev_of_mul_eq_one K (RingHom.id K) 0
        (a := t) (b := t⁻¹) (mul_inv_cancel₀ ht)
    have hx0 : (⊤ : (Spec (.of K)).Opens) ≤ xp ⁻¹ᵁ chartOpen K 0 := by
      rw [← hrev]
      exact top_le_polynomialPoint_preimage_chartOpen K 0 t
    have hx1 : (⊤ : (Spec (.of K)).Opens) ≤ xp ⁻¹ᵁ chartOpen K 1 := by
      simpa [xp] using top_le_polynomialPoint_preimage_chartOpen K 1 t⁻¹
    have hxW : (⊤ : (Spec (.of K)).Opens) ≤
        xp ⁻¹ᵁ (chartOpen K 0 ⊓ chartOpen K 1) := by
      rw [Scheme.Hom.preimage_inf]
      exact le_inf hx0 hx1
    have heval := congrArg (fun s =>
      (Scheme.ΓSpecIso (.of K)).hom (xp.appLE (chartOpen K 0 ⊓ chartOpen K 1) ⊤ hxW s)) hrel
    have hL : (Scheme.ΓSpecIso (.of K)).hom
        (xp.appLE (chartOpen K 0 ⊓ chartOpen K 1) ⊤ hxW
          ((projectiveLine K).presheaf.map
            (homOfLE (inf_le_right : chartOpen K 0 ⊓ chartOpen K 1 ≤ chartOpen K 1)).op g))
        = q.eval t⁻¹ := by
      rw [appLE_restrict_eq xp inf_le_right hxW hx1]
      have := chartSection_eval K 1 t⁻¹ g
      simpa [xp, q] using this
    let A : Γ(projectiveLine K, chartOpen K 0 ⊓ chartOpen K 1) :=
      (projectiveLine K).presheaf.map
        (homOfLE (inf_le_left : chartOpen K 0 ⊓ chartOpen K 1 ≤ chartOpen K 0)).op f
    let B : Γ(projectiveLine K, chartOpen K 0 ⊓ chartOpen K 1) :=
      (projectiveLine K).presheaf.map
        (homOfLE (inf_le_right : chartOpen K 0 ⊓ chartOpen K 1 ≤ chartOpen K 1)).op
        ((projectiveLine.chartSectionsEquiv K 1).symm Polynomial.X)
    have hA : (Scheme.ΓSpecIso (.of K)).hom
        (xp.appLE (chartOpen K 0 ⊓ chartOpen K 1) ⊤ hxW A) = p.eval t := by
      rw [appLE_restrict_eq xp inf_le_left hxW hx0]
      have hpt_le : (⊤ : (Spec (.of K)).Opens) ≤
          (projectiveLine.polynomialPoint K (RingHom.id K) 0 t) ⁻¹ᵁ chartOpen K 0 :=
        top_le_polynomialPoint_preimage_chartOpen K 0 t
      have hcongr := appLE_congr hrev.symm (chartOpen K 0) (⊤ : (Spec (.of K)).Opens)
        hx0 hpt_le
      have hxpp : xp.appLE (chartOpen K 0) ⊤ hx0 f =
          (projectiveLine.polynomialPoint K (RingHom.id K) 0 t).appLE (chartOpen K 0) ⊤
            hpt_le f := congrArg (fun ψ => ψ f) hcongr
      rw [hxpp]
      exact chartSection_eval K 0 t f
    have hB : (Scheme.ΓSpecIso (.of K)).hom
        (xp.appLE (chartOpen K 0 ⊓ chartOpen K 1) ⊤ hxW B) = t⁻¹ := by
      rw [appLE_restrict_eq xp inf_le_right hxW hx1]
      have h1 : (Scheme.ΓSpecIso (.of K)).hom
          ((projectiveLine.polynomialPoint K (RingHom.id K) 1 t⁻¹).appLE
            (chartOpen K 1) ⊤
            (top_le_polynomialPoint_preimage_chartOpen K 1 t⁻¹)
            ((projectiveLine.chartSectionsEquiv K 1).symm Polynomial.X)) = t⁻¹ := by
        rw [chartSectionsEquiv_symm_eval]
        simp
      simpa [xp] using h1
    have hR : (Scheme.ΓSpecIso (.of K)).hom
        (xp.appLE (chartOpen K 0 ⊓ chartOpen K 1) ⊤ hxW (A * B))
        = p.eval t * t⁻¹ := by
      have hmul : (xp.appLE (chartOpen K 0 ⊓ chartOpen K 1) ⊤ hxW) (A * B) =
          (xp.appLE (chartOpen K 0 ⊓ chartOpen K 1) ⊤ hxW) A *
          (xp.appLE (chartOpen K 0 ⊓ chartOpen K 1) ⊤ hxW) B :=
        map_mul _ A B
      rw [hmul]
      have hmul2 : (Scheme.ΓSpecIso (.of K)).hom
          ((xp.appLE (chartOpen K 0 ⊓ chartOpen K 1) ⊤ hxW) A *
           (xp.appLE (chartOpen K 0 ⊓ chartOpen K 1) ⊤ hxW) B) =
          (Scheme.ΓSpecIso (.of K)).hom
            ((xp.appLE (chartOpen K 0 ⊓ chartOpen K 1) ⊤ hxW) A) *
          (Scheme.ΓSpecIso (.of K)).hom
            ((xp.appLE (chartOpen K 0 ⊓ chartOpen K 1) ⊤ hxW) B) :=
        map_mul _ _ _
      rw [hmul2, hA, hB]
    rw [hL, hR] at heval
    exact heval
  have hall : ∀ s : K, s ≠ 0 → q.eval s = p.eval s⁻¹ * s := by
    intro s hs
    have ht : s⁻¹ ≠ 0 := inv_ne_zero hs
    have h := hmain s⁻¹ ht
    simpa [inv_inv] using h
  exact polynomial_natDegree_le_one_of_eval_inv p q hall

/-- **N4 (algebra form).** A polynomial of degree one over a field is injective on field
points. -/
lemma eval_injective_of_natDegree_eq_one {K : Type u} [Field K] (p : Polynomial K)
    (hdeg : p.natDegree = 1) :
    Function.Injective (fun t : K => p.eval t) := by
  obtain ⟨a, ha, b, hp⟩ := (Polynomial.natDegree_eq_one).mp hdeg
  intro x y hxy
  rw [← hp] at hxy
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hxy
  apply mul_left_cancel₀ ha
  exact add_right_cancel hxy

end HodgeAtoms

namespace HodgeAtoms

/-- **N4 (chart form).** A regular function on the first chart whose function `f · X₁/X₀` is
regular on the second chart, and whose polynomial is not constant, takes distinct values at
distinct field points of the first chart. -/
lemma eval_injective_of_chart_relation (K : Type u) [Field K] [Infinite K]
    (f : Γ(projectiveLine K, chartOpen K 0))
    (g : Γ(projectiveLine K, chartOpen K 1))
    (hrel :
      (projectiveLine K).presheaf.map
          (homOfLE (inf_le_right : chartOpen K 0 ⊓ chartOpen K 1 ≤ chartOpen K 1)).op g =
        (projectiveLine K).presheaf.map
            (homOfLE (inf_le_left : chartOpen K 0 ⊓ chartOpen K 1 ≤ chartOpen K 0)).op f *
          (projectiveLine K).presheaf.map
            (homOfLE (inf_le_right : chartOpen K 0 ⊓ chartOpen K 1 ≤ chartOpen K 1)).op
            ((projectiveLine.chartSectionsEquiv K 1).symm Polynomial.X))
    (hnonconst : ((projectiveLine.chartSectionsEquiv K 0) f).natDegree ≠ 0) :
    Function.Injective (fun t : K => ((projectiveLine.chartSectionsEquiv K 0) f).eval t) := by
  have hle := natDegree_le_one_of_chart_relation K f g hrel
  have hdeg : ((projectiveLine.chartSectionsEquiv K 0) f).natDegree = 1 := by
    omega
  exact eval_injective_of_natDegree_eq_one _ hdeg

end HodgeAtoms
