module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits

/-!
# The charts of the orbit limits on rational points

The two charts `𝔾ₘ → 𝔸¹` used for the orbit limits send the point with coordinate `u` to `u` and to
`u⁻¹`. A morphism to an affine scheme factors through a chart if its pullbacks of functions do.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.ClosedPointAction (baseIso firstStage pointsEquiv monomial_pullback
  coordinateEquiv coordinate_monomial)
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- A morphism from `T'` to an affine scheme factors through `j : T' ⟶ T` if all pullbacks of
functions are pullbacks of functions on `T`, and pullback of functions along `j` is injective. -/
theorem exists_factor_of_appTop {T T' V : Scheme} [IsAffine V] (j : T' ⟶ T)
    (hj : Function.Injective j.appTop) (o : T' ⟶ V)
    (ho : ∀ a, ∃ b, j.appTop b = o.appTop a) : ∃ g : T ⟶ V, j ≫ g = o := by
  choose φ hφ using ho
  let f : Γ(V, ⊤) →+* Γ(T, ⊤) :=
    { toFun := φ
      map_one' := hj (by rw [hφ, map_one, map_one])
      map_mul' := fun a b => hj (by rw [hφ, map_mul, map_mul, hφ, hφ])
      map_zero' := hj (by rw [hφ, map_zero, map_zero])
      map_add' := fun a b => hj (by rw [hφ, map_add, map_add, hφ, hφ]) }
  have h : CommRingCat.ofHom f ≫ j.appTop = o.appTop := by
    ext a
    exact hφ a
  refine ⟨T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f) ≫ V.isoSpec.inv, ?_⟩
  rw [Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp_assoc, h,
    ← Scheme.toSpecΓ_naturality_assoc]
  exact (congrArg (o ≫ ·) V.isoSpec.hom_inv_id).trans (Category.comp_id o)

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒
local notation "𝐓" => Scheme.asOver
  (Spec (CommRingCat.of (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ))))) 𝐒
local notation "h𝐆" => (Eq.trans (congrArg Grp.X (TauCeti.DiagonalizableGroup.groupScheme_def K
  (TauCeti.SplitTorus.characterGroup (Fin 1))))
    (congrArg Grp.X (TauCeti.hopfSpec_obj_eq_asOver K
      (ObjectProperty.FullSubcategory.obj (TauCeti.DiagonalizableGroup.coordinateRing K
        (TauCeti.SplitTorus.characterGroup (Fin 1)))))) : 𝐆 = 𝐓)
local notation "hT" => TauCeti.DiagonalizableGroup.groupScheme_X_left K
  (TauCeti.SplitTorus.characterGroup (Fin 1))

omit [IsAlgClosed K] in
/-- The rational point of the split torus with coordinate `b`, as a morphism of spectra. -/
private theorem pointsEquiv_symm_left (b : Kˣ) : (pointsEquiv.symm b).left =
    Spec.map (CommRingCat.ofHom (firstStage (pointsEquiv.symm b)).ofConv.toRingHom) ≫
      eqToHom (Eq.symm hT) := by
  have h : (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := K) (A := K)
      (TauCeti.SplitTorus.characterGroup (Fin 1))).symm (firstStage (pointsEquiv.symm b)) =
        baseIso.hom ≫ pointsEquiv.symm b :=
    (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := K) (A := K)
      (TauCeti.SplitTorus.characterGroup (Fin 1))).symm_apply_apply _
  have hh := congrArg (fun p => Over.Hom.left p) h
  simp only [TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_symm_apply_left] at hh
  change _ = 𝟙 𝐒 ≫ (pointsEquiv.symm b).left at hh
  rw [Category.id_comp] at hh
  exact hh.symm

/-- The chart at the end `e` sends the rational point with coordinate `b` to `b` (for `e = false`)
or `b⁻¹` (for `e = true`). -/
theorem unitPoint_comp_limitChart {V : Scheme} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v]
    [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x)) [ModObj 𝐆 (Over.mk v)]
    (e : Bool) (b : Kˣ) :
    (pointsEquiv.symm b ≫ (OrbitLimits.construction v normal).val.1 e).left =
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval ((if e then b⁻¹ else b : Kˣ) : K) : Polynomial K →ₐ[K] K).toRingHom) := by
  let c : Bool → (Polynomial K →ₐ[K] MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ))) := fun e =>
    (coordinateEquiv (R := K)).symm.toAlgHom.comp
      ((if e then LaurentPolynomial.invert.toAlgHom else AlgHom.id K _).comp
        Polynomial.toLaurentAlg)
  have hcX : (c e) Polynomial.X = MonoidAlgebra.single (Multiplicative.ofAdd
      (Finsupp.single (0 : Fin 1) (if e then (-1 : ℤ) else 1))) 1 :=
    (OrbitLimits.construction v normal).property.2.2.2.1 e
  have eqToHom_left_eq : ∀ {A B : Over 𝐒} (h : A = B),
      (eqToHom h).left = eqToHom (congrArg Comma.left h) := by
    intro A B h
    subst h
    rfl
  have hjl : ((OrbitLimits.construction v normal).val.1 e).left =
      eqToHom hT ≫ Spec.map (CommRingCat.ofHom (c e).toRingHom) := by
    change (eqToHom h𝐆 ≫ (Spec.map (CommRingCat.ofHom (c e).toRingHom)).asOver 𝐒).left = _
    simp only [Over.comp_left, eqToHom_left_eq]
    rfl
  have hc : ((firstStage (pointsEquiv.symm b)).ofConv).comp (c e) =
      Polynomial.aeval ((if e then b⁻¹ else b : Kˣ) : K) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, hcX, monomial_pullback]
    cases e <;> simp
  have cancel_eq : ∀ {W X Y Z : Scheme} (h : X = Y) (f : W ⟶ Y) (g : Y ⟶ Z),
      (f ≫ eqToHom h.symm) ≫ (eqToHom h ≫ g) = f ≫ g := by
    intro W X Y Z h f g
    subst h
    simp
  rw [Over.comp_left, hjl, pointsEquiv_symm_left]
  refine (cancel_eq hT _ _).trans ?_
  change Spec.map (CommRingCat.ofHom (firstStage (pointsEquiv.symm b)).ofConv.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (c e).toRingHom) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom
    (((firstStage (pointsEquiv.symm b)).ofConv).comp (c e)).toRingHom) = _
  rw [hc]

end HodgeAtoms
