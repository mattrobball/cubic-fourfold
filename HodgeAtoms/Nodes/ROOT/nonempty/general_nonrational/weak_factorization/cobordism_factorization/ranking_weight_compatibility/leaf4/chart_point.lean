module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- The orbit chart takes the torus point `u` to the point `u` of the affine line at the
zero end, and to `u⁻¹` at the infinity end. -/
theorem orbitLimits_chart_closedPoint {K : Type} [Field K] [IsAlgClosed K] {V : Scheme}
    (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]
    (e : Bool) (u : Kˣ) :
    (ClosedPointAction.pointsEquiv.symm u ≫ (OrbitLimits.construction v normal).val.1 e).left
        (IsLocalRing.closedPoint K) =
      (Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (((if e then u⁻¹ else u : Kˣ)) : K)).toRingHom))
        (IsLocalRing.closedPoint K) := by
  have hT : (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))).left = Spec (CommRingCat.of
      (MonoidAlgebra K (TauCeti.SplitTorus.characterGroup (Fin 1)))) :=
    TauCeti.DiagonalizableGroup.groupScheme_X_left K (TauCeti.SplitTorus.characterGroup (Fin 1))
  have hG : Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)) = Scheme.asOver
      (Spec (CommRingCat.of (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ)))))
      (Spec (CommRingCat.of K)) :=
    (congrArg Grp.X (TauCeti.DiagonalizableGroup.groupScheme_def K
      (TauCeti.SplitTorus.characterGroup (Fin 1)))).trans
      (congrArg Grp.X (TauCeti.hopfSpec_obj_eq_asOver K
        (ObjectProperty.FullSubcategory.obj (TauCeti.DiagonalizableGroup.coordinateRing K
          (TauCeti.SplitTorus.characterGroup (Fin 1))))))
  set cAlg : Polynomial K →ₐ[K] MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ)) :=
    (ClosedPointAction.coordinateEquiv (R := K)).symm.toAlgHom.comp
      ((if e then LaurentPolynomial.invert.toAlgHom else AlgHom.id K _).comp
        Polynomial.toLaurentAlg) with hcAlgdef
  have hchart : (OrbitLimits.construction v normal).val.1 e =
      eqToHom hG ≫ (Spec.map (CommRingCat.ofHom cAlg.toRingHom)).asOver
        (Spec (CommRingCat.of K)) :=
    congrFun (congrArg Prod.fst (OrbitLimits.construction v normal).property.1) e
  have eqToHom_left_eq : ∀ {A B : Over (Spec (CommRingCat.of K))} (h : A = B),
      (eqToHom h).left = eqToHom (congrArg Comma.left h) := by
    intro A B h
    subst h
    rfl
  have hjl : ((OrbitLimits.construction v normal).val.1 e).left =
      eqToHom hT ≫ Spec.map (CommRingCat.ofHom cAlg.toRingHom) := by
    rw [hchart, Over.comp_left, eqToHom_left_eq]
    rfl
  have hcX : cAlg Polynomial.X =
      MonoidAlgebra.single (Multiplicative.ofAdd
        (Finsupp.single (0 : Fin 1) (if e then (-1 : ℤ) else 1))) 1 :=
    (OrbitLimits.construction v normal).property.2.2.2.1 e
  have hpoint_formula : (ClosedPointAction.pointsEquiv.symm u).left =
      Spec.map (CommRingCat.ofHom (ClosedPointAction.firstStage
        (ClosedPointAction.pointsEquiv.symm u)).ofConv.toRingHom) ≫
        eqToHom (Eq.symm hT) := by
    have h : (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := K) (A := K)
        (TauCeti.SplitTorus.characterGroup (Fin 1))).symm
          (ClosedPointAction.firstStage (ClosedPointAction.pointsEquiv.symm u)) =
          ClosedPointAction.baseIso.hom ≫ ClosedPointAction.pointsEquiv.symm u :=
      (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := K) (A := K)
        (TauCeti.SplitTorus.characterGroup (Fin 1))).symm_apply_apply _
    have hh := congrArg (fun p => Over.Hom.left p) h
    simp only [TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_symm_apply_left] at hh
    change _ = 𝟙 (Spec (CommRingCat.of K)) ≫ (ClosedPointAction.pointsEquiv.symm u).left at hh
    rw [Category.id_comp] at hh
    exact hh.symm
  have hc : ((ClosedPointAction.firstStage (ClosedPointAction.pointsEquiv.symm u)).ofConv).comp
      cAlg = Polynomial.aeval (((if e then u⁻¹ else u : Kˣ)) : K) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, hcX, ClosedPointAction.monomial_pullback]
    cases e <;> simp
  have cancel_eq : ∀ {W X Y Z : Scheme} (h : X = Y) (f : W ⟶ Y) (g : Y ⟶ Z),
      (f ≫ eqToHom h.symm) ≫ (eqToHom h ≫ g) = f ≫ g := by
    intro W X Y Z h f g
    subst h
    simp
  have hmorph : (ClosedPointAction.pointsEquiv.symm u ≫
        (OrbitLimits.construction v normal).val.1 e).left =
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (((if e then u⁻¹ else u : Kˣ)) : K)).toRingHom) := by
    rw [Over.comp_left, hjl, hpoint_formula]
    refine (cancel_eq hT _ _).trans ?_
    change Spec.map (CommRingCat.ofHom (ClosedPointAction.firstStage
        (ClosedPointAction.pointsEquiv.symm u)).ofConv.toRingHom) ≫
      Spec.map (CommRingCat.ofHom cAlg.toRingHom) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    change Spec.map (CommRingCat.ofHom
      (((ClosedPointAction.firstStage (ClosedPointAction.pointsEquiv.symm u)).ofConv).comp
        cAlg).toRingHom) = _
    rw [hc]
  exact congrArg (fun f => f (IsLocalRing.closedPoint K)) hmorph

/-- The zero section of the orbit charts takes the closed point to the origin. -/
theorem orbitLimits_zeroSection_closedPoint {K : Type} [Field K] [IsAlgClosed K] {V : Scheme}
    (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)] :
    (OrbitLimits.construction v normal).val.2.1.left (IsLocalRing.closedPoint K) =
      (Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K)).toRingHom))
        (IsLocalRing.closedPoint K) := by
  have hz : (OrbitLimits.construction v normal).val.2.1 =
      ClosedPointAction.baseIso.inv ≫
        (Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K)).toRingHom)).asOver
          (Spec (CommRingCat.of K)) :=
    congrArg (fun d => d.2.1) (OrbitLimits.construction v normal).property.1
  rw [hz]
  exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum K) _ _)

/-- The orbit charts have dense range. -/
theorem orbitLimits_chart_denseRange {K : Type} [Field K] [IsAlgClosed K] {V : Scheme}
    (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)] (e : Bool) :
    DenseRange ((OrbitLimits.construction v normal).val.1 e).left := by
  rw [congrFun (congrArg Prod.fst (OrbitLimits.construction v normal).property.1) e]
  exact (OrbitLimits.construction v normal).property.2.2.1 e

/-- Two morphisms from the affine line to a separated scheme locally of finite type over the
base agree if they agree on the torus chart. -/
theorem orbitLimits_chart_hom_ext {K : Type} [Field K] [IsAlgClosed K] {V : Scheme}
    (v : V ⟶ Spec (CommRingCat.of K)) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)] (e : Bool)
    {Y : Over (Spec (CommRingCat.of K))} [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    (f g : Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) (Spec (CommRingCat.of K)) ⟶ Y)
    (h : (OrbitLimits.construction v normal).val.1 e ≫ f =
      (OrbitLimits.construction v normal).val.1 e ≫ g) : f = g := by
  apply Over.OverMorphism.ext
  have : AlgebraicGeometry.IsReduced (Scheme.asOver (Spec (CommRingCat.of (Polynomial K)))
      (Spec (CommRingCat.of K))).left :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (Polynomial K))))
  have hft : LocallyOfFiniteType (Scheme.asOver (Spec (CommRingCat.of (Polynomial K)))
      (Spec (CommRingCat.of K))).hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : LocallyOfFiniteType (f.left ≫ Y.hom) := by
    rw [Over.w f]
    exact hft
  have hopen : IsOpenImmersion ((OrbitLimits.construction v normal).val.1 e).left := by
    rw [congrFun (congrArg Prod.fst (OrbitLimits.construction v normal).property.1) e]
    exact (OrbitLimits.construction v normal).property.2.1 e
  refine ext_of_apply_eq Y.hom (Set.range ((OrbitLimits.construction v normal).val.1 e).left)
    hopen.isOpen_range.isLocallyClosed (orbitLimits_chart_denseRange v normal e) ?_
    ((Over.w f).trans (Over.w g).symm)
  rintro _ ⟨t, rfl⟩ _
  have h1 := congrArg (fun k : Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)) ⟶ Y =>
    k.left t) h
  simpa only [Over.comp_left, Scheme.Hom.comp_apply] using h1

end HodgeAtoms
