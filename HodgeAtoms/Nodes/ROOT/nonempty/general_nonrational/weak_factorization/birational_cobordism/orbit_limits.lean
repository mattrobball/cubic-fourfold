module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Orbit limits through the two Laurent charts

The base is an arbitrary algebraically closed field: algebraically closed so that
closed points are rational points. `false` indexes the zero end and `true` indexes
the infinity end.

The single exported definition packages, in order, the charts, zero section,
coordinate scalings, actual extension subtypes, endpoint evaluations, extension
relations, nonextension loci, the predicate for an actual open representative,
attracting sets, repelling sets, and the relation on all ordered pairs of
Mathlib connected components. Its proof component identifies those data with
the displayed constructions and proves the geometric and stability clauses.
The fixed-point space has the topology inherited twice, from the scheme to its
closed points and then to the existing fixed-point subtype.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.ClosedPointAction (baseIso firstStage pointsEquiv monomial_pullback
  coordinateEquiv coordinate_monomial closedPointEquiv closedPointEquiv_val
  action smul_eq translation orbit orbit_evaluate
  openAction openAction_equivariant openAction_closedPoints)
open scoped CategoryTheory.MonObj

namespace HodgeAtoms.OrbitLimits

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒
local notation "Λ" => (Fin 1 →₀ ℤ)
local notation "𝐓" => Scheme.asOver
  (Spec (CommRingCat.of (MonoidAlgebra K (Multiplicative (Fin 1 →₀ ℤ))))) 𝐒
local notation "h𝐆" => (Eq.trans (congrArg Grp.X (TauCeti.DiagonalizableGroup.groupScheme_def K
  (TauCeti.SplitTorus.characterGroup (Fin 1))))
    (congrArg Grp.X (TauCeti.hopfSpec_obj_eq_asOver K
      (ObjectProperty.FullSubcategory.obj (TauCeti.DiagonalizableGroup.coordinateRing K
        (TauCeti.SplitTorus.characterGroup (Fin 1)))))) : 𝐆 = 𝐓)
local notation "hT" => TauCeti.DiagonalizableGroup.groupScheme_X_left K
  (TauCeti.SplitTorus.characterGroup (Fin 1))


@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits"]
def construction {V : Scheme} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v]
    [LocallyOfFiniteType v] [QuasiCompact v]
    (_normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)] :=
  let c : Bool → (Polynomial K →ₐ[K] MonoidAlgebra K (Multiplicative Λ)) := fun e =>
    (coordinateEquiv (R := K)).symm.toAlgHom.comp
      ((if e then LaurentPolynomial.invert.toAlgHom else AlgHom.id K _).comp
        Polynomial.toLaurentAlg)
  let j : Bool → (𝐆 ⟶ 𝐀) := fun e =>
    eqToHom h𝐆 ≫ (Spec.map (CommRingCat.ofHom (c e).toRingHom)).asOver 𝐒
  let zeroSection : 𝟙_ (Over 𝐒) ⟶ 𝐀 :=
    baseIso.inv ≫ (Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K)).toRingHom)).asOver 𝐒
  let scalar : Bool → Kˣ → Kˣ := fun e u => if e then u⁻¹ else u
  let scalePull : Bool → Kˣ → (Polynomial K →ₐ[K] Polynomial K) := fun e u =>
    Polynomial.aeval (Polynomial.C (scalar e u).val * Polynomial.X)
  let scale : Bool → Kˣ → (𝐀 ⟶ 𝐀) := fun e u =>
    (Spec.map (CommRingCat.ofHom (scalePull e u).toRingHom)).asOver 𝐒
  let Extension : Bool → closedPoints V → Type := fun e x =>
    {f : 𝐀 ⟶ Over.mk v // j e ≫ f = orbit v x}
  let value : (e : Bool) → (x : closedPoints V) → Extension e x → closedPoints V :=
    fun _ _ f => closedPointEquiv v (zeroSection ≫ f.val)
  let L : Bool → closedPoints V → closedPoints V → Prop := fun e x y =>
    ∃ f : Extension e x, value e x f = y
  let locus : Bool → Set (closedPoints V) := fun e =>
    {x | ¬ Nonempty (Extension e x)}
  let representative : Bool → V.Opens → Prop := fun e U =>
    locus e = {x : closedPoints V | x.val ∈ U}
  letI := action v
  let Fixed := ↥(MulAction.fixedPoints Kˣ (closedPoints V))
  let Component := ConnectedComponents Fixed
  let attracting : Component → Set (closedPoints V) := fun F =>
    {x | ∃ y : Fixed, ConnectedComponents.mk y = F ∧ L false x y.val}
  let repelling : Component → Set (closedPoints V) := fun F =>
    {x | ∃ y : Fixed, ConnectedComponents.mk y = F ∧ L true x y.val}
  let prec : Component → Component → Prop := fun F₁ F₂ =>
    ∃ x : closedPoints V, x ∉ MulAction.fixedPoints Kˣ (closedPoints V) ∧
      (∃ y₁ : Fixed, ConnectedComponents.mk y₁ = F₁ ∧ L false x y₁.val) ∧
      (∃ y₂ : Fixed, ConnectedComponents.mk y₂ = F₂ ∧ L true x y₂.val)
  show { data :
      (Bool → (𝐆 ⟶ 𝐀)) × (𝟙_ (Over 𝐒) ⟶ 𝐀) × (Bool → Kˣ → (𝐀 ⟶ 𝐀)) ×
      (Bool → closedPoints V → Type) ×
      ((e : Bool) → (x : closedPoints V) → Extension e x → closedPoints V) ×
      (Bool → closedPoints V → closedPoints V → Prop) ×
      (Bool → Set (closedPoints V)) × (Bool → V.Opens → Prop) ×
      (Component → Set (closedPoints V)) × (Component → Set (closedPoints V)) ×
      (Component → Component → Prop) //
    data = (j, zeroSection, scale, Extension, value, L, locus, representative, attracting, repelling, prec) ∧
    (∀ e, IsOpenImmersion (j e).left) ∧
    (∀ e, DenseRange (j e).left) ∧
    (∀ e, (c e) Polynomial.X =
      MonoidAlgebra.single (Multiplicative.ofAdd
        (Finsupp.single (0 : Fin 1) (if e then (-1 : ℤ) else 1))) 1) ∧
    (∀ (e : Bool) (u : Kˣ), scale e u ≫ scale e u⁻¹ = 𝟙 𝐀) ∧
    (∀ (e : Bool) (u : Kˣ), zeroSection ≫ scale e u = zeroSection) ∧
    (∀ (e : Bool) (u : Kˣ) (x : closedPoints V) (f : Extension e x),
      j e ≫ scale e u ≫ f.val = orbit v (u • x)) ∧
    (∀ (e : Bool) (x : closedPoints V) (f g : Extension e x), f = g) ∧
    (∀ (e : Bool) (x y z : closedPoints V), L e x y → L e x z → y = z) ∧
    (∀ p : Fixed, attracting (ConnectedComponents.mk p) =
      {x | ∃ y : Fixed, y ∈ connectedComponent p ∧ L false x y.val}) ∧
    (∀ p : Fixed, repelling (ConnectedComponents.mk p) =
      {x | ∃ y : Fixed, y ∈ connectedComponent p ∧ L true x y.val}) ∧
    (∀ (e : Bool) (u : Kˣ) (x : closedPoints V) (f : Extension e x),
      scale e u ≫ f.val = f.val ≫ (translation v u).hom) ∧
    (∀ (e : Bool) (u : Kˣ) (x : closedPoints V),
      x ∈ locus e → u • x ∈ locus e) ∧
    (∀ (e : Bool) (U W : V.Opens), representative e U → representative e W → U = W) ∧
    (∀ (e : Bool) (U : V.Opens), representative e U →
      ∃ sigmaU : ModObj 𝐆 (Over.mk (U.ι ≫ v)), letI := sigmaU
        IsModHom 𝐆 (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v) ∧
        (letI := action (U.ι ≫ v)
          ∀ (u : Kˣ) (x : closedPoints U.toScheme),
            U.ι (u • x).val =
              (u • closedPointEquiv v ((closedPointEquiv (U.ι ≫ v)).symm x ≫
                (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v))).val)) } from
  ⟨(j, zeroSection, scale, Extension, value, L, locus, representative, attracting, repelling, prec), by
    have eqToHom_left_eq : ∀ {A B : Over 𝐒} (h : A = B),
        (eqToHom h).left = eqToHom (congrArg Comma.left h) := by
      intro A B h
      subst h
      rfl
    have hjl (e : Bool) : (j e).left =
        eqToHom hT ≫ Spec.map (CommRingCat.ofHom (c e).toRingHom) := by
      simp only [j, Over.comp_left, eqToHom_left_eq]
      rfl
    have open_eqToHom : ∀ {X Y Z : Scheme} (h : X = Y) (g : Y ⟶ Z),
        IsOpenImmersion g → IsOpenImmersion (eqToHom h ≫ g) := by
      intro X Y Z h g hg
      subst h
      simpa using hg
    have hopen (e : Bool) : IsOpenImmersion (j e).left := by
      rw [hjl]
      refine open_eqToHom _ _ ?_
      have hl : IsOpenImmersion (Spec.map (CommRingCat.ofHom
          (Polynomial.toLaurent : Polynomial K →+* LaurentPolynomial K))) :=
        IsOpenImmersion.of_isLocalization (Polynomial.X : Polynomial K)
      have hc : IsIso (CommRingCat.ofHom (coordinateEquiv (R := K)).symm.toRingEquiv.toRingHom) :=
        inferInstanceAs (IsIso (coordinateEquiv (R := K)).toRingEquiv.toCommRingCatIso.inv)
      have hi : IsIso (CommRingCat.ofHom
          (LaurentPolynomial.invert : LaurentPolynomial K ≃ₐ[K] LaurentPolynomial K).toRingEquiv.toRingHom) :=
        inferInstanceAs (IsIso (LaurentPolynomial.invert (R := K)).toRingEquiv.toCommRingCatIso.hom)
      cases e
      · change IsOpenImmersion (Spec.map (CommRingCat.ofHom
          ((coordinateEquiv (R := K)).symm.toRingHom.comp Polynomial.toLaurent)))
        rw [CommRingCat.ofHom_comp, Spec.map_comp]
        infer_instance
      · change IsOpenImmersion (Spec.map (CommRingCat.ofHom
          ((coordinateEquiv (R := K)).symm.toRingHom.comp
            (LaurentPolynomial.invert.toRingHom.comp Polynomial.toLaurent))))
        rw [CommRingCat.ofHom_comp, Spec.map_comp, CommRingCat.ofHom_comp, Spec.map_comp]
        infer_instance
    have dense_eqToHom : ∀ {X Y Z : Scheme} (h : X = Y) (g : Y ⟶ Z),
        DenseRange g → DenseRange (eqToHom h ≫ g) := by
      intro X Y Z h g hg
      subst h
      simpa using hg
    have hdense (e : Bool) : DenseRange (j e).left := by
      rw [hjl]
      refine dense_eqToHom _ _ ?_
      change DenseRange (PrimeSpectrum.comap (c e).toRingHom)
      rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
      intro p hp
      have hinj : Function.Injective (c e) := by
        cases e
        · exact (coordinateEquiv (R := K)).symm.injective.comp Polynomial.toLaurent_injective
        · exact (coordinateEquiv (R := K)).symm.injective.comp
            (LaurentPolynomial.invert.injective.comp Polynomial.toLaurent_injective)
      have hp0 : p = 0 := hinj (by simpa using hp)
      simp [hp0]
    have hcX (e : Bool) : (c e) Polynomial.X =
        MonoidAlgebra.single (Multiplicative.ofAdd
          (Finsupp.single (0 : Fin 1) (if e then (-1 : ℤ) else 1))) 1 := by
      apply (coordinateEquiv (R := K)).injective
      simp only [c, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply]
      cases e
      · change Polynomial.toLaurent Polynomial.X = (coordinateEquiv (R := K))
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (1 : ℤ))) 1)
        rw [Polynomial.toLaurent_X, coordinate_monomial, Finsupp.single_eq_same]
        rfl
      · change LaurentPolynomial.invert (Polynomial.toLaurent Polynomial.X) = (coordinateEquiv (R := K))
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) 1)
        rw [Polynomial.toLaurent_X, LaurentPolynomial.invert_T, coordinate_monomial,
          Finsupp.single_eq_same]
        rfl
    have point_formula (b : Kˣ) : (pointsEquiv.symm b).left =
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
    have point_chart (e : Bool) (b : Kˣ) : (pointsEquiv.symm b ≫ j e).left =
        Spec.map (CommRingCat.ofHom (Polynomial.aeval (scalar e b).val).toRingHom) := by
      have hc : ((firstStage (pointsEquiv.symm b)).ofConv).comp (c e) =
          Polynomial.aeval (scalar e b).val := by
        apply Polynomial.algHom_ext
        rw [AlgHom.comp_apply, hcX, monomial_pullback]
        cases e <;> simp [scalar]
      have hcomp : (pointsEquiv.symm b ≫ j e).left = (pointsEquiv.symm b).left ≫ (j e).left :=
        Over.comp_left ..
      have cancel_eq : ∀ {W X Y Z : Scheme} (h : X = Y) (f : W ⟶ Y) (g : Y ⟶ Z),
          (f ≫ eqToHom h.symm) ≫ (eqToHom h ≫ g) = f ≫ g := by
        intro W X Y Z h f g
        subst h
        simp
      rw [hcomp, hjl, point_formula]
      refine (cancel_eq hT _ _).trans ?_
      change Spec.map (CommRingCat.ofHom (firstStage (pointsEquiv.symm b)).ofConv.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (c e).toRingHom) =
          Spec.map (CommRingCat.ofHom (Polynomial.aeval (scalar e b).val).toRingHom)
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      change Spec.map (CommRingCat.ofHom
        (((firstStage (pointsEquiv.symm b)).ofConv).comp (c e)).toRingHom) = _
      rw [hc]
    have scale_inverse (e : Bool) (u : Kˣ) : scale e u ≫ scale e u⁻¹ = 𝟙 𝐀 := by
      have h : (scalePull e u).comp (scalePull e u⁻¹) = AlgHom.id K (Polynomial K) := by
        apply Polynomial.algHom_ext
        simp only [AlgHom.comp_apply, scalePull, Polynomial.aeval_X, map_mul,
          Polynomial.aeval_C, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, AlgHom.id_apply]
        rw [← mul_assoc, ← Polynomial.C_mul, ← Units.val_mul]
        have hs : scalar e u⁻¹ * scalar e u = 1 := by cases e <;> simp [scalar]
        rw [hs]
        simp
      apply Over.OverMorphism.ext
      change Spec.map (CommRingCat.ofHom (scalePull e u).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (scalePull e u⁻¹).toRingHom) = 𝟙 _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      change Spec.map (CommRingCat.ofHom ((scalePull e u).comp (scalePull e u⁻¹)).toRingHom) = _
      rw [h]
      change Spec.map (𝟙 (CommRingCat.of (Polynomial K))) = _
      exact Spec.map_id _
    have scale_zero (e : Bool) (u : Kˣ) : zeroSection ≫ scale e u = zeroSection := by
      have h : (Polynomial.aeval (0 : K)).comp (scalePull e u) = Polynomial.aeval 0 := by
        apply Polynomial.algHom_ext
        simp [scalePull]
      apply Over.OverMorphism.ext
      change (𝟙 𝐒 ≫ Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K)).toRingHom)) ≫
        Spec.map (CommRingCat.ofHom (scalePull e u).toRingHom) =
          𝟙 𝐒 ≫ Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K)).toRingHom)
      simp only [Category.id_comp]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      change Spec.map (CommRingCat.ofHom ((Polynomial.aeval (0 : K)).comp (scalePull e u)).toRingHom) = _
      rw [h]
    have point_scale (e : Bool) (u b : Kˣ) :
        pointsEquiv.symm b ≫ j e ≫ scale e u = pointsEquiv.symm (u * b) ≫ j e := by
      have h : (Polynomial.aeval (scalar e b).val).comp (scalePull e u) =
          Polynomial.aeval (scalar e (u * b)).val := by
        apply Polynomial.algHom_ext
        simp only [AlgHom.comp_apply, scalePull, Polynomial.aeval_X, map_mul,
          Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
        have hs : scalar e u * scalar e b = scalar e (u * b) := by
          cases e <;> simp [scalar, mul_comm]
        rw [← Units.val_mul, hs]
      apply Over.OverMorphism.ext
      rw [← Category.assoc, Over.comp_left, point_chart, point_chart]
      change Spec.map (CommRingCat.ofHom (Polynomial.aeval (scalar e b).val).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (scalePull e u).toRingHom) = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      change Spec.map (CommRingCat.ofHom
        ((Polynomial.aeval (scalar e b).val).comp (scalePull e u)).toRingHom) = _
      rw [h]
    have ha1ft : LocallyOfFiniteType 𝐀.hom := by
      change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom
        (algebraMap K (Polynomial K))))
      rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
      exact RingHom.finiteType_algebraMap.mpr inferInstance
    have unique (e : Bool) (x : closedPoints V) (f g : Extension e x) : f = g := by
      apply Subtype.ext
      apply Over.OverMorphism.ext
      have : IsOpenImmersion (j e).left := hopen e
      have hfv : f.val.left ≫ v = 𝐀.hom := f.val.w
      have : LocallyOfFiniteType (f.val.left ≫ v) := by
        rw [hfv]
        exact ha1ft
      have : IsReduced 𝐀.left :=
        inferInstanceAs (IsReduced (Spec (CommRingCat.of (Polynomial K))))
      apply ext_of_apply_eq v (Set.range (j e).left)
        (IsOpenImmersion.isOpen_range (j e).left).isLocallyClosed (hdense e)
      · rintro _ ⟨t, rfl⟩ _
        have h : j e ≫ f.val = j e ≫ g.val := f.property.trans g.property.symm
        exact congrArg (fun h : 𝐆 ⟶ Over.mk v => h.left t) h
      · exact f.val.w.trans g.val.w.symm
    have endpoint_unique (e : Bool) (x y z : closedPoints V)
        (hy : L e x y) (hz : L e x z) : y = z := by
      obtain ⟨f, hf⟩ := hy
      obtain ⟨g, hg⟩ := hz
      rw [← hf, ← hg, unique e x f g]
    have scale_orbit (e : Bool) (u : Kˣ) (x : closedPoints V) (f : Extension e x) :
        j e ≫ scale e u ≫ f.val = orbit v (u • x) := by
      apply Over.OverMorphism.ext
      have : LocallyOfFiniteType 𝐆.hom :=
        TauCeti.DiagonalizableGroup.locallyOfFiniteType_groupScheme K _
      have : LocallyOfFiniteType ((j e ≫ scale e u ≫ f.val).left ≫ v) := by
        have h : (j e ≫ scale e u ≫ f.val).left ≫ v = 𝐆.hom :=
          (j e ≫ scale e u ≫ f.val).w
        rw [h]
        infer_instance
      have : IsReduced 𝐆.left := (congrArg IsReduced hT).mpr
        (inferInstanceAs (IsReduced (Spec (CommRingCat.of (MonoidAlgebra K (Multiplicative Λ))))))
      apply ext_of_apply_eq v Set.univ isOpen_univ.isLocallyClosed dense_univ
      · intro t _ ht
        let p := (closedPointEquiv 𝐆.hom).symm ⟨t, ht⟩
        let b : Kˣ := pointsEquiv p
        have hb : pointsEquiv.symm b = p := pointsEquiv.symm_apply_apply p
        have hp : p.left (IsLocalRing.closedPoint K) = t := by
          rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
        have he : closedPointEquiv v (p ≫ j e ≫ scale e u ≫ f.val) =
            closedPointEquiv v (p ≫ orbit v (u • x)) := by
          rw [← hb, ← Category.assoc (pointsEquiv.symm b) (j e) (scale e u ≫ f.val),
            ← Category.assoc (pointsEquiv.symm b ≫ j e) (scale e u) f.val]
          rw [Category.assoc (pointsEquiv.symm b) (j e) (scale e u), point_scale,
            Category.assoc, f.property, orbit_evaluate, orbit_evaluate]
          rw [mul_comm u b, mul_smul]
        have hh := congrArg Subtype.val he
        change f.val.left ((scale e u).left ((j e).left (p.left (IsLocalRing.closedPoint K)))) =
          (orbit v (u • x)).left (p.left (IsLocalRing.closedPoint K)) at hh
        rw [hp] at hh
        exact hh
      · exact (j e ≫ scale e u ≫ f.val).w.trans (orbit v (u • x)).w.symm
    have horbit (u : Kˣ) (x : closedPoints V) :
        orbit v (u • x) = orbit v x ≫ (translation v u).hom := by
      have hp : (closedPointEquiv v).symm (u • x) =
          pointsEquiv.symm u • (closedPointEquiv v).symm x := by
        rw [smul_eq, Equiv.symm_apply_apply]
      have horbitMap (y : 𝟙_ (Over 𝐒) ⟶ Over.mk v) :
          TauCeti.orbitMap 𝐆 y = (𝟙 𝐆) • (toUnit 𝐆 ≫ y) := by
        rw [← Category.id_comp (TauCeti.orbitMap 𝐆 y), TauCeti.comp_orbitMap]
      simp only [orbit, horbitMap, translation, hp, TauCeti.comp_translation_hom,
        ModObj.comp_smul, ← mul_smul]
      rw [mul_comm]
    have parameter_translation (e : Bool) (u : Kˣ) (x : closedPoints V) (f : Extension e x) :
        scale e u ≫ f.val = f.val ≫ (translation v u).hom := by
      have hh := unique e (u • x)
        ⟨scale e u ≫ f.val, scale_orbit e u x f⟩
        ⟨f.val ≫ (translation v u).hom, by
          rw [← Category.assoc, f.property, horbit]⟩
      exact congrArg Subtype.val hh
    have exists_scale (e : Bool) (u : Kˣ) (x : closedPoints V)
        (f : Extension e x) : Nonempty (Extension e (u • x)) := by
      exact ⟨⟨scale e u ≫ f.val, scale_orbit e u x f⟩⟩
    have stable (e : Bool) (u : Kˣ) (x : closedPoints V)
        (hx : x ∈ locus e) : u • x ∈ locus e := by
      intro ⟨f⟩
      have h := exists_scale e u⁻¹ (u • x) f
      rw [inv_smul_smul] at h
      exact hx h
    have open_unique (e : Bool) (U W : V.Opens)
        (hU : representative e U) (hW : representative e W) : U = W := by
      have : JacobsonSpace V := LocallyOfFiniteType.jacobsonSpace v
      have hc (x : closedPoints V) : x.val ∈ U ↔ x.val ∈ W := by
        have hh := congrArg (fun A : Set (closedPoints V) => x ∈ A) (hU.symm.trans hW)
        exact iff_of_eq hh
      apply SetLike.ext
      intro x
      constructor
      · intro hx
        by_contra hnx
        have hn : ((U : Set V) ∩ (W : Set V)ᶜ).Nonempty := ⟨x, hx, hnx⟩
        obtain ⟨y, ⟨hyU, hyW⟩, hyc⟩ := nonempty_inter_closedPoints hn
          (U.isOpen.isLocallyClosed.inter W.isOpen.isClosed_compl.isLocallyClosed)
        exact hyW ((hc ⟨y, hyc⟩).mp hyU)
      · intro hx
        by_contra hnx
        have hn : ((W : Set V) ∩ (U : Set V)ᶜ).Nonempty := ⟨x, hx, hnx⟩
        obtain ⟨y, ⟨hyW, hyU⟩, hyc⟩ := nonempty_inter_closedPoints hn
          (W.isOpen.isLocallyClosed.inter U.isOpen.isClosed_compl.isLocallyClosed)
        exact hyU ((hc ⟨y, hyc⟩).mpr hyW)
    have attracting_component (p : Fixed) : attracting (ConnectedComponents.mk p) =
        {x | ∃ y : Fixed, y ∈ connectedComponent p ∧ L false x y.val} := by
      ext x
      simp only [attracting, Set.mem_ofPred_eq, ConnectedComponents.coe_eq_coe']
    have repelling_component (p : Fixed) : repelling (ConnectedComponents.mk p) =
        {x | ∃ y : Fixed, y ∈ connectedComponent p ∧ L true x y.val} := by
      ext x
      simp only [repelling, Set.mem_ofPred_eq, ConnectedComponents.coe_eq_coe']
    refine ⟨rfl, hopen, hdense, hcX, scale_inverse, scale_zero, scale_orbit,
      unique, endpoint_unique, attracting_component, repelling_component,
      parameter_translation, stable, open_unique, ?_⟩
    intro e U hU
    have hstable (u : Kˣ) (x : closedPoints V) (hx : x.val ∈ U) : (u • x).val ∈ U := by
      have hx' : x ∈ locus e := by rw [hU]; exact hx
      have hu := stable e u x hx'
      rw [hU] at hu
      exact hu
    exact ⟨openAction v U hstable, openAction_equivariant v U hstable,
      openAction_closedPoints v U hstable⟩⟩

end HodgeAtoms.OrbitLimits
