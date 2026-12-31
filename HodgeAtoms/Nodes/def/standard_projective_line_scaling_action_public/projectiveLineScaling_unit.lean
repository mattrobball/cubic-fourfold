module


public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Mod.Basic
import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action.morphism
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.projectiveLineScalingMorphism

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {k index : Type u} [CommRing k] [Subsingleton index] [Inhabited index]

local notation "S" => Spec (CommRingCat.of k)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme k index)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)

local notation "scaling" => projectiveLineScalingMorphism (k := k) (index := index)

open scoped MonObj in
/-- The identity torus element acts as the identity on the projective line. -/
@[blueprint "def.standard_projective_line_scaling_action.unit_law"]
theorem projectiveLineScaling_unit :
    (η[T] ▷ P) ≫ scaling = (λ_ P).hom := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change _ ≫ (P).hom = _ ≫ (P).hom
    exact (Over.w _).trans (Over.w _).symm
  · change ((η[T] ▷ P).left ≫ (scaling).left) ≫
        pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) =
      (λ_ P).hom.left ≫
        pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
    rw [CategoryTheory.Over.leftUnitor_hom_left]
    let U := (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜
      (X : Fin 2 → MvPolynomial (Fin 2) (ULift.{u} ℤ)) (fun i => isHomogeneous_X _ i)
      (fun _ => Nat.zero_lt_one)
      (Proj.irrelevant_le_span_range_X (Fin 2) (ULift.{u} ℤ))).openCover
    let qT : (T ⊗ P).left ⟶ Proj 𝒜 :=
      pullback.snd (T).hom (P).hom ≫
        pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
    let q1 : (𝟙_ (Over S) ⊗ P).left ⟶ Proj 𝒜 :=
      pullback.snd (𝟙 S) (P).hom ≫
        pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
    have hq : (η[T] ▷ P).left ≫ qT = q1 := by
      erw [← Category.assoc, CategoryTheory.Over.whiskerRight_left_snd]
      rfl
    refine Scheme.Cover.hom_ext (U.pullback₁ q1) _ _ ?_
    intro i
    change Fin 2 at i
    let W := U.pullback₁ q1
    let V := U.pullback₁ qT
    let ψ : W.X i ⟶ V.X i :=
      pullback.map q1 (U.f i) qT (U.f i) ((η[T] ▷ P).left) (𝟙 (U.X i)) (𝟙 (Proj 𝒜))
        (by rw [Category.comp_id]; exact hq.symm) (by simp)
    have hψf : ψ ≫ V.f i = W.f i ≫ (η[T] ▷ P).left := by
      erw [pullback.lift_fst]
      rfl
    have hchart : V.f i ≫ (scaling).left ≫
        pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) =
        scalingActionChartMap (k := k) (index := index) i :=
      projectiveLineScaling_on_chart (k := k) (index := index) i
    calc
      W.f i ≫ ((η[T] ▷ P).left ≫ (scaling).left) ≫
          pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) =
        (W.f i ≫ (η[T] ▷ P).left) ≫ (scaling).left ≫
          pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) := by
          erw [Category.assoc, Category.assoc]
      _ = (ψ ≫ V.f i) ≫ (scaling).left ≫
            pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) := by
          erw [← hψf]
      _ = ψ ≫ scalingActionChartMap (k := k) (index := index) i := by
          erw [Category.assoc, hchart]
      _ = W.f i ≫ q1 := by
        have hcond : W.f i ≫ q1 = pullback.snd q1 (U.f i) ≫ U.f i :=
          pullback.condition
        rw [hcond]
        have hchart2 : scalingActionChartMap (k := k) (index := index) i =
            (V.X i).toSpecΓ ≫
              Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := k) (index := index) i)) ≫
                U.f i := by
          rfl
        rw [hchart2, ← Category.assoc]
        erw [← Category.assoc]
        suffices ((ψ ≫ (V.X i).toSpecΓ) ≫
            Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := k) (index := index) i))) =
            pullback.snd q1 (U.f i) by
          rw [this]
          rfl
        apply AlgebraicGeometry.ext_to_Spec
        simp only [Scheme.Γ_map_op, Scheme.Hom.comp_appTop]
        erw [← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc,
          Scheme.Γ_map_op]
        -- Ring-level goal: chart map pulled back along the unit is the identity chart map.
        -- First compute the left side on homogeneous fractions; the right side is
        -- the pullback chart coordinate.
        classical
        let hT := TauCeti.DiagonalizableGroup.groupScheme_X_left k
          (TauCeti.SplitTorus.characterGroup index)
        let aV : Γ(V.X i, ⊤) :=
          ((V.f i ≫ pullback.fst (T).hom (P).hom ≫ eqToHom hT).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra k (Multiplicative (index →₀ ℤ))))).inv.hom
              (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (default : index) (if i = 0 then 1 else -1))) 1)))
        let tV : Γ(V.X i, ⊤) :=
          ((U.pullbackHom qT i).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom
              (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) 1 (X (1 - i))
                (by simpa using isHomogeneous_X (ULift.{u} ℤ) (1 - i)))))
        let tW : Γ(W.X i, ⊤) :=
          ((U.pullbackHom q1 i).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom
              (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) 1 (X (1 - i))
                (by simpa using isHomogeneous_X (ULift.{u} ℤ) (1 - i)))))
        let fV : MvPolynomial (Fin 2) (ULift.{u} ℤ) →+* Γ(V.X i, ⊤) :=
          eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
            (fun j => if j = i then 1 else aV * tV)
        let fW : MvPolynomial (Fin 2) (ULift.{u} ℤ) →+* Γ(W.X i, ⊤) :=
          eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
            (fun j => if j = i then 1 else tW)
        have hρ : ∀ (n : ℕ) (p : MvPolynomial (Fin 2) (ULift.{u} ℤ))
            (hp : p ∈ 𝒜 (n • (1 : ℕ))),
            scalingActionChartRingMap (k := k) (index := index) i
              (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp) = fV p := by
          intro n p hp
          have hlift : ∀ {R : Type u} [CommRing R]
              (f : MvPolynomial (Fin 2) (ULift.{u} ℤ) →+* R) (hf : f (X i) = 1)
              (n : ℕ) (p : MvPolynomial (Fin 2) (ULift.{u} ℤ)) (hp : p ∈ 𝒜 (n • (1 : ℕ))),
              ((IsLocalization.Away.lift (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ)) (g := f) (by simp [hf]) :
                Localization.Away (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ)) →+* R).comp
                  (algebraMap (HomogeneousLocalization.Away 𝒜 (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ)))
                    (Localization.Away (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ))) :
                    HomogeneousLocalization.Away 𝒜 (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ)) →+*
                      Localization.Away (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ))))
                  (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp) = f p := by
            intro R _ f hf n p hp
            rw [RingHom.comp_apply]
            change IsLocalization.lift _ (Localization.mk p
              (⟨X i ^ n, n, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ)))) = _
            rw [Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
            simp [hf]
          unfold scalingActionChartRingMap
          exact hlift _ (by simp) n p hp
        -- The torus character pulls back to 1 along the unit, and the chart
        -- coordinate pulls back to the unit-side chart coordinate.
        have hψa : ψ.appTop.hom aV = 1 := by
          let G := TauCeti.SplitTorus.characterGroup index
          let R := MonoidAlgebra k (Multiplicative (index →₀ ℤ))
          let K₀ := Grp.mk ((Spec (CommRingCat.of R)).asOver S)
          have hK : TauCeti.SplitTorus.groupScheme k index = K₀ :=
            (TauCeti.DiagonalizableGroup.groupScheme_def k G).trans
              (TauCeti.hopfSpec_obj_eq_asOver k (TauCeti.DiagonalizableGroup.coordinateRing k G).obj)
          have unit_val : ∀ (K : Grp (Over S)) (h : K = K₀) {Z : Scheme.{u}}
              (m : Z ⟶ (𝟙_ (Over S)).left) (x : Multiplicative (index →₀ ℤ)),
              (m ≫ η[K.X].left ≫ eqToHom (congrArg (fun L : Grp (Over S) => L.X.left) h)).appTop.hom
                ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom (MonoidAlgebra.single x 1)) = 1 := by
            intro K h Z m x
            subst h
            simp only [eqToHom_refl, Category.comp_id]
            let c : CommRingCat.of R ⟶ CommRingCat.of k :=
              CommRingCat.ofHom (Bialgebra.counitAlgHom k R)
            change (m ≫ Spec.map c).appTop.hom _ = 1
            rw [Scheme.Hom.comp_appTop]
            have nat := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
              (Scheme.ΓSpecIso_inv_naturality c)) (MonoidAlgebra.single x 1)
            change m.appTop.hom ((Spec.map c).appTop.hom _) = 1
            erw [← nat]
            have hc : c (MonoidAlgebra.single x 1) = 1 := by
              change Coalgebra.counit (R := k) (MonoidAlgebra.single x (1 : k)) = 1
              rw [MonoidAlgebra.counit_single]
              rfl
            change m.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
              (c (MonoidAlgebra.single x 1))) = 1
            rw [hc, map_one, map_one]
          have hf := Over.whiskerRight_left_fst (R := P) η[T]
          have hcomp : ψ ≫ V.f i ≫ pullback.fst (T).hom (P).hom =
              W.f i ≫ pullback.fst (𝟙_ (Over S)).hom (P).hom ≫ η[T].left := by
            calc
              ψ ≫ V.f i ≫ pullback.fst (T).hom (P).hom =
                  (ψ ≫ V.f i) ≫ pullback.fst (T).hom (P).hom := (Category.assoc _ _ _).symm
              _ = (W.f i ≫ (η[T] ▷ P).left) ≫ pullback.fst (T).hom (P).hom := by rw [hψf]
              _ = W.f i ≫ ((η[T] ▷ P).left ≫ pullback.fst (T).hom (P).hom) :=
                Category.assoc _ _ _
              _ = _ := by rw [hf]
          have hmor : ψ ≫ V.f i ≫ pullback.fst (T).hom (P).hom ≫ eqToHom hT =
              (W.f i ≫ pullback.fst (𝟙_ (Over S)).hom (P).hom) ≫ η[T].left ≫ eqToHom hT := by
            rw [← Category.assoc (V.f i), ← Category.assoc ψ, hcomp]
            simp only [Category.assoc]
          have h1 : ψ.appTop.hom aV =
              ((W.f i ≫ pullback.fst (𝟙_ (Over S)).hom (P).hom) ≫ η[T].left ≫ eqToHom hT).appTop.hom
                ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra k (Multiplicative (index →₀ ℤ))))).inv.hom
                  (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (default : index)
                    (if i = 0 then 1 else -1))) 1)) := by
            rw [← hmor, Scheme.Hom.comp_appTop]
            rfl
          rw [h1]
          exact unit_val _ hK _ _
        have hψhom : ψ ≫ U.pullbackHom qT i = U.pullbackHom q1 i := by
          erw [pullback.lift_snd]
          rfl
        have hψt : ψ.appTop.hom tV = tW := by
          have h := congrArg Scheme.Hom.appTop hψhom
          rw [Scheme.Hom.comp_appTop] at h
          have hr := RingHom.congr_fun (congrArg CommRingCat.Hom.hom h)
            ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv.hom
              (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) 1 (X (1 - i))
                (by simpa using isHomogeneous_X (ULift.{u} ℤ) (1 - i))))
          exact hr
        have hψf : ψ.appTop.hom.comp fV = fW := by
          apply MvPolynomial.ringHom_ext
          · intro x
            simp [fV, fW]
          · intro j
            by_cases hj : j = i <;> simp [fV, fW, hj, hψa, hψt]
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro r
        obtain ⟨n, p, hp, rfl⟩ :=
          HomogeneousLocalization.Away.mk_surjective 𝒜 (isHomogeneous_X _ i) r
        -- Every element of the chart ring is the normalized evaluation of a homogeneous
        -- polynomial at `(1, t)`, where `t` is the chart coordinate.
        have hscale : ∀ {R : Type u} [CommRing R] (c : ULift.{u} ℤ →+* R) (v w : Fin 2 → R)
            (s : R), (∀ j, w j = s * v j) → ∀ (n : ℕ) (p : MvPolynomial (Fin 2) (ULift.{u} ℤ)),
            p.IsHomogeneous n → eval₂Hom c w p = s ^ n * eval₂Hom c v p := by
          intro R _ c v w s hw n p hp
          rw [coe_eval₂Hom, coe_eval₂Hom, eval₂_eq', eval₂_eq', Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdeg := hp.degree_eq_sum_deg_support hd
          simp only [hw, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
          have hsum : ∑ j, d j = n := by
            rw [hdeg]
            exact (Finset.sum_subset (Finset.subset_univ _) (by simp)).symm
          rw [hsum]
          ring
        have hC : ∀ {R : Type u} [CommRing R] (f g : ULift.{u} ℤ →+* R), f = g := by
          intro R _ f g
          ext ⟨m⟩
          have e : (⟨m⟩ : ULift.{u} ℤ) = ((m : ℤ) : ULift.{u} ℤ) := by
            ext
            simp
          rw [e, map_intCast, map_intCast]
        have hother : ∀ a b : Fin 2, b ≠ a → b = 1 - a := by decide
        let L := Localization.Away (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ))
        let tA : HomogeneousLocalization.Away 𝒜 (X i) :=
          HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) 1 (X (1 - i))
            (by simpa using isHomogeneous_X (ULift.{u} ℤ) (1 - i))
        let cA : ULift.{u} ℤ →+* HomogeneousLocalization.Away 𝒜 (X i) :=
          (Int.castRingHom (HomogeneousLocalization.Away 𝒜 (X i))).comp
            (ULift.ringEquiv.{0, u} (R := ℤ)).toRingHom
        have hgen : ∀ (n : ℕ) (p : MvPolynomial (Fin 2) (ULift.{u} ℤ))
            (hp : p ∈ 𝒜 (n • (1 : ℕ))),
            HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp =
              eval₂Hom cA (fun j => if j = i then 1 else tA) p := by
          intro n p hp
          apply HomogeneousLocalization.val_injective
          let v : HomogeneousLocalization.Away 𝒜 (X i) →+* L := algebraMap _ _
          rw [← HomogeneousLocalization.algebraMap_apply, ← HomogeneousLocalization.algebraMap_apply,
            ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
          change Localization.mk p (⟨X i ^ n, n, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ))) = _
          rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq_mul]
          have hp' : p.IsHomogeneous n := by simpa using hp
          let e : MvPolynomial (Fin 2) (ULift.{u} ℤ) →+* L := algebraMap _ _
          have he : e = eval₂Hom (v.comp cA) (fun j => e (X j)) := by
            apply MvPolynomial.ringHom_ext
            · intro a
              simp only [coe_eval₂Hom, eval₂_C]
              exact RingHom.congr_fun (hC (e.comp C) (v.comp cA)) a
            · intro j
              simp
          have hw : ∀ j, e (X j) = e (X i) * v (if j = i then 1 else tA) := by
            intro j
            by_cases hj : j = i
            · simp [hj]
            · simp only [hj, ↓reduceIte]
              rw [hother i j hj]
              change _ = e (X i) * Localization.mk (X (1 - i)) (⟨X i ^ 1, 1, rfl⟩ : Submonoid.powers (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ)))
              rw [Localization.mk_eq_mk', mul_comm]
              simp only [pow_one]
              exact (IsLocalization.mk'_spec L (X (1 - i)) (⟨X i, 1, by simp⟩ : Submonoid.powers (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ)))).symm
          have key := hscale (v.comp cA) (fun j => v (if j = i then 1 else tA))
            (fun j => e (X j)) (e (X i)) hw n p hp'
          change e p = _
          rw [he, key, mul_comm, map_pow]
        have hφ : ∀ {R : Type u} [CommRing R] (φ : HomogeneousLocalization.Away 𝒜 (X i) →+* R)
            (n : ℕ) (p : MvPolynomial (Fin 2) (ULift.{u} ℤ)) (hp : p ∈ 𝒜 (n • (1 : ℕ))),
            φ (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp) =
              eval₂Hom ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)
                (fun j => if j = i then 1 else φ tA) p := by
          intro R _ φ n p hp
          rw [hgen n p hp, ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom,
            hC (φ.comp cA) ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)]
          congr 2
          funext j
          split_ifs <;> simp
        change ψ.appTop.hom (scalingActionChartRingMap (k := k) (index := index) i
            (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp)) =
          ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i)))).inv ≫
            (pullback.snd q1 (U.f i)).appTop).hom
            (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n p hp)
        rw [hρ, ← RingHom.comp_apply, hψf, hφ]
        rfl





set_option maxHeartbeats 1200000


section ProductAction





end ProductAction

end HodgeAtoms
