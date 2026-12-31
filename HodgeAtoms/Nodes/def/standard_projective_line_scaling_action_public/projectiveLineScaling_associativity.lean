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
/-- Multiplication of torus elements agrees with composition of the two scaling maps. -/
@[blueprint "def.standard_projective_line_scaling_action.associativity"]
theorem projectiveLineScaling_associativity :
    (μ[T] ▷ P) ≫ scaling = (α_ T T P).hom ≫ T ◁ scaling ≫ scaling := by
  classical
  let π : (P).left ⟶ Proj 𝒜 := pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
  let U := (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜
    (X : Fin 2 → MvPolynomial (Fin 2) (ULift.{u} ℤ)) (fun i => isHomogeneous_X _ i)
    (fun _ => Nat.zero_lt_one)
    (Proj.irrelevant_le_span_range_X (Fin 2) (ULift.{u} ℤ))).openCover
  let B (i : Fin 2) : CommRingCat := CommRingCat.of (HomogeneousLocalization.Away 𝒜 (X i))
  let chartInclusion (i : Fin 2) : Spec (B i) ⟶ Proj 𝒜 :=
    Proj.awayι 𝒜 (X i) (isHomogeneous_X _ i) Nat.zero_lt_one
  let coordinate (i : Fin 2) : B i :=
    HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) 1 (X (1 - i))
      (by simpa using isHomogeneous_X (ULift.{u} ℤ) (1 - i))
  let eval {W : Scheme.{u}} {R : CommRingCat.{u}} (f : W ⟶ Spec R) (r : R) :=
    f.appTop.hom ((Scheme.ΓSpecIso R).inv.hom r)
  have eval_comp {W Y : Scheme.{u}} {R : CommRingCat.{u}} (f : W ⟶ Y) (g : Y ⟶ Spec R) (r : R) :
      eval (f ≫ g) r = f.appTop.hom (eval g r) := rfl
  have eval_spec {W : Scheme.{u}} {R R' : CommRingCat.{u}} (f : W ⟶ Spec R') (g : R ⟶ R') (r : R) :
      eval (f ≫ Spec.map g) r = eval f (g r) := by
    rw [eval_comp]
    congr 1
    exact (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality g)) r).symm
  have spec_factor {W : Scheme.{u}} {R : CommRingCat.{u}} (f : W ⟶ Spec R) :
      f = W.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appTop) := by
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  -- A basis monomial of the torus coordinate ring is group-like.
  let G := TauCeti.SplitTorus.characterGroup index
  let χ {W : Over S} (i : Fin 2) (a : W ⟶ T) : Γ(W.left, ⊤) :=
    eval (a.left ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left k G))
      (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (default : index) (if i = 0 then 1 else -1))) 1)
  let R := MonoidAlgebra k (Multiplicative (index →₀ ℤ))
  let K₀ := Grp.mk ((Spec (CommRingCat.of R)).asOver S)
  have hK : TauCeti.SplitTorus.groupScheme k index = K₀ :=
    (TauCeti.DiagonalizableGroup.groupScheme_def k G).trans
      (TauCeti.hopfSpec_obj_eq_asOver k (TauCeti.DiagonalizableGroup.coordinateRing k G).obj)
  have character_mul {W : Over S} (K : Grp (Over S)) (h : K = K₀)
      (a b : W ⟶ K.X) (x : Multiplicative (index →₀ ℤ)) :
      let k := eqToHom (congrArg (fun L : Grp (Over S) => L.X.left) h)
      let r : R := MonoidAlgebra.single x 1
      eval ((lift a b ≫ μ[K.X]).left ≫ k) r =
        eval (a.left ≫ k) r * eval (b.left ≫ k) r := by
    subst K
    dsimp only
    have htransport :
        eqToHom (congrArg (fun L : Grp (Over S) => L.X.left) (rfl : K₀ = K₀)) =
          𝟙 K₀.X.left := eqToHom_refl _ _
    simp only [htransport, Over.comp_left]
    let r : R := MonoidAlgebra.single x 1
    let tensorIso := (pullbackSpecIso k R R).hom
    let f : W.left ⟶ Spec (CommRingCat.of (TensorProduct k R R)) := (lift a b).left ≫ tensorIso
    let j₁ : CommRingCat.of R ⟶ CommRingCat.of (TensorProduct k R R) :=
      CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom
    let j₂ : CommRingCat.of R ⟶ CommRingCat.of (TensorProduct k R R) :=
      CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom)
    let δ : CommRingCat.of R ⟶ CommRingCat.of (TensorProduct k R R) :=
      CommRingCat.ofHom (Bialgebra.comulAlgHom k R)
    have hδ : δ r = j₁ r * j₂ r := by
      change Coalgebra.comul (R := k) (MonoidAlgebra.single x (1 : k)) =
        TensorProduct.tmul k r 1 * TensorProduct.tmul k 1 r
      simp [Algebra.TensorProduct.tmul_mul_tmul, r]
    have hfst : tensorIso ≫ Spec.map j₁ = (fst K₀.X K₀.X).left := pullbackSpecIso_hom_fst k R R
    have hsnd : tensorIso ≫ Spec.map j₂ = (snd K₀.X K₀.X).left := pullbackSpecIso_hom_snd k R R
    have h₁ : f ≫ Spec.map j₁ = a.left :=
      (Category.assoc (lift a b).left tensorIso (Spec.map j₁)).trans
        ((congrArg ((lift a b).left ≫ ·) hfst).trans
          (congrArg (fun l => l.left) (lift_fst a b)))
    have h₂ : f ≫ Spec.map j₂ = b.left :=
      (Category.assoc (lift a b).left tensorIso (Spec.map j₂)).trans
        ((congrArg ((lift a b).left ≫ ·) hsnd).trans
          (congrArg (fun l => l.left) (lift_snd a b)))
    have hm : (lift a b).left ≫ μ[K₀.X].left = f ≫ Spec.map δ := by
      rw [show μ[K₀.X].left = tensorIso ≫ Spec.map δ from mul_spec_asOver_spec_left]
      exact (Category.assoc (lift a b).left tensorIso (Spec.map δ)).symm
    let value (l : W.left ⟶ Spec (CommRingCat.of R)) := eval l r
    have hid (l : W.left ⟶ K₀.X.left) :
        eval (l ≫ 𝟙 K₀.X.left) r = eval l r :=
      congrArg value (Category.comp_id l)
    calc
      _ = eval ((lift a b).left ≫ μ[K₀.X].left) r := hid _
      _ = eval (f ≫ Spec.map δ) r := congrArg value hm
      _ = eval f (δ r) := eval_spec f δ r
      _ = eval f (j₁ r) * eval f (j₂ r) := by
        rw [hδ]
        simp only [eval, map_mul]
      _ = eval a.left r * eval b.left r :=
        congrArg₂ (· * ·)
          ((eval_spec f j₁ r).symm.trans (congrArg value h₁))
          ((eval_spec f j₂ r).symm.trans (congrArg value h₂))
      _ = _ := congrArg₂ (· * ·) (hid a.left).symm (hid b.left).symm
  have χ_mul {W : Over S} (i : Fin 2) (a b : W ⟶ T) :
      χ i (lift a b ≫ μ[T]) = χ i a * χ i b :=
    character_mul _ hK a b (Multiplicative.ofAdd (Finsupp.single (default : index) (if i = 0 then 1 else -1)))
  have spec_ext {W : Scheme.{u}} {R : CommRingCat.{u}} (f g : W ⟶ Spec R)
      (h : ∀ r : R, eval f r = eval g r) : f = g := by
    have he : (Scheme.ΓSpecIso R).inv ≫ f.appTop = (Scheme.ΓSpecIso R).inv ≫ g.appTop :=
      CommRingCat.hom_ext (RingHom.ext h)
    rw [spec_factor f, spec_factor g, he]
  let normalized {R : Type u} [CommRing R] (i : Fin 2) (t : R) :=
    eval₂Hom ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom)
      (fun j : Fin 2 => if j = i then 1 else t)
  -- On chart i the action multiplies the ratio of coordinates by χ i a.
  have scale {W : Over S} (i : Fin 2) (a : W ⟶ T) (p : W ⟶ P)
      (u : W.left ⟶ Spec (B i)) (hu : u ≫ chartInclusion i = p.left ≫ π) :
      ∃ v : W.left ⟶ Spec (B i),
        v ≫ chartInclusion i = (lift a p ≫ scaling).left ≫ π ∧
        ∀ n m (hm : m ∈ 𝒜 (n • 1)),
          eval v (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n m hm) =
            normalized i (χ i a * eval u (coordinate i)) m := by
    let q := (snd T P).left ≫ π
    let V := U.pullback₁ q
    let f := (lift a p).left
    have hf : f ≫ q = u ≫ U.f i := by
      change f ≫ (snd T P).left ≫ π = u ≫ chartInclusion i
      rw [← Category.assoc, ← Over.comp_left, lift_snd, hu]
    let g : W.left ⟶ V.X i := pullback.lift f u hf
    have hg₁ : g ≫ V.f i = f := pullback.lift_fst _ _ _
    have hg₂ : g ≫ U.pullbackHom q i = u := pullback.lift_snd _ _ _
    let ρ : B i ⟶ Γ(V.X i, ⊤) := CommRingCat.ofHom (scalingActionChartRingMap (k := k) (index := index) i)
    refine ⟨g ≫ (V.X i).toSpecΓ ≫ Spec.map ρ, ?_, ?_⟩
    · change g ≫ ((V.X i).toSpecΓ ≫ Spec.map ρ) ≫ chartInclusion i = _
      rw [Category.assoc]
      change g ≫ scalingActionChartMap (k := k) (index := index) i = _
      rw [← projectiveLineScaling_on_chart (k := k) (index := index) i]
      change g ≫ V.f i ≫ (scaling).left ≫ π =
        (f ≫ (scaling).left) ≫ π
      rw [← Category.assoc g, hg₁, Category.assoc]
    · intro n m hm
      rw [← Category.assoc, eval_spec, eval_comp]
      have eval_unit (x : Γ(V.X i, ⊤)) : eval (V.X i).toSpecΓ x = x := by
        change ((Scheme.ΓSpecIso Γ(V.X i, ⊤)).inv ≫ (V.X i).toSpecΓ.appTop) x = x
        rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
        rfl
      rw [eval_unit]
      let t := eval (U.pullbackHom q i) (coordinate i)
      let c := eval (V.f i ≫ (fst T P).left ≫
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left k G))
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (default : index) (if i = 0 then 1 else -1))) 1)
      let e := normalized i (c * t)
      have hloc : ρ (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n m hm) =
          e m := by
        have hX : e (X i) = 1 := by simp [e, normalized]
        change (IsLocalization.Away.lift (g := e) (X i) (by simp [hX]) :
          Localization.Away (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ)) →+* Γ(V.X i, ⊤))
          (Localization.mk m (⟨X i ^ n, n, rfl⟩ :
            Submonoid.powers (X i : MvPolynomial (Fin 2) (ULift.{u} ℤ)))) = _
        rw [IsLocalization.Away.lift, Localization.mk_eq_mk', IsLocalization.lift_mk'_spec]
        simp [hX]
      rw [hloc]
      have ht : g.appTop.hom t = eval u (coordinate i) :=
        (eval_comp g (U.pullbackHom q i) (coordinate i)).symm.trans
          (congrArg (eval · (coordinate i)) hg₂)
      have hc : g.appTop.hom c = χ i a := by
        dsimp only [c, χ]
        rw [← eval_comp, ← Category.assoc g, hg₁, ← Category.assoc,
          ← Over.comp_left, lift_fst]
      have he : g.appTop.hom.comp e = normalized i (χ i a * eval u (coordinate i)) := by
        apply MvPolynomial.ringHom_ext
        · intro x
          simp [e, normalized]
        · intro j
          by_cases hj : j = i <;> simp [e, normalized, hj, hc, ht]
      exact RingHom.congr_fun he m
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change _ ≫ (P).hom = _ ≫ (P).hom
    exact (Over.w _).trans (Over.w _).symm
  · let D := (T ⊗ T) ⊗ P
    let q := (snd (T ⊗ T) P).left ≫ π
    change _ ≫ π = _ ≫ π
    apply Scheme.Cover.hom_ext (U.pullback₁ q)
    intro i
    change Fin 2 at i
    let c := (U.pullback₁ q).f i
    let W := Over.mk (c ≫ D.hom)
    let e : W ⟶ D := Over.homMk c rfl
    have he_left : e.left = (U.pullback₁ q).f i := rfl
    let a : W ⟶ T := e ≫ fst (T ⊗ T) P ≫ fst T T
    let b : W ⟶ T := e ≫ fst (T ⊗ T) P ≫ snd T T
    let p : W ⟶ P := e ≫ snd (T ⊗ T) P
    have he : e = lift (lift a b) p := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;> simp [a, b]
      · simp [p]
    let u : W.left ⟶ Spec (B i) := U.pullbackHom q i
    have hu : u ≫ chartInclusion i = p.left ≫ π := by
      exact Scheme.Cover.pullbackHom_map U q i
    obtain ⟨v, hv, hv_coord⟩ := scale i (lift a b ≫ μ[T]) p u hu
    obtain ⟨w, hw, hw_coord⟩ := scale i b p u hu
    obtain ⟨z, hz, hz_coord⟩ := scale i a (lift b p ≫ scaling) w hw
    have hw' : eval w (coordinate i) = χ i b * eval u (coordinate i) := by
      dsimp only [coordinate]
      rw [hw_coord]
      have hi := (by decide : ∀ j : Fin 2, 1 - j ≠ j) i
      simp [normalized, hi, coordinate]
    have hvz : v = z := by
      apply spec_ext
      intro r
      obtain ⟨n, m, hm, hr⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜
        (isHomogeneous_X (ULift.{u} ℤ) i) (show HomogeneousLocalization.Away 𝒜 (X i) from r)
      let d := HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ i) n m hm
      calc
        _ = eval v d := congrArg (eval v) hr.symm
        _ = normalized i (χ i (lift a b ≫ μ[T]) * eval u (coordinate i)) m := hv_coord n m hm
        _ = normalized i (χ i a * eval w (coordinate i)) m := by
          rw [hw', χ_mul i a b, mul_assoc]
        _ = eval z d := (hz_coord n m hm).symm
        _ = _ := congrArg (eval z) hr
    have hleft : e ≫ (μ[T] ▷ P) ≫ scaling =
        lift (lift a b ≫ μ[T]) p ≫ scaling := by
      conv_lhs => rw [he]
      rw [lift_whiskerRight_assoc]
    have hright : e ≫ (α_ T T P).hom ≫ T ◁ scaling ≫ scaling =
        lift a (lift b p ≫ scaling) ≫ scaling := by
      have h : e ≫ (α_ T T P).hom = lift a (lift b p) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [a]
        · apply CartesianMonoidalCategory.hom_ext <;> simp [b, p]
      rw [← Category.assoc e, h, lift_whiskerLeft_assoc]
    calc
      _ = (lift (lift a b ≫ μ[T]) p ≫ scaling).left ≫ π := by
        simpa only [Over.comp_left, Category.assoc, he_left] using
          congrArg (fun f => f.left ≫ π) hleft
      _ = v ≫ chartInclusion i := hv.symm
      _ = z ≫ chartInclusion i := by rw [hvz]
      _ = (lift a (lift b p ≫ scaling) ≫ scaling).left ≫ π := hz
      _ = _ := by
        simpa only [Over.comp_left, Category.assoc, he_left] using
          congrArg (fun f => f.left ≫ π) hright.symm




set_option maxHeartbeats 1200000


section ProductAction





end ProductAction

end HodgeAtoms
