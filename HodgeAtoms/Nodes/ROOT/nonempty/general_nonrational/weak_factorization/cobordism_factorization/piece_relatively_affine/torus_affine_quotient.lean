module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
public import Mathlib.CategoryTheory.Monoidal.Mod
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme.api
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.torus_points
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.of_sectionwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.sectionwise_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_quotient
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.BaseChange
import Mathlib.Algebra.MonoidAlgebra.Lift

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj CategoryTheory.Obj

namespace HodgeAtoms

/-- The global functions of the morphism `Spec R ⟶ V` to an affine scheme given by a ring map
are that ring map. -/
private theorem appTop_specMap_isoSpec_inv (V : Scheme.{0}) [IsAffine V] {R : CommRingCat.{0}}
    (g : Γ(V, ⊤) ⟶ R) :
    (Spec.map g ≫ V.isoSpec.inv).appTop ≫ (Scheme.ΓSpecIso R).hom = g := by
  have h1 : V.isoSpec.inv.appTop ≫ (Scheme.ΓSpecIso Γ(V, ⊤)).hom = 𝟙 _ := by
    have h2 : V.isoSpec.hom.appTop = (Scheme.ΓSpecIso Γ(V, ⊤)).hom := Scheme.toSpecΓ_appTop V
    rw [← h2, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
    rfl
  rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc]
  exact (congrArg (· ≫ g) h1).trans (Category.id_comp g)

/-- Invertible functions on an `S`-scheme are points of the rank-one split torus over `S`,
multiplicatively and naturally, and the torus is affine over `S`. -/
private theorem exists_unitPoint (S : Scheme.{0}) :
    IsAffineHom (splitTorusOver S (Fin 1)).X.hom ∧
    ∃ Φ : ∀ T : Over S, Γ(T.left, ⊤)ˣ →* (T ⟶ (splitTorusOver S (Fin 1)).X),
      (∀ (T T' : Over S) (p : T ⟶ T') (w : Γ(T'.left, ⊤)ˣ),
        p ≫ Φ T' w = Φ T (Units.map p.left.appTop.hom.toMonoidHom w)) ∧
      ∀ T, Function.Surjective (Φ T) := by
  rw [splitTorusOver_def]
  obtain ⟨χ, hχ, -⟩ := Stack.exists_splitTorusPoints (ULift.{0} ℤ) (Fin 1)
  let G := (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X
  have hG : IsAffine G.left := by
    rw [show G.left = _ from TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
      (TauCeti.SplitTorus.characterGroup (Fin 1))]
    infer_instance
  refine ⟨?_, ?_⟩
  · change IsAffineHom (Limits.pullback.snd G.hom (specULiftZIsTerminal.from S))
    have h : IsAffineHom G.hom := inferInstance
    exact Stacks.AlgebraicGeometry.IsAffineHom.pullback_snd _ _
  let adj := Over.mapPullbackAdj (specULiftZIsTerminal.from S)
  let δ : ∀ T : Over S, Γ(T.left, ⊤)ˣ →
      ((Over.map (specULiftZIsTerminal.from S)).obj T ⟶ G) := fun T w =>
    (χ _).symm fun _ => w
  have hδ : ∀ T w i, χ _ (δ T w) i = w := fun T w i =>
    congrFun ((χ _).apply_symm_apply _) i
  have hδmul : ∀ T w w', δ T (w * w') = δ T w * δ T w' := fun T w w' =>
    map_mul (χ _).symm (fun _ => w) (fun _ => w')
  refine ⟨fun T => MonoidHom.mk' (fun w => adj.homEquiv T G (δ T w)) (fun w w' => ?_),
    fun T T' p w => ?_, fun T g => ?_⟩
  · rw [hδmul, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
      Functor.map_mul, MonObj.comp_mul]
    rfl
  · change p ≫ adj.homEquiv T' G (δ T' w) = adj.homEquiv T G (δ T _)
    rw [← adj.homEquiv_naturality_left]
    congr 1
    apply (χ _).injective
    funext i
    rw [hχ, hδ, hδ]
    rfl
  · refine ⟨χ _ ((adj.homEquiv T G).symm g) 0, ?_⟩
    change adj.homEquiv T G (δ T _) = g
    rw [← (adj.homEquiv T G).apply_symm_apply g]
    congr 1
    apply (χ _).injective
    funext i
    rw [hδ, Equiv.symm_apply_apply, Subsingleton.elim i 0]

/-- A rank-one split torus action on an affine scheme has a Reynolds operator: an additive
projection of the functions onto the invariant functions, linear over them. -/
private theorem exists_reynolds {S : Scheme.{0}} (V : Over S)
    [ModObj (splitTorusOver S (Fin 1)).X V] [IsAffine V.left] :
    ∃ E : Γ(V.left, ⊤) →+ Γ(V.left, ⊤),
      (∀ b, (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := V)).left.appTop (E b) =
        (snd (splitTorusOver S (Fin 1)).X V).left.appTop (E b)) ∧
      (∀ g b, (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := V)).left.appTop g =
        (snd (splitTorusOver S (Fin 1)).X V).left.appTop g → E (g * b) = g * E b) ∧
      E 1 = 1 := by
  obtain ⟨-, Φ, hΦ, hsurj⟩ := exists_unitPoint S
  -- The universal point: `Spec B[t, t⁻¹]` with the coordinate `t`.
  let inc : Γ(V.left, ⊤) →+* MonoidAlgebra Γ(V.left, ⊤) (Multiplicative ℤ) :=
    MonoidAlgebra.singleOneRingHom
  let T₀ : Over S := Over.mk (Spec.map (CommRingCat.ofHom inc) ≫ V.left.isoSpec.inv ≫ V.hom)
  let v₀ : T₀ ⟶ V := Over.homMk (Spec.map (CommRingCat.ofHom inc) ≫ V.left.isoSpec.inv)
    (by simp [T₀])
  let τ : (MonoidAlgebra Γ(V.left, ⊤) (Multiplicative ℤ))ˣ :=
    Units.map (MonoidAlgebra.of _ _) (toUnits (Multiplicative.ofAdd (1 : ℤ)))
  let t : Γ(T₀.left, ⊤)ˣ := Units.map
    (Scheme.ΓSpecIso (.of (MonoidAlgebra Γ(V.left, ⊤) (Multiplicative ℤ)))).inv.hom.toMonoidHom τ
  let θ : Γ(V.left, ⊤) →+* MonoidAlgebra Γ(V.left, ⊤) (Multiplicative ℤ) :=
    ((Φ T₀ t • v₀).left.appTop ≫
      (Scheme.ΓSpecIso (.of (MonoidAlgebra Γ(V.left, ⊤) (Multiplicative ℤ)))).hom).hom
  -- Evaluation of a Laurent polynomial at a ring map and a unit.
  let ev : ∀ {C : Type} [CommRing C], (Γ(V.left, ⊤) →+* C) → Cˣ →
      (MonoidAlgebra Γ(V.left, ⊤) (Multiplicative ℤ) →+* C) := fun f w =>
    MonoidAlgebra.liftNCRingHom f ((Units.coeHom _).comp (zpowersHom _ w))
      fun _ _ => Commute.all _ _
  have hev : ∀ {C : Type} [CommRing C] (f : Γ(V.left, ⊤) →+* C) (w : Cˣ) (m : Multiplicative ℤ)
      (x : Γ(V.left, ⊤)),
      ev f w (MonoidAlgebra.single m x) = f x * ((w ^ m.toAdd : Cˣ) : C) := by
    intro C _ f w m x
    exact MonoidAlgebra.liftNCRingHom_single _ _ _ _ _
  have hU : ∀ (T : Over S) (v : T ⟶ V) (w : Γ(T.left, ⊤)ˣ) (b : Γ(V.left, ⊤)),
      (Φ T w • v).left.appTop b = ev v.left.appTop.hom w (θ b) := by
    intro T v w b
    let e : MonoidAlgebra Γ(V.left, ⊤) (Multiplicative ℤ) →+* Γ(T.left, ⊤) :=
      ev v.left.appTop.hom w
    let p₀ : T.left ⟶ Spec (.of (MonoidAlgebra Γ(V.left, ⊤) (Multiplicative ℤ))) :=
      T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom e)
    have he : CommRingCat.ofHom inc ≫ CommRingCat.ofHom e = v.left.appTop := by
      ext x
      change e (MonoidAlgebra.single 1 x) = v.left.appTop x
      simp [e, hev]
    have hp₀ : p₀ ≫ Spec.map (CommRingCat.ofHom inc) ≫ V.left.isoSpec.inv = v.left := by
      have h1 : p₀ ≫ Spec.map (CommRingCat.ofHom inc) = v.left ≫ V.left.isoSpec.hom := by
        rw [Category.assoc, ← Spec.map_comp, he]
        exact (Scheme.toSpecΓ_naturality v.left).symm
      rw [← Category.assoc, h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    let p : T ⟶ T₀ := Over.homMk p₀ (by
      change p₀ ≫ Spec.map (CommRingCat.ofHom inc) ≫ V.left.isoSpec.inv ≫ V.hom = T.hom
      rw [reassoc_of% hp₀]
      exact Over.w v)
    have hpv : p ≫ v₀ = v := Over.OverMorphism.ext hp₀
    have hΓ : (Scheme.ΓSpecIso (.of (MonoidAlgebra Γ(V.left, ⊤) (Multiplicative ℤ)))).inv ≫
        p₀.appTop = CommRingCat.ofHom e := by
      rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc, Scheme.toSpecΓ_appTop,
        Iso.inv_hom_id]
      exact Category.comp_id _
    have hpt : Units.map p.left.appTop.hom.toMonoidHom t = w := by
      ext
      refine (ConcreteCategory.congr_hom hΓ (τ : MonoidAlgebra _ _)).trans ?_
      change e (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ℤ)) 1) = w
      simp [e, hev]
    have hact : Φ T w • v = p ≫ (Φ T₀ t • v₀) := by
      rw [Hom.smul_def, Hom.smul_def, comp_lift_assoc, hΦ, hpt, hpv]
    have h0 : (Φ T₀ t • v₀).left.appTop b =
        (Scheme.ΓSpecIso (.of (MonoidAlgebra Γ(V.left, ⊤) (Multiplicative ℤ)))).inv (θ b) :=
      ((Scheme.ΓSpecIso _).hom_inv_id_apply _).symm
    rw [hact]
    change p₀.appTop ((Φ T₀ t • v₀).left.appTop b) = e (θ b)
    rw [h0]
    exact ConcreteCategory.congr_hom hΓ (θ b)
  -- Coassociativity, in degree zero.
  have hco : ∀ b, θ ((θ b).coeff 1) = MonoidAlgebra.single 1 ((θ b).coeff 1) := by
    intro b
    let C := MonoidAlgebra (MonoidAlgebra Γ(V.left, ⊤) (Multiplicative ℤ)) (Multiplicative ℤ)
    let κ : MonoidAlgebra Γ(V.left, ⊤) (Multiplicative ℤ) →+* C := MonoidAlgebra.singleOneRingHom
    let f : Γ(V.left, ⊤) →+* C := κ.comp inc
    let T₂ : Over S := Over.mk (Spec.map (CommRingCat.ofHom f) ≫ V.left.isoSpec.inv ≫ V.hom)
    let v₂ : T₂ ⟶ V := Over.homMk (Spec.map (CommRingCat.ofHom f) ≫ V.left.isoSpec.inv)
      (by simp [T₂])
    let out : Γ(T₂.left, ⊤) →+* C := (Scheme.ΓSpecIso (.of C)).hom.hom
    let lift₂ : Cˣ →* Γ(T₂.left, ⊤)ˣ :=
      Units.map (Scheme.ΓSpecIso (.of C)).inv.hom.toMonoidHom
    have hout : ∀ w : Cˣ, Units.map out.toMonoidHom (lift₂ w) = w := fun w => by
      refine Units.ext ?_
      exact (Scheme.ΓSpecIso (.of C)).inv_hom_id_apply _
    have hv₂ : out.comp v₂.left.appTop.hom = f := by
      have h : v₂.left.appTop ≫ (Scheme.ΓSpecIso (.of C)).hom = CommRingCat.ofHom f :=
        appTop_specMap_isoSpec_inv V.left (CommRingCat.ofHom f)
      exact congrArg CommRingCat.Hom.hom h
    have hout_ev : ∀ (g : Γ(V.left, ⊤) →+* Γ(T₂.left, ⊤)) (w : Γ(T₂.left, ⊤)ˣ),
        out.comp (ev g w) = ev (out.comp g) (Units.map out.toMonoidHom w) := by
      intro g w
      refine MonoidAlgebra.ringHom_ext (fun x => ?_) (fun m => ?_)
      · simp [hev]
      · simp only [RingHom.comp_apply, hev, map_one, one_mul]
        rw [← map_zpow]
        rfl
    let s : Cˣ := Units.map (MonoidAlgebra.of _ _) (toUnits (Multiplicative.ofAdd (1 : ℤ)))
    let t' : Cˣ := Units.map κ.toMonoidHom τ
    have hpow : ∀ m : Multiplicative ℤ, Multiplicative.ofAdd (1 : ℤ) ^ m.toAdd = m := fun m => by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    have hC : ev f (s * t') (θ b) =
        ev ((ev f t').comp θ) s (θ b) := by
      have h := congrArg (fun a : T₂ ⟶ V => out (a.left.appTop b))
        (mul_smul (Φ T₂ (lift₂ s)) (Φ T₂ (lift₂ t')) v₂)
      simp only [← map_mul] at h
      rw [hU, hU] at h
      have h3 : out.comp ((Φ T₂ (lift₂ t') • v₂).left.appTop.hom) = (ev f t').comp θ := by
        ext x : 1
        change out ((Φ T₂ (lift₂ t') • v₂).left.appTop x) = ev f t' (θ x)
        rw [hU]
        refine (RingHom.congr_fun (hout_ev _ _) (θ x)).trans ?_
        rw [hv₂, hout]
      refine Eq.trans ?_ (h.trans ?_)
      · refine ((RingHom.congr_fun (hout_ev _ _) (θ b)).trans ?_).symm
        rw [hv₂, hout]
      · refine (RingHom.congr_fun (hout_ev _ _) (θ b)).trans ?_
        rw [h3, hout]
    have ht' : ev f t' = κ := by
      refine MonoidAlgebra.ringHom_ext (fun x => ?_) (fun m => ?_)
      · simp [hev, f, inc]
      · rw [hev, show t' ^ m.toAdd = Units.map κ.toMonoidHom (τ ^ m.toAdd) from
          (map_zpow _ _ _).symm]
        have hτ : ((τ ^ m.toAdd : _ˣ) : MonoidAlgebra Γ(V.left, ⊤) (Multiplicative ℤ)) =
            MonoidAlgebra.single m 1 := by
          simp only [τ, ← map_zpow, hpow]
          rfl
        change f 1 * κ ((τ ^ m.toAdd : _ˣ) : MonoidAlgebra Γ(V.left, ⊤) (Multiplicative ℤ)) = _
        rw [map_one, one_mul, hτ]
    have hL : ∀ y, (ev f (s * t') y).coeff 1 = MonoidAlgebra.single 1 (y.coeff 1) := by
      intro y
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y z hy hz =>
        rw [map_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
          Finsupp.add_apply, hy, hz, MonoidAlgebra.single_add]
      | single m x =>
        have : ev f (s * t') (MonoidAlgebra.single m x) =
            MonoidAlgebra.single m (MonoidAlgebra.single m x) := by
          have hs : ((s ^ m.toAdd : Cˣ) : C) = MonoidAlgebra.single m 1 := by
            simp only [s, ← map_zpow, hpow]
            rfl
          have ht : ((t' ^ m.toAdd : Cˣ) : C) =
              MonoidAlgebra.single 1 (MonoidAlgebra.single m 1) := by
            simp only [t', τ, ← map_zpow, hpow]
            rfl
          rw [hev, show (s * t') ^ m.toAdd = s ^ m.toAdd * t' ^ m.toAdd from (Commute.all s t').mul_zpow _,
            Units.val_mul, hs, ht]
          change MonoidAlgebra.single 1 (MonoidAlgebra.single 1 x) *
            (MonoidAlgebra.single m 1 *
              MonoidAlgebra.single 1 (MonoidAlgebra.single m 1)) = _
          erw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
            MonoidAlgebra.single_mul_single]
          simp only [one_mul, mul_one]
          erw [MonoidAlgebra.single_mul_single]
          simp only [one_mul, mul_one]
        rw [this]
        by_cases hm : m = 1
        · subst hm
          simp
        · simp [hm]
    have hR : ∀ y, (ev (κ.comp θ) s y).coeff 1 = θ (y.coeff 1) := by
      intro y
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp
      | add y z hy hz =>
        rw [map_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
          Finsupp.add_apply, hy, hz, map_add]
      | single m x =>
        have : ev (κ.comp θ) s (MonoidAlgebra.single m x) = MonoidAlgebra.single m (θ x) := by
          have hs : ((s ^ m.toAdd : Cˣ) : C) = MonoidAlgebra.single m 1 := by
            simp only [s, ← map_zpow, hpow]
            rfl
          rw [hev, hs]
          change MonoidAlgebra.single 1 (θ x) * MonoidAlgebra.single m 1 = _
          rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
        rw [this]
        by_cases hm : m = 1
        · subst hm
          simp
        · simp [hm]
    rw [ht'] at hC
    have := congrArg (fun z : C => z.coeff 1) hC
    simp only [hL, hR] at this
    exact this.symm
  have hinv_of : ∀ g : Γ(V.left, ⊤), θ g = MonoidAlgebra.single 1 g →
      (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := V)).left.appTop g =
        (snd (splitTorusOver S (Fin 1)).X V).left.appTop g := by
    intro g hg
    obtain ⟨w, hw⟩ := hsurj _ (fst (splitTorusOver S (Fin 1)).X V)
    have hsmul : Φ _ w • snd (splitTorusOver S (Fin 1)).X V =
        ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := V) := by
      rw [hw, Hom.smul_def, lift_fst_snd, Category.id_comp]
    have h := hU _ (snd (splitTorusOver S (Fin 1)).X V) w g
    rw [hsmul, hg] at h
    refine h.trans ((hev _ _ _ _).trans ?_)
    simp
  have hof_inv : ∀ g : Γ(V.left, ⊤),
      (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := V)).left.appTop g =
        (snd (splitTorusOver S (Fin 1)).X V).left.appTop g → θ g = MonoidAlgebra.single 1 g := by
    intro g hg
    have h1 : (Φ T₀ t • v₀).left.appTop g = v₀.left.appTop g := by
      have h2 := congrArg (fun z => (lift (Φ T₀ t) v₀).left.appTop z) hg
      have h3 : lift (Φ T₀ t) v₀ ≫ snd (splitTorusOver S (Fin 1)).X V = v₀ := lift_snd _ _
      rw [Hom.smul_def]
      refine h2.trans ?_
      exact congrArg (fun a : T₀ ⟶ V => a.left.appTop g) h3
    have h4 : v₀.left.appTop ≫
        (Scheme.ΓSpecIso (.of (MonoidAlgebra Γ(V.left, ⊤) (Multiplicative ℤ)))).hom =
        CommRingCat.ofHom inc :=
      appTop_specMap_isoSpec_inv V.left (CommRingCat.ofHom inc)
    change (Scheme.ΓSpecIso _).hom ((Φ T₀ t • v₀).left.appTop g) = _
    rw [h1]
    exact ConcreteCategory.congr_hom h4 g
  let E : Γ(V.left, ⊤) →+ Γ(V.left, ⊤) :=
    { toFun := fun b => (θ b).coeff 1
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨E, fun b => hinv_of _ (hco b), fun g b hg => ?_, ?_⟩
  · change (θ (g * b)).coeff 1 = g * (θ b).coeff 1
    rw [map_mul, hof_inv g hg, MonoidAlgebra.coeff_single_one_mul]
  · change (θ 1).coeff 1 = 1
    simp [MonoidAlgebra.one_def]

/-- An invariant morphism of affine schemes over `S` from a scheme with a rank-one split torus
action, whose functions on the target are exactly the invariant functions, is an affine good
quotient. -/
@[blueprint "torus_affine_quotient"]
theorem affineGoodQuotient_of_splitTorus_invariants {S : Scheme.{0}} (V N : Over S)
    [ModObj (splitTorusOver S (Fin 1)).X V] [IsAffine V.left] [IsAffine N.left] (q : V ⟶ N)
    (hq : ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := V) ≫ q =
      snd (splitTorusOver S (Fin 1)).X V ≫ q)
    (hinj : Function.Injective q.left.appTop)
    (hinv : ∀ g : Γ(V.left, ⊤),
      (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := V)).left.appTop g =
        (snd (splitTorusOver S (Fin 1)).X V).left.appTop g → ∃ r, q.left.appTop r = g) :
    affineGoodQuotient (splitTorusOver S (Fin 1)).X V N inferInstance q hq := by
  obtain ⟨E, hE, hlin, hE1⟩ := exists_reynolds V
  have hqleft : (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := V)).left ≫ q.left =
      (snd (splitTorusOver S (Fin 1)).X V).left ≫ q.left := congrArg Over.Hom.left hq
  have hr : ∀ r : Γ(N.left, ⊤),
      (ModObj.smul (M := (splitTorusOver S (Fin 1)).X) (X := V)).left.appTop (q.left.appTop r) =
        (snd (splitTorusOver S (Fin 1)).X V).left.appTop (q.left.appTop r) := fun r =>
    congrArg (fun f : ((splitTorusOver S (Fin 1)).X ⊗ V).left ⟶ N.left => f.appTop r) hqleft
  have hcomap : Function.Surjective (PrimeSpectrum.comap q.left.appTop.hom) := by
    intro p
    let φ : Γ(N.left, ⊤) →+* Γ(V.left, ⊤) := q.left.appTop.hom
    rw [← Set.mem_range, PrimeSpectrum.mem_range_comap_iff]
    refine le_antisymm (fun r hr' => ?_) Ideal.le_comap_map
    have key : ∀ x ∈ Ideal.map φ p.asIdeal, ∀ b, ∃ s ∈ p.asIdeal, φ s = E (b * x) := by
      intro x hx
      refine Submodule.span_induction (p := fun x _ => ∀ b, ∃ s ∈ p.asIdeal, φ s = E (b * x))
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨s, hs, rfl⟩ b
        obtain ⟨c, hc⟩ := hinv _ (hE b)
        refine ⟨s * c, Ideal.mul_mem_right _ _ hs, ?_⟩
        rw [mul_comm b, hlin _ b (hr s), map_mul]
        exact congrArg (φ s * ·) hc
      · intro b
        exact ⟨0, zero_mem _, by rw [map_zero, mul_zero, map_zero]⟩
      · intro x y _ _ h₁ h₂ b
        obtain ⟨s, hs, h₁⟩ := h₁ b
        obtain ⟨s', hs', h₂⟩ := h₂ b
        exact ⟨s + s', add_mem hs hs', by rw [map_add, h₁, h₂, mul_add, map_add]⟩
      · intro a x _ h b
        obtain ⟨s, hs, h⟩ := h (b * a)
        exact ⟨s, hs, by rw [h, smul_eq_mul, mul_assoc]⟩
    obtain ⟨s, hs, h⟩ := key _ hr' 1
    have h' : E (1 * φ r) = φ r := by
      rw [one_mul, ← mul_one (φ r), hlin _ 1 (hr r), hE1]
    exact hinj (h.trans h') ▸ hs
  have hsurj : Surjective q.left := by
    have h1 : Surjective (Spec.map q.left.appTop) := ⟨hcomap⟩
    have h2 : q.left = V.left.isoSpec.hom ≫ Spec.map q.left.appTop ≫ N.left.isoSpec.inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact Scheme.toSpecΓ_naturality q.left
    rw [h2]
    infer_instance
  have haff : IsAffineHom q.left := inferInstance
  have hP : IsAffine ((splitTorusOver S (Fin 1)).X ⊗ V).left := by
    have h1 := (exists_unitPoint S).1
    have h2 : IsAffineHom (snd (splitTorusOver S (Fin 1)).X V).left := by
      rw [Over.snd_left]
      exact Stacks.AlgebraicGeometry.IsAffineHom.pullback_snd _ _
    exact isAffine_of_isAffineHom (snd (splitTorusOver S (Fin 1)).X V).left
  exact affineGoodQuotient_of_sectionwise _ V N q hqleft haff hsurj
    (sectionwise_of_basicOpen _ _ q.left hqleft
      (invariant_sections_basicOpen_of_isAffine _ _ q.left hqleft hinj hinv))

end HodgeAtoms
