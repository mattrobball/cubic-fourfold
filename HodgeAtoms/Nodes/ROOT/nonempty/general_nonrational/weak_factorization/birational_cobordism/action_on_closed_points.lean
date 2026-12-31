module

public meta import HodgeAtoms.Blueprint.Attr
import all Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
@[expose] public noncomputable section
namespace HodgeAtoms.ClosedPointAction
/-- The monoidal unit comparison for the spectrum functor, in the direction from
the spectrum of the base ring over itself to the unit of the slice category. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.base_iso"]
def baseIso {R : Type*} [CommRing R] :
    (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of R)) ≅
      𝟙_ (Over (Spec (CommRingCat.of R))) := by
  letI := (braidedAlgSpec (R := CommRingCat.of R)).toMonoidal
  exact (Functor.Monoidal.εIso (algSpec (CommRingCat.of R))).symm

/-- Multiplicative equivalence from `Spec R`-points of the rank-one split torus over `Spec R`
to the convolution group of `R`-algebra endomorphisms of its coordinate ring. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.first_stage"]
def firstStage {R : Type} [CommRing R] :
    (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶
        Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) ≃*
      WithConv (MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ)) →ₐ[R] R) :=
  (((yonedaMon.obj (.mk (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))))).mapIso
      (baseIso (R := R)).op).monCatIsoToMulEquiv).trans
    (TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := R) (A := R)
      (TauCeti.SplitTorus.characterGroup (Fin 1)))

/-- Multiplicative equivalence from `Spec R`-points of the rank-one split torus over `Spec R`
to `Rˣ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.points_equiv", irreducible]
def pointsEquiv {R : Type} [CommRing R] :
    (𝟙_ (Over (Spec (CommRingCat.of R))) ⟶
        Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) ≃* Rˣ := by
  exact (firstStage (R := R)).trans ((TauCeti.SplitTorus.pointsMulEquiv (R := R) (A := R)
    (σ := Fin 1)).trans (MulEquiv.funUnique (Fin 1) Rˣ))

/-- Translation is the given action evaluated at the group point corresponding to a unit of `R`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.translation"]
def translation {R : Type} [CommRing R] {V : Scheme} (v : V ⟶ Spec (CommRingCat.of R))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (Over.mk v)]
    (u : Rˣ) : Over.mk v ≅ Over.mk v :=
  TauCeti.translation (Over.mk v) (pointsEquiv.symm u)

variable {K : Type} [Field K] [IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "Λ" => (Fin 1 →₀ ℤ)

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.monomial_pullback"]
theorem monomial_pullback (u : Kˣ) (m : Λ) :
    (firstStage (pointsEquiv.symm u)).ofConv (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) =
      (u ^ m 0 : Kˣ).val := by
  simp only [pointsEquiv, MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
  rw [TauCeti.SplitTorus.pointsMulEquiv_symm_apply, WithConv.ofConv_toConv,
    TauCeti.DiagonalizableGroup.point_single_one, TauCeti.freeAbelianCharEquiv_symm_apply_ofAdd,
    Finsupp.prod_fintype _ _ (fun _ => zpow_zero _), Fin.prod_univ_one]
  rfl

variable {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType v]

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.closed_point_equiv"]
def closedPointEquiv : (𝟙_ (Over 𝐒) ⟶ Over.mk v) ≃ closedPoints V :=
  (show (𝟙_ (Over 𝐒) ⟶ Over.mk v) ≃ {p : 𝐒 ⟶ V // p ≫ v = 𝟙 _} from
    { toFun := fun p => ⟨p.left, p.w⟩
      invFun := fun p => Over.homMk p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (pointEquivClosedPoint v)

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.closed_point_equiv_symm_left"]
theorem closedPointEquiv_symm_left (x : closedPoints V) :
    ((closedPointEquiv v).symm x).left = pointOfClosedPoint v x.val x.property := rfl

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.closed_point_equiv_val"]
theorem closedPointEquiv_val (p : 𝟙_ (Over 𝐒) ⟶ Over.mk v) :
    (closedPointEquiv v p).val = p.left (IsLocalRing.closedPoint K) := rfl

variable [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]

/-- The actual Hom action, transported by the two point dictionaries. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.action", instance_reducible] def action : MulAction Kˣ (closedPoints V) := by
  letI := (closedPointEquiv v).symm.mulAction (𝟙_ (Over 𝐒) ⟶ 𝐆)
  exact MulAction.compHom (closedPoints V) pointsEquiv.symm.toMonoidHom



@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.smul_eq"]
theorem smul_eq (u : Kˣ) (x : closedPoints V) :
    letI := action v
    u • x = closedPointEquiv v (pointsEquiv.symm u • (closedPointEquiv v).symm x) := rfl

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.translation_apply"]
theorem translation_apply (u : Kˣ) (x : closedPoints V) :
    letI := action v
    (u • x).val = (translation v u).hom.left x.val := by
  let := action v
  rw [smul_eq, closedPointEquiv_val]
  have h : (closedPointEquiv v).symm x ≫ (translation v u).hom =
      pointsEquiv.symm u • (closedPointEquiv v).symm x := by
    rw [translation, TauCeti.comp_translation_hom, toUnit_unit, Category.id_comp]
  rw [← h]
  rw [Over.comp_left]
  change (translation v u).hom.left (((closedPointEquiv v).symm x).left
    (IsLocalRing.closedPoint K)) = _
  rw [← closedPointEquiv_val, Equiv.apply_symm_apply]

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.orbit"]
def orbit (x : closedPoints V) : 𝐆 ⟶ Over.mk v :=
  TauCeti.orbitMap 𝐆 ((closedPointEquiv v).symm x)

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.orbit_evaluate"]
theorem orbit_evaluate (u : Kˣ) (x : closedPoints V) :
    letI := action v
    closedPointEquiv v (pointsEquiv.symm u ≫ orbit v x) = u • x := by
  let := action v
  rw [smul_eq]
  congr 1
  rw [orbit, TauCeti.comp_orbitMap, toUnit_unit, Category.id_comp]

/-- For an action of the rank-one split torus over an algebraically closed field on a reduced,
separated scheme locally of finite type over that field, faithfulness on closed points is equivalent to
having no nonidentity unit whose induced translation is the identity. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.faithful_iff"]
theorem faithful_iff [IsReduced V] [IsSeparated v] :
    letI := action v
    FaithfulSMul Kˣ (closedPoints V) ↔
      ∀ u : Kˣ, (translation v u).hom = 𝟙 (Over.mk v) → u = 1 := by
  let := action v
  rw [faithfulSMul_iff]
  constructor
  · intro h u hu
    apply h u
    intro x
    apply Subtype.ext
    rw [translation_apply, hu]
    rfl
  · intro h u hu
    apply h u
    apply Over.OverMorphism.ext
    change (translation v u).hom.left = 𝟙 V
    have htv : (translation v u).hom.left ≫ v = v := (translation v u).hom.w
    have : LocallyOfFiniteType ((translation v u).hom.left ≫ v) := by rw [htv]; infer_instance
    apply ext_of_apply_eq (X := V) (Y := V) (f := (translation v u).hom.left)
      (g := 𝟙 V) v Set.univ isOpen_univ.isLocallyClosed dense_univ
    · intro x _ hx
      have hh := congrArg Subtype.val (hu ⟨x, hx⟩)
      rw [translation_apply] at hh
      exact hh
    · simp only [htv, Category.id_comp]

/-- Evaluation at the unique exponent coordinate identifies the Laurent algebras. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.coordinate_equiv"]
def coordinateEquiv {R : Type*} [CommSemiring R] :
    MonoidAlgebra R (Multiplicative Λ) ≃ₐ[R] AddMonoidAlgebra R ℤ :=
  (MonoidAlgebra.domCongr R R ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative).trans
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv R R ℤ).symm

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.coordinate_monomial"]
theorem coordinate_monomial (m : Fin 1 →₀ ℤ) (c : K) :
    coordinateEquiv (MonoidAlgebra.single (Multiplicative.ofAdd m) c) =
      AddMonoidAlgebra.single (m 0) c := by
  rw [coordinateEquiv, AlgEquiv.trans_apply, MonoidAlgebra.domCongr_single,
    AlgEquiv.symm_apply_eq, AddMonoidAlgebra.toMultiplicativeAlgEquiv_single]
  rfl

variable (U : V.Opens)
local notation "𝐔" => Over.mk (U.ι ≫ v)
local notation "iU" => (Over.homMk U.ι rfl : 𝐔 ⟶ Over.mk v)

/-- Closed-point stability forces the actual action to map the open into itself. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.open_action_range"]
theorem open_action_range
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U) :
    Set.range ((𝐆 ◁ iU) ≫ γ[𝐆,Over.mk v]).left ⊆ Set.range U.ι := by
  let := action v
  have : LocallyOfFiniteType 𝐆.hom :=
    TauCeti.DiagonalizableGroup.locallyOfFiniteType_groupScheme K _
  have : LocallyOfFiniteType (𝐆 ⊗ 𝐔).hom := by
    change LocallyOfFiniteType (Limits.pullback.fst 𝐆.hom (U.ι ≫ v) ≫ 𝐆.hom)
    infer_instance
  have : JacobsonSpace (𝐆 ⊗ 𝐔).left :=
    LocallyOfFiniteType.jacobsonSpace (𝐆 ⊗ 𝐔).hom
  let f : (𝐆 ⊗ 𝐔).left ⟶ V := ((𝐆 ◁ iU) ≫ γ[𝐆,Over.mk v]).left
  have hc (z : closedPoints (𝐆 ⊗ 𝐔).left) : f z.val ∈ U := by
    let q : 𝟙_ (Over 𝐒) ⟶ 𝐆 ⊗ 𝐔 :=
      (closedPointEquiv (𝐆 ⊗ 𝐔).hom).symm z
    let g : 𝟙_ (Over 𝐒) ⟶ 𝐆 := q ≫ fst 𝐆 𝐔
    let x : 𝟙_ (Over 𝐒) ⟶ Over.mk v := q ≫ snd 𝐆 𝐔 ≫ iU
    have hx : (closedPointEquiv v x).val ∈ U := by
      change U.ι ((q ≫ snd 𝐆 𝐔).left (IsLocalRing.closedPoint K)) ∈ U
      exact ((q ≫ snd 𝐆 𝐔).left (IsLocalRing.closedPoint K)).property
    have he : f z.val = (pointsEquiv g • closedPointEquiv v x).val := by
      rw [smul_eq, Equiv.symm_apply_apply, MulEquiv.symm_apply_apply,
        closedPointEquiv_val]
      have hq : g • x = q ≫ ((𝐆 ◁ iU) ≫ γ[𝐆,Over.mk v]) := by
        dsimp only [g, x]
        rw [Hom.smul_def, ← comp_lift_assoc]
        congr 1
      rw [hq, Over.comp_left]
      change f z.val = f (q.left (IsLocalRing.closedPoint K))
      have hz : q.left (IsLocalRing.closedPoint K) = z.val := by
        rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
      rw [hz]
    rw [he]
    exact stable (pointsEquiv g) (closedPointEquiv v x) hx
  rintro _ ⟨z, rfl⟩
  change f z ∈ Set.range U.ι
  rw [Scheme.Opens.range_ι]
  by_contra hz
  have hn : (f ⁻¹' (U : Set V)ᶜ).Nonempty := ⟨z, hz⟩
  have hclosed : IsClosed (f ⁻¹' (U : Set V)ᶜ) :=
    U.isOpen.isClosed_compl.preimage f.continuous
  obtain ⟨w, hw, hwc⟩ := nonempty_inter_closedPoints hn hclosed.isLocallyClosed
  exact hw (hc ⟨w, hwc⟩)

/-- The unique lift of the actual action to a stable open. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.open_action_map"]
def openActionMap
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U) :
    𝐆 ⊗ 𝐔 ⟶ 𝐔 :=
  Over.homMk (IsOpenImmersion.lift U.ι ((𝐆 ◁ iU) ≫ γ[𝐆,Over.mk v]).left
    (open_action_range v U stable)) (by
      change _ ≫ (U.ι ≫ v) = _
      rw [← Category.assoc, IsOpenImmersion.lift_fac]
      exact Over.w ((𝐆 ◁ iU) ≫ γ[𝐆,Over.mk v]))

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.open_action_map_fac"]
theorem openActionMap_fac
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U) :
    openActionMap v U stable ≫ iU = (𝐆 ◁ iU) ≫ γ[𝐆,Over.mk v] := by
  apply Over.OverMorphism.ext
  exact IsOpenImmersion.lift_fac _ _ _

universe u v

/-- A module action restricts to any object through which its action map factors
along a monomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.open_action", instance_reducible]
def openActionFromFactorization {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {G A B : C} [MonObj G] (i : B ⟶ A) [Mono i] [ModObj G A]
    (lift : G ⊗ B ⟶ B)
    (fac : lift ≫ i = (G ◁ i) ≫ γ[G, A]) : ModObj G B := by
  refine { smul := lift, one_smul := ?_, mul_smul := ?_ }
  · change η[G] ▷ B ≫ lift = (λ_ B).hom
    apply (cancel_mono i).1
    rw [Category.assoc, fac, ← Category.assoc, ← whisker_exchange]
    simp
  · change μ[G] ▷ B ≫ lift =
      (α_ G G B).hom ≫ G ◁ lift ≫ lift
    apply (cancel_mono i).1
    simp only [Category.assoc, fac]
    rw [← whiskerLeft_comp_assoc, fac, whiskerLeft_comp_assoc]
    rw [← Category.assoc (μ[G] ▷ B), ← whisker_exchange]
    rw [Category.assoc, ModObj.mul_smul_self]
    rw [associator_naturality_right_assoc]

/-- Restriction of the complex torus action to a stable open. -/
@[instance_reducible]
def openAction
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U) :
    ModObj 𝐆 𝐔 := by
  have : Mono iU := Over.mono_of_mono_left iU
  exact openActionFromFactorization iU (openActionMap v U stable)
    (openActionMap_fac v U stable)

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.open_action_equivariant"]
theorem openAction_equivariant
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U) :
    letI := openAction v U stable
    IsModHom 𝐆 iU := by
  let := openAction v U stable
  exact ⟨openActionMap_fac v U stable⟩

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.open_action_map_unique"]
theorem openActionMap_unique
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    (a : 𝐆 ⊗ 𝐔 ⟶ 𝐔)
    (ha : a ≫ iU = (𝐆 ◁ iU) ≫ γ[𝐆,Over.mk v]) :
    a = openActionMap v U stable := by
  have : Mono iU := Over.mono_of_mono_left iU
  apply (cancel_mono iU).1
  rw [ha, openActionMap_fac]

/-- For Tau Ceti's rank-one split torus over an algebraically closed field, an equivariant open
inclusion has a stable subset of closed points under the action transported from the torus points. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.equivariant_open_stable"]
theorem equivariant_open_stable [ModObj 𝐆 𝐔] [IsModHom 𝐆 iU] :
    letI := action v
    ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U := by
  let := action v
  intro u x hx
  let y : 𝐔.left := ⟨x.val, hx⟩
  have hyc : IsClosed {y} := preimage_closedPoints_subset U.ι.isOpenEmbedding.injective
    U.ι.continuous x.property
  let y' : closedPoints 𝐔.left := ⟨y, hyc⟩
  let p : 𝟙_ (Over 𝐒) ⟶ 𝐔 := (closedPointEquiv (U.ι ≫ v)).symm y'
  have hp : closedPointEquiv v (p ≫ iU) = x := by
    apply Subtype.ext
    rw [closedPointEquiv_val]
    change U.ι (p.left (IsLocalRing.closedPoint K)) = x.val
    have hpy : p.left (IsLocalRing.closedPoint K) = y := by
      rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
    rw [hpy]
    rfl
  rw [← hp, smul_eq, Equiv.symm_apply_apply, ← IsModHom.map_smul iU,
    closedPointEquiv_val]
  change U.ι ((pointsEquiv.symm u • p).left (IsLocalRing.closedPoint K)) ∈ U
  exact ((pointsEquiv.symm u • p).left (IsLocalRing.closedPoint K)).property

/-- The restricted closed-point action commutes with the inclusion. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.open_action_closed_points"]
theorem openAction_closedPoints
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U) :
    letI := openAction v U stable
    letI := action v
    letI := action (U.ι ≫ v)
    ∀ (u : Kˣ) (x : closedPoints U.toScheme),
      U.ι (u • x).val =
        (u • closedPointEquiv v ((closedPointEquiv (U.ι ≫ v)).symm x ≫ iU)).val := by
  let := openAction v U stable
  have := openAction_equivariant v U stable
  let := action v
  let := action (U.ι ≫ v)
  intro u x
  rw [smul_eq, smul_eq, Equiv.symm_apply_apply, closedPointEquiv_val,
    closedPointEquiv_val, ← IsModHom.map_smul iU]
  rfl

/-- The rank-one torus point dictionary and its closed-point specialization, with the
translation, orbit, stabilizer, faithfulness and invariant-open properties.  The
components are existing Mathlib equivalences and action structures. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points", no_expose]
def construction :
    (MonoidAlgebra K (Multiplicative Λ) ≃ₐ[K] AddMonoidAlgebra K ℤ) ×
    ((𝟙_ (Over 𝐒) ⟶ 𝐆) ≃* Kˣ) ×
    ((𝟙_ (Over 𝐒) ⟶ Over.mk v) ≃ closedPoints V) ×
    {a : MulAction Kˣ (closedPoints V) // letI := a
      (∀ (m : Λ) (c : K), coordinateEquiv (MonoidAlgebra.single (Multiplicative.ofAdd m) c) =
        AddMonoidAlgebra.single (m 0) c) ∧
      (∀ (u : Kˣ) (m : Λ),
        (firstStage (pointsEquiv.symm u)).ofConv
            (MonoidAlgebra.single (Multiplicative.ofAdd m) 1) =
          (u ^ m 0 : Kˣ).val) ∧
      (∀ (u : Kˣ) (x : closedPoints V),
        u • x = closedPointEquiv v (pointsEquiv.symm u • (closedPointEquiv v).symm x)) ∧
      (∀ x : closedPoints V,
        ((closedPointEquiv v).symm x).left = pointOfClosedPoint v x.val x.property) ∧
      (∀ (u : Kˣ) (x : closedPoints V),
        (u • x).val = (translation v u).hom.left x.val) ∧
      (∀ (u : Kˣ) (x : closedPoints V),
        closedPointEquiv v (pointsEquiv.symm u ≫ orbit v x) = u • x) ∧
      (∀ (x : closedPoints V) (u : Kˣ),
        u ∈ MulAction.stabilizer Kˣ x ↔ u • x = x) ∧
      (∀ x : closedPoints V,
        x ∈ MulAction.fixedPoints Kˣ (closedPoints V) ↔ ∀ u : Kˣ, u • x = x) ∧
      (∀ (A : SubMulAction Kˣ (closedPoints V)) (u : Kˣ) (x : closedPoints V),
        x ∈ A → u • x ∈ A) ∧
      (∀ A : SubMulAction Kˣ (closedPoints V),
        (∀ x ∈ A, MulAction.stabilizer Kˣ x = ⊥) ↔
        ∀ x ∈ A, ∀ u : Kˣ, u • x = x → u = 1) ∧
      (∀ (_ : IsReduced V) (_ : IsSeparated v),
        FaithfulSMul Kˣ (closedPoints V) ↔
        ∀ u : Kˣ, (translation v u).hom = 𝟙 (Over.mk v) → u = 1) ∧
      (∀ (U : V.Opens)
        (_stable : ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U),
        ∃ sigmaU : ModObj 𝐆 (Over.mk (U.ι ≫ v)), letI := sigmaU
          IsModHom 𝐆 (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v) ∧
          (letI := action (U.ι ≫ v)
            ∀ (u : Kˣ) (x : closedPoints U.toScheme),
            U.ι (u • x).val =
              (u • closedPointEquiv v ((closedPointEquiv (U.ι ≫ v)).symm x ≫
                (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v))).val) ∧
          (∀ b : 𝐆 ⊗ Over.mk (U.ι ≫ v) ⟶ Over.mk (U.ι ≫ v),
            b ≫ (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v) =
              (𝐆 ◁ (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v)) ≫
                γ[𝐆,Over.mk v] → b = γ[𝐆,Over.mk (U.ι ≫ v)])) ∧
      (∀ (U : V.Opens) (sigmaU : ModObj 𝐆 (Over.mk (U.ι ≫ v))), letI := sigmaU
        IsModHom 𝐆 (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v) →
        ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)} := by
  refine ⟨coordinateEquiv (R := K), pointsEquiv, closedPointEquiv v, action v, ?_⟩
  let := action v
  refine ⟨coordinate_monomial, monomial_pullback, smul_eq v,
    closedPointEquiv_symm_left v, translation_apply v, orbit_evaluate v,
    (fun _ _ => MulAction.mem_stabilizer_iff), (fun _ => MulAction.mem_fixedPoints),
    (fun _ u _ hx => SMulMemClass.smul_mem u hx), ?_, ?_, ?_, ?_⟩
  · intro A
    simp only [Subgroup.eq_bot_iff_forall, MulAction.mem_stabilizer_iff]
  · intro _ _
    exact faithful_iff v
  · intro U stable
    refine ⟨openAction v U stable, openAction_equivariant v U stable,
      openAction_closedPoints v U stable, ?_⟩
    exact openActionMap_unique v U stable
  · intro U sigmaU hi
    let := sigmaU
    let := hi
    exact equivariant_open_stable v U

end HodgeAtoms.ClosedPointAction
