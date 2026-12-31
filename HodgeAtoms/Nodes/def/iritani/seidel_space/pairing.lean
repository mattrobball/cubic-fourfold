module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelRestrictInfinity
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_add
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_smul
import HodgeAtoms.Nodes.«def».iritani.seidel_space.restriction_pair
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_loop
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)

section

variable (k : ℤ) (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- The algebraic action of the rank-two torus on a fibre of a Seidel fibration, through the
character `(t, b) ↦ t b^(-k)`. -/
abbrev seidelFibreModObj : ModObj (T₂).X Y.over :=
  Mod.scalarRestriction
    (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
        (Finsupp.single (⟨true⟩ : ULift.{0} Bool) (1 : ℤ) +
          Finsupp.single (⟨false⟩ : ULift.{0} Bool) (-k)) ≫
      TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} (Fin 1))
        (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (⟨0⟩ : ULift.{0} (Fin 1))))).hom.hom
    Y.over

/-- The `T × ℂˣ`-equivariant Poincaré pairing of a fibre of a Seidel fibration, with values in the
polynomials in the equivariant parameters: the degree-zero three-point integral with the unit. -/
@[blueprint "seidel_fibre_pairing_exists_unique"]
theorem seidelFibrePairing_existsUnique (action : IsRankOneTorusAction Y) :
    letI := seidelFibreModObj k Y
    letI := seidelFibreAction k (ComplexPoint Y.over)
    letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
    ∃! P : SeidelFibreCohomology k (ComplexPoint Y.over) →ₗ[ℂ]
        SeidelFibreCohomology k (ComplexPoint Y.over) →ₗ[ℂ] MvPolynomial Bool ℂ,
      ∀ x y, IsTorusGromovWittenValue Y 3 0 ![x, y, 1] (P x y) := by
  letI := seidelFibreModObj k Y
  letI := seidelFibreAction k (ComplexPoint Y.over)
  letI := seidelFibreAction_continuousSMul k (ComplexPoint Y.over)
  -- The algebraic and analytic actions on the twisted fibre agree on complex points.
  have hLoop : IsLoopTorusAction Y := by
    intro h x
    letI : MulAction (𝟙_ (Over S) ⟶ (T₂).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    let c : Bool → ℂˣ := fun i => TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
      (sigma := ULift.{0} Bool) (ClosedPointAction.baseIso.hom ≫ h) ⟨i⟩
    let ψ : (T₂).X ⟶ (T).X :=
      (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
          (Finsupp.single (⟨true⟩ : ULift.{0} Bool) (1 : ℤ) +
            Finsupp.single (⟨false⟩ : ULift.{0} Bool) (-k)) ≫
        TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} (Fin 1))
          (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (⟨0⟩ : ULift.{0} (Fin 1))))).hom.hom
    -- the scalar restriction acts through the composed cocharacter
    have hscalar : (letI := Mod.scalarRestriction ψ Y.over; h • x) = (h ≫ ψ) • x := by
      change lift h x ≫ (ψ ▷ Y.over ≫ ModObj.smul (M := (T).X) (X := Y.over)) =
        lift (h ≫ ψ) x ≫ ModObj.smul (M := (T).X) (X := Y.over)
      rw [← Category.assoc, lift_whiskerRight]
    -- key: the point of `h ≫ ψ` is the fibre character evaluated at `c`
    have hpoint : TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (sigma := ULift.{0} (Fin 1)) (ClosedPointAction.baseIso.hom ≫ (h ≫ ψ)) ⟨0⟩ =
        seidelFibreCharacter k c := by
      let m : ULift.{0} Bool →₀ ℤ := Finsupp.single (⟨true⟩ : ULift.{0} Bool) (1 : ℤ) +
        Finsupp.single (⟨false⟩ : ULift.{0} Bool) (-k)
      let χ : Multiplicative (ULift.{0} (Fin 1) →₀ ℤ) →* Multiplicative ℤ :=
        AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (⟨0⟩ : ULift.{0} (Fin 1)))
      let p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℂ)) ⟶ (T₂).X :=
        ClosedPointAction.baseIso.hom ≫ h
      have hψ : ψ = (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m ≫
          TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} (Fin 1))
            χ).hom.hom := rfl
      have hcomp : ClosedPointAction.baseIso.hom ≫ (h ≫ ψ) =
          (p ≫ (TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m).hom.hom) ≫
            (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} (Fin 1))
              χ).hom.hom := by
        rw [hψ]; rfl
      rw [hcomp]
      rw [TauCeti.SplitTorus.schemePointsMulEquiv_cocharacterGroupSchemeMap]
      have hco : TauCeti.SplitTorus.cocharEquiv χ ⟨0⟩ = 1 := by
        have hχ : χ = (Finsupp.applyAddHom (⟨0⟩ : ULift.{0} (Fin 1))).toMultiplicative := rfl
        rw [hχ, TauCeti.SplitTorus.cocharEquiv_applyAddHom, Pi.single_eq_same]
      rw [hco, zpow_one]
      rw [TauCeti.SplitTorus.multiplicativeGroupSchemePointsMulEquiv_characterGroupSchemeMap]
      rw [show m = Finsupp.single (⟨true⟩ : ULift.{0} Bool) (1 : ℤ) +
            Finsupp.single (⟨false⟩ : ULift.{0} Bool) (-k) from rfl]
      rw [Finsupp.prod_add_index (by intro a _; exact zpow_zero _)
        (by intro a _ b1 b2; exact zpow_add _ b1 b2)]
      rw [Finsupp.prod_single_index (zpow_zero _), Finsupp.prod_single_index (zpow_zero _)]
      change (c true) ^ (1 : ℤ) * (c false) ^ (-k) = c true * c false ^ (-k)
      rw [zpow_one]
    rw [hscalar]
    change (seidelFibreCharacter k c) • x = (h ≫ ψ) • x
    have hg := action (h ≫ ψ) x
    rw [← hg, hpoint]
  have hex : ∀ x y : SeidelFibreCohomology k (ComplexPoint Y.over),
      ∃! p : MvPolynomial Bool ℂ, IsTorusGromovWittenValue Y 3 0 ![x, y, 1] p :=
    fun x y => torusGromovWitten_existsUnique Y hLoop 3 0 ![x, y, 1]
  have hadd : ∀ x x' y : SeidelFibreCohomology k (ComplexPoint Y.over),
      (hex (x + x') y).choose = (hex x y).choose + (hex x' y).choose := by
    intro x x' y
    have hq : IsTorusGromovWittenValue Y 3 0 ![(x + x'), y, 1]
        ((hex x y).choose + (hex x' y).choose) := by
      rw [isTorusGromovWittenValue_iff]
      intro a b
      letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over :=
        Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom Y.over
      letI := loopCocharacterAction a b (ComplexPoint Y.over)
      letI := loopCocharacterAction_continuousSMul a b (ComplexPoint Y.over)
      let f : Bool → Polynomial ℂ := fun i : Bool =>
        if i then Polynomial.C (a : ℂ) * Polynomial.X else Polynomial.C (b : ℂ) * Polynomial.X
      let v : Fin 3 → BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
        fun i => torusBorelOneParameterRestriction a b (ComplexPoint Y.over) (![x, y, 1] i)
      let w : Fin 3 → BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
        fun i => torusBorelOneParameterRestriction a b (ComplexPoint Y.over) (![x', y, 1] i)
      let u : Fin 3 → BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
        fun i => torusBorelOneParameterRestriction a b (ComplexPoint Y.over) (![(x + x'), y, 1] i)
      have hA : IsGeometricBorelDescendantValue Y 3 0 v (fun _ => 0)
          (MvPolynomial.aeval f (hex x y).choose) :=
        (isTorusGromovWittenValue_iff Y 3 0 ![x, y, 1] (hex x y).choose).mp
          (hex x y).choose_spec.1 a b
      have hB : IsGeometricBorelDescendantValue Y 3 0 w (fun _ => 0)
          (MvPolynomial.aeval f (hex x' y).choose) :=
        (isTorusGromovWittenValue_iff Y 3 0 ![x', y, 1] (hex x' y).choose).mp
          (hex x' y).choose_spec.1 a b
      have hw : ∀ j, j ≠ 0 → w j = v j := by
        intro j hj; fin_cases j <;> simp_all [v, w]
      have hu : Function.update v 0 (v 0 + w 0) = u := by
        funext i; fin_cases i <;> simp [v, w, u, map_add]
      rw [map_add]
      have hAdd := geometricBorelDescendantValue_add Y 3 0 v w (fun _ => 0) 0 _ _ hA hB hw
      rwa [hu] at hAdd
    exact ((hex (x + x') y).choose_spec.2 _ hq).symm
  have hsmul : ∀ (c : ℂ) (x y : SeidelFibreCohomology k (ComplexPoint Y.over)),
      (hex (c • x) y).choose = c • (hex x y).choose := by
    intro c x y
    have hq : IsTorusGromovWittenValue Y 3 0 ![(c • x), y, 1] (c • (hex x y).choose) := by
      rw [isTorusGromovWittenValue_iff]
      intro a b
      letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over :=
        Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom Y.over
      letI := loopCocharacterAction a b (ComplexPoint Y.over)
      letI := loopCocharacterAction_continuousSMul a b (ComplexPoint Y.over)
      let f : Bool → Polynomial ℂ := fun i : Bool =>
        if i then Polynomial.C (a : ℂ) * Polynomial.X else Polynomial.C (b : ℂ) * Polynomial.X
      let v : Fin 3 → BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
        fun i => torusBorelOneParameterRestriction a b (ComplexPoint Y.over) (![x, y, 1] i)
      let w : Fin 3 → BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
        fun i => torusBorelOneParameterRestriction a b (ComplexPoint Y.over) (![(c • x), y, 1] i)
      letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      have hA : IsGeometricBorelDescendantValue Y 3 0 v (fun _ => 0)
          (MvPolynomial.aeval f (hex x y).choose) :=
        (isTorusGromovWittenValue_iff Y 3 0 ![x, y, 1] (hex x y).choose).mp
          (hex x y).choose_spec.1 a b
      have hCc : (Polynomial.C c) • v 0 = c • v 0 := by
        change (Polynomial.aeval (borelLambda (ComplexPoint Y.over) ℂ)) (Polynomial.C c) • v 0 =
          c • v 0
        rw [Polynomial.aeval_C, smul_eq_mul, Algebra.smul_def]
      have hu : Function.update v 0 ((Polynomial.C c) • v 0) = w := by
        funext i; fin_cases i
        · change Function.update v 0 ((Polynomial.C c) • v 0) 0 = w 0
          rw [Function.update_self, hCc]
          simp [v, w, map_smul]
        · simp [v, w]
        · simp [v, w]
      have hsm := geometricBorelDescendantValue_smul Y 3 0 v (fun _ => 0) 0 (Polynomial.C c)
        (MvPolynomial.aeval f (hex x y).choose) hA
      rw [hu] at hsm
      have hmul : MvPolynomial.aeval f (c • (hex x y).choose) =
          Polynomial.C c * MvPolynomial.aeval f (hex x y).choose := by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
      rwa [hmul]
    exact ((hex (c • x) y).choose_spec.2 _ hq).symm
  have hadd' : ∀ x y y' : SeidelFibreCohomology k (ComplexPoint Y.over),
      (hex x (y + y')).choose = (hex x y).choose + (hex x y').choose := by
    intro x y y'
    have hq : IsTorusGromovWittenValue Y 3 0 ![x, (y + y'), 1]
        ((hex x y).choose + (hex x y').choose) := by
      rw [isTorusGromovWittenValue_iff]
      intro a b
      letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over :=
        Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom Y.over
      letI := loopCocharacterAction a b (ComplexPoint Y.over)
      letI := loopCocharacterAction_continuousSMul a b (ComplexPoint Y.over)
      let f : Bool → Polynomial ℂ := fun i : Bool =>
        if i then Polynomial.C (a : ℂ) * Polynomial.X else Polynomial.C (b : ℂ) * Polynomial.X
      let v : Fin 3 → BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
        fun i => torusBorelOneParameterRestriction a b (ComplexPoint Y.over) (![x, y, 1] i)
      let w : Fin 3 → BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
        fun i => torusBorelOneParameterRestriction a b (ComplexPoint Y.over) (![x, y', 1] i)
      let u : Fin 3 → BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
        fun i => torusBorelOneParameterRestriction a b (ComplexPoint Y.over) (![x, (y + y'), 1] i)
      have hA : IsGeometricBorelDescendantValue Y 3 0 v (fun _ => 0)
          (MvPolynomial.aeval f (hex x y).choose) :=
        (isTorusGromovWittenValue_iff Y 3 0 ![x, y, 1] (hex x y).choose).mp
          (hex x y).choose_spec.1 a b
      have hB : IsGeometricBorelDescendantValue Y 3 0 w (fun _ => 0)
          (MvPolynomial.aeval f (hex x y').choose) :=
        (isTorusGromovWittenValue_iff Y 3 0 ![x, y', 1] (hex x y').choose).mp
          (hex x y').choose_spec.1 a b
      have hw : ∀ j, j ≠ 1 → w j = v j := by
        intro j hj; fin_cases j <;> simp_all [v, w]
      have hu : Function.update v 1 (v 1 + w 1) = u := by
        funext i; fin_cases i <;> simp [v, w, u, map_add]
      rw [map_add]
      have hAdd := geometricBorelDescendantValue_add Y 3 0 v w (fun _ => 0) 1 _ _ hA hB hw
      rwa [hu] at hAdd
    exact ((hex x (y + y')).choose_spec.2 _ hq).symm
  have hsmul' : ∀ (c : ℂ) (x y : SeidelFibreCohomology k (ComplexPoint Y.over)),
      (hex x (c • y)).choose = c • (hex x y).choose := by
    intro c x y
    have hq : IsTorusGromovWittenValue Y 3 0 ![x, (c • y), 1] (c • (hex x y).choose) := by
      rw [isTorusGromovWittenValue_iff]
      intro a b
      letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over :=
        Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom Y.over
      letI := loopCocharacterAction a b (ComplexPoint Y.over)
      letI := loopCocharacterAction_continuousSMul a b (ComplexPoint Y.over)
      let f : Bool → Polynomial ℂ := fun i : Bool =>
        if i then Polynomial.C (a : ℂ) * Polynomial.X else Polynomial.C (b : ℂ) * Polynomial.X
      let v : Fin 3 → BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
        fun i => torusBorelOneParameterRestriction a b (ComplexPoint Y.over) (![x, y, 1] i)
      let w : Fin 3 → BorelCohomologyRing (ComplexPoint Y.over) ℂ :=
        fun i => torusBorelOneParameterRestriction a b (ComplexPoint Y.over) (![x, (c • y), 1] i)
      letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
        Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
      have hA : IsGeometricBorelDescendantValue Y 3 0 v (fun _ => 0)
          (MvPolynomial.aeval f (hex x y).choose) :=
        (isTorusGromovWittenValue_iff Y 3 0 ![x, y, 1] (hex x y).choose).mp
          (hex x y).choose_spec.1 a b
      have hCc : (Polynomial.C c) • v 1 = c • v 1 := by
        change (Polynomial.aeval (borelLambda (ComplexPoint Y.over) ℂ)) (Polynomial.C c) • v 1 =
          c • v 1
        rw [Polynomial.aeval_C, smul_eq_mul, Algebra.smul_def]
      have hu : Function.update v 1 ((Polynomial.C c) • v 1) = w := by
        funext i; fin_cases i
        · simp [v, w]
        · change Function.update v 1 ((Polynomial.C c) • v 1) 1 = w 1
          rw [Function.update_self, hCc]
          simp [v, w, map_smul]
        · simp [v, w]
      have hsm := geometricBorelDescendantValue_smul Y 3 0 v (fun _ => 0) 1 (Polynomial.C c)
        (MvPolynomial.aeval f (hex x y).choose) hA
      rw [hu] at hsm
      have hmul : MvPolynomial.aeval f (c • (hex x y).choose) =
          Polynomial.C c * MvPolynomial.aeval f (hex x y).choose := by
        rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
      rwa [hmul]
    exact ((hex x (c • y)).choose_spec.2 _ hq).symm
  let P0 : SeidelFibreCohomology k (ComplexPoint Y.over) →ₗ[ℂ]
      SeidelFibreCohomology k (ComplexPoint Y.over) →ₗ[ℂ] MvPolynomial Bool ℂ :=
    LinearMap.mk₂ ℂ (fun x y => (hex x y).choose)
      (fun x x' y => hadd x x' y) (fun c x y => hsmul c x y)
      (fun x y y' => hadd' x y y') (fun c x y => hsmul' c x y)
  refine ⟨P0, fun x y => (hex x y).choose_spec.1, ?_⟩
  intro P hP
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  exact (hex x y).choose_spec.2 (P x y) (hP x y)

end

section

variable (k : ℤ) (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- The `T × ℂˣ`-equivariant Poincaré pairing of a fibre of a Seidel fibration. -/
@[blueprint "seidel_fibre_pairing", no_expose]
def seidelFibrePairing (action : IsRankOneTorusAction Y) :
    SeidelFibreCohomology k (ComplexPoint Y.over) →ₗ[ℂ]
      SeidelFibreCohomology k (ComplexPoint Y.over) →ₗ[ℂ] MvPolynomial Bool ℂ :=
  (seidelFibrePairing_existsUnique k Y action).choose

end

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The Gysin image of a class of the fibre over `[1,0]` in the equivariant cohomology of the
Seidel space: the unique class whose restriction to that fibre is the product with the Euler class
`z` of the normal bundle, and which restricts to zero on the fibre over `[0,1]`. -/
@[blueprint "seidel_gysin_zero_exists_unique"]
theorem seidelGysinZero_existsUnique :
    ∃! i : SeidelFibreCohomology 0 Y →ₗ[ℂ] torusBorelCohomology Bool (SeidelSpace k Y),
      ∀ a, seidelRestrictZero k Y (i a) = seidelFibreLoopParameter 0 Y * a ∧
        seidelRestrictInfinity k Y (i a) = 0 := by
  let i : SeidelFibreCohomology 0 Y → torusBorelCohomology Bool (SeidelSpace k Y) :=
    fun a => (seidelRestrictionPair_existsUnique k Y (seidelFibreLoopParameter 0 Y * a)
      (-a)).choose
  have hi : ∀ a, seidelRestrictZero k Y (i a) = seidelFibreLoopParameter 0 Y * a ∧
      seidelRestrictInfinity k Y (i a) = 0 := by
    intro a
    have h := (seidelRestrictionPair_existsUnique k Y (seidelFibreLoopParameter 0 Y * a)
      (-a)).choose_spec.1
    refine ⟨h.1, ?_⟩
    rw [h.2]
    simp [← mul_add]
  have harg : ∀ a : SeidelFibreCohomology 0 Y,
      seidelFibreLoopParameter 0 Y * a + seidelFibreLoopParameter 0 Y * (-a) = 0 := by
    intro a
    simp [← mul_add]
  have hargs : ∀ (c : ℂ) (a : SeidelFibreCohomology 0 Y),
      seidelFibreLoopParameter 0 Y * (c • a) +
        seidelFibreLoopParameter 0 Y * (-(c • a)) = 0 := by
    intro c a
    have h1 : seidelFibreLoopParameter 0 Y * (c • a) =
        c • (seidelFibreLoopParameter 0 Y * a) := mul_smul_comm _ _ _
    have h2 : seidelFibreLoopParameter 0 Y * (-(c • a)) =
        -(seidelFibreLoopParameter 0 Y * (c • a)) := by
      show seidelFibreLoopParameter 0 Y * (-(c • a)) = _
      exact mul_neg (seidelFibreLoopParameter 0 Y) (c • a)
    rw [h1, h2, h1, add_neg_cancel]
  have h0add : ∀ x y : torusBorelCohomology Bool (SeidelSpace k Y),
      seidelRestrictZero k Y (x + y) = seidelRestrictZero k Y x + seidelRestrictZero k Y y :=
    fun x y => (seidelRestrictZero k Y).toLinearMap.map_add x y
  have hIadd : ∀ x y : torusBorelCohomology Bool (SeidelSpace k Y),
      seidelRestrictInfinity k Y (x + y) =
        seidelRestrictInfinity k Y x + seidelRestrictInfinity k Y y :=
    fun x y => (seidelRestrictInfinity k Y).toLinearMap.map_add x y
  have h0smul : ∀ (c : ℂ) (x : torusBorelCohomology Bool (SeidelSpace k Y)),
      seidelRestrictZero k Y (c • x) = c • seidelRestrictZero k Y x :=
    fun c x => (seidelRestrictZero k Y).toLinearMap.map_smul c x
  have hIsmul : ∀ (c : ℂ) (x : torusBorelCohomology Bool (SeidelSpace k Y)),
      seidelRestrictInfinity k Y (c • x) = c • seidelRestrictInfinity k Y x :=
    fun c x => (seidelRestrictInfinity k Y).toLinearMap.map_smul c x
  have hΦ0 : seidelTransport k Y (0 : SeidelFibreCohomology 0 Y) = 0 := map_zero _
  have key2 : ∀ a b : SeidelFibreCohomology 0 Y, (0 : SeidelFibreCohomology k Y) =
      seidelTransport k Y (seidelFibreLoopParameter 0 Y * (a + b) +
        seidelFibreLoopParameter 0 Y * (-(a + b))) := by
    intro a b
    rw [← hΦ0, ← harg (a + b)]
  have key2s : ∀ (c : ℂ) (a : SeidelFibreCohomology 0 Y), (0 : SeidelFibreCohomology k Y) =
      seidelTransport k Y (seidelFibreLoopParameter 0 Y * (c • a) +
        seidelFibreLoopParameter 0 Y * (-(c • a))) := by
    intro c a
    rw [← hΦ0, ← hargs c a]
  let I : SeidelFibreCohomology 0 Y →ₗ[ℂ] torusBorelCohomology Bool (SeidelSpace k Y) :=
    { toFun := i
      map_add' := fun a b => ((seidelRestrictionPair_existsUnique k Y
          (seidelFibreLoopParameter 0 Y * (a + b)) (-(a + b))).choose_spec.2 _
        ⟨by simp only [h0add, (hi a).1, (hi b).1, ← mul_add],
         by rw [hIadd, (hi a).2, (hi b).2, add_zero]; exact key2 a b⟩).symm
      map_smul' := fun c a => ((seidelRestrictionPair_existsUnique k Y
          (seidelFibreLoopParameter 0 Y * (c • a)) (-(c • a))).choose_spec.2 _
        ⟨by simp [h0smul, (hi a).1, mul_smul_comm],
         by rw [hIsmul, (hi a).2, smul_zero]; exact key2s c a⟩).symm }
  refine ⟨I, hi, fun j hj => LinearMap.ext fun a =>
      (seidelRestrictionPair_existsUnique k Y (seidelFibreLoopParameter 0 Y * a)
        (-a)).choose_spec.2 _ ⟨(hj a).1, by rw [(hj a).2]; simp [← mul_add]⟩⟩

/-- The equivariant Gysin pushforward along the inclusion of the fibre over `[1,0]`. -/
@[blueprint "seidel_gysin_zero", no_expose]
def seidelGysinZero :
    SeidelFibreCohomology 0 Y →ₗ[ℂ] torusBorelCohomology Bool (SeidelSpace k Y) :=
  (seidelGysinZero_existsUnique k Y).choose

/-- The Gysin image of a class of the fibre over `[0,1]` in the equivariant cohomology of the
Seidel space: the unique class which restricts to zero on the fibre over `[1,0]`, and whose
restriction to its fibre is the product with the Euler class `-z` of the normal bundle. -/
@[blueprint "seidel_gysin_infinity_exists_unique"]
theorem seidelGysinInfinity_existsUnique :
    ∃! i : SeidelFibreCohomology k Y →ₗ[ℂ] torusBorelCohomology Bool (SeidelSpace k Y),
      ∀ a, seidelRestrictZero k Y (i a) = 0 ∧
        seidelRestrictInfinity k Y (i a) = -(seidelFibreLoopParameter k Y * a) := by
  have hloop : ∀ x : SeidelFibreCohomology 0 Y,
      seidelTransport k Y (seidelFibreLoopParameter 0 Y * x) =
        seidelFibreLoopParameter k Y * seidelTransport k Y x :=
    seidelTransport_loopParameter_mul k Y
  let e : SeidelFibreCohomology k Y → SeidelFibreCohomology 0 Y :=
    fun b => -((seidelTransport k Y).symm b)
  have htransport : ∀ b, seidelTransport k Y (seidelFibreLoopParameter 0 Y * e b) =
      -(seidelFibreLoopParameter k Y * b) := by
    intro b
    have hz : seidelFibreLoopParameter 0 Y * e b =
        -(seidelFibreLoopParameter 0 Y * (seidelTransport k Y).symm b) := by
      show seidelFibreLoopParameter 0 Y * (-((seidelTransport k Y).symm b)) = _
      exact mul_neg (seidelFibreLoopParameter 0 Y) ((seidelTransport k Y).symm b)
    calc seidelTransport k Y (seidelFibreLoopParameter 0 Y * e b)
        = seidelTransport k Y
            (-(seidelFibreLoopParameter 0 Y * (seidelTransport k Y).symm b)) :=
          congrArg _ hz
      _ = -(seidelTransport k Y
            (seidelFibreLoopParameter 0 Y * (seidelTransport k Y).symm b)) := by
          simp
      _ = -(seidelFibreLoopParameter k Y * b) := by
          rw [hloop]
          congr 1
          congr 1
          exact (seidelTransport k Y).apply_symm_apply b
  let i : SeidelFibreCohomology k Y → torusBorelCohomology Bool (SeidelSpace k Y) :=
    fun b => (seidelRestrictionPair_existsUnique k Y 0 (e b)).choose
  have hi : ∀ b, seidelRestrictZero k Y (i b) = 0 ∧
      seidelRestrictInfinity k Y (i b) = -(seidelFibreLoopParameter k Y * b) := by
    intro b
    have h := (seidelRestrictionPair_existsUnique k Y 0 (e b)).choose_spec.1
    refine ⟨h.1, h.2.trans ?_⟩
    rw [zero_add]
    exact htransport b
  have h0add : ∀ x y : torusBorelCohomology Bool (SeidelSpace k Y),
      seidelRestrictZero k Y (x + y) = seidelRestrictZero k Y x + seidelRestrictZero k Y y :=
    fun x y => (seidelRestrictZero k Y).toLinearMap.map_add x y
  have hIadd : ∀ x y : torusBorelCohomology Bool (SeidelSpace k Y),
      seidelRestrictInfinity k Y (x + y) =
        seidelRestrictInfinity k Y x + seidelRestrictInfinity k Y y :=
    fun x y => (seidelRestrictInfinity k Y).toLinearMap.map_add x y
  have h0smul : ∀ (c : ℂ) (x : torusBorelCohomology Bool (SeidelSpace k Y)),
      seidelRestrictZero k Y (c • x) = c • seidelRestrictZero k Y x :=
    fun c x => (seidelRestrictZero k Y).toLinearMap.map_smul c x
  have hIsmul : ∀ (c : ℂ) (x : torusBorelCohomology Bool (SeidelSpace k Y)),
      seidelRestrictInfinity k Y (c • x) = c • seidelRestrictInfinity k Y x :=
    fun c x => (seidelRestrictInfinity k Y).toLinearMap.map_smul c x
  let I : SeidelFibreCohomology k Y →ₗ[ℂ] torusBorelCohomology Bool (SeidelSpace k Y) :=
    { toFun := i
      map_add' := fun a b => ((seidelRestrictionPair_existsUnique k Y 0
          (e (a + b))).choose_spec.2 _
        ⟨by simp only [h0add, (hi a).1, (hi b).1, add_zero],
         by simp only [hIadd, (hi a).2, (hi b).2, ← neg_add, ← mul_add,
           ← htransport (a + b), zero_add]⟩).symm
      map_smul' := fun c a => ((seidelRestrictionPair_existsUnique k Y 0
          (e (c • a))).choose_spec.2 _
        ⟨by simp only [h0smul, (hi a).1, smul_zero],
         by simp only [hIsmul, (hi a).2, smul_neg, ← mul_smul_comm,
           ← htransport (c • a), zero_add, RingHom.id_apply]⟩).symm }
  refine ⟨I, hi, fun j hj => LinearMap.ext fun a =>
      (seidelRestrictionPair_existsUnique k Y 0 (e a)).choose_spec.2 _
        ⟨(hj a).1, (hj a).2.trans ((htransport a).symm.trans
          (congrArg (seidelTransport k Y) (zero_add _).symm))⟩⟩

/-- The equivariant Gysin pushforward along the inclusion of the fibre over `[0,1]`. -/
@[blueprint "seidel_gysin_infinity", no_expose]
def seidelGysinInfinity :
    SeidelFibreCohomology k Y →ₗ[ℂ] torusBorelCohomology Bool (SeidelSpace k Y) :=
  (seidelGysinInfinity_existsUnique k Y).choose

end

end HodgeAtoms
