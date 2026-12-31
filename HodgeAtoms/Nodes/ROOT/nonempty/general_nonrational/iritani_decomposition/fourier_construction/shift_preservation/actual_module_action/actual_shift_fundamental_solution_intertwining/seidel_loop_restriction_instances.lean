module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfect
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.parameter_shift_aeval.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTorusShear.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelFibreCharacter_zero_shear
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "T2" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} Bool)

/-- Precomposing the `k`-th Seidel fibre character with the one-parameter subgroup
`(s^a, s^b)` equals precomposing the `0`-th fibre character with the shifted subgroup
`(s^(a - k b), s^b)`. -/
lemma seidelFibreCharacter_loopShear_comp (k a b : ℤ) :
    (seidelFibreCharacter k).comp (loopCocharacter a b) =
      (seidelFibreCharacter 0).comp (loopCocharacter (a - k * b) b) := by
  apply MonoidHom.ext
  intro t
  simp only [MonoidHom.comp_apply, seidelFibreCharacter_apply, loopCocharacter,
    MonoidHom.pi_apply, Bool.false_eq_true, ite_true, ite_false]
  simp only [zpowGroupHom_apply, neg_zero, zpow_zero, mul_one]
  rw [show (t ^ b) ^ (-k) = t ^ (b * (-k)) from (zpow_mul t b (-k)).symm,
    ← zpow_add]
  congr 1
  ring

/-- The `ℂˣ`-action induced by the one-parameter subgroup `(s^a, s^b)` on the `k`-th Seidel
fibre agrees with that on the `0`-th fibre for the shifted subgroup
`(s^(a - k b), s^b)`. -/
lemma seidelFibre_loopAction_eq (k a b : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] :
    (letI := seidelFibreAction k Y
     loopCocharacterAction a b Y) =
    (letI := seidelFibreAction 0 Y
     loopCocharacterAction (a - k * b) b Y) := by
  apply MulAction.ext
  funext t x
  change (seidelFibreCharacter k (loopCocharacter a b t)) • x =
    (seidelFibreCharacter 0 (loopCocharacter (a - k * b) b t)) • x
  rw [show (seidelFibreCharacter k) (loopCocharacter a b t) =
      (seidelFibreCharacter 0) (loopCocharacter (a - k * b) b t) from
    DFunLike.congr_fun (seidelFibreCharacter_loopShear_comp k a b) t]

/-- The character associated to a lattice element of the rank-one split torus. -/
noncomputable def seidelLoopChar1 (m : ULift.{0} (Fin 1) →₀ ℤ) :
    T1 ⟶ TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ :=
  TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m

/-- The cocharacter associated to a cocharacter of the rank-one split torus. -/
noncomputable def seidelLoopCo1 (ψ : Multiplicative (ULift.{0} (Fin 1) →₀ ℤ) →* Multiplicative ℤ) :
    TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ ⟶ T1 :=
  TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} (Fin 1)) ψ

/-- The character associated to a lattice element of the rank-two split torus. -/
noncomputable def seidelLoopCharB (m : ULift.{0} Bool →₀ ℤ) :
    T2 ⟶ TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ :=
  TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) m

/-- The cocharacter associated to a cocharacter of the rank-two split torus. -/
noncomputable def seidelLoopCoB (ψ : Multiplicative (ULift.{0} Bool →₀ ℤ) →* Multiplicative ℤ) :
    TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ ⟶ T2 :=
  TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := ULift.{0} Bool) ψ

/-- The scalar restriction morphism defining the `k`-th Seidel fibre action. -/
noncomputable def seidelFibrePsiGrp (k : ℤ) : T2 ⟶ T1 :=
  seidelLoopCharB (Finsupp.single (⟨true⟩ : ULift.{0} Bool) (1 : ℤ) +
        Finsupp.single (⟨false⟩ : ULift.{0} Bool) (-k)) ≫
    seidelLoopCo1 (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (⟨0⟩ : ULift.{0} (Fin 1))))

/-- The cocharacter `(eval true)^c (eval false)^d` has coordinate function
`true ↦ c`, `false ↦ d`. -/
lemma cocharEquiv_bool (c d : ℤ) :
    TauCeti.SplitTorus.cocharEquiv
      (AddMonoidHom.toMultiplicative
        (c • (Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) : (ULift.{0} Bool →₀ ℤ) →+ ℤ) +
         d • (Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool) : (ULift.{0} Bool →₀ ℤ) →+ ℤ))) =
      fun i : ULift.{0} Bool => if i.down then c else d := by
  ext i
  rcases i with ⟨b⟩
  cases b <;> simp [TauCeti.SplitTorus.cocharEquiv_apply, Finsupp.applyAddHom_apply]

/-- The lattice pairing of `m` with a linear combination of the two coordinate cocharacters
is the corresponding linear combination of the two coordinates of `m`. -/
lemma latticePairing_bool (m : ULift.{0} Bool →₀ ℤ) (c d : ℤ) :
    TauCeti.SplitTorus.latticePairing m
      (Additive.ofMul (AddMonoidHom.toMultiplicative
        (c • (Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) : (ULift.{0} Bool →₀ ℤ) →+ ℤ) +
         d • (Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool) : (ULift.{0} Bool →₀ ℤ) →+ ℤ)))) =
      m ⟨true⟩ * c + m ⟨false⟩ * d := by
  rw [TauCeti.SplitTorus.latticePairing_ofMul, TauCeti.SplitTorus.pairing_eq_dotPairing,
    cocharEquiv_bool, TauCeti.SplitTorus.dotPairing_apply]
  rw [Finsupp.sum_fintype _ _ (by simp)]
  rw [Fintype.sum_equiv Equiv.ulift
    (fun x : ULift.{0} Bool => m x * (if x.down = true then c else d))
    (fun b : Bool => m ⟨b⟩ * (if b = true then c else d))
    (by intro x; cases x with | up b => cases b <;> rfl)]
  rw [Fintype.sum_bool]
  simp

/-- The loop restriction of the Seidel fibre scalar-restriction morphism at `k` equals the
loop restriction at `0` with shifted parameters `(a - k b, b)`. -/
lemma psiGrp_loop_eq (k a b : ℤ) :
    loopTorusCocharacter a b ≫ seidelFibrePsiGrp k =
      loopTorusCocharacter (a - k * b) b ≫ seidelFibrePsiGrp 0 := by
  unfold seidelFibrePsiGrp seidelLoopCharB seidelLoopCo1
  rw [loopTorusCocharacter_eq, loopTorusCocharacter_eq]
  change (seidelLoopChar1 (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)) ≫
      seidelLoopCoB (AddMonoidHom.toMultiplicative
        (a • (Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) : (ULift.{0} Bool →₀ ℤ) →+ ℤ) +
         b • (Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool) : (ULift.{0} Bool →₀ ℤ) →+ ℤ)))) ≫
      (seidelLoopCharB (Finsupp.single (⟨true⟩ : ULift.{0} Bool) (1 : ℤ) +
            Finsupp.single (⟨false⟩ : ULift.{0} Bool) (-k)) ≫
        seidelLoopCo1 (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (⟨0⟩ : ULift.{0} (Fin 1))))) =
    (seidelLoopChar1 (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ)) ≫
      seidelLoopCoB (AddMonoidHom.toMultiplicative
        ((a - k * b) • (Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) : (ULift.{0} Bool →₀ ℤ) →+ ℤ) +
         b • (Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool) : (ULift.{0} Bool →₀ ℤ) →+ ℤ)))) ≫
      (seidelLoopCharB (Finsupp.single (⟨true⟩ : ULift.{0} Bool) (1 : ℤ) +
            Finsupp.single (⟨false⟩ : ULift.{0} Bool) (-(0 : ℤ))) ≫
        seidelLoopCo1 (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (⟨0⟩ : ULift.{0} (Fin 1)))))
  let χ : ℤ → ℤ → Multiplicative (ULift.{0} Bool →₀ ℤ) →* Multiplicative ℤ :=
    fun c d => AddMonoidHom.toMultiplicative
      (c • (Finsupp.applyAddHom (⟨true⟩ : ULift.{0} Bool) : (ULift.{0} Bool →₀ ℤ) →+ ℤ) +
       d • (Finsupp.applyAddHom (⟨false⟩ : ULift.{0} Bool) : (ULift.{0} Bool →₀ ℤ) →+ ℤ))
  let ch1 : T1 ⟶ TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ :=
    seidelLoopChar1 (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
  let co0 : TauCeti.DiagonalizableGroup.multiplicativeGroupScheme ℂ ⟶ T1 :=
    seidelLoopCo1 (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom (⟨0⟩ : ULift.{0} (Fin 1))))
  let mk : ULift.{0} Bool →₀ ℤ := Finsupp.single (⟨true⟩ : ULift.{0} Bool) (1 : ℤ) +
    Finsupp.single (⟨false⟩ : ULift.{0} Bool) (-k)
  let m0 : ULift.{0} Bool →₀ ℤ := Finsupp.single (⟨true⟩ : ULift.{0} Bool) (1 : ℤ) +
    Finsupp.single (⟨false⟩ : ULift.{0} Bool) (-(0 : ℤ))
  have hmid : ∀ (m : ULift.{0} Bool →₀ ℤ) (c d : ℤ),
      seidelLoopCoB (χ c d) ≫ seidelLoopCharB m =
        TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := ℂ)
          (TauCeti.SplitTorus.latticePairing m (Additive.ofMul (χ c d))) :=
    fun m c d =>
      TauCeti.SplitTorus.cocharacterGroupSchemeMap_comp_characterGroupSchemeMap
        (R := ℂ) (sigma := ULift.{0} Bool) m (χ c d)
  have h1 : TauCeti.SplitTorus.latticePairing mk (Additive.ofMul (χ a b)) = a - k * b := by
    rw [latticePairing_bool]
    simp [mk]
    ring
  have h2 : TauCeti.SplitTorus.latticePairing m0
      (Additive.ofMul (χ (a - k * b) b)) = a - k * b := by
    rw [latticePairing_bool]
    simp [m0]
  have hL : (ch1 ≫ seidelLoopCoB (χ a b)) ≫ (seidelLoopCharB mk ≫ co0) =
      ch1 ≫ (TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := ℂ) (a - k * b) ≫ co0) := by
    calc
      (ch1 ≫ seidelLoopCoB (χ a b)) ≫ (seidelLoopCharB mk ≫ co0)
          = ch1 ≫ (seidelLoopCoB (χ a b) ≫ (seidelLoopCharB mk ≫ co0)) := Category.assoc _ _ _
      _ = ch1 ≫ ((seidelLoopCoB (χ a b) ≫ seidelLoopCharB mk) ≫ co0) := by
            rw [Category.assoc]
      _ = ch1 ≫ (TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := ℂ) (a - k * b) ≫ co0) := by
            rw [show seidelLoopCoB (χ a b) ≫ seidelLoopCharB mk =
              TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := ℂ)
                (TauCeti.SplitTorus.latticePairing mk (Additive.ofMul (χ a b))) from hmid mk a b,
              h1]
  have hR : (ch1 ≫ seidelLoopCoB (χ (a - k * b) b)) ≫ (seidelLoopCharB m0 ≫ co0) =
      ch1 ≫ (TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := ℂ) (a - k * b) ≫ co0) := by
    calc
      (ch1 ≫ seidelLoopCoB (χ (a - k * b) b)) ≫ (seidelLoopCharB m0 ≫ co0)
          = ch1 ≫ (seidelLoopCoB (χ (a - k * b) b) ≫ (seidelLoopCharB m0 ≫ co0)) := Category.assoc _ _ _
      _ = ch1 ≫ ((seidelLoopCoB (χ (a - k * b) b) ≫ seidelLoopCharB m0) ≫ co0) := by
            rw [Category.assoc]
      _ = ch1 ≫ (TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := ℂ) (a - k * b) ≫ co0) := by
            rw [show seidelLoopCoB (χ (a - k * b) b) ≫ seidelLoopCharB m0 =
              TauCeti.DiagonalizableGroup.powEndGroupSchemeMap (R := ℂ)
                (TauCeti.SplitTorus.latticePairing m0 (Additive.ofMul (χ (a - k * b) b))) from
                hmid m0 (a - k * b) b,
              h2]
  exact hL.trans hR.symm

/-- Two module-object structures on the same object with the same action morphism are equal. -/
lemma modObj_ext' {C : Type*} [Category C] [MonoidalCategory C]
    {D : Type*} [Category D] [MonoidalLeftAction C D]
    {A : C} [MonObj A] {M : D} (x y : ModObj A M) (h : x.smul = y.smul) : x = y := by
  cases x
  cases y
  congr

/-- Restricting scalars twice along `f` and `g` equals restricting along the composite
`f ≫ g`. -/
lemma mod_scalarRestriction_comp
    {C : Type*} [Category C] [MonoidalCategory C] [MonoidalLeftAction C C]
    {A B E : C} [MonObj A] [MonObj B] [MonObj E]
    (f : A ⟶ B) [IsMonHom f] (g : B ⟶ E) [IsMonHom g]
    (M : C) [ModObj E M] :
    (letI := Mod.scalarRestriction g M
     Mod.scalarRestriction f M) =
    Mod.scalarRestriction (f ≫ g) M := by
  let i1 : ModObj B M := Mod.scalarRestriction g M
  let i2 : ModObj A M := Mod.scalarRestriction f M
  let i3 : ModObj A M := Mod.scalarRestriction (f ≫ g) M
  change i2 = i3
  apply modObj_ext'
  simp only [i2, i3, Mod.scalarRestriction_smul]
  simp [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]

/-- Under the loop restriction to `(s^a, s^b)`, the `k`-th Seidel fibre module-object
structure on the master target agrees with the `0`-th structure at shifted parameters
`(s^(a - k b), s^b)`. -/
lemma seidelModObj_loopRestriction_eq (k a b : ℤ) (Y : SmoothProjectiveComplexVariety)
    [ModObj (T1).X Y.over] :
    (letI := seidelFibreModObj k Y;
     Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom Y.over) =
    (letI := seidelFibreModObj 0 Y;
     Mod.scalarRestriction (loopTorusCocharacter (a - k * b) b).hom.hom Y.over) := by
  change (letI := Mod.scalarRestriction (seidelFibrePsiGrp k).hom.hom Y.over;
      Mod.scalarRestriction (loopTorusCocharacter a b).hom.hom Y.over) =
    (letI := Mod.scalarRestriction (seidelFibrePsiGrp 0).hom.hom Y.over;
      Mod.scalarRestriction (loopTorusCocharacter (a - k * b) b).hom.hom Y.over)
  rw [mod_scalarRestriction_comp, mod_scalarRestriction_comp]
  change Mod.scalarRestriction (loopTorusCocharacter a b ≫ seidelFibrePsiGrp k).hom.hom Y.over =
    Mod.scalarRestriction (loopTorusCocharacter (a - k * b) b ≫ seidelFibrePsiGrp 0).hom.hom Y.over
  rw [psiGrp_loop_eq k a b]

/-- Transport a Borel cohomology class along an equality of `ℂˣ`-actions. -/
noncomputable def castBorel {Y : Type} [TopologicalSpace Y]
    {A B : MulAction ℂˣ Y} (h : A = B)
    (cA : @ContinuousSMul ℂˣ Y A.toSMul _ _) (cB : @ContinuousSMul ℂˣ Y B.toSMul _ _)
    (x : @BorelCohomologyRing Y _ A cA ℂ _) :
    @BorelCohomologyRing Y _ B cB ℂ _ := by
  subst h
  exact x

/-- Transport along the identity equality of `ℂˣ`-actions is the identity. -/
lemma castBorel_refl {Y : Type} [TopologicalSpace Y]
    {A : MulAction ℂˣ Y}
    (cA : @ContinuousSMul ℂˣ Y A.toSMul _ _)
    (x : @BorelCohomologyRing Y _ A cA ℂ _) :
    castBorel rfl cA cA x = x := by
  rfl

/-- Transport of the unit of the Borel cohomology ring along an equality of actions is the
unit. -/
lemma castBorel_one {Y : Type} [TopologicalSpace Y]
    {A B : MulAction ℂˣ Y} (h : A = B)
    (cA : @ContinuousSMul ℂˣ Y A.toSMul _ _) (cB : @ContinuousSMul ℂˣ Y B.toSMul _ _) :
    castBorel h cA cB (1 : @BorelCohomologyRing Y _ A cA ℂ _) =
      (1 : @BorelCohomologyRing Y _ B cB ℂ _) := by
  cases h
  exact castBorel_refl cA (1 : @BorelCohomologyRing Y _ A cA ℂ _)

/-- Transport a torus-Borel cohomology class along an equality of actions. -/
noncomputable def castTorusBorel {κ Y : Type} [TopologicalSpace Y]
    {A B : MulAction (κ → ℂˣ) Y} (h : A = B)
    (x : ↥(@torusBorelCohomology κ Y _ A)) :
    ↥(@torusBorelCohomology κ Y _ B) := by
  subst h
  exact x

/-- Transport along the identity equality of torus actions is the identity. -/
lemma castTorusBorel_refl {κ Y : Type} [TopologicalSpace Y]
    {A : MulAction (κ → ℂˣ) Y}
    (x : ↥(@torusBorelCohomology κ Y _ A)) :
    castTorusBorel rfl x = x := by
  rfl

end HodgeAtoms
