module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.overlap_maps
import HodgeAtoms.Nodes.«def».iritani.seidel_space.overlap
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.chart_cohomology
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.overlap
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_overlap
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_surj
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTorusShear
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.low_degree_sphere
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom
import TauCeti.AlgebraicTopology.Cohomology.Point

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

/-- The stage-`n` one-coordinate Borel model of `ℂˣ` is homeomorphic to `𝔼[n]`. -/
@[blueprint "seidel_units_stage_homeomorph"]
noncomputable def seidelUnitsStageHomeomorph (n : ℕ) :
    ↥(@torusBorelApproximation Unit ℂˣ _ (unitTorusAction ℂˣ) n) ≃ₜ 𝔼[n] where
  toFun := letI := unitTorusAction ℂˣ; Quotient.lift
    (fun p : TorusVectors Unit n × ℂˣ => p.2⁻¹ • p.1 ())
    (by
      rintro ⟨v, c⟩ ⟨v', c'⟩ ⟨s, hs⟩
      obtain rfl : s • v' = v := congrArg Prod.fst hs
      obtain rfl : s • c' = c := congrArg Prod.snd hs
      show ((s () * c')⁻¹) • (s () • v' ()) = c'⁻¹ • v' ()
      rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one])
  invFun w := letI := unitTorusAction ℂˣ;
    TauCeti.BalancedProduct.mk (Unit → ℂˣ) (fun _ => w) 1
  left_inv p := by
    letI := unitTorusAction ℂˣ
    induction p using TauCeti.BalancedProduct.ind with
    | h v c =>
      change TauCeti.BalancedProduct.mk (Unit → ℂˣ) (fun _ => c⁻¹ • v ()) 1 =
        TauCeti.BalancedProduct.mk (Unit → ℂˣ) v c
      apply TauCeti.BalancedProduct.mk_eq_mk_iff.mpr
      refine ⟨fun _ : Unit => c⁻¹, ?_, ?_⟩
      · funext i
        cases i
        rfl
      · show c⁻¹ * c = 1
        exact inv_mul_cancel c
  right_inv w := by
    show (1 : ℂˣ)⁻¹ • w = w
    simp
  continuous_toFun :=
    Continuous.quotient_lift
      ((nonZeroSubMul_continuous_smul n).comp
        (Continuous.prodMk (continuous_inv.comp continuous_snd)
          ((continuous_apply ()).comp continuous_fst))) _
  continuous_invFun :=
    continuous_quotient_mk'.comp
      ((continuous_pi fun _ => continuous_id).prodMk continuous_const)

/-- Singular cohomology of `𝔼[n]` in degree two vanishes for `1 ≤ n`. -/
@[blueprint "punctured_space_singular_cohomology_two_eq_zero"]
theorem puncturedSpace_singularCohomology_two_eq_zero (n : ℕ) (hn : 1 ≤ n) :
    ∀ x : ↥((TopCat.of 𝔼[n]).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2),
      x = 0 := by
  have hconn : (ContinuousMap.const 𝔼[n] PUnit.unit).IsNConnected (2 * n + 1) := by
    refine ⟨fun b => ⟨⟨Pi.single 0 1, fun h => by simpa using congrFun h 0⟩, Joined.refl _⟩,
      fun k hk x => ?_, fun k _hk x => ?_⟩
    · intro α β _
      haveI := puncturedSpace_subsingleton_pi n k hk x
      exact Subsingleton.elim α β
    · intro β
      exact ⟨⟦GenLoop.const⟧, Subsingleton.elim _ _⟩
  have hSiso : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (ContinuousMap.const 𝔼[n] PUnit.unit)) 2) :=
    hconn.isIso_singularCohomologyMap ℂ ℂ (ModuleCat.of ℂ ℂ) (m := 2) (by omega)
  have hinj : Function.Injective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (ContinuousMap.const 𝔼[n] PUnit.unit)) 2).hom := by
    haveI := hSiso
    exact (ModuleCat.mono_iff_injective _).1 inferInstance
  have hpoint : ∀ y : ↥((TopCat.of PUnit).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2), y = 0 := by
    intro y
    have h := TauCeti.isZero_singularCohomology_point (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (TopCat.of PUnit) (n := 2) (by norm_num)
    have hid : (𝟙 (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
        (TopCat.of PUnit) 2)) = 0 :=
      (CategoryTheory.Limits.IsZero.iff_id_eq_zero _).1 h
    have hy := ConcreteCategory.congr_hom hid y
    simpa using hy
  intro x
  haveI := hSiso
  have hy : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (ContinuousMap.const 𝔼[n] PUnit.unit)) 2).hom
      ((inv (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (ContinuousMap.const 𝔼[n] PUnit.unit)) 2)).hom x) = x := by
    simpa using ConcreteCategory.congr_hom (IsIso.hom_inv_id _) x
  exact hy.symm.trans (by simp only [hpoint, map_zero])

/-- The one-coordinate character class of `ℂˣ` acting on itself by multiplication vanishes. -/
@[blueprint "seidel_units_character_class_eq_zero"]
theorem seidelUnitsCharacterClass_eq_zero :
    letI := unitTorusAction ℂˣ
    letI : ContinuousSMul (Unit → ℂˣ) ℂˣ :=
      ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
    torusBorelCharacterClass Unit ℂˣ (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
      (continuous_apply ()) = 0 := by
  letI := unitTorusAction ℂˣ
  letI : ContinuousSMul (Unit → ℂˣ) ℂˣ :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  set χ := torusBorelCharacterClass Unit ℂˣ (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
    (continuous_apply ()) with hχdef
  have hdeg : χ ∈ torusBorelDegree Unit ℂˣ 2 :=
    torusBorelCharacterClass_mem_degree Unit ℂˣ _ _
  have h2 : ∀ n : ℕ, 1 ≤ n -> (χ.val n) 2 = 0 := by
    intro n hn
    have hzero : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom ⟨⇑(seidelUnitsStageHomeomorph n).symm,
          (seidelUnitsStageHomeomorph n).continuous_invFun⟩) 2).hom ((χ.val n) 2) = 0 :=
      puncturedSpace_singularCohomology_two_eq_zero n hn _
    calc (χ.val n) 2 = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom ⟨⇑(seidelUnitsStageHomeomorph n),
            (seidelUnitsStageHomeomorph n).continuous_toFun⟩) 2).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom ⟨⇑(seidelUnitsStageHomeomorph n).symm,
              (seidelUnitsStageHomeomorph n).continuous_invFun⟩) 2).hom ((χ.val n) 2)) :=
        (singularCohomologyMap_homeomorph_symm_apply (seidelUnitsStageHomeomorph n) 2 _).symm
      _ = 0 := by rw [hzero, map_zero]
  apply Subtype.ext
  funext m
  ext d
  change (χ.val m) d = 0
  by_cases hd2 : d = 2
  · subst hd2
    cases m with
    | zero =>
      have hcompat := congrArg (fun z => z 2)
        (torusBorelCohomology_pullback_inclusion χ (show 0 ≤ 1 by omega))
      rw [Stack.ordinaryCohomologyPullback_apply, h2 1 le_rfl, map_zero] at hcompat
      exact hcompat.symm
    | succ m' => exact h2 (m' + 1) (by omega)
  · exact (torusBorelDegree_mem_iff Unit ℂˣ).mp hdeg m d (by exact_mod_cast hd2)

section

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

attribute [local instance] seidelFibreActionZero seidelFibreActionZero_continuousSMul

/-- The second-coordinate character class on `Y × ℂˣ` vanishes. -/
@[blueprint "seidel_prod_character_class_false_eq_zero"]
theorem seidelProdCharacterClass_false_eq_zero :
    torusBorelCharacterClass Bool (Y × ℂˣ) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
      (continuous_apply false) = 0 := by
  have hπ : Continuous (MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) :=
    continuous_pi fun _ => continuous_apply false
  have hcomp : (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()).comp
        (MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) =
      Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false := by
    ext t
    rfl
  have hχ0 : letI := unitTorusAction ℂˣ
      letI : ContinuousSMul (Unit → ℂˣ) ℂˣ :=
        ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
      torusBorelCharacterClass Unit ℂˣ (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
        (continuous_apply ()) = 0 :=
    seidelUnitsCharacterClass_eq_zero
  calc torusBorelCharacterClass Bool (Y × ℂˣ) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false)
        (continuous_apply false)
      = torusBorelCharacterClass Bool (Y × ℂˣ)
          ((Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()).comp
            (MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false))
          ((continuous_apply ()).comp hπ) := by
        congr 1
    _ = (letI := unitTorusAction ℂˣ
        letI : ContinuousSMul (Unit → ℂˣ) ℂˣ :=
          ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
        torusBorelPullback (MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) hπ
          (ContinuousMap.snd : C(Y × ℂˣ, ℂˣ)) (fun t p => rfl))
        (letI := unitTorusAction ℂˣ
        letI : ContinuousSMul (Unit → ℂˣ) ℂˣ :=
          ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
        torusBorelCharacterClass Unit ℂˣ (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
          (continuous_apply ())) :=
      by
        letI := unitTorusAction ℂˣ
        letI : ContinuousSMul (Unit → ℂˣ) ℂˣ :=
          ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
        exact (torusBorelPullback_characterClass _ hπ _ (fun t p => rfl) _ _).symm
    _ = 0 := by
      rw [hχ0]
      exact map_zero _

end

end HodgeAtoms
