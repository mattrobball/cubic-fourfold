module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.character_class_additive.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.cohomology_api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.section.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj


namespace HodgeAtoms

/-- The unit comparison of rank-one Borel cohomology with the Borel cohomology of the
one-coordinate torus sends the class whose character is the single coordinate to the equivariant
parameter of `Y`. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.iritani.seidel_space.pairing.perfect.0.HodgeAtoms.unitTorusBorelComparison_borelLambda"]
theorem unitTorusBorelComparison_borelLambda (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    letI := unitTorusAction Y
    letI : ContinuousSMul (Unit → ℂˣ) Y :=
      ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
    (unitTorusBorelComparison_existsUnique Y).choose.symm
        (torusBorelCharacterClass Unit Y (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
          (continuous_apply ())) =
      borelLambda Y ℂ := by
  letI := unitTorusAction Y
  letI : ContinuousSMul (Unit → ℂˣ) Y :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  letI : MulAction ℂˣ PUnit.{1} :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  letI := unitTorusAction PUnit.{1}
  letI : ContinuousSMul (Unit → ℂˣ) PUnit.{1} :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  let constMap : C(Y, PUnit.{1}) := ContinuousMap.const Y PUnit.unit
  have hlamP : borelLambda PUnit.{1} ℂ =
      DirectSum.of (fun j => (borelCohomology (ModuleCat.of ℂ ℂ) PUnit.{1} j : Type)) 2
        ((borelLambda PUnit.{1} ℂ) 2) := by
    refine DirectSum.ext fun j => ?_
    by_cases hj : j = 2
    · subst hj; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne 2 j _ hj]
      exact DirectSum.of_eq_of_ne 2 j _ hj
  let uY := (unitTorusBorelComparison_existsUnique Y).choose
  let uP := (unitTorusBorelComparison_existsUnique PUnit.{1}).choose
  have hnat : uY (borelCohomologyRingPullback (R := ℂ) constMap (fun _ _ => Subsingleton.elim _ _)
      (borelLambda PUnit.{1} ℂ)) =
      torusBorelPullback
        (MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
        (continuous_pi fun _ : Unit => continuous_apply ())
        constMap (fun _ _ => Subsingleton.elim _ _) (uP (borelLambda PUnit.{1} ℂ)) := by
    have he {n : ℕ} (t : Unit → ℂˣ) (v : TorusVectors Unit n) :
        ContinuousMap.id (TorusVectors Unit n) (t • v) =
          (MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) t •
            ContinuousMap.id (TorusVectors Unit n) v := by
      change t • v = (MonoidHom.pi fun _ : Unit =>
        Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) t • v
      funext i
      cases i
      rfl
    have hstage (n : ℕ) (hn : 2 ≤ n) :
        (uY (borelCohomologyRingPullback (R := ℂ) constMap (fun _ _ => Subsingleton.elim _ _)
          (borelLambda PUnit.{1} ℂ))).val n =
        (torusBorelPullback
          (MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
          (continuous_pi fun _ : Unit => continuous_apply ())
          constMap (fun _ _ => Subsingleton.elim _ _) (uP (borelLambda PUnit.{1} ℂ))).val n := by
      have htgt : torusBorelDescend
          (MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
          (ContinuousMap.id (TorusVectors Unit n)) he constMap (fun _ _ => Subsingleton.elim _ _) ≫
            unitTorusBorelMap PUnit.{1} n =
          unitTorusBorelMap Y n ≫ borelApproximationMap constMap (fun _ _ => Subsingleton.elim _ _) n := by
        ext x
        refine TauCeti.BalancedProduct.ind (G := Unit → ℂˣ) (fun v y => ?_) x
        change (unitTorusBorelMap PUnit.{1} n).hom
            ((torusBorelDescend
              (MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
              (ContinuousMap.id (TorusVectors Unit n)) he
              constMap (fun _ _ => Subsingleton.elim _ _)).hom (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v y)) =
          (borelApproximationMap constMap (fun _ _ => Subsingleton.elim _ _) n).hom
            ((unitTorusBorelMap Y n).hom (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v y))
        refine (congrArg (unitTorusBorelMap PUnit.{1} n).hom
          (torusBorelDescend_mk
            (MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
            (ContinuousMap.id (TorusVectors Unit n)) he
            constMap (fun _ _ => Subsingleton.elim _ _) v y)).trans ?_
        rw [unitTorusBorelMap_mk, unitTorusBorelMap_mk]
        simp only [ContinuousMap.id_apply]
        rw [borelApproximationMap_mk constMap (fun _ _ => Subsingleton.elim _ _) n]
      have hR := torusBorelPullback_val_of_vectorMap
        (MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
        (continuous_pi fun _ : Unit => continuous_apply ())
        constMap (fun _ _ => Subsingleton.elim _ _) n (ContinuousMap.id (TorusVectors Unit n)) he
        (uP (borelLambda PUnit.{1} ℂ))
      have huP : (uP (borelLambda PUnit.{1} ℂ)).val n =
          ordinaryCohomologyPullback ℂ (unitTorusBorelMap PUnit.{1} n).hom
            (DirectSum.of (fun j => ((borelApproximation PUnit.{1} n).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) 2
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} 2 n hn).symm
                ((borelLambda PUnit.{1} ℂ) 2))) := by
        conv_lhs => rw [hlamP]
        exact (unitTorusBorelComparison_existsUnique PUnit.{1}).choose_spec.1 2
          ((borelLambda PUnit.{1} ℂ) 2) n hn
      have hpb_of : borelCohomologyRingPullback (R := ℂ) constMap (fun _ _ => Subsingleton.elim _ _)
          (borelLambda PUnit.{1} ℂ) =
          DirectSum.of (fun j => (borelCohomology (ModuleCat.of ℂ ℂ) Y j : Type)) 2
            ((borelRestriction (ModuleCat.of ℂ ℂ) constMap (fun _ _ => Subsingleton.elim _ _) 2).hom
              ((borelLambda PUnit.{1} ℂ) 2)) := by
        conv_lhs => rw [hlamP, ← DirectSum.lof_eq_of ℂ]
        exact borelCohomologyRingPullback_apply_of constMap (fun _ _ => Subsingleton.elim _ _) 2 _
      have hL : (uY (borelCohomologyRingPullback (R := ℂ) constMap (fun _ _ => Subsingleton.elim _ _)
          (borelLambda PUnit.{1} ℂ))).val n =
          ordinaryCohomologyPullback ℂ (unitTorusBorelMap Y n).hom
            (DirectSum.of (fun j => ((borelApproximation Y n).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) 2
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 n hn).symm
                ((borelRestriction (ModuleCat.of ℂ ℂ) constMap (fun _ _ => Subsingleton.elim _ _) 2).hom
                  ((borelLambda PUnit.{1} ℂ) 2)))) := by
        rw [hpb_of]
        exact (unitTorusBorelComparison_existsUnique Y).choose_spec.1 2 _ n hn
      have hstab_comm :
          (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 n hn).symm
              ((borelRestriction (ModuleCat.of ℂ ℂ) constMap (fun _ _ => Subsingleton.elim _ _) 2).hom
                ((borelLambda PUnit.{1} ℂ) 2)) =
            (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (borelApproximationMap constMap (fun _ _ => Subsingleton.elim _ _) n) 2).hom
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} 2 n hn).symm
                ((borelLambda PUnit.{1} ℂ) 2)) := by
        apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 n hn).injective
        rw [LinearEquiv.apply_symm_apply, borelStabilityEquiv_apply]
        have hsq : finiteModelInclusion Y 2 n hn ≫
            borelApproximationMap constMap (fun _ _ => Subsingleton.elim _ _) n =
            borelApproximationMap constMap (fun _ _ => Subsingleton.elim _ _) 2 ≫
              finiteModelInclusion PUnit.{1} 2 n hn := by
          ext x
          refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
          change borelApproximationMap constMap (fun _ _ => Subsingleton.elim _ _) n
              (finiteModelInclusion Y 2 n hn (TauCeti.BalancedProduct.mk ℂˣ e y)) =
            finiteModelInclusion PUnit.{1} 2 n hn
              (borelApproximationMap constMap (fun _ _ => Subsingleton.elim _ _) 2
                (TauCeti.BalancedProduct.mk ℂˣ e y))
          rw [finiteModelInclusion_mk Y 2 n hn,
            borelApproximationMap_mk constMap (fun _ _ => Subsingleton.elim _ _) n,
            borelApproximationMap_mk constMap (fun _ _ => Subsingleton.elim _ _) 2,
            finiteModelInclusion_mk PUnit.{1} 2 n hn]
        have hsq' := congrArg (fun g => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
          (k := ℂ) (M := ModuleCat.of ℂ ℂ) g 2).hom
            ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} 2 n hn).symm
              ((borelLambda PUnit.{1} ℂ) 2))) hsq
        simp only [TopCat.singularCohomologyMap_comp, ModuleCat.hom_comp,
          LinearMap.comp_apply] at hsq'
        rw [hsq', borelRestriction_eq_singularCohomologyMap,
          ← borelStabilityEquiv_apply ℂ (ModuleCat.of ℂ ℂ) PUnit.{1} 2 n hn,
          LinearEquiv.apply_symm_apply]
        rfl
      rw [hL, hR, huP, ← ordinaryCohomologyPullback_comp_stage, htgt,
        ordinaryCohomologyPullback_comp_stage]
      congr 1
      refine DirectSum.ext fun r => ?_
      rw [Stack.ordinaryCohomologyPullback_apply]
      by_cases hr : 2 = r
      · subst hr
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same, hstab_comm]
      · rw [DirectSum.of_eq_of_ne 2 r _ (Ne.symm hr),
          DirectSum.of_eq_of_ne 2 r _ (Ne.symm hr), map_zero]
    apply Subtype.ext
    funext n
    by_cases hn : 2 ≤ n
    · exact hstage n hn
    · have hn2 : n ≤ 2 := by omega
      rw [← torusBorelCohomology_pullback_inclusion _ hn2,
        ← torusBorelCohomology_pullback_inclusion _ hn2, hstage 2 le_rfl]
  have hlamY : borelLambda Y ℂ =
      borelCohomologyRingPullback (R := ℂ) constMap (fun _ _ => Subsingleton.elim _ _)
        (borelLambda PUnit.{1} ℂ) :=
    (borelCohomologyRingPullback_lambda constMap (fun _ _ => Subsingleton.elim _ _)).symm
  have hchar : torusBorelCharacterClass Unit Y (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
      (continuous_apply ()) =
      torusBorelPullback
        (MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
        (continuous_pi fun _ : Unit => continuous_apply ())
        constMap (fun _ _ => Subsingleton.elim _ _) (uP (borelLambda PUnit.{1} ℂ)) := by
    refine (torusBorelCharacterClass_eq
      (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) (continuous_apply ())).trans ?_
    exact DFunLike.congr_fun
      (borelToTorusPullback_eq
        (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) (continuous_apply ())
        constMap (fun _ _ => Subsingleton.elim _ _))
      (borelLambda PUnit.{1} ℂ)
  have hcon : torusBorelCharacterClass Unit Y (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
      (continuous_apply ()) =
      uY (borelCohomologyRingPullback (R := ℂ) constMap (fun _ _ => Subsingleton.elim _ _)
        (borelLambda PUnit.{1} ℂ)) := by
    rw [hnat]
    exact hchar
  rw [hlamY, hcon, AlgEquiv.symm_apply_apply]

/-- The one-parameter restriction of the parameter homomorphism is the homomorphism sending the
parameter at each coordinate of the torus to the one-parameter restriction of that parameter. -/
theorem torusBorelOneParameterRestriction_parameterHom (a b : ℤ) (Y : Type)
    [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y] [ContinuousSMul (Bool → ℂˣ) Y]
    (f : MvPolynomial Bool ℂ) :
    letI := loopCocharacterAction a b Y
    letI := loopCocharacterAction_continuousSMul a b Y
    torusBorelOneParameterRestriction a b Y ((torusBorelParameterHom Bool Y f).val) =
      Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)
        (MvPolynomial.aeval (fun i : Bool =>
          if i then Polynomial.C (a : ℂ) * Polynomial.X
          else Polynomial.C (b : ℂ) * Polynomial.X) f) := by
  letI := loopCocharacterAction a b Y
  letI := loopCocharacterAction_continuousSMul a b Y
  letI := unitTorusAction Y
  letI : ContinuousSMul (Unit → ℂˣ) Y :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  let lhsHom : MvPolynomial Bool ℂ →ₐ[ℂ] BorelCohomologyRing Y ℂ :=
    (torusBorelOneParameterRestriction a b Y).comp
      ((Subalgebra.center ℂ (torusBorelCohomology Bool Y)).val.comp
        (torusBorelParameterHom Bool Y))
  let rhsHom : MvPolynomial Bool ℂ →ₐ[ℂ] BorelCohomologyRing Y ℂ :=
    (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).comp
      (MvPolynomial.aeval fun i : Bool =>
        if i then Polynomial.C (a : ℂ) * Polynomial.X
        else Polynomial.C (b : ℂ) * Polynomial.X)
  suffices h : lhsHom = rhsHom from DFunLike.congr_fun h f
  have happ : ∀ (x : torusBorelCohomology Bool Y),
      torusBorelOneParameterRestriction a b Y x =
        ((unitTorusBorelComparison_existsUnique Y).choose.symm.toAlgHom)
          (torusBorelPullback
            ((loopCocharacter a b).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
            ((loopCocharacter_continuous a b).comp (continuous_apply ())) (ContinuousMap.id Y)
            (fun _ _ => rfl) x) :=
    fun _ => torusBorelOneParameterRestriction_apply a b Y _
  have cmp_borelLambda :
      (unitTorusBorelComparison_existsUnique Y).choose.symm
          (torusBorelCharacterClass Unit Y (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())
            (continuous_apply ())) = borelLambda Y ℂ :=
    unitTorusBorelComparison_borelLambda Y
  apply MvPolynomial.algHom_ext
  intro i
  cases i
  · -- `i = false`: the loop parameter
    show torusBorelOneParameterRestriction a b Y
        ((torusBorelParameterHom Bool Y (MvPolynomial.X false)).val) = _
    rw [torusBorelParameterHom_X, happ]
    have hpb := torusBorelPullback_characterClass
      ((loopCocharacter a b).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
      ((loopCocharacter_continuous a b).comp (continuous_apply ())) (ContinuousMap.id Y)
      (fun _ _ => rfl) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false) (continuous_apply false)
    have hcomp : (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false).comp
        ((loopCocharacter a b).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())) =
        (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) ^ b := by
      ext t
      rfl
    simp only [hcomp] at hpb
    rw [hpb]
    have hface : ∀ (p : Continuous ((Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) ^ b)),
        ((unitTorusBorelComparison_existsUnique Y).choose.symm.toAlgHom)
            (torusBorelCharacterClass Unit Y
              (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) () ^ b) p) =
          (b : ℂ) • borelLambda Y ℂ := by
      intro p
      have hz := torusBorelCharacterClass_zpow (Y := Y)
        (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) (continuous_apply ()) b p
      rw [hz, map_smul]
      show (b : ℂ) • ((unitTorusBorelComparison_existsUnique Y).choose.symm)
          (torusBorelCharacterClass Unit Y
            (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) (continuous_apply ())) = _
      rw [cmp_borelLambda]
    have hrhs : rhsHom (MvPolynomial.X false) = (b : ℂ) • borelLambda Y ℂ := by
      have e1 : rhsHom = (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).comp
          (MvPolynomial.aeval fun i : Bool =>
            if i then Polynomial.C (a : ℂ) * Polynomial.X
            else Polynomial.C (b : ℂ) * Polynomial.X) := rfl
      rw [e1, AlgHom.comp_apply, MvPolynomial.aeval_X]
      simp only [reduceCtorEq, ite_false, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, Algebra.smul_def]
    rw [hrhs]
    exact hface _
  · -- `i = true`: the equivariant parameter
    show torusBorelOneParameterRestriction a b Y
        ((torusBorelParameterHom Bool Y (MvPolynomial.X true)).val) = _
    rw [torusBorelParameterHom_X, happ]
    have hpb := torusBorelPullback_characterClass
      ((loopCocharacter a b).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
      ((loopCocharacter_continuous a b).comp (continuous_apply ())) (ContinuousMap.id Y)
      (fun _ _ => rfl) (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true) (continuous_apply true)
    have hcomp : (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true).comp
        ((loopCocharacter a b).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ())) =
        (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) ^ a := by
      ext t
      rfl
    simp only [hcomp] at hpb
    rw [hpb]
    have hface : ∀ (p : Continuous ((Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) ^ a)),
        ((unitTorusBorelComparison_existsUnique Y).choose.symm.toAlgHom)
            (torusBorelCharacterClass Unit Y
              (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) () ^ a) p) =
          (a : ℂ) • borelLambda Y ℂ := by
      intro p
      have hz := torusBorelCharacterClass_zpow (Y := Y)
        (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) (continuous_apply ()) a p
      rw [hz, map_smul]
      show (a : ℂ) • ((unitTorusBorelComparison_existsUnique Y).choose.symm)
          (torusBorelCharacterClass Unit Y
            (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()) (continuous_apply ())) = _
      rw [cmp_borelLambda]
    have hrhs : rhsHom (MvPolynomial.X true) = (a : ℂ) • borelLambda Y ℂ := by
      have e1 : rhsHom = (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).comp
          (MvPolynomial.aeval fun i : Bool =>
            if i then Polynomial.C (a : ℂ) * Polynomial.X
            else Polynomial.C (b : ℂ) * Polynomial.X) := rfl
      rw [e1, AlgHom.comp_apply, MvPolynomial.aeval_X]
      simp only [ite_true, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.smul_def]
    rw [hrhs]
    exact hface _

end HodgeAtoms
