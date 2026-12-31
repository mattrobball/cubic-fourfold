module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.fixed_cubic_conormal_sequence
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild1
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild4
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.evaluation_chart_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.conormal_to_pullback_differentials_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- For a smooth cubic hypersurface in complex projective five-space, the specified restricted Euler
and conormal maps form exact sequences. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences"]
theorem euler_and_conormal_sequences
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ A 3)
    (hX : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let P : Scheme := Proj A
    let T : P.Modules := Proj.twistingSheaf A (-1 : ℤ)
    let S : P.Modules := (∐ fun (_ : Fin 6) => T)
    let O : P.Modules := SheafOfModules.unit P.ringCatSheaf
    let Ω : P.Modules := (letI : (P).Over (Spec (CommRingCat.of ℂ)) := ⟨(Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom
        (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom))⟩; (P).relativeDifferentials ℂ)
    let H_F := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let X : Scheme := H_F.left
    let i : X ⟶ P := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
    let O_P : ℤ → P.Modules := fun k => Proj.twistingSheaf A k
    let O_X : ℤ → X.Modules := fun k => (Scheme.Modules.pullback i).obj (O_P k)
    let B : X.Modules := (Scheme.Modules.pullback i).obj Ω
    let S_X : X.Modules := (∐ fun (_ : Fin 6) => O_X (-1 : ℤ))
    let O_X_unit : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let iUnit : (Scheme.Modules.pullback i).obj O ≅ O_X_unit :=
      Scheme.Modules.pullbackObjUnitIso i
    (∃ (ε : S ⟶ O) (ρ : Ω ⟶ S) (hcomp : ρ ≫ ε = 0),
      (∀ j : Fin 6,
        let U := Proj.basicOpen A (MvPolynomial.X j)
        let E := Scheme.Modules.overEquiv U
        let V := SheafOfModules.overFunctor P.ringCatSheaf U
        ∃ iOver : V.obj S ≅ (∐ fun (_ : Fin 6) => T.over U),
          (∀ k : Fin 6,
            V.map (Sigma.ι (fun (_ : Fin 6) => T) k) ≫ iOver.hom =
              Sigma.ι (fun (_ : Fin 6) => T.over U) k) ∧
          let iEval := E.functor.mapIso iOver.symm ≪≫
            (Scheme.Modules.overFunctorEquiv U).app S
          let iTarget := (Scheme.Modules.overFunctorEquiv U).app O
          ∃ iCot :
              (∐ fun (_ : Fin 6) => E.functor.obj (T.over U)) ≅
                (Scheme.Modules.restrictFunctor U.ι).obj S,
            (∀ k : Fin 6,
              Sigma.ι (fun (_ : Fin 6) => E.functor.obj (T.over U)) k ≫ iCot.hom =
                ((Scheme.Modules.overFunctorEquiv U).app T).hom ≫
                  (Scheme.Modules.restrictFunctor U.ι).map
                    (Sigma.ι (fun (_ : Fin 6) => T) k)) ∧
            (iEval.hom ≫ (Scheme.Modules.restrictFunctor U.ι).map ε ≫
                iTarget.inv = evaluationChartArrow j) ∧
            ((Scheme.Modules.restrictFunctor U.ι).map ρ ≫ iCot.inv =
              (cotangentChartFrame j).inv ≫ cotangentChartLocalArrow j)) ∧
      (ShortComplex.mk ρ ε hcomp).ShortExact ∧
      ((ShortComplex.mk ρ ε hcomp).map (Scheme.Modules.pullback i)).ShortExact ∧
      ∃ iPull : S_X ≅ (Scheme.Modules.pullback i).obj S,
        (∀ k : Fin 6,
          Sigma.ι (fun (_ : Fin 6) => O_X (-1 : ℤ)) k ≫ iPull.hom =
            (Scheme.Modules.pullback i).map (Sigma.ι (fun (_ : Fin 6) => T) k)) ∧
        let ρ_X : B ⟶ S_X := (Scheme.Modules.pullback i).map ρ ≫ iPull.inv
        let ε_X : S_X ⟶ O_X_unit :=
          iPull.hom ≫ (Scheme.Modules.pullback i).map ε ≫ iUnit.hom
        ∃ hcomp_X : ρ_X ≫ ε_X = 0,
          (ShortComplex.mk ρ_X ε_X hcomp_X).ShortExact) ∧
    let pP : P ⟶ Spec (CommRingCat.of ℂ) :=
      (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) A).hom
    let pX : X ⟶ Spec (CommRingCat.of ℂ) := H_F.hom
    letI : IsClosedImmersion i := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
    let Ω_P : P.Modules := (letI : (P).Over (Spec (CommRingCat.of ℂ)) := ⟨pP⟩; (P).relativeDifferentials ℂ)
    let Ω_X : X.Modules := (letI : (X).Over (Spec (CommRingCat.of ℂ)) := ⟨pX⟩; (X).relativeDifferentials ℂ)
    let B' : X.Modules := (Scheme.Modules.pullback i).obj Ω_P
    let I_X : P.Modules := i.ker.sheaf
    let pbI : X.Modules := i.conormal.obj
    ∃ e : O_P (-3) ≅ I_X,
      (∀ j : Fin 6,
        let U : P.Opens := Proj.basicOpen A (MvPolynomial.X j)
        let hx : MvPolynomial.X j ∈ A 1 :=
          (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j)
        Scheme.Modules.Hom.app (e.hom ≫ i.ker.sheafι) U
            (Proj.twistingSheaf.chartGenerator (-3) (MvPolynomial.X j) hx U le_rfl) =
          (Proj.awayToSection A (MvPolynomial.X j)).hom
            (HomogeneousLocalization.Away.mk A hx 3 F hhom)) ∧
      ∃ hcomp : i ≫ pP = pX,
        let δ : pbI ⟶ B' := conormalToPullbackDifferentialsMap X P pP i
        let π : B' ⟶ Ω_X := (letI : X.Over (Spec (CommRingCat.of ℂ)) := ⟨pX⟩;
          letI : P.Over (Spec (CommRingCat.of ℂ)) := ⟨pP⟩;
          letI : i.IsOver (Spec (CommRingCat.of ℂ)) := ⟨hcomp⟩;
          TauCeti.AlgebraicGeometry.cotangentMap ℂ i)
        ∃ hz : δ ≫ π = 0,
          (ShortComplex.mk δ π hz).ShortExact ∧
          let eX : O_X (-3) ≅ pbI := (Scheme.Modules.pullback i).mapIso e ≪≫
              i.conormalObjIsoPullbackKer.symm
          ∃ hz' : (eX.hom ≫ δ) ≫ π = 0,
            (ShortComplex.mk (eX.hom ≫ δ) π hz').ShortExact := by
  exact ⟨restricted_euler_sequence F hF hhom hX,
    fixed_cubic_conormal_sequence F hF hhom hX⟩

end HodgeAtoms
