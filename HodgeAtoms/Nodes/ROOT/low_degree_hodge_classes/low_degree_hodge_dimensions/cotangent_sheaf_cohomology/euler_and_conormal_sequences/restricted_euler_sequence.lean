module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.pullback_locally_split
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.twist_multiplication_iso.mu11_isomorphism.standard_open_cover
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild1
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild4
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.evaluation_chart_arrow
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- Let R = ℂ[x₀,x₁,x₂,x₃,x₄,x₅] with its total-degree grading, let P = Proj(R), let F be a nonzero homogeneous element of degree 3, let X = Proj(R/(F)) be smooth over Spec ℂ, and let i: X → P be the canonical closed immersion. For each integer k let O_P(k) be the sheaf associated with R(k), put O_X(k) = i^*O_P(k), let Ω¹_{P/ℂ} be the sheaf of Kähler differentials, and put B = i^*Ω¹_{P/ℂ}. Then the restricted Euler sequence 0 → B → O_X(-1)^{⊕6} → O_X → 0 is exact as a sequence of O_X-modules. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence"]
theorem restricted_euler_sequence
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (_hX : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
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
    ∃ (ε : S ⟶ O) (ρ : Ω ⟶ S) (hcomp : ρ ≫ ε = 0),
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
      ∃ (iPull : S_X ≅ (Scheme.Modules.pullback i).obj S),
        (∀ k : Fin 6,
          Sigma.ι (fun (_ : Fin 6) => O_X (-1 : ℤ)) k ≫ iPull.hom =
            (Scheme.Modules.pullback i).map (Sigma.ι (fun (_ : Fin 6) => T) k)) ∧
        let ρ_X : B ⟶ S_X := (Scheme.Modules.pullback i).map ρ ≫ iPull.inv
        let ε_X : S_X ⟶ O_X_unit :=
          iPull.hom ≫ (Scheme.Modules.pullback i).map ε ≫ iUnit.hom
        ∃ (hcomp_X : ρ_X ≫ ε_X = 0),
          (ShortComplex.mk ρ_X ε_X hcomp_X).ShortExact := by
  have assemble {X Y : Scheme} (i : X ⟶ Y) (T Ω : Y.Modules)
      (U : Fin 6 → Y.Opens) (hU : TopologicalSpace.IsOpenCover U)
      (Chart : ((∐ fun _ : Fin 6 => T) ⟶ SheafOfModules.unit Y.ringCatSheaf) →
        (Ω ⟶ (∐ fun _ : Fin 6 => T)) → Prop)
      (ambient :
        let S : Y.Modules := ∐ fun _ : Fin 6 => T
        let O : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
        ∃ (ε : S ⟶ O) (ρ : Ω ⟶ S) (z : ρ ≫ ε = 0),
          Chart ε ρ ∧ (ShortComplex.mk ρ ε z).ShortExact ∧
            (Scheme.Modules.isFiniteLocallyFree Y Ω ∧
              Scheme.Modules.isFiniteLocallyFree Y S ∧
              Scheme.Modules.isFiniteLocallyFree Y O) ∧
            (∀ j, Nonempty ((ShortComplex.mk ρ ε z).map
              (Scheme.Modules.restrictFunctor (U j).ι)).Splitting)) :
      let S : Y.Modules := ∐ fun _ : Fin 6 => T
      let O : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
      let G := Scheme.Modules.pullback i
      let S' := ∐ fun _ : Fin 6 => G.obj T
      let iUnit := Scheme.Modules.pullbackObjUnitIso i
      ∃ (ε : S ⟶ O) (ρ : Ω ⟶ S) (z : ρ ≫ ε = 0),
        Chart ε ρ ∧ (ShortComplex.mk ρ ε z).ShortExact ∧
          ((ShortComplex.mk ρ ε z).map G).ShortExact ∧
          ∃ e : S' ≅ G.obj S,
            (∀ k : Fin 6, Sigma.ι (fun _ : Fin 6 => G.obj T) k ≫ e.hom =
              G.map (Sigma.ι (fun _ : Fin 6 => T) k)) ∧
            let ρ' := G.map ρ ≫ e.inv
            let ε' := e.hom ≫ G.map ε ≫ iUnit.hom
            ∃ z' : ρ' ≫ ε' = 0, (ShortComplex.mk ρ' ε' z').ShortExact := by
    intro S O G S' iUnit
    obtain ⟨ε, ρ, z, hChart, hExact, -, hSplit⟩ := ambient
    let C := ShortComplex.mk ρ ε z
    have hPull : (C.map G).ShortExact :=
      HodgeAtoms.pullback_shortExact_of_locallySplit i hU C hExact hSplit
    let e : S' ≅ G.obj S := asIso (sigmaComparison G (fun _ : Fin 6 => T))
    refine ⟨ε, ρ, z, hChart, hExact, hPull, e, fun k => ι_comp_sigmaComparison G _ k, ?_⟩
    let ρ' := G.map ρ ≫ e.inv
    let ε' := e.hom ≫ G.map ε ≫ iUnit.hom
    have z' : ρ' ≫ ε' = 0 := by
      have hz : G.map ρ ≫ G.map ε = 0 := (C.map G).zero
      simp only [ρ', ε', Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hz, zero_comp]
    refine ⟨z', ShortComplex.shortExact_of_iso ?_ hPull⟩
    refine ShortComplex.isoMk (Iso.refl _) e.symm iUnit ?_ ?_
    · exact (Category.id_comp _).trans rfl
    · change e.inv ≫ ε' = G.map ε ≫ iUnit.hom
      exact e.inv_hom_id_assoc _
  exact assemble (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom) _ _
    (fun j => Proj.basicOpen A (MvPolynomial.X j))
    proj_mvPolynomial_iSup_basicOpen_X_eq_top _ ambient_euler_sequence
