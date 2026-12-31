module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.evaluation_chart_arrow
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild1
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrowChild4
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.evaluation_map_glues
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_map_glues

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits
open scoped AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

private lemma combine_existsUnique_nested {α β ι : Type*}
    {I J : ι → Type*}
    {PA : ∀ j, I j → Prop} {PB : ∀ j, J j → Prop}
    {P : α → ∀ j, I j → Prop} {Q : β → ∀ j, J j → Prop}
    (h1 : ∃! a : α, ∀ j : ι, ∃ x : I j, PA j x ∧ P a j x)
    (h2 : ∃! b : β, ∀ j : ι, ∃ y : J j, PB j y ∧ Q b j y) :
    ∃! a : α, ∃! b : β, ∀ j : ι,
      ∃ x : I j, PA j x ∧ ∃ y : J j, PB j y ∧ P a j x ∧ Q b j y := by
  obtain ⟨a, ha, ha_uniq⟩ := h1
  obtain ⟨b, hb, hb_uniq⟩ := h2
  refine ⟨a, ⟨b, fun j => ?_, fun b' hb' => hb_uniq b' fun j => ?_⟩,
    fun a' ⟨b', hab', _⟩ => ha_uniq a' fun j => ?_⟩
  · obtain ⟨x, hx, hpx⟩ := ha j
    obtain ⟨y, hy, hqy⟩ := hb j
    exact ⟨x, hx, y, hy, hpx, hqy⟩
  · obtain ⟨_, _, y, hy, _, hqy⟩ := hb' j
    exact ⟨y, hy, hqy⟩
  · obtain ⟨x, hx, _, _, hpx, _⟩ := hab' j
    exact ⟨x, hx, hpx⟩

/-- For the native projective space `P = Proj ℂ[x₀,…,x₅]`, the six standard opens
`Uⱼ = D₊(xⱼ)` cover `P`. The local evaluation arrows from six copies of the native
twist `O_P(-1)` to `O_P`, and the local cotangent Euler arrows from the native relative
Kähler differential sheaf to six copies of that twist, are restrictions of unique global
`O_P`-linear morphisms. The chart arrows are the canonical maps whose values in the
frames `ℓⱼ = 1/xⱼ` and `d(uᵢⱼ)`, with `uᵢⱼ = xᵢ/xⱼ`, are respectively
`(aᵢ) ↦ Σᵢ uᵢⱼ aᵢ` and `d(uᵢⱼ) ↦ (eᵢ - uᵢⱼ eⱼ)ℓⱼ`; these are the actual arrows supplied
by `evaluationChartArrow` and `(cotangentChartFrame j).inv ≫ cotangentChartLocalArrow j`,
not arbitrary maps. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue"]
theorem euler_maps_glue :
    let P : Scheme := Proj A
    let T := Proj.twistingSheaf A (-1 : ℤ)
    let S := (∐ fun (_ : Fin 6) => T)
    let O := SheafOfModules.unit P.ringCatSheaf
    ∃! ε : S ⟶ O,
      ∃! ρ : (letI : ((Proj A)).Over (Spec (CommRingCat.of ℂ)) := ⟨(Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom
            (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom))⟩; ((Proj A)).relativeDifferentials ℂ) ⟶ S,
        ∀ j : Fin 6,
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
                  (cotangentChartFrame j).inv ≫ cotangentChartLocalArrow j) :=
  combine_existsUnique_nested HodgeAtoms.evaluationMapGlues HodgeAtoms.cotangentMapGlues

end
