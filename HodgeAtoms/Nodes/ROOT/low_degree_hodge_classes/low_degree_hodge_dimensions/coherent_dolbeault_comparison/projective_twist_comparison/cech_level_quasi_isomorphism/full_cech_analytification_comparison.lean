module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.carrier_public.analytificationOfModule

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For a smooth complex scheme `Y` of relative dimension `d`, a family `U` of opens and an
`O_Y`-module `L`: the full Čech complex of `L` on `U`, the full Čech complex of its analytification
on the inverse images of `U` in the complex points, and the comparison map between them given by
the unit of the pullback/pushforward adjunction. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism.full_cech_analytification_comparison"]
noncomputable def fullCechAnalytificationComparison (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] {ι : Type} (U : ι → Y.left.Opens) (L : Y.left.Modules) :
    Σ C : CochainComplex AddCommGrpCat.{0} ℕ, Σ D : CochainComplex AddCommGrpCat.{0} ℕ, C ⟶ D := by
  let ev : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
    TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
  letI : (Opens.map ev).IsContinuous
      (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (TopCat.of (ComplexPoint Y))) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map ev
    · exact coverPreserving_opens_map ev
  let φ_Y := HodgeAtoms.pointwiseEvaluationRingSheafMorphism Y d ev rfl
  letI : (PresheafOfModules.pushforward φ_Y.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  letI : (SheafOfModules.pushforward φ_Y).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ_Y
  let adj := SheafOfModules.pullbackPushforwardAdjunction φ_Y
  let unitAb := (SheafOfModules.toSheaf _).map (adj.unit.app L)
  let P := ((SheafOfModules.toSheaf _).obj L).obj
  let G := Opens.map ev
  let V : ι → Opens (TopCat.of (ComplexPoint Y)) := fun i => G.obj (U i)
  let Q := ((SheafOfModules.toSheaf _).obj (analytificationOfModule Y d L)).obj
  have hGiso : ∀ (n : ℕ) (x : Fin (n + 1) → ι), IsIso (piComparison G fun j ↦ U (x j)) := by
    intro n x
    refine ⟨homOfLE ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    classical
    have key : (Finset.univ.inf fun j => U (x j)) ≤ ∏ᶜ fun j => U (x j) :=
      leOfHom (Pi.lift fun j => homOfLE (Finset.inf_le (Finset.mem_univ j)))
    intro p hp
    apply key
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_finset_inf]
    simp only [Finset.inf_eq_iInf, Finset.mem_univ, iInf_pos, Set.iInf_eq_iInter,
      Set.mem_iInter, Function.comp_apply, SetLike.mem_coe]
    exact fun j => leOfHom (Pi.π (fun j => G.obj (U (x j))) j) hp
  exact ⟨(cechComplexFunctor (A := AddCommGrpCat.{0}) U).obj P,
    (cechComplexFunctor (A := AddCommGrpCat.{0}) V).obj Q,
    (cechComplexFunctor U).map unitAb.hom ≫
      (TauCeti.CategoryTheory.cechComplexCompIso G U Q hGiso).inv⟩

end HodgeAtoms
