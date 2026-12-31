module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api.smooth_relative_dimension
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option quotPrecheck false in
local notation "valAt(" f "," V "," z ")" => (((Over.Hom.left f).app V).toFunctor.obj z).down.as
local notation "S" => Spec (CommRingCat.of ℂ)

/-- The projection to occupied coordinates is smooth of the dimension
of the complementary power. On test objects it recovers any evaluation
with those coordinates, including when the occupied family is empty. -/
theorem bigJFixed_occupied_projection (F : SmoothProjectiveComplexVariety)
    {m n : ℕ} (u : Fin n ↪ Fin m) :
    let R := schemePower F.over m
    let U := schemePower F.over (m-n)
    let Y := schemePower F.over n
    let d := TopologicalSpace.dim F.over.left
    AlgebraicGeometry.IsIntegral R.left ∧ IsProjective R.hom ∧
    SmoothOfRelativeDimension (m*d) R.hom ∧
    AlgebraicGeometry.IsIntegral U.left ∧ IsProjective U.hom ∧
    SmoothOfRelativeDimension ((m-n)*d) U.hom ∧
    ∃ (b : R ⟶ Y) (s : R ⟶ U),
      IsPullback b.left s.left Y.hom U.hom ∧
      SmoothOfRelativeDimension ((m-n)*d) b.left ∧
      (∀ i, b.left ≫ WidePullback.π (fun _ : Fin n => F.over.hom) i =
        WidePullback.π (fun _ : Fin m => F.over.hom) (u i)) ∧
      ∀ {C : StackOver S} (g : StackOver.Hom C (schemeOverStack R))
        (c : StackOver.Hom C (schemeOverStack Y))
        (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : C.X.toSchPseudofunctor.obj V),
        (∀ i, valAt(g,V,z) ≫ WidePullback.π (fun _ : Fin m => F.over.hom) (u i) =
          valAt(c,V,z) ≫ WidePullback.π (fun _ : Fin n => F.over.hom) i) →
        valAt(g,V,z) ≫ b.left = valAt(c,V,z) := by
  intro R U Y d
  have hR := schemePower_projective_integral F m
  have hU := schemePower_projective_integral F (m-n)
  have sm := schemePower_smoothOfRelativeDimension F.over d (m-n)
  obtain ⟨_,b,s,pb,hb,_⟩ := bigJFixed_power_complement F.over u
  refine ⟨hR.1,hR.2.2.1,schemePower_smoothOfRelativeDimension F.over d m,
    hU.1,hU.2.2.1,sm,b,s,pb,?_,hb,?_⟩
  · exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension ((m-n)*d)) pb.flip sm
  intro C g c V z h
  apply WidePullback.hom_ext (arrows := fun _ : Fin n => F.over.hom)
  · intro i
    refine (Category.assoc _ _ _).trans ((congrArg (valAt(g,V,z) ≫ ·) (hb i)).trans ?_)
    exact h i
  · change _ ≫ Y.hom = _ ≫ Y.hom
    refine (Category.assoc _ _ _).trans ((congrArg (valAt(g,V,z) ≫ ·) (Over.w b)).trans ?_)
    exact (StackOver.Hom.str_app g V.as.unop z).trans (StackOver.Hom.str_app c V.as.unop z).symm

end HodgeAtoms
