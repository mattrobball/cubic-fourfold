module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_away
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_atlas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.gw_smoothing_ambient
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_over_c_independence
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
local notation "Ground" => Spec (CommRingCat.of ℂ)

/-- Every point of the node stack atlas admits simultaneous étale
coordinates with a smoothing parameter regular near the base point. -/
theorem bigJFixed_smoothing_regular {C M : StackOver Ground} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π) (x : A.locus) :
    ∃ (R T : Type) (_ : CommRing R) (_ : CommRing T) (t : R)
      (b : Spec (.of R) ⟶ A.chart.base) (g : Spec (.of T) ⟶ A.chart.curve)
      (ψ : Spec (.of T) ⟶ Spec (.of (NodeAlgebra R t))) (y : Spec (.of T)),
      Etale b ∧ Etale g ∧ Etale ψ ∧ g y = A.inclusion x ∧
      g ≫ A.chart.family = ψ ≫ Spec.algebraMap R (NodeAlgebra R t) ≫ b ∧
      NodeAlgebra.coord t 0 ∈ (ψ y).asIdeal ∧ NodeAlgebra.coord t 1 ∈ (ψ y).asIdeal ∧
      ∃ f : R, algebraMap R (NodeAlgebra R t) f ∉ (ψ y).asIdeal ∧
        IsSMulRegular (Localization.Away f) (algebraMap R (Localization.Away f) t) := by
  obtain ⟨R,T,_,_,t,b,g,ψ,y,hb,hg,hψ,hy,he,hx₀,hx₁⟩ := bigJFixed_smoothing_model A x
  refine ⟨R,T,_,_,t,b,g,ψ,y,hb,hg,hψ,hy,he,hx₀,hx₁,?_⟩
  have hchartCart : IsTwoCartesian A.chart.toCurve (schemeStackMap A.chart.family)
      A.family.left A.chart.toBase :=
    ⟨A.chart.cartesian.square, A.chart.cartesian.apex_eq,
      A.chart.cartesian.fst_heq, A.chart.cartesian.snd_heq⟩
  have htoCurveEtale : IsRepresentableWith (HoldsViaSome @Etale) A.chart.toCurve :=
    isRepresentableWith_fst_of_isTwoCartesian hchartCart A.etale
  have htoCurveSurj : IsRepresentableWith (HoldsViaSome @Surjective) A.chart.toCurve :=
    isRepresentableWith_fst_of_isTwoCartesian hchartCart A.covers
  have htoCurveSmooth : IsRepresentableWith (HoldsViaSome @Smooth) A.chart.toCurve :=
    ⟨htoCurveEtale.1, htoCurveEtale.2.1, fun T s => by
      obtain ⟨R, π', hπ'⟩ := htoCurveEtale.2.2 T s
      exact ⟨R, π', @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ'⟩⟩
  let aTotal : SmoothAtlas A.total.X.toSchPseudofunctor :=
    ⟨A.chart.curve, A.chart.toCurve, htoCurveSmooth, htoCurveSurj⟩
  let q : A.chart.curve ⟶ Ground :=
    A.total.str ((aTotal.map.app (.mk (op aTotal.U))).toFunctor.obj
      (show ULift.{1} (Discrete (aTotal.U ⟶ aTotal.U)) from ⟨⟨𝟙 aTotal.U⟩⟩))
  have : Smooth q :=
    (isSmoothOver_iff_forall_atlas A.total A.totalDM.1.isAlgebraicStack).mp A.smoothTotal aTotal
  have hn := bigJFixed_smoothing_germ t (g ≫ q) ψ y hx₀ hx₁
  obtain ⟨_,_,_,p,hp,_⟩ := bigJFixed_smoothing_atlas A
  have : TauCeti.AlgebraicGeometry.IsRegular Ground :=
    (isRegular_Spec_iff (.of ℂ)).mpr inferInstance
  have : IsRegularRing R := (isRegular_Spec_iff (.of R)).mp
    (IsRegular.of_smooth (b ≫ p))
  let P := PrimeSpectrum.comap (algebraMap R (NodeAlgebra R t)) (ψ y)
  exact bigJFixed_smoothing_away t P.asIdeal hn

end HodgeAtoms.Stack
