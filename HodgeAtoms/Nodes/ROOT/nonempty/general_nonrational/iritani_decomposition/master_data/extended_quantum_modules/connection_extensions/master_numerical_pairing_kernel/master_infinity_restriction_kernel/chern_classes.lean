module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.line_first_chern_of_iso.api
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.complex_chern_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_pullback_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_line_singular_pullback_of_fiberwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicTopology.Cohomology.Point
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public section

open AlgebraicGeometry CategoryTheory Limits AlgebraicTopology.Singular
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
set_option quotPrecheck false in
local notation "c₁[" Y ", " N "]" =>
  integralLineFirstChernClass (ComplexPoint Y) ℂ (generalAnalyticLineBundle Y N).Fiber
    (Module.finrank_self ℂ)
local notation "pull₂(" f ")" => TopCat.singularCohomologyMap (R := ModuleCat.of ℤ ℤ) (k := ℤ)
  (M := ModuleCat.of ℤ ℤ) (TopCat.ofHom f) 2

/-- The integral first Chern class of an analytified line bundle commutes with pullback. -/
theorem analyticChern_pullback {X Y : Over Base} [Smooth X.hom] [Smooth Y.hom]
    [IsSeparated X.hom] [IsSeparated Y.hom] [QuasiCompact X.hom] [QuasiCompact Y.hom]
    (f : X ⟶ Y) (N : InvertibleSheaf Y.left) :
    pull₂(Point.continuousMap f) c₁[Y, N] = c₁[X, (InvertibleSheaf.pullback f.left).obj N] := by
  obtain ⟨-, -, ⟨e, Φ, hΦ, -⟩, -⟩ := analytic_pullback_chern_class X Y f N
  have h : (fun v : Bundle.TotalSpace ℂ
        (generalAnalyticLineBundle X ((InvertibleSheaf.pullback f.left).obj N)).Fiber =>
      Bundle.TotalSpace.mk' ℂ v.proj (e v.proj v.snd)) = Φ := funext fun v => (hΦ v).symm
  have h' := integralLinePullback_aux_neg (g := Point.continuousMap f) (e := e)
    (h ▸ Φ.continuous)
  exact neg_inj.mp ((map_neg _ _).symm.trans h')

/-- The Chern class of the ideal line bundle of an effective Cartier divisor vanishes away from
the divisor. -/
theorem analyticChern_restrict_compl_divisor {Y : Over Base} [Smooth Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] (I : Y.left.IdealSheafData) (hI : I.IsEffectiveCartier)
    (S : Set (ComplexPoint Y)) (hS : ∀ z ∈ S, z.underlying ∉ (I.support : Set Y.left)) :
    pull₂((⟨Subtype.val, continuous_subtypeVal⟩ : C(↥S, ComplexPoint Y)))
      c₁[Y, hI.toInvertibleSheaf] = 0 := by
  let U : Y.left.Opens := I.support.compl
  let W := ComplexPoint.openScheme Y U
  let i : W ⟶ Y := ComplexPoint.openInclusion Y U
  let pt : Over Base := Over.mk (𝟙 Base)
  let t : W ⟶ pt := Over.homMk W.hom (Category.comp_id _)
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have : IsNoetherian Y.left := {}
  have : Smooth W.hom := inferInstanceAs (Smooth (U.ι ≫ Y.hom))
  have : IsSeparated W.hom := inferInstanceAs (IsSeparated (U.ι ≫ Y.hom))
  have : QuasiCompact W.hom := inferInstanceAs (QuasiCompact (U.ι ≫ Y.hom))
  have : Smooth pt.hom := inferInstanceAs (Smooth (𝟙 Base))
  have : IsSeparated pt.hom := inferInstanceAs (IsSeparated (𝟙 Base))
  have : QuasiCompact pt.hom := inferInstanceAs (QuasiCompact (𝟙 Base))
  -- the ideal bundle restricts to the pullback of a bundle on the point
  have htop : I.comap U.ι = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
    ext x
    exact iff_of_false x.2 id
  have htriv : ∀ (J : W.left.IdealSheafData) (hJ : J.IsEffectiveCartier), J = ⊤ →
      LineBundleClass.mk hJ.toInvertibleSheaf = 1 := by
    rintro J hJ rfl
    exact LineBundleClass.mk_toInvertibleSheaf_top
  have hcomap : (I.comap U.ι).IsEffectiveCartier :=
    htop ▸ Scheme.IdealSheafData.isEffectiveCartier_top U.toScheme
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : InvertibleSheaf pt.left, LineBundleClass.mk N₀ = 1 :=
    ⟨InvertibleSheaf.trivial _, rfl⟩
  have hiso : Nonempty (((InvertibleSheaf.pullback i.left).obj hI.toInvertibleSheaf).obj ≅
      ((InvertibleSheaf.pullback t.left).obj N₀).obj) := by
    rw [← LineBundleClass.mk_eq_mk_iff, ← LineBundleClass.pullback_mk,
      ← LineBundleClass.pullback_mk, hN₀, LineBundleClass.pullback_one]
    exact (hI.pullback_mk_toInvertibleSheaf hcomap).trans (htriv _ _ htop)
  obtain ⟨κ⟩ := hiso
  have hpt : TauCeti.lineFirstChernClass ℂ (generalAnalyticLineBundle pt N₀).Fiber
      (Module.finrank_self ℂ) = 0 := by
    have : Unique (TopCat.of (ComplexPoint pt)) :=
      { default := 𝟙 pt
        uniq := fun a => Over.mkIdTerminal.hom_ext a (𝟙 pt) }
    have := ModuleCat.subsingleton_of_isZero
      (TauCeti.isZero_singularCohomology_point (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of (ComplexPoint pt)) two_ne_zero)
    exact Subsingleton.elim _ _
  have hW : c₁[W, (InvertibleSheaf.pullback i.left).obj hI.toInvertibleSheaf] = 0 := by
    rw [integralLineFirstChernClass_eq,
      generalAnalyticLineBundle_lineFirstChernClass_eq_of_iso W
        (ObjectProperty.isoMk _ κ),
      ← analyticTransport_lineFirstChern_pullback t N₀, hpt]
    exact (congrArg _ (map_zero _)).trans (map_zero _)
  have hzero : pull₂(Point.continuousMap i) c₁[Y, hI.toInvertibleSheaf] = 0 :=
    (analyticChern_pullback i hI.toInvertibleSheaf).trans hW
  -- the complement of the divisor factors through the open subscheme
  have hmem (z : ↥S) : z.1 ∈ Point.overOpen U := hS z.1 z.2
  let g : C(↥S, ComplexPoint W) :=
    ⟨fun z => (ComplexPoint.openHomeomorph Y U).symm ⟨z.1, hmem z⟩,
      (ComplexPoint.openHomeomorph Y U).symm.continuous.comp
        (continuous_subtypeVal.subtype_mk _)⟩
  have hg : (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥S, ComplexPoint Y)) =
      (Point.continuousMap i).comp g := by
    ext z : 1
    exact (congrArg Subtype.val
      ((ComplexPoint.openHomeomorph Y U).apply_symm_apply ⟨z.1, hmem z⟩)).symm
  rw [hg, TopCat.ofHom_comp]
  refine (TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℤ ℤ) (k := ℤ)
    (M := ModuleCat.of ℤ ℤ) _ _ 2 _).trans ?_
  rw [hzero, map_zero]

/-- On the complex projective line there is an integral functional on degree two cohomology
which takes a pulled back line bundle class to minus its degree. -/
theorem projectiveLine_chern_pairing :
    letI : (Pline).left.Over Base := ⟨(Pline).hom⟩
    ∃ ψ : (TopCat.of (ComplexPoint Pline)).singularCohomology (ModuleCat.of ℤ ℤ) ℤ
        (ModuleCat.of ℤ ℤ) 2 →+ ℤ,
      ∀ (Y : Over Base) [Smooth Y.hom] [IsProper Y.hom] (f : Pline ⟶ Y)
        (N : InvertibleSheaf Y.left),
        ψ (pull₂(Point.continuousMap f) c₁[Y, N]) =
          -((InvertibleSheaf.pullback f.left).obj N).eulerDegree ℂ := by
  let : (Pline).left.Over Base := ⟨(Pline).hom⟩
  have : SmoothOfRelativeDimension 1 (Pline).hom := by
    simpa using projective_space_smooth_relative_dimension 1
  have : Smooth (Pline).hom := SmoothOfRelativeDimension.smooth 1 _
  have : IsProjective (Pline).hom := ⟨⟨{
    ambientDimension := 1
    immersion := 𝟙 (Pline).left
    immersion_toBase := Category.id_comp _ }⟩⟩
  have : ConnectedSpace (Pline).left := projective_line_connected
  let : SecondCountableTopology (ComplexPoint Pline) :=
    generalAnalyticLineBundle_finite_type_second_countable Pline
  let c : AlgebraicTopology.Singular.Homology ℤ (TopCat.of (ComplexPoint Pline)) 2 :=
    Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class 1 Pline))
  let X := TopCat.of (ComplexPoint Pline)
  let ψ : X.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2 →+ ℤ :=
    { toFun := fun y => (X.singularKronecker ℤ 2 y).hom c
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun a b => by rw [map_add]; rfl }
  refine ⟨ψ, ?_⟩
  intro Y _ _ f N
  have h2 := algebraicLineBundleFirstChernClass_pullback_eq_neg_integralLine Y Pline f N
  have h4 : c₁[Pline, (InvertibleSheaf.pullback f.left).obj N] =
      -(cochainModelComparison ℤ X 2).hom (algebraicLineBundleFirstChernClass Pline 1
        ((InvertibleSheaf.pullback f.left).obj N)) :=
    (neg_neg _).symm.trans (congrArg Neg.neg h2.symm)
  refine (congrArg ψ ((analyticChern_pullback f N).trans h4)).trans ?_
  exact (map_neg ψ _).trans
    (congrArg Neg.neg (normalizedCurveDegree Pline ((InvertibleSheaf.pullback f.left).obj N)))

end HodgeAtoms
