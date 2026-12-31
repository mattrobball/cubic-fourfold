module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_geometric_euler
import HodgeAtoms.Nodes.«def».geometric_line_euler_class.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.naturality
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_line_singular_pullback_of_fiberwise
import TauCeti.Topology.VectorBundle.RestrictScalars
import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped Manifold ContDiff
attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The cochain model comparison of a pullback of an inverse-compared class is the TauCeti
singular pullback of the class. -/
@[blueprint "cochain_model_pullback_inv_apply"]
theorem cochainModelComparison_pullback_inv_apply
    {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {g : C(T, S)}
    (a : (TopCat.of S).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2) :
    (cochainModelComparison ℤ (TopCat.of T) 2).hom
        (cohomologyMap ℤ 2 (TopCat.ofHom g) ((cochainModelComparison ℤ (TopCat.of S) 2).inv a)) =
      @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ ℤ) ℤ _
        ModuleCat.Algebra.instLinear (ModuleCat.of ℤ ℤ) _ _ (TopCat.ofHom g) 2 a := by
  rw [integralCochainModelComparison_naturality,
    CategoryTheory.Iso.inv_hom_id_apply (cochainModelComparison ℤ (TopCat.of S) 2) a]

/-- The compared pullback of the negative integral first Chern class of `E` is the TauCeti
singular pullback of that class: the comparison step of the parent theorem, on its own. -/
@[blueprint "integral_line_pullback_aux_comparison"]
theorem integralLinePullback_aux_comparison
    {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {g : C(T, S)}
    {E : S → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] :
    (cochainModelComparison ℤ (TopCat.of T) 2).hom
        (cohomologyMap ℤ 2 (TopCat.ofHom g)
          ((cochainModelComparison ℤ (TopCat.of S) 2).inv
            (-integralLineFirstChernClass S ℂ E (Module.finrank_self ℂ)))) =
      @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ ℤ) ℤ _
        ModuleCat.Algebra.instLinear (ModuleCat.of ℤ ℤ) _ _ (TopCat.ofHom g) 2
        (-integralLineFirstChernClass S ℂ E (Module.finrank_self ℂ)) :=
  cochainModelComparison_pullback_inv_apply _

/-- The TauCeti singular pullback of the negative integral first Chern class of `E` is the
negative of that of `E'`: the negated singular-pullback step of the parent theorem. -/
@[blueprint "integral_line_pullback_aux_neg"]
theorem integralLinePullback_aux_neg
    {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {g : C(T, S)}
    {E : S → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    {E' : T → Type} [∀ x, AddCommGroup (E' x)] [∀ x, Module ℂ (E' x)]
    [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (Bundle.TotalSpace ℂ E')]
    [FiberBundle ℂ E'] [VectorBundle ℂ ℂ E']
    {e : ∀ x, E' x ≃L[ℂ] ((g : T → S) *ᵖ E) x}
    (hcont : Continuous (fun v : Bundle.TotalSpace ℂ E' =>
      Bundle.TotalSpace.mk' ℂ v.proj (e v.proj v.snd))) :
    @TopCat.singularCohomologyMap _ _ _ _ (ModuleCat.of ℤ ℤ) ℤ _
        ModuleCat.Algebra.instLinear (ModuleCat.of ℤ ℤ) _ _ (TopCat.ofHom g) 2
        (-integralLineFirstChernClass S ℂ E (Module.finrank_self ℂ)) =
      -integralLineFirstChernClass T ℂ E' (Module.finrank_self ℂ) := by
  have hS : integralLineFirstChernClass S ℂ E (Module.finrank_self ℂ) =
      singularCohomologyULiftEquiv ℤ (TopCat.of S) 2 (TauCeti.firstChernClass ℂ E) := by
    letI : NormedSpace ℝ ℂ := NormedSpace.restrictScalars ℝ ℂ ℂ
    letI (t : S) : Module ℝ (E t) := Module.restrictScalars ℝ ℂ (E t)
    letI : IsScalarTower ℝ ℂ ℂ := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    letI (t : S) : IsScalarTower ℝ ℂ (E t) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    rw [integralLineFirstChernClass_eq S ℂ E (Module.finrank_self ℂ),
      ← TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ)]
  refine Eq.trans (map_neg _ _) ?_
  refine Eq.trans (congrArg Neg.neg (congrArg _ hS)) ?_
  exact congrArg Neg.neg (integralLineFirstChernClass_singularMap_pullback_of_fiberwise hcont)

/-- Naturality of the integral first Chern class of a complex line bundle under a
fibrewise complex-linear isomorphism to a pullback bundle, continuous on total
spaces: the class of `E'` is the pullback along `g` of the class of `E`. -/
@[blueprint "integral_line_pullback_first_chern_class_of_fiberwise"]
theorem integralLineFirstChernClass_pullback_of_fiberwise
    {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {g : C(T, S)}
    {E : S → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]
    {E' : T → Type} [∀ x, AddCommGroup (E' x)] [∀ x, Module ℂ (E' x)]
    [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (Bundle.TotalSpace ℂ E')]
    [FiberBundle ℂ E'] [VectorBundle ℂ ℂ E']
    {e : ∀ x, E' x ≃L[ℂ] ((g : T → S) *ᵖ E) x}
    (hcont : Continuous (fun v : Bundle.TotalSpace ℂ E' =>
      Bundle.TotalSpace.mk' ℂ v.proj (e v.proj v.snd))) :
    (cochainModelComparison ℤ (TopCat.of T) 2).hom
        (cohomologyMap ℤ 2 (TopCat.ofHom g)
          ((cochainModelComparison ℤ (TopCat.of S) 2).inv
            (-integralLineFirstChernClass S ℂ E (Module.finrank_self ℂ)))) =
      -integralLineFirstChernClass T ℂ E' (Module.finrank_self ℂ) :=
  Eq.trans integralLinePullback_aux_comparison (integralLinePullback_aux_neg hcont)
/-- TauCeti's first Chern class of a complex line bundle is the Euler class of its
complex orientation reindexed along any proof of `2 * finrank ℂ ℂ = 1 + 1`: the
Euler-class identification step of the parent theorem, on its own. -/
@[blueprint "integral_line_pullback_aux_euler"]
theorem integralLinePullback_aux_euler
    {S : Type} [TopologicalSpace S]
    {E : S → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    {h : 2 * Module.finrank ℂ ℂ = 1 + 1} :
    TauCeti.firstChernClass ℂ E =
      ((TauCeti.VectorBundleOrientation.complex ℂ E).reindex (finCongr h)).eulerClass
        Complex.finrank_real_complex := by
  rw [TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ),
    TauCeti.lineFirstChernClass_def, TauCeti.complexEulerClass_def]

/-- The homology functor applied to the ULift singular cochain isomorphism sends the
Euler class of a complex line bundle (complex orientation, reindexed along any proof
of `2 * finrank ℂ ℂ = 1 + 1`) to the first Chern class of the bundle under the ULift
coefficient equivalence: the ULift-translation step of the parent theorem, on its
own. -/
@[blueprint "integral_line_pullback_aux_ulift"]
theorem integralLinePullback_aux_ulift
    {S : Type} [TopologicalSpace S]
    {E : S → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
    [∀ x, Module ℝ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace ℂ E)]
    [FiberBundle ℂ E] [VectorBundle ℂ ℂ E] [VectorBundle ℝ ℂ E]
    {h : 2 * Module.finrank ℂ ℂ = 1 + 1} :
    ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℤ (TopCat.of S)).1).hom
      (((TauCeti.VectorBundleOrientation.complex ℂ E).reindex (finCongr h)).eulerClass
        Complex.finrank_real_complex) =
      singularCohomologyULiftEquiv ℤ (TopCat.of S) 2 (TauCeti.firstChernClass ℂ E) := by
  rw [← integralLinePullback_aux_euler (E := E)]
  have key : ∀ a : (TopCat.of S).singularCohomology (ModuleCat.of ℤ (ULift ℤ)) ℤ
        (ModuleCat.of ℤ (ULift ℤ)) 2,
      ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℕ) 2).mapIso
          (singularCochainULiftIso ℤ (TopCat.of S)).1).hom a =
        singularCohomologyULiftEquiv ℤ (TopCat.of S) 2 a := by
    intro a
    rw [singularCohomologyULiftEquiv_apply, CategoryTheory.Functor.mapIso_hom,
      HomologicalComplex.homologyFunctor_map]
  exact key _

/-- The compared algebraic first Chern class of a pulled-back line bundle on a smooth
projective curve is the negative of the integral first Chern class of its
analytification. No smoothness on the target is used. -/
@[blueprint "ulift_equiv_first_chern_class_eq_euler"]
theorem algebraicLineBundleFirstChernClass_pullback_eq_neg_integralLine
    (Y : Over (Spec (CommRingCat.of ℂ))) [IsProper Y.hom]
    (C : Over (Spec (CommRingCat.of ℂ)))
    [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom]
    [T2Space (ComplexPoint C)] [SecondCountableTopology (ComplexPoint C)]
    (f : C ⟶ Y)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    (cochainModelComparison ℤ (TopCat.of (ComplexPoint C)) 2).hom
        (algebraicLineBundleFirstChernClass C 1
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)) =
      -integralLineFirstChernClass (ComplexPoint C) ℂ
        (generalAnalyticLineBundle C
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber
        (Module.finrank_self ℂ) := by
  classical
  let Ls := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L
  let Z := generalAnalyticLineBundle C Ls
  letI : Z.IsContMDiff 𝓘(ℂ, Fin 1 → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic C Ls).1 1
  letI instModR : ∀ x : ComplexPoint C, Module ℝ (Z.Fiber x) :=
    fun x => Module.restrictScalars ℝ ℂ (Z.Fiber x)
  letI instTower : ∀ x : ComplexPoint C, IsScalarTower ℝ ℂ (Z.Fiber x) :=
    fun x => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI instVecR : VectorBundle ℝ ℂ Z.Fiber :=
    VectorBundle.restrictScalars ℝ ℂ ℂ Z.Fiber
  haveI : CompactSpace (ComplexPoint C) :=
    AlgebraicGeometry.IsProjective.complexPoint_compactSpace
  have halg : algebraicLineBundleFirstChernClass C 1 Ls =
      integralFirstChernClass 1 (ComplexPoint C) Z.Fiber :=
    algebraicLineBundleFirstChernClass_eq_integralFirstChernClass C 1 Ls
  have hC1 := complexLineBundleC1_eq_geometricEuler 1 (ComplexPoint C) Z.Fiber
  rw [halg, hC1, geometricLineEulerClass_def]

end HodgeAtoms
