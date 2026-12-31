module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness_rawQ
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import TauCeti.CategoryTheory.Linear.FullyFaithful
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- Every rational singular cohomology group of the analytic complex points of a smooth, proper,
nonempty projective scheme over `ℂ` is finite dimensional over `ℚ`. The group is the actual
`TauCeti.singularCohomologyFunctor` object for those complex points. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.degreewise_betti_finite_dimensional"]
theorem finiteDimensional_smoothProjectiveRationalBetti
    (X : Over (Spec ↧ℂ))
    [IsProper X.hom] [IsProjective X.hom] [Smooth X.hom]
    (hX : Nonempty X.left) (k : ℕ) :
    FiniteDimensional ℚ ((TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℚ (ULift.{u} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{u} ℚ)) k).obj
        (Opposite.op (TopCat.of (ComplexPoint X)))) := by
  classical
  let T : TopCat.{0} := TopCat.of (ComplexPoint X)
  let F : ModuleCat.{0} ℚ ⥤ ModuleCat.{u} ℚ := ModuleCat.uliftFunctor.{u, 0} ℚ
  have hF : ∀ J : Type, Limits.PreservesColimitsOfShape (Discrete J) F := by
    intro J
    let iso : forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0} ⋙ AddCommGrpCat.uliftFunctor.{u, 0} ≅
        F ⋙ forget₂ (ModuleCat.{u} ℚ) AddCommGrpCat.{u} :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
    have : Limits.PreservesColimitsOfShape (Discrete J)
        (F ⋙ forget₂ (ModuleCat.{u} ℚ) AddCommGrpCat.{u}) :=
      Limits.preservesColimitsOfShape_of_natIso iso
    exact Limits.preservesColimitsOfShape_of_reflects_of_preserves F
      (forget₂ (ModuleCat.{u} ℚ) AddCommGrpCat.{u})
  have hHom : Module.Finite ℚ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj
        (ModuleCat.of ℚ ℚ)).obj T) :=
    finiteDimensional_singularHomology_smoothProjectiveComplexPoint_rawQ X k
  have hCoh : Module.Finite ℚ
      (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) :=
    (T.finite_singularCohomology_iff k).mpr hHom
  let eChain := (F.singularChainComplexFunctorObjCompMapIso (ModuleCat.of ℚ ℚ)).app T
  have e : ((TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℚ (ULift.{u} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{u} ℚ)) k).obj (Opposite.op T)) ≃ₗ[ℚ]
      ULift.{u} (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k) := by
    let C0 : ChainComplex (ModuleCat.{0} ℚ) ℕ :=
      ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ ℚ)).obj T
    let Cu : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
      (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj C0
    let D0 : CochainComplex (ModuleCat.{0} ℚ) ℕ :=
      T.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)
    let E : CochainComplex (ModuleCat.{u} ℚ) ℕ :=
      ChainComplex.linearYonedaObj Cu ℚ (F.obj (ModuleCat.of ℚ ℚ))
    let eInput := (TauCeti.ChainComplex.linearYonedaFunctor ℚ
      (F.obj (ModuleCat.of ℚ ℚ))).mapIso eChain.op
    let eC : ∀ i, ULift.{u} (C0.X i ⟶ ModuleCat.of ℚ ℚ) ≃ₗ[ℚ]
        (Cu.X i ⟶ F.obj (ModuleCat.of ℚ ℚ)) := fun i =>
      (ULift.moduleEquiv (R := ℚ)).trans (F.homLinearEquiv ℚ (C0.X i) (ModuleCat.of ℚ ℚ))
    have heC : ∀ i (y : ULift.{u} (C0.X i ⟶ ModuleCat.of ℚ ℚ)), eC i y = F.map y.down := by
      intro i y
      simp only [eC, LinearEquiv.trans_apply, ULift.moduleEquiv_apply]
      exact Functor.homLinearEquiv_apply ℚ F y.down
    have hFd : ∀ {A B : ModuleCat.{0} ℚ} (f : A ⟶ B) (y : F.obj A),
        (F.map f y).down = f y.down := by
      intro A B f y
      simp only [F, ModuleCat.uliftFunctor_map]
      rfl
    let eF : (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj D0 ≅ E :=
      HomologicalComplex.Hom.isoOfComponents
        (fun i => (eC i).toModuleIso)
        (by
          intro i j _
          ext x
          have hE : ∀ y : Cu.X i ⟶ F.obj (ModuleCat.of ℚ ℚ), E.d i j y = Cu.d j i ≫ y :=
            fun y => TauCeti.ChainComplex.linearYonedaObj_d_apply (k := ℚ)
              (Y := F.obj (ModuleCat.of ℚ ℚ)) (X := Cu) i j y
          have h0 : ∀ y : C0.X i ⟶ ModuleCat.of ℚ ℚ, D0.d i j y = C0.d j i ≫ y :=
            fun y => TauCeti.ChainComplex.linearYonedaObj_d_apply (k := ℚ)
              (Y := ModuleCat.of ℚ ℚ) (X := C0) i j y
          refine (ModuleCat.comp_apply _ _ x).trans
            (Eq.trans ?_ (ModuleCat.comp_apply _ _ x).symm)
          let x' : ULift.{u} (C0.X i ⟶ ModuleCat.of ℚ ℚ) := x
          change E.d i j (eC i x') = eC j (F.map (D0.d i j) x)
          exact (hE _).trans <|
            (congrArg (Cu.d j i ≫ ·) (heC i x')).trans <|
            (F.map_comp _ _).symm.trans <|
            (congrArg F.map (h0 x'.down).symm).trans <|
            (congrArg F.map (hFd (D0.d i j) x).symm).trans (heC j _).symm)
    let eH := (Functor.mapHomologicalComplexCompHomologyFunctorIso F (ComplexShape.up ℕ) k).app D0
    exact (HomologicalComplex.homologyMapIso eInput k ≪≫
      (HomologicalComplex.homologyMapIso eF k).symm ≪≫ eH).toLinearEquiv
  have : Module.Finite ℚ
      (ULift.{u} (T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k)) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := ℚ)).symm
  exact Module.Finite.equiv e.symm

end HodgeAtoms

end
