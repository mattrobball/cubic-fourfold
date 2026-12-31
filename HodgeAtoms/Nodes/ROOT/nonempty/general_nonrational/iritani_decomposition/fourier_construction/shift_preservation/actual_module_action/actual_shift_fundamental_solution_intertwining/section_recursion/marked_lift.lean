module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.curve_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.curve_mark.api
public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open TauCeti.AlgebraicGeometry.Spaces
set_option quotPrecheck false
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] HasDerivedCategory.standard
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
local notation "SDM" X:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
local notation "S₀" => Spec (.of ℂ)
open Opposite
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
theorem seidelMarkedLift
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {D : PrestableTheory Y n β} (μ : D.CurveModel)
    (H : Grp (Over S₀)) (hH : IsSplitTorusOver H) [ModObj H.X Y.over]
    {m : ℕ} (act : TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin m)) ⟶ H) (i : Fin n) :
    let M := stableMapDMRealization Y n β
    let p : St M.X ⟶ St D.B := D.p
    let q : St D.C ⟶ St D.B := D.q
    let T := D.theory
    let ev : St M.X ⟶ St (schemeStack Y.scheme) := (stableMapMarkedEvaluationOver Y H hH n β act i).left
    let hS := (SDM S₀).isAlgebraicStack
    ∀ (Ob : RelativePerfectObstructionTheory M.toBase T.hM hS)
      (hf : M.toBase = p.vcomp T.b)
      (trans : StackCotangentTransitivityForComposite p T.b T.hM T.hB hS
        T.pot.presentation (hf ▸ Ob.presentation))
      (abs : StableMapAbsoluteObstructionTheory p T.b M.toBase hf T.hM T.hB hS T.pot Ob.presentation trans)
      (u₀ : DerivedCategory.Q.obj Ob.resolution ≅ abs.homotopyFiber.fiber)
      (_ : ∃ tr : (hf ▸ Ob.presentation : RelativeDmCotangentPresentation
        (p.vcomp T.b)).cotangentObject T.hM hS = Ob.presentation.cotangentObject T.hM hS,
        Ob.morphism = u₀.hom ≫ abs.morphism ≫ eqToHom tr)
      (e : ev ≫ schemeStackMap Y.structureMap ≅ M.toBase ≫ 𝟙 _),
    let π : (twoFibreProductStack p q).toSchPseudofunctor ⟶ (stableMapDMRealization Y n β).X.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.fst p q
    let ρ : (twoFibreProductStack p q).toSchPseudofunctor ⟶ D.C.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.snd p q
    let K := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap Y.structureMap)
      (SDM Y.scheme) (SDM S₀).isAlgebraicStack T.aS
    let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) T.hM T.hB T.a
    let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) T.hU T.hC T.a'
    let Z := K.cotangentObject (SDM Y.scheme) (SDM S₀).isAlgebraicStack
    let A := (dmStackDerivedPullback T.F (SDM Y.scheme) T.hU).obj Z
    let Lπ := dmStackDerivedPullback π T.hM T.hU
    let c := (RelativeDmCotangentDescent T.hM T.hU T.hB T.hC p ρ π q
      (twoFibreProductComm p q) I I').val
    let d := (RelativeDmCotangentDescent (SDM Y.scheme) T.hU (SDM S₀).isAlgebraicStack T.hC
      (schemeStackMap Y.structureMap) ρ T.F T.h T.eF K I').val
    ∀ (a : T.pot.presentation = I) (_ : IsIso c)
      (k : A ⟶ Lπ.obj (DerivedCategory.Q.obj T.pot.resolution)),
      k ≫ Lπ.map (T.pot.morphism ≫ eqToHom
        (congrArg (fun R => R.cotangentObject T.hM T.hB) a)) ≫ c = d →
    ∃ (σ : (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶ (twoFibreProductStack p q).toSchPseudofunctor)
    (r : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (stableMapDMRealization Y n β).X.toSchPseudofunctor)
      (G := (stableMapDMRealization Y n β).X.toSchPseudofunctor))
      (σ.vcomp (TauCeti.Stack.twoFiberProduct.fst p q))
      (Pseudofunctor.StrongTrans.id (stableMapDMRealization Y n β).X.toSchPseudofunctor))
    (θ : ev ≅ σ ≫ T.F),
    let j := (dmDerivedPullbackIdentityIso (stableMapDMRealization Y n β).X T.hM).symm.app
        ((dmStackDerivedPullback ev (SDM Y.scheme) T.hM).obj Z) ≪≫
      ((dmDerivedPullbackCompIso ev (Pseudofunctor.StrongTrans.id ((stableMapDMRealization Y n β).X.toSchPseudofunctor)) (SDM Y.scheme) T.hM T.hM).app Z).symm ≪≫
      (dmEtaleDerivedTwoMorphism (SDM Y.scheme) T.hM (Bicategory.leftUnitor ev ≪≫ θ)).app Z ≪≫
      (dmDerivedPullbackCompIso T.F σ (SDM Y.scheme) T.hU T.hM).app Z
    let G := dmStackDerivedPullback σ T.hU T.hM
    let u := (dmDerivedPullbackCompIso π σ T.hM T.hU T.hM).symm ≪≫
      dmEtaleDerivedTwoMorphism T.hM T.hM r ≪≫ dmDerivedPullbackIdentityIso _ T.hM
    (∀ (S : Scheme.{0}) (w : M.X.toSchPseudofunctor.obj ⟨op S⟩),
        μ.point D.p S (fib[σ,⟨op S⟩].obj w) ≫
          μ.familyMap (fib[D.p,⟨op S⟩].map ((r.hom.as.app ⟨op S⟩).toNatTrans.app w)) =
        (μ.family (fib[D.p,⟨op S⟩].obj w)).marking i) ∧
    ∃ v : (dmStackDerivedPullback ev (SDM Y.scheme) T.hM).obj Z ⟶ DerivedCategory.Q.obj Ob.resolution,
      v ≫ Ob.morphism = (RelativeDmCotangentDescent (SDM Y.scheme) T.hM hS hS
        (schemeStackMap Y.structureMap) M.toBase ev (𝟙 _) e K Ob.presentation).val ∧
      v ≫ u₀.hom ≫ abs.homotopyFiber.inclusion =
        j.hom ≫ G.map k ≫ u.hom.app (DerivedCategory.Q.obj T.pot.resolution) := by
  intro M p q T ev hS Ob hf trans abs u₀ hm e π ρ K I I' Z A Lπ c d a hc k hk
  obtain ⟨t,l,σ,r,v,coh,hmark⟩ := seidelCurveMark μ.toCurveStackModel D.p i
  obtain ⟨θ⟩ := seidelCurveEvaluation μ H hH act i σ r hmark
  refine ⟨σ,r,θ,?_⟩
  intro j G u
  refine ⟨hmark,seidelAbsoluteLift Ob abs u₀ hm (SDM Y.scheme) K ev e _ ?_⟩
  intro e'
  exact seidelMarkedSection p q T σ r t l ev θ e' (hf ▸ Ob.presentation) trans a hc k hk v coh
end HodgeAtoms
