module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_tests.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.etale_detect
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.detection_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.module_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.realization_sum
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "D[" X "]" => schemeStack_isDeligneMumford X
local notation "Z[" X "]" => normalChartEtaleModule X
local notation "P[" f "]" => Scheme.Modules.pullback f
local notation "C[" f "]" => bigJFixed_pullback_comparison f
local notation "U[" f "," X "," Y "]" => dmModulePullback (schemeStackMap f) D[Y] D[X]

open MonoidalCategory
attribute [local instance] smallEtaleHasDerivedCategory
local notation "S" => Spec (CommRingCat.of ℂ)

theorem seidelDetectionCriterion {Y : Scheme.{0}} (F : SmoothProjectiveComplexVariety)
    (M : StackOver S) (hM : IsDeligneMumford M.X)
    (G : StackOver S) (hG : IsDeligneMumford G.X)
    (f : Fin 2 → StackInGroupoids.Hom M.X (schemeStack Y))
    (w : StackInGroupoids.Hom (schemeStack F.scheme) G.X) (inc : StackInGroupoids.Hom G.X M.X)
    (i : Fin 2 → (F.scheme ⟶ Y)) (hi : ∀ m, w.vcomp (inc.vcomp (f m)) = schemeStackMap (i m))
    (Ω : Y.Modules) (K : FiniteLocallyFreeSheaf F.scheme) (l : ∀ m, K.obj ⟶ P[i m].obj Ω)
    (A : DifferentialStackModules (schemeStack Y))
    (Ob : RelativePerfectObstructionTheory M.toBase hM D[S].isAlgebraicStack)
    {r₁ r₀ : ℕ} (hr : Ob.HasRanks r₁ r₀)
    (hk : (r₀ : ℤ) - r₁ = K.rank (genericPoint F.scheme))
    (hpt : ∀ x : ComplexPoint F.over, Limits.IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj
      ((dmStackDerivedPullback ((schemeStackMap (show S ⟶ F.scheme from x.left)).vcomp
        (w.vcomp inc)) hM D[S]).obj (DerivedCategory.Q.obj Ob.resolution)))) :
    let B := dmBaseDifferentials hM M.toBase
    ∀ (df : ∀ m, (dmModulePullback (f m) D[Y] hM).obj A ⟶ B),
    (∀ pt : ComplexPoint F.over,
      let x : S ⟶ F.scheme := pt.left
      let p := (schemeStackMap x).vcomp (w.vcomp inc)
      ∃ (V : Scheme.{0}) (c : V ⟶ Y) (z : Fin 2 → (S ⟶ V)),
        (∀ m, x ≫ i m = z m ≫ c) ∧ seidelEvaluationTests Ω i K.obj l x c z ∧
        ∀ u : U[c,V,Y].obj A ⟶ Z[V].obj (𝟙_ V.Modules),
        ∃ ψ : (dmModulePullback p hM D[S]).obj B ⟶ Z[S].obj (𝟙_ (S).Modules),
        ∀ m (j : StackInGroupoids.Hom (schemeStack S) (schemeStack Y))
          (e : j = p.vcomp (f m)) (h : j = (schemeStackMap (z m)).vcomp (schemeStackMap c)),
          (dmModulePullbackCongr D[Y] D[S] e).hom.app A ≫
            (dmModulePullbackComp p (f m) D[S] hM D[Y]).inv.app A ≫
            (dmModulePullback p hM D[S]).map (df m) ≫ ψ =
          (dmModulePullbackCongr D[Y] D[S] h).hom.app A ≫
            (dmModulePullbackComp (schemeStackMap (z m)) (schemeStackMap c) D[S] D[V] D[Y]).inv.app A ≫
            U[z m,S,V].map u ≫ C[z m].inv.app (𝟙_ V.Modules) ≫
            Z[S].map (Scheme.Modules.pullbackObjUnitIso (z m)).hom) →
    HasMarkedCotangentIso hG hM f w inc i hi Ω K.obj l A B df := by
  intro B df test
  obtain ⟨M₁,M₀,d,h₁,h₀,hd,a,b,⟨q⟩⟩ := seidelDetectionPresentation F M hM G hG w inc Ob hr hpt
  refine HasMarkedCotangentIso.intro hG hM f w inc i hi Ω K.obj l A B df ?_
  intro hY hD ξ H Z₀ ρ δ U₀ J Dp b₀
  refine seidelEtaleDetect F d h₁ h₀ hd a b K hk q _ ?_
  intro pt φ
  let x : S ⟶ F.scheme := pt.left
  let p := (schemeStackMap x).vcomp (w.vcomp inc)
  obtain ⟨V,c,z,h,tests,lift⟩ := test pt
  obtain ⟨y,hy⟩ := tests.apply h φ
  let u := U[c,V,Y].map ξ.hom ≫ C[c].inv.app Ω ≫ Z[V].map y
  obtain ⟨ψ,hψ⟩ := lift u
  let R := U[x,S,F.scheme]
  let ψ' := R.map ((dmModulePullbackComp w inc hD hG hM).hom.app B) ≫
    (dmModulePullbackComp (schemeStackMap x) (w.vcomp inc) D[S] hD hM).hom.app B ≫ ψ
  have hx := fun m => schemeStackMap_comp_eq x (i m)
  have hz := fun m => (congrArg schemeStackMap (h m)).trans (schemeStackMap_comp_eq (z m) c)
  refine ⟨ψ', seidelRealizationSum x i z c h Ω ξ hx hz K.obj l _ Dp ψ' y φ hy ?_⟩
  intro m
  have he : schemeStackMap (x ≫ i m) = p.vcomp (f m) := by
    dsimp only [p]
    rw [strongTrans_vcomp_assoc, strongTrans_vcomp_assoc w inc, hi, hx]
  have hm := seidelModulePoint D[S] hD hG hM hY (schemeStackMap x) w inc (f m)
    (hi m) (hx m) he (df m)
  have ha := congrArg (fun t => t ≫ ψ) hm
  simp only [Category.assoc] at ha
  exact ha.trans (hψ m _ he (hz m))
end HodgeAtoms
