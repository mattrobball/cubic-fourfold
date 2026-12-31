module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_stable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_chart.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.differential_chart.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_stable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.flf_extension
open TauCeti.SheafOfModules (ringCatSheaf)
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))

local notation "Torus" => T(ℂ,1)
local notation "SpecC" => Spec (CommRingCat.of ℂ)
open MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open Limits
/-- If the sum of the selected marked cotangent arrows is invertible,
the ordinary eigenvector tests identify the action on the whole chart. -/
theorem fixedEvaluationSumIso {Y D : Scheme.{0}} {n : ℕ} (i : Fin n → (D ⟶ Y))
    (Ω : Y.Modules) (A : DifferentialStackModules (schemeStack Y))
    (Φ : ∀ m, (Scheme.Modules.pullback (i m)).obj Ω ⟶ (Scheme.Modules.pullback (i m)).obj Ω)
    (N : DifferentialStackModules (schemeStack D))
    (δ : ∀ m, (dmModulePullback (schemeStackMap (i m)) (schemeStack_isDeligneMumford Y)
        (schemeStack_isDeligneMumford D)).obj A ⟶ N)
    (E : A ≅ (normalChartEtaleModule Y).obj Ω) (α : N ⟶ N)
    (h : fixedEvaluationEigenTests i Ω A Φ N δ E α)
    (K : D.Modules) (τ : K ⟶ K)
    (l : ∀ m, K ⟶ (Scheme.Modules.pullback (i m)).obj Ω)
    (hl : ∀ m, τ ≫ l m ≫ Φ m = l m) :
    let T := normalChartEtaleModule D
    let C := fun m => dmModulePullback (schemeStackMap (i m)) (schemeStack_isDeligneMumford Y)
        (schemeStack_isDeligneMumford D)
    let U := fun m => (Scheme.Modules.pullback (i m)).obj Ω
    let J : ∀ m, (C m).obj A ≅ T.obj (U m) :=
      fun m => (C m).mapIso E ≪≫ ((bigJFixed_pullback_comparison (i m)).app Ω).symm
    let b := fun m => T.map (l m) ≫ (J m).inv ≫ δ m
    IsIso (∑ m, b m) → ∃ e : N ≅ T.obj K, α ≫ e.hom = e.hom ≫ T.map τ := by
  intro T C U J b hb
  have he (m : Fin n) : b m ≫ α = T.map τ ≫ b m := h m K (l m) τ (hl m)
  let e := asIso (∑ m, b m)
  have hw : e.hom ≫ α = T.map τ ≫ e.hom := by
    change (∑ m, b m) ≫ α = T.map τ ≫ ∑ m, b m
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun m _ => he m
  refine ⟨e.symm, ?_⟩
  change α ≫ e.inv = e.inv ≫ T.map τ
  rw [← cancel_epi e.hom, ← Category.assoc, hw, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Iso.hom_inv_id_assoc]

/-- The split cotangent comparison at the point two gives the prescribed
moving chart action with the second summand fixed. -/
theorem fixedSplitEvaluationChart
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : StackOver SpecC) (hX : IsDeligneMumford X.X)
    (act : DmStackGroupAction (G := (Torus).X) X.X X.toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (Torus).X X).X)
    (inc : StackOver.Hom (OnBase F) X)
    (D : SmoothProjectiveComplexVariety)
    (w : StackOver.Hom ⟨schemeStack D.scheme, schemeStackMap D.structureMap⟩ (OnBase F))
    (K R : D.scheme.Modules) (τ : K ⟶ K)
    (hK : SheafOfModules.isFiniteLocallyFree D.scheme.ringCatSheaf K)
    (hR : SheafOfModules.isFiniteLocallyFree D.scheme.ringCatSheaf R)
    (s : 𝟙_ (Over SpecC) ⟶ (Torus).X)
    (hs : (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
      (ClosedPointAction.baseIso.hom ≫ s) ⟨0⟩).val = 2)
    (hc : bigJFixedActionComparison F hF X hX act hTX inc D w (K ⊞ R)
      (biprod.map τ (𝟙 R)) s) :
    bigJFixedChartAction F hF X hX act hTX inc D w K τ := by
  have h := bigJFixed_monomial_chart F hF X hX act hTX inc D w _ _ s
    (bigJFixed_point_value s hs) hc
  apply bigJFixed_torus_chart F hF X hX act hTX inc D w K τ
  refine bigJFixed_chart_of_sequence F hF X hX act hTX inc D w K τ (K ⊞ R)
    (isFiniteLocallyFree_biprod _ hK hR) R biprod.inl inferInstance biprod.snd
    biprod.inl_snd (ShortComplex.Splitting.ofHasBinaryBiproduct K R).shortExact.exact
    (biprod.map τ (𝟙 R)) ?_ ?_ h
  · simp
  · simp

end HodgeAtoms
