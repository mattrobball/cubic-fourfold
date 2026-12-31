module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.coefficient_map_core
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.evaluation_sections
public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false


local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (Et X) RingCat)


open MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false

open scoped TensorProduct

/-- The transpose of a module map evaluated at one acts on sections by the map itself. -/
theorem traceKernel_chart_curry_value
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}} {M N : SheafOfModules.{u} (ringCatSheaf R)}
    (φ : M ⟶ N) (U : C) (x : M.val.obj (op U)) :
    let σ := curry ((ρ_ M).hom ≫ φ)
    (M.ihomObjEquiv N U (σ.val.app (op U) (1 : R.obj.obj (op U)))).val.app
      (op (Over.mk (𝟙 U))) x = φ.val.app (op U) x := by
  intro σ
  let F := SheafOfModules.forget (ringCatSheaf R)
  have hs : (𝟙 M ⊗ₘ σ) ≫ (ihom.ev M).app N = ((ρ_ M).hom ≫ φ) ≫ 𝟙 N := by
    rw [id_tensorHom, Category.comp_id, ← uncurry_eq]
    exact uncurry_curry _
  have h := chartEvaluation_on_sections (𝟙 M) σ (𝟙 N) _ hs U x (1 : R.obj.obj (op U))
  refine h.trans (congrArg (φ.val.app (op U)) ?_)
  have hr := Functor.LaxMonoidal.right_unitality F M
  dsimp only [F] at hr
  rw [TauCeti.SheafOfModules.forget_ε, whiskerLeft_id, Category.id_comp] at hr
  have he := congrArg (fun k => k.app (op U) (x ⊗ₜ[R.obj.obj (op U)] (1 : R.obj.obj (op U)))) hr
  exact he.symm.trans (one_smul _ x)

/-- On the whole chart, the scheme map associated to the curried section is
the original map on chart sections. -/
theorem traceKernel_chart_curry_top {T T' B Y : Scheme.{u}} (i : T ⟶ T') (b' : T' ⟶ B)
    (q : Y ⟶ B) {X : AlgSpace.{u}} (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    (J : T.Modules) (hJ : J.IsQuasicoherent) (A : Charts X) :
    let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let Ω : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X Y f
      (schemeDifferentialPair q).1 (schemeDifferentialPair_isQuasicoherent q)
    let M : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X T π J hJ
    ∀ (φ : Ω ⟶ M) (x : Ω.val.obj (op A)),
    let σ := curry ((ρ_ Ω).hom ≫ φ)
    (coefficientChartEquiv q (i ≫ b') J hJ X (π ≫ AlgSpace.ofScheme.map (i ≫ b')) π rfl f hf A
      (σ.val.app (op A) (1 : RC.obj.obj (op A)))).app ⊤ x.down =
      (φ.val.app (op A) x).down := by
  intro RC Ω M φ x σ
  exact (coefficientChartEquiv_eval_id i b' q π f hf J hJ A _ x).symm.trans
    (congrArg ULift.down (traceKernel_chart_curry_value φ A x))

end HodgeAtoms.Stack
