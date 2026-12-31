module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.coefficient_map_core
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.affine_chart_ext
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.derivation_value.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.derivation_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.evaluation_sections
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



open MonoidalCategory Functor.LaxMonoidal
open TauCeti.SheafOfModules (ringCatSheaf)
set_option backward.isDefEq.respectTransparency false in
theorem traceKernel_subchart_contraction {S Y T : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    {X : AlgSpace.{u}} (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map b)
    (J : T.Modules) (hJ : J.IsQuasicoherent) (A : Charts X) :
    let RC : Sheaf (Et X) CommRingCat.{u+1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u+1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let M : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let N : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X T π J hJ
    let g := schemeChartToBase A (ofPresheafHom f.hom)
    ∀ {L B D : SheafOfModules.{u+1} (ringCatSheaf RC)}
      (e : L ⟶ M) (c : B ⟶ (ihom M).obj N) (j : D ⟶ N) (k : L ⊗ B ⟶ D),
      (e ⊗ₘ c) ≫ (ihom.ev M).app N = k ≫ j →
    ∀ (W : Y.Opens) (hw : ⊤ ≤ g ⁻¹ᵁ W) (x : Γ(Y,W))
      (a : L.val.obj (op A)) (v : B.val.obj (op A)),
      e.val.app (op A) a = ULift.up (g.pullbackSectionsLE Ω W ⊤ hw
        ((HodgeAtoms.schemeDifferentialPair q).2.d x)) →
      ULift.up (derivationValue q b X π f hf J hJ A (c.val.app (op A) v) W hw x) =
        j.val.app (op A) (k.val.app (op A)
          ((μ (SheafOfModules.forget (ringCatSheaf RC)) L B).app (op A)
            (a ⊗ₜ[RC.obj.obj (op A)] v))) := by
  intro RC Ω M N g L B D e c j k hk W hw x a v ha
  have hchart := chartEvaluation_on_sections e c j k hk A a v
  rw [ha] at hchart
  have hderiv := derivationValue_eq_ihomObjEquiv q b X π f hf J hJ A
    (c.val.app (op A) v) W hw x
  have hdx : ((Scheme.Modules.pullback g).obj Ω).val.map (homOfLE hw).op
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app Ω).app W
          ((HodgeAtoms.schemeDifferentialPair q).2.d x)) =
      g.pullbackSectionsLE Ω W ⊤ hw ((HodgeAtoms.schemeDifferentialPair q).2.d x) := by
    rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
    rfl
  rw [hderiv, ULift.up_down, hdx]
  exact hchart

end HodgeAtoms.Stack
