module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data.coefficient_map_core
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic
import StacksFrontier.AlgebraicGeometry.Modules.QuasicoherentPullbackScheme

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.affine_chart_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pullback_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.derivation_value.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.derivation_value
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




/-- The derivation value of a restricted coefficient section on a subchart is
evaluation of the internal-Hom section on the pulled-back universal differential. -/
theorem traceKernel_affine_coefficient_key {S Y T : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    {X : AlgSpace.{u}} (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map q = π ≫ AlgSpace.ofScheme.map b)
    (J : T.Modules) (hJ : J.IsQuasicoherent) (A : Charts X) :

    let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨_, (Presheaf.isSheaf_iff_isSheaf_comp _ _
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let Mcoef : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      coefficientSheaf q b J hJ X (π ≫ AlgSpace.ofScheme.map b) π rfl f hf
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let N : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      quasiCoherentPullback X Y f Ω
        (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let K : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf OS) :=
      quasiCoherentPullback X T π J hJ
    ∀ (B : Charts X) (m : B ⟶ A) (W : Y.Opens)
      (hw : ⊤ ≤ (schemeChartToBase B (ofPresheafHom f.hom)) ⁻¹ᵁ W) (x : Γ(Y,W))
      (D : Mcoef.val.obj (op A)),
    ((SheafOfModules.ihomObjEquiv (R := OS) N K A D).val.app
      (op (Over.mk m)) (ULift.up ((schemeChartToBase B (ofPresheafHom f.hom)).pullbackSectionsLE
        Ω W ⊤ hw ((HodgeAtoms.schemeDifferentialPair q).2.d x)))).down =
    derivationValue q b X π f hf J hJ B (Mcoef.val.map m.op D) W hw x := by
  intro OS Mcoef Ω N K B m W hw x D
  have hmap := SheafOfModules.ihomObjEquiv_map_app N K D m (𝟙 B)
    (ULift.up (((Scheme.Modules.pullback (schemeChartToBase B (ofPresheafHom f.hom))).obj Ω).presheaf.map
      (homOfLE hw).op
      ((((Scheme.Modules.pullbackPushforwardAdjunction
        (schemeChartToBase B (ofPresheafHom f.hom))).unit.app Ω).app W
        ((HodgeAtoms.schemeDifferentialPair q).2.d x)))))
  have hderiv := derivationValue_eq_ihomObjEquiv q b X π f hf J hJ B
    (Mcoef.val.map m.op D) W hw x
  rw [Category.id_comp] at hmap
  erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
  exact (congrArg ULift.down hmap).symm.trans hderiv.symm

end HodgeAtoms.Stack
