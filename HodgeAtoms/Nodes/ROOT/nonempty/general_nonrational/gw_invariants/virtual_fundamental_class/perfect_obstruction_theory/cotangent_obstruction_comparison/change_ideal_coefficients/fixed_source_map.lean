module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.coefficient_map


public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)

open Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

/-- A map of pulled-back kernel modules acts on chart derivations by
postcomposition, evaluated on every section of the pulled-back differentials. -/
theorem fixedSourceChartCoefficientModule_map
    {S Y T T₁ T₂ : Scheme.{u}} (y : Y ⟶ S) [Smooth y]
    (b₂' : T₂ ⟶ S) (b₁' : T₁ ⟶ S) (i₂ : T ⟶ T₂) (i₁ : T ⟶ T₁)
    (X : AlgSpace.{u}) (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf₂ : f ≫ AlgSpace.ofScheme.map y = π ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂'))
    (hf₁ : f ≫ AlgSpace.ofScheme.map y = π ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁')) :
  let T_sch := T
  let J₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
  let J₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
  let hJ₂ := Scheme.Modules.isQuasicoherent_pullback i₂ i₂.ker.sheaf
  let hJ₁ := Scheme.Modules.isQuasicoherent_pullback i₁ i₁.ker.sheaf
  let F₂ := (SheafOfModules.toSheaf (O X)).obj
    (fixedSourceChartCoefficientModule i₂ b₂' y X π f hf₂)
  let F₁ := (SheafOfModules.toSheaf (O X)).obj
    (fixedSourceChartCoefficientModule i₁ b₁' y X π f hf₁)
  ∀ v : J₂ ⟶ J₁,
  let Ω := (HodgeAtoms.schemeDifferentialPair y).1
  let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
    ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
      (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
  let ΩX : SheafOfModules.{u + 1} (ringCatSheaf OS) :=
    quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent y)
  let K₂ : SheafOfModules.{u + 1} (ringCatSheaf OS) :=
    quasiCoherentPullback X T_sch π J₂ hJ₂
  let K₁ : SheafOfModules.{u + 1} (ringCatSheaf OS) :=
    quasiCoherentPullback X T_sch π J₁ hJ₁
  let ChartsX := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)
  ∃ φ : F₂ ⟶ F₁,
    ∀ (V : ChartsX) (D : F₂.obj.obj (op V)) (x : ΩX.val.obj (op V)),
      let tv := schemeChartToBase V (algebraicSpaceStackMap π)
      let eval := (SheafOfModules.ihomObjEquiv (R := OS) ΩX K₂ V D).val.app
        (op (Over.mk (𝟙 V)))
      let evalNew := (SheafOfModules.ihomObjEquiv (R := OS) ΩX K₁ V
        (φ.hom.app (op V) D)).val.app (op (Over.mk (𝟙 V)))
      evalNew x = ULift.up (((Scheme.Modules.pullback tv).map v).app ⊤ (eval x).down) := by
  intro T_sch J₂ J₁ hJ₂ hJ₁ F₂ F₁ v
  exact fixedSourceObstructionChangeIdealCoefficientMap y b₂' b₁' i₂ i₁ J₂ hJ₂ J₁ hJ₁ π f hf₂ hf₁ v

end HodgeAtoms.Stack
