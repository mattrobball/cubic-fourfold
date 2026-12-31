module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import Mathlib.Algebra.Category.ModuleCat.Ulift
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_restriction_comparison_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_restriction_qc
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The restriction comparison has underlying sheaf data: the scheme pullback is quasi-coherent,
and on each scheme object the restricted realization is quasi-coherent and isomorphic, object by
object, to the lifted global sections of the pulled-back module. -/
@[blueprint "etale_module_restriction_comparison_data"]
theorem etaleModuleRestrictionComparisonData (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let gT : S.StrongTrans (schemeStack Z).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom g.hom
    let R_sheaf : Sheaf (schemeObjectSite S) RingCat.{u + 1} :=
      ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩
    let M := etaleModuleRealization X Z g N hN
    ∀ (V : InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)),
      let fV := schemeChartToBase V gT
      let NV := (Scheme.Modules.pullback fV).obj N
      let hW (W : Over V) : W.left.U ⟶ V.U :=
        AlgSpace.ofScheme.preimage (W.left.chart.inv ≫ W.hom.hom.φ ≫ V.chart.hom)
      let NW (W : Over V) : W.left.U.Modules :=
        (Scheme.Modules.pullback (hW W)).obj NV
      let NV_mod (W : Over V) :
          ModuleCat.{u} (((R_sheaf.over V).obj).obj (Opposite.op W)) :=
        (ModuleCat.restrictScalars
          ((representedGlobalSectionsEvaluation W.left.U).toRingHom.comp
            (globalFunctionsMap W.left.chart.inv.hom))).obj
          ((NW W).val.obj (Opposite.op ⊤))
      ∃ (hNV : NV.IsQuasicoherent)
        (NV_sheaf : SheafOfModules.{u + 1} (R_sheaf.over V))
        (eV : M.over V ≅ NV_sheaf)
        (eW : ∀ (W : Over V),
          NV_sheaf.val.obj (Opposite.op W) ≅
            (ModuleCat.uliftFunctor.{u + 1, u}
              (((R_sheaf.over V).obj).obj (Opposite.op W))).obj (NV_mod W)),
        (SheafOfModules.isQuasicoherent (R_sheaf.over V)) (M.over V) := by
  dsimp only
  intro V
  obtain ⟨NV_sheaf, eV, eW, _hsec⟩ :=
    etaleModuleRestrictionComparisonSections X Z g N hN V
  haveI : N.IsQuasicoherent := hN
  exact ⟨inferInstance, NV_sheaf, eV, eW,
    etaleModuleRealizationOverIsQuasicoherent X Z g N hN V⟩

end HodgeAtoms.Stack
