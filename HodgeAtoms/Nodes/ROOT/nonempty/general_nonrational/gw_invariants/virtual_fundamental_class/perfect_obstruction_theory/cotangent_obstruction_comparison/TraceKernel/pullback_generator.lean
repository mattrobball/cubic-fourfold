module
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.open_chart_value
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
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

/-- The inverse section comparison sends iterated restriction of a generator
to its direct pullback. -/
theorem traceKernel_pullback_generator {S V : Scheme.{u}} (g : V ⟶ S) (N : S.Modules)
    (W : Over V) (f : W.left ⟶ S) (hf : W.hom ≫ g = f)
    (U : S.Opens) (B : V.Opens) (hB : B ≤ g ⁻¹ᵁ U)
    (hW : ⊤ ≤ W.hom ⁻¹ᵁ B) (s : Γ(N,U)) :
    let E := (Scheme.Modules.sectionsLinearEquiv
      ((Scheme.Modules.pullbackCongr hf).app N).symm ⊤).trans
      (Scheme.Modules.bigSectionsPullbackEquiv g N W)
    let h : ⊤ ≤ f ⁻¹ᵁ U := by
      rw [← hf]
      exact hW.trans (Set.preimage_mono hB)
    E.symm (W.hom.pullbackSectionsLE ((Scheme.Modules.pullback g).obj N) B ⊤ hW
      (g.pullbackSectionsLE N U B hB s)) = f.pullbackSectionsLE N U ⊤ h s := by
  intro E h
  change (Scheme.Modules.sectionsLinearEquiv
      ((Scheme.Modules.pullbackCongr hf).app N).symm ⊤).symm
    ((Scheme.Modules.bigSectionsPullbackEquiv g N W).symm
      (W.hom.pullbackSectionsLE ((Scheme.Modules.pullback g).obj N) B ⊤ hW
        (g.pullbackSectionsLE N U B hB s))) = _
  rw [Scheme.Modules.bigSectionsPullbackEquiv_symm_apply,
    Scheme.Modules.sectionsLinearEquiv_symm_apply, Iso.symm_inv, Iso.app_hom,
    Scheme.Hom.pullbackSectionsLE_comp_hom]
  exact Scheme.Hom.pullbackSectionsLE_congr _ _ _ _ _ hf s

variable {S Y T : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    (J : T.Modules) (hJ : J.IsQuasicoherent)
    (X : AlgSpace.{u}) (bX : X ⟶ AlgSpace.ofScheme.obj S)
    (π : X ⟶ AlgSpace.ofScheme.obj T) (hπ : π ≫ AlgSpace.ofScheme.map b = bX)
    (f : X ⟶ AlgSpace.ofScheme.obj Y) (hf : f ≫ AlgSpace.ofScheme.map q = bX)

/-- Reduce the chart equation on a pulled generator to the same generator on each subchart. -/
theorem traceKernel_chart_value_goal (U : Charts X) :
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let fStrong := HodgeAtoms.Stack.ofPresheafHom f.hom
    let πStrong := HodgeAtoms.Stack.ofPresheafHom π.hom
    let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let M : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent q)
    let N : SheafOfModules.{u+1} (ringCatSheaf RC) := quasiCoherentPullback X T π J hJ
    let fU := schemeChartToBase U fStrong
    let πU := schemeChartToBase U πStrong
    let D : Over U → Over U.U :=
      fun Wt => Over.mk (AlgSpace.ofScheme.preimage
        (Wt.left.chart.inv ≫ Wt.hom.hom.φ ≫ U.chart.hom))
    let G : ∀ Wt : Over U,
        Γ((Scheme.Modules.pullback (schemeChartToBase Wt.left πStrong)).obj J, ⊤)
          ≃ₗ[Γ(Wt.left.U, ⊤)]
          Γ((Scheme.Modules.pullback (D Wt).hom).obj
            ((Scheme.Modules.pullback πU).obj J), ⊤) :=
      fun Wt => (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
        ((Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility _ T (op U) (op Wt.left)
            Wt.hom.op πStrong)).app J).symm ⊤).trans
        (Scheme.Modules.bigSectionsPullbackEquiv πU J (D Wt))
    ∀ (l : M ⟶ N),
      let σ := curry ((ρ_ M).hom ≫ l)
      let φ := coefficientChartEquiv q b J hJ X bX π hπ f hf U
        (σ.val.app (op U) (1 : RC.obj.obj (op U)))
      ∀ (Q : U.U.Modules) (c : (Scheme.Modules.pullback πU).obj J ⟶ Q)
        (A : Y.Opens) (V : U.U.Opens) (hV : V ≤ fU ⁻¹ᵁ A) (x : Γ(Ω,A)) (y : Γ(Q,V)),
      (∀ (W : Over U) (_aff : IsAffine (D W).left) (h : ⊤ ≤ (D W).hom ⁻¹ᵁ V),
        let fW := schemeChartToBase W.left fStrong
        let hfW : ⊤ ≤ fW ⁻¹ᵁ A := by
          dsimp only [fW]
          rw [← chartRealizationRestrictionBaseCompatibility _ Y (op U) (op W.left)
            W.hom.op fStrong]
          exact h.trans (Set.preimage_mono hV)
        let z := fW.pullbackSectionsLE Ω A ⊤ hfW x
        (D W).hom.pullbackSectionsLE Q V ⊤ h y =
          ((Scheme.Modules.pullback (D W).hom).map c).app ⊤
            (G W ((l.val.app (op W.left) (ULift.up z)).down))) →
      y = (φ ≫ c).app V (fU.pullbackSectionsLE Ω A V hV x) := by
  intro Ω fStrong πStrong RC M N fU πU D G l σ φ Q c A V hV x y hy
  refine traceKernel_open_chart_value q b J hJ X bX π hπ f hf U l Q c V _ y ?_
  intro W aff h z
  have he := traceKernel_pullback_generator fU Ω (D W) (schemeChartToBase W.left fStrong)
    (chartRealizationRestrictionBaseCompatibility _ Y (op U) (op W.left) W.hom.op fStrong)
    A V hV h x
  refine (hy W aff h).trans ?_
  exact congrArg (fun w => ((Scheme.Modules.pullback (D W).hom).map c).app ⊤
    (G W ((l.val.app (op W.left) (ULift.up w)).down))) he.symm

end HodgeAtoms.Stack
