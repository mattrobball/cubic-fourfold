module
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_curry_over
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

/-- It suffices to compare sections over an open by pulling back to affine subcharts
whose entire scheme maps into that open. -/
theorem traceKernel_open_chart_test {X : AlgSpace.{u}} (U : Charts X)
    (N : U.U.Modules) (V : U.U.Opens) (x y : Γ(N,V)) :
    let D : Over U → Over U.U := fun W => Over.mk (AlgSpace.ofScheme.preimage
      (W.left.chart.inv ≫ W.hom.hom.φ ≫ U.chart.hom))
    (∀ (W : Over U) (_aff : IsAffine (D W).left) (h : ⊤ ≤ (D W).hom ⁻¹ᵁ V),
      (D W).hom.pullbackSectionsLE N V ⊤ h x =
      (D W).hom.pullbackSectionsLE N V ⊤ h y) → x = y := by
  intro D h
  apply Scheme.Modules.sections_ext_of_isAffineOpen
  intro R hR hRV
  obtain ⟨W, hW⟩ := coefficientChartOver_strictPresentation X U (Over.mk R.ι)
    (show Etale R.ι from inferInstance)
  rw [dmEtaleChartMap_def] at hW
  change D W = Over.mk R.ι at hW
  have hw := h W
  rw [hW] at hw
  apply (Scheme.Modules.bijective_pullbackSectionsLE_ι N R ⊤ rfl).injective
  have hh : ⊤ ≤ R.ι ⁻¹ᵁ V := (show ⊤ ≤ R.ι ⁻¹ᵁ R by simp).trans (Set.preimage_mono hRV)
  rw [Scheme.Hom.pullbackSectionsLE_map R.ι N V ⊤ hh,
    Scheme.Hom.pullbackSectionsLE_map R.ι N V ⊤ hh]
  exact hw hR hh

variable {S Y T : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    (J : T.Modules) (hJ : J.IsQuasicoherent)
    (X : AlgSpace.{u}) (bX : X ⟶ AlgSpace.ofScheme.obj S)
    (π : X ⟶ AlgSpace.ofScheme.obj T) (hπ : π ≫ AlgSpace.ofScheme.map b = bX)
    (f : X ⟶ AlgSpace.ofScheme.obj Y) (hf : f ≫ AlgSpace.ofScheme.map q = bX)

/-- Test a proposed value of a coefficient map followed by an ideal comparison on an arbitrary open. -/
theorem traceKernel_open_chart_value (U : Charts X) :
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
    let E : ∀ Wt : Over U,
        Γ((Scheme.Modules.pullback (schemeChartToBase Wt.left fStrong)).obj Ω, ⊤)
          ≃ₗ[Γ(Wt.left.U, ⊤)]
          Γ((Scheme.Modules.pullback (D Wt).hom).obj
            ((Scheme.Modules.pullback fU).obj Ω), ⊤) :=
      fun Wt => (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
        ((Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility _ Y (op U) (op Wt.left)
            Wt.hom.op fStrong)).app Ω).symm ⊤).trans
        (Scheme.Modules.bigSectionsPullbackEquiv fU Ω (D Wt))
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
        (V : U.U.Opens) (x : Γ((Scheme.Modules.pullback fU).obj Ω,V)) (y : Γ(Q,V)),
      (∀ (W : Over U) (_aff : IsAffine (D W).left) (h : ⊤ ≤ (D W).hom ⁻¹ᵁ V),
        let z := (D W).hom.pullbackSectionsLE ((Scheme.Modules.pullback fU).obj Ω) V ⊤ h x
        (D W).hom.pullbackSectionsLE Q V ⊤ h y =
          ((Scheme.Modules.pullback (D W).hom).map c).app ⊤
            (G W ((l.val.app (op W.left) (ULift.up ((E W).symm z))).down))) →
      y = (φ ≫ c).app V x := by
  intro Ω fStrong πStrong RC M N fU πU D E G l σ φ Q c V x y hy
  apply traceKernel_open_chart_test U Q V
  intro W aff h
  refine (hy W aff h).trans ?_
  let z := (D W).hom.pullbackSectionsLE ((Scheme.Modules.pullback fU).obj Ω) V ⊤ h x
  have hv := traceKernel_chart_curry_over q b J hJ X bX π hπ f hf U l W z
  refine (congrArg (((Scheme.Modules.pullback (D W).hom).map c).app ⊤) hv.symm).trans ?_
  have hn := (D W).hom.pullbackSectionsLE_naturality _ V ⊤ h (φ ≫ c) x
  rw [Functor.map_comp] at hn
  exact hn

end HodgeAtoms.Stack
