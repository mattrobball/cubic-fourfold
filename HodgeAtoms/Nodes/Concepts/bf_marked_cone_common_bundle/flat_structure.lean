module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

open CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
/-- The underlying geometric transpose evaluated on a scheme chart
sends each sheafified function to its value at the identity section. -/
theorem markedFlatStructure
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (_hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    let X := sliceExtension F
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let Rfl := site.structureSheafAsSmall.{0, 1, 1}
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let p := inducedFunctor (fun A : SchemeChartEtaleObjectData X => A.object)
    let q := schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site _hDM
    ∃ (d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙
            (Functor.whiskeringLeft _ _ _).obj p.op ≅
          sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op),
      let U := sheafCompose J (forget CommRingCat.{1})
      let V := sheafCompose K (forget CommRingCat.{1})
      let β := v.geometric.adj.homEquiv (U.obj R) (V.obj Rfl) (V.map v.structureMap)
      let η := toSheafify J (structurePresheaf X)
      (∀ (A : SchemeChartEtaleObjectData X),
        ∃ hΓ : Rfl.obj.obj (op (q.obj A)) =
            CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op A.U))),
          ∀ s : globalFunctions A.object.V.obj,
            (eqToHom hΓ)
              ((d.hom.app (V.obj Rfl)).app (op A) (β.hom.app (op A.object) (η.app (op A.object) s))) =
            ULift.up (s.1 (Functor.elementsMk A.object.V.obj (op A.U)
              (A.chart.inv.hom.app (op A.U) (𝟙 A.U))))) ∧
      ∀ (A : SchemeChartEtaleObjectData X),
        let U := p.obj A
        let V := q.obj A
        let chartMap := geometricChartComparison p q v.geometric d A
        IsIso chartMap ∧ Nonempty (ChartSliceData R Rfl v U V chartMap) := by
  intro X J R Rfl K p q v
  obtain ⟨d,r,⟨hd,hr⟩,hc⟩ := bigFlatToSmallEtaleRingedTopos_spec F hF hStk site _hDM
  refine ⟨d,?_⟩
  intro U V β η
  refine ⟨?_,hc⟩
  intro A
  obtain ⟨h,he⟩ := hd A
  refine ⟨h,fun s => ?_⟩
  have hb : β = U.map ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      v.geometric).homEquiv R Rfl v.structureMap) :=
    (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction_homEquiv_forget
      v.geometric R Rfl v.structureMap).symm
  rw [hb]
  erw [← hr Rfl A]
  exact he s

end HodgeAtoms.Stack
