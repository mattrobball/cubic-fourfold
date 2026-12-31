module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.etale_smooth_dimension
public import Mathlib.Analysis.Complex.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.slice_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization.analytic_fundamental_class_public.complexSpecIdentity_isProjective
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_section_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_descent

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Behrend, Lemma 7, for insertion on the universal prestable curve. -/
@[blueprint "HodgeAtoms.Stack.prestableInsertion_etale"]
theorem prestableInsertion_etale (n : ℕ) :
    let S := Spec (.of ℂ)
    let F := (universalPrestableCurve.{0} n).over S
    let H := prestableCurveStack (n+1) S
    ∀ (hFG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
      (hHG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨T⟩))
      (hFS : F.IsStack (Scheme.fppfTopology.over S))
      (hHS : H.IsStack (Scheme.fppfTopology.over S)),
      IsAlgebraicStack (StackOver.ofSlice F hFG hFS).X →
      IsAlgebraicStack (StackOver.ofSlice H hHG hHS).X →
      ∀ (a : F ⟶ H), IsPrestableExtraMarkMorphism a →
        IsRepresentableWith (HoldsViaSome @Etale) (sliceExtensionMap a) := by
  intro S F H hFG hHG hFS hHS hF hH a ha
  have hrep := prestableInsertion_representable S n hFG hHG hFS hHS hF hH a ha
  apply insertion_etale_of_charts _ hrep
  -- Specialize the absolute universal-curve presentation to the complex point.
  have : IsProjective (𝟙 (Spec (.of ℂ))) := complexSpecIdentity_isProjective
  let Y : SmoothProjectiveComplexVariety :=
    { scheme := Spec (.of ℂ)
      structureMap := 𝟙 _ }
  obtain ⟨p₀,mp,hBG,hBS,hCG,hCS,iM,iB,iC,p,q,bCurve,ib,ip,iq,hM,hB,hC⟩ :=
    stableMapSquare_sliceData Y n 0
  have hq := (stableMapSquare_geometry Y n 0 p₀ mp hBG hBS hCG hCS
    iM iB iC p q bCurve ib ip iq hM hB hC).2.2.2.2.2.1
  intro K _ _ x
  let g := SliceExtension.g x
  let x₀ : F.obj ⟨op (Over.mk g)⟩ := (SliceExtension.base_eq x).symm ▸ x.1.fiber
  obtain ⟨m,hr,P,s,hP,hst,hs,havoid,b,hb⟩ := insertion_point_model K x₀
  let e : Fin n ↪ Fin (n+m) := Fin.castAddEmb m
  let d : Fin (n+1) ↪ Fin (n+m+1) := Fin.castLEEmb (by omega)
  obtain ⟨M,U,u,hu,hgu,E,hE,hEm⟩ :=
    insertion_marking_chart S hr (rfl : n+m = n+m) e (fun _ => rfl) hBG hBS
  obtain ⟨N,Z,t,ht,hgt,J,hJ,hJm⟩ :=
    insertion_marking_chart S (Nat.le_succ_of_le hr) (show n+1+m = n+m+1 by omega)
      d (fun _ => rfl) hHG hHS
  let D := U.family.obj.of.obj.curve
  let L := Z.family.obj.of.obj.curve
  obtain ⟨V,l,hl,hlS,hV,A,B,r,v,c,hc,δ,hδ,hA,hB',hrp,hrm,hvp,hvm,hδv,hx⟩ :=
    insertion_restrict_chart hr N Z M U e d (Fin.ext rfl) (fun _ => Fin.ext rfl)
  obtain ⟨R,_⟩ := hq.2.2 M.left u
  obtain ⟨f,hf,hval⟩ := insertion_source_chart iC iB q bCurve ib iq hC hB u R hCG hCS hBG hBS
    (@SmoothOfRelativeDimension m) hu (D.reindex e) E hE hEm
  let fV := (schemeStackMap V.ι).vcomp f
  have hfV := insertion_open m _ f (schemeStackMap_representableEtale V.ι) hf
  refine ⟨V.toScheme,fV,m,hfV,?_,?_⟩
  · -- At the identity of V, the insertion is the other marking chart.
    let k := l ≫ N.hom
    have hk : k = (V.ι ≫ D.toBase) ≫ SliceExtension.g
        ((u.app ⟨op M.left⟩).toFunctor.obj ⟨⟨𝟙 M.left⟩⟩) := by
      rw [hgu, Category.assoc]
      exact hlS
    obtain ⟨z,⟨iz⟩,b₀,hb₀⟩ := hval V.toScheme V.ι k hk B v δ hvp hvm hδ hδv
    have hb₁ : z.val.section_.hom ≫ b₀.inv.1.left.hom = yoneda.map δ := by
      have hi : b₀.hom.1.left.hom ≫ b₀.inv.1.left.hom = 𝟙 _ :=
        congrArg (fun t => t.1.left.hom) b₀.hom_inv_id
      rw [← hb₀, Category.assoc, hi]
      exact Category.comp_id _
    obtain ⟨j⟩ := insertion_chart_comparison ha (Over.mk k) z A B hA hB' c hc δ hδ hx b₀.symm hb₁
    have hk' : k = l ≫ SliceExtension.g ((t.app ⟨op N.left⟩).toFunctor.obj ⟨⟨𝟙 N.left⟩⟩) := by
      rw [hgt]
    obtain ⟨jt⟩ := insertion_target_chart t (L.reindex d) J hJ hJm V.toScheme l k hk' A r
      hrp hrm ((a.app ⟨op (Over.mk k)⟩).toFunctor.obj z) j
    let tV := (schemeStackMap l).vcomp t
    have htV := insertion_open m _ t (schemeStackMap_representableEtale l) ht
    apply isRepresentableWith_of_iso (f := tV) _ htV
    apply (StackInGroupoids.yonedaEquiv V.toScheme (StackOver.ofSlice H hHG hHS).X).fullyFaithfulFunctor.preimageIso
    let G := ((sliceExtensionMap a).app ⟨op V.toScheme⟩).toFunctor
    exact (t.app ⟨op V.toScheme⟩).toFunctor.mapIso (eqToIso (schemeStackMap_app_id l)) ≪≫
      jt.symm ≪≫ (eqToIso (sliceMap_obj_mk a k z)).symm ≪≫ G.mapIso
        (iz ≪≫ (f.app ⟨op V.toScheme⟩).toFunctor.mapIso (eqToIso (schemeStackMap_app_id V.ι).symm))
  · obtain ⟨w,v',hg,hp,hm,hsv⟩ := insertion_point_lift g P s hP hst hs havoid U V hV
    have hg' : g = ((w ≫ V.ι) ≫ D.toBase) ≫ SliceExtension.g
        ((u.app ⟨op M.left⟩).toFunctor.obj ⟨⟨𝟙 M.left⟩⟩) := by
      rw [hgu]
      exact hg
    obtain ⟨z,⟨iz⟩,b',hb'⟩ := hval _ (w ≫ V.ι) g hg' (P.reindex e) v' s hp
      (fun i => hm (e i)) hs hsv
    obtain ⟨j⟩ := insertion_section_iso z x₀ b' b (yoneda.map s) hb' hb
    refine ⟨⟨⟨w⟩⟩,⟨?_⟩⟩
    exact iz.symm ≪≫ (inclFibre (F := F) _ g).mapIso j ≪≫ eqToIso (SliceExtension.mk_eta x)

end HodgeAtoms.Stack
