module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.flat_value.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.chart_section.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartFlatModuleSection

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The chart section of a direct image realizes a native section of a flat slice
and its evaluation against a dual point is the pulled back normal cone value. -/
theorem chartFlatModuleSection_normalCone_value {Base U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (sameScheme : (AsSmall.down.obj q).base.left = U)
    {P : Scheme.{0}} (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    [HasWeakSheafify J (Type 1)]
    (R₀ : Sheaf J CommRingCat.{1})
    (v : Sheaf.RingedToposMorphism R₀
      (site.structureSheafAsSmall.{0, 1, 1}.over q))
    (B : C) :
    let N := i.conormal
    let O := site.structureSheafAsSmall.{0, 1, 1}
    let R := O.over q
    let K := ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
      site.siteTopology).over q
    let real := flatSlice_vectorModuleRealization F site q
    let toFlat : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf R) :=
      sameScheme ▸ real.choose_spec.choose
    let project := Over.post (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).obj q).base
    letI := TauCeti.SheafOfModules.monoidalClosed R
    ∀ (V V' : Over q) (f : V' ⟶ V)
      (relative : v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj B)) ≅
        (presheafToSheaf K (Type 1)).obj (yoneda.obj V))
      (openImmersion : IsOpenImmersion (project.obj V).hom)
      (range : HEq (project.obj V).hom.opensRange (⊤ : U.Opens)) (w : N.obj.val.obj (op ⊤))
      (x : ((Sheaf.moduleDirectImage v).obj (toFlat.obj N)).val.obj (op B))
      (_ : (real.choose_spec.choose_spec.2.choose.hom.app (sameScheme.symm ▸ N)).app (op V)
          ((eqToHom (congrArg (fun M => M.val.obj (op V))
            (chartTransportModuleObj sameScheme real.choose_spec.choose N)))
            (chartFlatModuleSection R₀ R v B V relative (toFlat.obj N) x)) =
        ULift.up (chartNativeFlatOpenSection sameScheme (project.obj V) N ⊤ openImmersion range w))
      (A : Over q) (κ : V' ⟶ A)
      (T : Scheme.{0}) (hT : (AsSmall.down.obj A.left).base.left = T) (u : T ⟶ U)
      (ν : Over.mk u ⟶ Over.mk i.normalConeToBase)
      (j : Over.mk i.normalConeToBase ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X)
      (_h : let ν' : Over.mk u ⟶ (MorphismProperty.Over.forget _ _ U).obj i.normalConeOver := ν
            relativeSpecSymmetricAlgebraPullbackHomEquiv N (Over.mk u) (ν ≫ j) =
              ((Scheme.Modules.pullbackPushforwardAdjunction u).homEquiv
                N.obj (𝟙_ T.Modules)).symm
                  (relativeSpecSymmetricAlgebraHomAddEquiv N (Over.mk u)
                    (ν' ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver)))
      (g : (normalSheafChartTests F q sameScheme).obj V' ⟶ Over.mk u)
      (_ : g.left = (AsSmall.down.map κ.left).base.left ≫ eqToHom hT)
      (ξ : (SheafOfModules.dual (toFlat.obj N)).val.obj (op V'))
      (_ : isChartFlatDualPoint F site q sameScheme N V' (g ≫ ν ≫ j) ξ)
      (hΓ : O.obj.obj (op A.left) = CommRingCat.of (ULift.{1}
        (Scheme.Γ.obj (op T)))),
      evaluateSheafDualSection R (toFlat.obj N) V'
        (let F := ((SheafOfModules.toSheaf (ringCatSheaf R)) ⋙
            sheafCompose K (forget AddCommGrpCat.{1})).obj (toFlat.obj N)
         let s := (toSheafify K (yoneda.obj V)).app (op V) (𝟙 V)
         evaluateDirectImageSection (F := F) v.geometric
           ((v.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj B))).obj.map f.op
             (relative.inv.hom.app (op V) s)) x) ξ =
        (ringCatSheaf O).obj.map κ.left.op (show (ringCatSheaf O).obj.obj (op A.left) from
          (eqToHom hΓ.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op T))) ⟶ _)
              (ULift.up (normalConeSectionValue i (Over.mk u) ν w))) := by
  let N := i.conormal
  let O := site.structureSheafAsSmall.{0, 1, 1}
  let R := O.over q
  let real := flatSlice_vectorModuleRealization F site q
  let toFlat : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf R) :=
    sameScheme ▸ real.choose_spec.choose
  refine fun V V' f relative oi range w x ht A κ T hT u ν j hj g hg ξ hξ hΓ => ?_
  have hrestrict := chartFlatModuleSection_restrict R₀ R v B V f relative (toFlat.obj N) x
  have hnormal := isChartFlatDualPoint.normalCone_value F site q sameScheme i
    V V' f oi range w
    (chartFlatModuleSection R₀ R v B V relative (toFlat.obj N) x) ht
    A κ T hT u ν j hj g hg ξ hξ hΓ
  exact (congrArg (fun u' => evaluateSheafDualSection R (toFlat.obj N) V' u' ξ)
      hrestrict.symm).trans hnormal

end HodgeAtoms.Stack
