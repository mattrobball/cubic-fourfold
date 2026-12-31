module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api

/-!
# Values of sections of direct images at the tautological points of charts

Let `g` be a morphism of topoi and let `d` identify the direct images of sheaves of sets, on a family
of charts, with restriction along a functor. The tautological point of a chart is the point of the
inverse image of the chart which the comparison of represented sheaves sends to the identity. The
value of a section of a direct image at this point is its image under `d`.
-/

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w t s v₁ u₁

/-- The value of a section of a direct image at the tautological point of a chart is the image of the
section under the comparison of the direct image with the restriction to the charts. -/
theorem evaluateDirectImageSection_of_geometricChartComparison
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    {E : Type t} [Category.{s} E] (p : E ⥤ C) (q : E ⥤ D)
    (g : GeometricMorphism J K)
    (d : g.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    (A : E)
    (P : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (p.obj A)))).obj.obj
      (op (q.obj A)))
    (hP : (geometricChartComparison p q g d A).hom.app (op (q.obj A)) P =
      ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj (q.obj A))).app
        (op (q.obj A)) (𝟙 (q.obj A)))
    (F : Sheaf K (Type w)) (x : (g.R.obj F).obj.obj (op (p.obj A))) :
    evaluateDirectImageSection g P x = (d.hom.app F).app (op A) x := by
  let Uhat := (presheafToSheaf J (Type w)).obj (yoneda.obj (p.obj A))
  let Vhat := (presheafToSheaf K (Type w)).obj (yoneda.obj (q.obj A))
  let one := ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj (q.obj A))).app
        (op (q.obj A)) (𝟙 (q.obj A))
  let y : F.obj.obj (op (q.obj A)) := (d.hom.app F).app (op A) x
  let h : Vhat ⟶ F := ((sheafificationAdjunction K (Type w)).homEquiv
    (yoneda.obj (q.obj A)) F).symm (yonedaEquiv.symm y)
  have hy : h.hom.app (op (q.obj A)) one = y := by
    have h1 : yonedaEquiv (((sheafificationAdjunction K (Type w)).homEquiv
        (yoneda.obj (q.obj A)) F) h) = y := by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [Adjunction.homEquiv_unit, yonedaEquiv_comp] at h1
    exact h1
  have hx : (d.inv.app F).app (op A) y = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (d.hom_inv_id_app F) (op A)) x
  have hnat : (g.R.map h).hom.app (op (p.obj A)) ((d.inv.app Vhat).app (op A) one) = x := by
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (d.inv.naturality h) (op A)) one
    exact h2.symm.trans ((congrArg ((d.inv.app F).app (op A)) hy).trans hx)
  have hfac : geometricChartComparison p q g d A ≫ h = (g.adj.homEquiv Uhat F).symm
      (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj (p.obj A)) (g.R.obj F)).symm
        (yonedaEquiv.symm x)) := by
    rw [geometricChartComparison_def]
    refine (g.adj.homEquiv_naturality_right_symm _ _).symm.trans (congrArg _ ?_)
    refine ((sheafificationAdjunction J (Type w)).homEquiv_naturality_right_symm _ _).symm.trans
      (congrArg _ ?_)
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hnat
  have h3 : (geometricChartComparison p q g d A ≫ h).hom.app (op (q.obj A)) P = y :=
    (congrArg (h.hom.app (op (q.obj A))) hP).trans hy
  exact (congrArg (fun k : g.L.obj Uhat ⟶ F => k.hom.app (op (q.obj A)) P) hfac).symm.trans h3

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})] [HasSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {T : Sheaf K CommRingCat.{w}}

/-- The value at the tautological point of a chart of the pullback of a section `m` of a module is the
image, under the comparison of direct images with restriction to the charts, of the section of the
direct image of the pullback given by `m`. -/
theorem modulePullbackPointValue_of_geometricChartComparison (φ : Sheaf.RingedToposMorphism R T)
    {B : Type u₁} [Category.{v₁} B] (p : B ⥤ C) (q : B ⥤ D)
    (d : φ.geometric.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    (E : SheafOfModules.{w} (ringCatSheaf R)) (b : B)
    (P : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (p.obj b)))).obj.obj
      (op (q.obj b)))
    (hP : (geometricChartComparison p q φ.geometric d b).hom.app (op (q.obj b)) P =
      ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj (q.obj b))).app
        (op (q.obj b)) (𝟙 (q.obj b)))
    (m : E.val.obj (op (p.obj b))) :
    modulePullbackPointValue φ E P m =
      (d.hom.app ((SheafOfModules.toSheaf (ringCatSheaf T) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).obj ((Sheaf.modulePullback R T φ).obj E))).app
          (op b) (((Sheaf.modulePullbackDirectImageAdjunction R T φ).unit.app E).val.app
            (op (p.obj b)) m) := by
  have h3 : (Sheaf.modulePullbackUnitOnTypes φ E).hom.app (op (p.obj b)) m =
      (show ((Sheaf.moduleDirectImage φ).obj ((Sheaf.modulePullback R T φ).obj E)).val.obj
        (op (p.obj b)) from ((Sheaf.modulePullbackDirectImageAdjunction R T φ).unit.app E).val.app
            (op (p.obj b)) m) := by
    rw [Sheaf.modulePullbackUnitOnTypes_apply]
    exact directImage_underlying_app φ E _ _ m
  refine (modulePullbackPointValue_eq φ E P m).trans ?_
  refine (congrArg (evaluateDirectImageSection φ.geometric P) h3).trans ?_
  exact evaluateDirectImageSection_of_geometricChartComparison p q φ.geometric d b P hP _ _

end HodgeAtoms.Stack
