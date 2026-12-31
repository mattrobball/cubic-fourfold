module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_ringed_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackStalkMateComp
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.EdgeMapBaseChange

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u w

open CategoryTheory.Sheaf

/-- The conjugate of the pullback comparison around a ringed square is
the direct-image comparison in the reverse direction. -/
private theorem zariskiBaseChange_conjugate
    {C D E B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} E] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {H : GrothendieckTopology E} {I : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [I.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify I AddCommGrpCat.{w}] [I.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}} {W : Sheaf I CommRingCat.{w}}
    (z : RingedToposMorphism R S) (q : RingedToposMorphism S W)
    (p : RingedToposMorphism R T) (e : RingedToposMorphism T W)
    (sq : RingedToposMorphism.Iso (z.comp q) (p.comp e))
    (i : modulePullback _ _ z ⋙ modulePullback _ _ q ≅
        modulePullback _ _ p ⋙ modulePullback _ _ e)
    (α : moduleDirectImage p ⋙ modulePullback _ _ z ⟶
        modulePullback _ _ e ⋙ moduleDirectImage q)
    (hi : i = (modulePullbackCompIso z q).symm ≪≫ modulePullbackTwoIso sq ≪≫
          modulePullbackCompIso p e)
    (hα : α = mateEquiv (modulePullbackDirectImageAdjunction _ _ p)
        (modulePullbackDirectImageAdjunction _ _ q) i.hom) :
    mateEquiv (modulePullbackDirectImageAdjunction _ _ e)
        (modulePullbackDirectImageAdjunction _ _ z) α =
      (moduleDirectImageCompIso p e).hom ≫ (moduleDirectImageTwoIso sq).hom ≫
        (moduleDirectImageCompIso z q).inv := by
  let az := modulePullbackDirectImageAdjunction _ _ z
  let ae := modulePullbackDirectImageAdjunction _ _ e
  let ap := modulePullbackDirectImageAdjunction _ _ p
  let aq := modulePullbackDirectImageAdjunction _ _ q
  let a := modulePullbackDirectImageAdjunction _ _ (z.comp q)
  let b := modulePullbackDirectImageAdjunction _ _ (p.comp e)
  have h₁ : conjugateEquiv (ap.comp ae) b (modulePullbackCompIso p e).hom =
      (moduleDirectImageCompIso p e).hom := by
    exact (congrArg (conjugateEquiv (ap.comp ae) b)
      (congrArg Iso.hom (modulePullbackCompIso_def.{w} p e))).trans
      (Adjunction.conjugateEquiv_leftAdjointCompIso_inv ap ae b
        (moduleDirectImageCompIso p e))
  have h₂ : conjugateEquiv b a (modulePullbackTwoIso sq).hom =
      (moduleDirectImageTwoIso sq).hom := by
    exact (congrArg (conjugateEquiv b a)
      (congrArg Iso.hom (modulePullbackTwoIso_def.{w} sq))).trans
      ((conjugateEquiv b a).apply_symm_apply (moduleDirectImageTwoIso sq).hom)
  have h₃ : conjugateEquiv a (az.comp aq) (modulePullbackCompIso z q).inv =
      (moduleDirectImageCompIso z q).inv := by
    apply Stacks.CategoryTheory.conjugateEquiv_inv_of_hom
    exact (congrArg (conjugateEquiv (az.comp aq) a)
      (congrArg Iso.hom (modulePullbackCompIso_def.{w} z q))).trans
      (Adjunction.conjugateEquiv_leftAdjointCompIso_inv az aq a
        (moduleDirectImageCompIso z q))
  rw [hα]
  refine (iterated_mateEquiv_conjugateEquiv ap aq az ae i.hom).trans ?_
  rw [hi, ← h₁, ← h₂, ← h₃, conjugateEquiv_comp,
    conjugateEquiv_comp]
  rfl


/-- Taking the second mate recovers the direct-image square. -/
theorem zariskiBaseChange_secondMate {S T : Scheme.{u}} (g : S ⟶ T)
    (sq : RingedToposMorphism.Iso
      ((zariskiLiftedRingedToposMorphism.{u,u+1} g).comp (etaleZariskiRingedToposMorphism S))
      ((etaleZariskiRingedToposMorphism T).comp
        (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)))) :
    let z := zariskiLiftedRingedToposMorphism.{u,u+1} g
    let e := inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
    let p := etaleZariskiRingedToposMorphism T
    let q := etaleZariskiRingedToposMorphism S
    mateEquiv (modulePullbackDirectImageAdjunction _ _ e)
        (modulePullbackDirectImageAdjunction _ _ z)
        (TwoSquare.mk _ _ _ _ (projectiveBundleZariskiBaseChange g sq)) =
      (moduleDirectImageCompIso p e).hom ≫ (moduleDirectImageTwoIso sq).hom ≫
        (moduleDirectImageCompIso z q).inv := by
  intro z e p q
  exact zariskiBaseChange_conjugate z q p e sq (schemeCurveIndexPullbackSquare g sq)
    (projectiveBundleZariskiBaseChange g sq) (schemeCurveIndexPullbackSquare_eq g sq)
    (projectiveBundleZariskiBaseChange_eq_mate g sq)

/-- A relation between maps to iterated module direct images given by the
comparison square evaluates via its geometric direct-image component. -/
private theorem zariskiBaseChange_transpose
    {C D E B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} E] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {H : GrothendieckTopology E} {I : GrothendieckTopology B}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}} {W : Sheaf I CommRingCat.{w}}
    (z : RingedToposMorphism R S) (q : RingedToposMorphism S W)
    (p : RingedToposMorphism R T) (e : RingedToposMorphism T W)
    (sq : RingedToposMorphism.Iso (z.comp q) (p.comp e))
    (N : SheafOfModules.{w} (ringCatSheaf W)) {A : SheafOfModules.{w} (ringCatSheaf R)}
    (uZ : A ⟶ (moduleDirectImage z).obj ((moduleDirectImage q).obj N))
    (vE : A ⟶ (moduleDirectImage p).obj ((moduleDirectImage e).obj N))
    (heq : vE ≫ (moduleDirectImageCompIso p e).hom.app N ≫ (moduleDirectImageTwoIso sq).hom.app N ≫
        (moduleDirectImageCompIso z q).inv.app N = uZ)
    (U : Cᵒᵖ) (s : A.val.obj U) :
    let F := (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{w})).obj N
    (sq.toGeometricIso.beta.hom.app F).hom.app U (uZ.val.app U s) = vE.val.app U s := by
  intro F
  let b := moduleDirectImageCompIso p e
  let a := moduleDirectImageCompIso z q
  let l := moduleDirectImageTwoIso sq
  let y := uZ.val.app U s
  have ha : (a.hom.app N).val.app U y = y := by
    have h := congrArg (fun f => f.hom.app U ((a.hom.app N).val.app U y))
      (moduleDirectImageCompIso_inv_app_underlying z q N)
    exact h.symm.trans (congrArg (fun f => f.val.app U y) (a.hom_inv_id_app N))
  have hcancel : uZ ≫ a.hom.app N ≫ l.inv.app N ≫ b.inv.app N =
      vE := by
    rw [← heq, Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
    exact Category.comp_id vE
  have h₁ := congrArg (fun f => f.hom.app U y)
    (moduleDirectImageTwoIso_inv_app_underlying sq N)
  have h₂ := congrArg (fun f => f.hom.app U ((l.inv.app N).val.app U y))
    (moduleDirectImageCompIso_inv_app_underlying p e N)
  refine h₁.symm.trans (h₂.symm.trans ?_)
  exact (congrArg (fun v => (b.inv.app N).val.app U ((l.inv.app N).val.app U v))
    ha.symm).trans (congrArg (fun f => f.val.app U s) hcancel)

set_option cleanup.letToHave false in
/-- The direct-image component of the scheme square on the whole open
has a left inverse given by evaluation at a single section pair. -/
theorem zariskiBaseChange_evalPair {S T : Scheme.{u}} (g : S ⟶ T) :
    let V := fun T : Scheme.{u} => op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : T.Opens))
    let K := fun T : Scheme.{u} =>
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj ⊤
    let z := zariskiLiftedRingedToposMorphism.{u,u+1} g
    let e := inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
    let p := etaleZariskiRingedToposMorphism T
    let q := etaleZariskiRingedToposMorphism S
    let P := sectionPairFunctor (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S)
    ∃ (sq : RingedToposMorphism.Iso (z.comp q) (p.comp e))
      (t : (P.obj (K T)).obj.obj (op (K S))),
      ∀ (F : Sheaf (etaleTopology (schemeStack S).toSchPseudofunctor) (Type (u+1)))
        (y : F.obj.obj (op (K S))) (w : P.obj (K T) ⟶ F),
        (sq.toGeometricIso.beta.hom.app F).hom.app (V T) y = w →
          y = w.hom.app (op (K S)) t := by
  intro V K z e p q P
  refine (schemeEtaleZariskiRingedSquare g).elim fun sq _ => ?_
  let R := P.obj (K T)
  let β := sq.toGeometricIso.beta
  let t : R.obj.obj (op (K S)) := (β.inv.app R).hom.app (V T) (𝟙 R)
  refine ⟨sq, t, ?_⟩
  intro F y w hw
  have hn := congrArg (fun k => k.hom.app (V T) (𝟙 R)) (β.inv.naturality w)
  have hy := congrArg (fun k => k.hom.app (V T) y) (β.hom_inv_id_app F)
  let e := fun f : R ⟶ F => (β.inv.app F).hom.app (V T) f
  exact hy.symm.trans ((congrArg e hw).trans ((congrArg e (Category.id_comp w).symm).trans hn))

/-- Evaluate a base change whose mate is the direct-image comparison, on an
arbitrary section. The two left adjoints may be any choices of module pullback. -/
theorem zariskiBaseChange_mateSections
    {C D E B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} E] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {H : GrothendieckTopology E} {I : GrothendieckTopology B}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {T : Sheaf H CommRingCat.{w}} {W : Sheaf I CommRingCat.{w}}
    (z : RingedToposMorphism R S) (q : RingedToposMorphism S W)
    (p : RingedToposMorphism R T) (e : RingedToposMorphism T W)
    (sq : RingedToposMorphism.Iso (z.comp q) (p.comp e))
    {L : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S)}
    {L' : SheafOfModules.{w} (ringCatSheaf T) ⥤ SheafOfModules.{w} (ringCatSheaf W)}
    (az : L ⊣ moduleDirectImage z) (ae : L' ⊣ moduleDirectImage e)
    (α : moduleDirectImage p ⋙ L ⟶ L' ⋙ moduleDirectImage q)
    (h : mateEquiv ae az (TwoSquare.mk _ _ _ _ α) =
      (moduleDirectImageCompIso p e).hom ≫ (moduleDirectImageTwoIso sq).hom ≫
        (moduleDirectImageCompIso z q).inv)
    (M : SheafOfModules.{w} (ringCatSheaf T)) (N : SheafOfModules.{w} (ringCatSheaf W))
    (c : L'.obj M ⟶ N) (U : Cᵒᵖ) (s : ((moduleDirectImage p).obj M).val.obj U) :
    let uZ := az.homEquiv ((moduleDirectImage p).obj M) ((moduleDirectImage q).obj N)
      (α.app M ≫ (moduleDirectImage q).map c)
    let uE := ae.homEquiv M N c
    let F := (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{w})).obj N
    (sq.toGeometricIso.beta.hom.app F).hom.app U (uZ.val.app U s) =
      ((moduleDirectImage p).map uE).val.app U s := by
  intro uZ uE F
  have hm := Stacks.CategoryTheory.map_homEquiv_comp_mateEquiv_app ae az
    (TwoSquare.mk _ _ _ _ α) c
  rw [h] at hm
  exact zariskiBaseChange_transpose z q p e sq N uZ ((moduleDirectImage p).map uE) hm U s

end HodgeAtoms.Stack
