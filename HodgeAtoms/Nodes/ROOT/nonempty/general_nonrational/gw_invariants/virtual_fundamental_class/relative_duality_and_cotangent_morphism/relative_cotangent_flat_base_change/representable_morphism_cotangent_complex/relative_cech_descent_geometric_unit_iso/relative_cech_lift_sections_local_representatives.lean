module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square.lift_identification
import Mathlib.CategoryTheory.Sites.Sheafification

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

universe u

/-- Sections of a pulled back sheaf on the Čech nerve locally come from
sections pulled back from étale representables on `X`. -/
@[blueprint "relative_cech_lift_sections_local_representatives"]
theorem relativeCechLiftSectionsLocalRepresentatives
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    (F : Sheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))) :
    let L := (relativeCotangentAugmentation hS f hf a hX).geometric.L
    let Y := yoneda ⋙ presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))
    let e := relativeCechLiftIdentification hS f hf a hX
    let Ktop := SimplicialSpaceEtaleSite.topology (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))
    ∀ (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))
      (y : (L.obj F).obj.obj (op U)),
      ∃ T : Sieve U, T ∈ Ktop U ∧
        ∀ ⦃C : SimplicialSpaceEtaleSite _⦄ (k : C ⟶ U), T k →
          ∃ (W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (t' : Y.obj W' ⟶ F)
            (q : (relativeCechEtalePullbackRepresentable hS f hf a W').obj (op C)),
            (L.obj F).obj.map k.op y =
              ((e W').inv ≫ (L.map t').hom).app (op C) q := by
  intro L Y e Ktop U y
  let ε := relativeCotangentAugmentation hS f hf a hX
  let J := etaleTopology X.toSchPseudofunctor
  let adj := ε.geometric.adj
  let R := ε.geometric.R
  let eW : ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      (Y.obj W ⟶ F) ≃ F.obj.obj (op W) :=
    fun W => ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W) F).trans
      yonedaEquiv
  let tr : ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      (R.obj (L.obj F)).obj.obj (op W) ≃ (L.obj (Y.obj W) ⟶ L.obj F) :=
    fun W => ((adj.homEquiv (Y.obj W) (L.obj F)).trans
      (((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W)
        (R.obj (L.obj F))).trans yonedaEquiv)).symm
  let η := adj.unit.app F
  have htr : ∀ (W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (ξ : F.obj.obj (op W')),
      tr W' (η.hom.app (op W') ξ) = L.map ((eW W').symm ξ) := by
    intro W' ξ
    apply (adj.homEquiv (Y.obj W') (L.obj F)).injective
    have h1 : adj.homEquiv (Y.obj W') (L.obj F) (tr W' (η.hom.app (op W') ξ)) =
        ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W')
          (R.obj (L.obj F))).symm (yonedaEquiv.symm (η.hom.app (op W') ξ)) := by
      show adj.homEquiv (Y.obj W') (L.obj F)
          ((adj.homEquiv (Y.obj W') (L.obj F)).symm
            (((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W')
              (R.obj (L.obj F))).symm (yonedaEquiv.symm (η.hom.app (op W') ξ)))) = _
      rw [Equiv.apply_symm_apply]
    have h2 : adj.homEquiv (Y.obj W') (L.obj F) (L.map ((eW W').symm ξ)) =
        (eW W').symm ξ ≫ η := by
      rw [Adjunction.homEquiv_unit]
      exact (adj.unit.naturality _).symm
    rw [h1, h2]
    have hcomp : ∀ ga : yoneda.obj W' ⟶ F.obj,
        η.hom.app (op W') (yonedaEquiv ga) = yonedaEquiv (ga ≫ η.hom) := by
      intro ga
      simp [yonedaEquiv, NatTrans.comp_app]
    have hg : ξ =
        yonedaEquiv (((sheafificationAdjunction J (Type (u + 1))).homEquiv
          (yoneda.obj W') F) ((eW W').symm ξ)) :=
      (Equiv.apply_symm_apply (eW W') ξ).symm
    have h3 : yonedaEquiv.symm (η.hom.app (op W') ξ) =
        ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W') F)
          ((eW W').symm ξ) ≫ η.hom := by
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← hcomp]
      exact congrArg (η.hom.app (op W')) (Equiv.apply_symm_apply (eW W') ξ).symm
    rw [h3]
    have h4 := (sheafificationAdjunction J (Type (u + 1))).homEquiv_naturality_right
      (X := yoneda.obj W') ((eW W').symm ξ) η
    have h5 : ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W') F)
          ((eW W').symm ξ) ≫ η.hom =
        ((sheafificationAdjunction J (Type (u + 1))).homEquiv (yoneda.obj W')
          (R.obj (L.obj F))) ((eW W').symm ξ ≫ η) := h4.symm
    rw [h5]
    exact Equiv.symm_apply_apply _ _
  -- Colimit presentation: F and L F as colimits over the category of elements.
  let ιd : (F.obj.Elements)ᵒᵖ ⥤ Sheaf Ktop (Type (u + 1)) :=
    (CategoryTheory.Functor.Elements.π F.obj).leftOp ⋙ CategoryTheory.yoneda ⋙
      presheafToSheaf J (Type (u + 1)) ⋙ L
  let Sfu : Sheaf Ktop (Type (u + 1)) ⥤ ((SimplicialSpaceEtaleSite
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))ᵒᵖ ⥤ Type (u + 1)) :=
    sheafToPresheaf Ktop (Type (u + 1))
  have hc0 := CategoryTheory.Limits.isColimitOfPreserves (presheafToSheaf J (Type (u + 1)))
    (CategoryTheory.Functor.Elements.isColimitYonedaCocone F.obj)
  let cF : CategoryTheory.Limits.Cocone ((CategoryTheory.Functor.Elements.π F.obj).leftOp ⋙
      CategoryTheory.yoneda ⋙ presheafToSheaf J (Type (u + 1))) :=
    { pt := F
      ι := { app := fun j =>
               ((presheafToSheaf J (Type (u + 1))).mapCocone
                 (CategoryTheory.Functor.Elements.yonedaCocone F.obj)).ι.app j ≫
                 (CategoryTheory.sheafificationIso F).inv
             naturality := by
               intro j1 j2 φ
               simp only [CategoryTheory.Functor.const_obj_map, CategoryTheory.Category.id_comp,
                 ← CategoryTheory.Category.assoc]
               congr 1
               exact ((presheafToSheaf J (Type (u + 1))).mapCocone
                 (CategoryTheory.Functor.Elements.yonedaCocone F.obj)).ι.naturality φ } }
  have hcF : CategoryTheory.Limits.IsColimit cF :=
    CategoryTheory.Limits.IsColimit.ofIsoColimit hc0
      (CategoryTheory.Limits.Cocone.ext (CategoryTheory.sheafificationIso F).symm
        (fun _ => rfl))
  haveI := adj.leftAdjoint_preservesColimits
  let cLF : CategoryTheory.Limits.Cocone ιd := L.mapCocone cF
  have hcLF : CategoryTheory.Limits.IsColimit cLF :=
    CategoryTheory.Limits.isColimitOfPreserves L hcF
  let ηiso : (Sfu ⋙ presheafToSheaf Ktop (Type (u + 1))) ≅
      𝟭 (Sheaf Ktop (Type (u + 1))) :=
    NatIso.ofComponents (fun G => (CategoryTheory.sheafificationIso G).symm) (by
      intro G H φ
      ext1
      simp [CategoryTheory.sheafificationIso, CategoryTheory.sheafifyLift_comp, Sfu]
      conv_lhs => rw [← CategoryTheory.Category.id_comp φ.hom]
      exact CategoryTheory.sheafifyLift_comp (J := Ktop) (𝟙 G.obj) _ φ.hom _)
  let α : ((ιd ⋙ Sfu) ⋙ presheafToSheaf Ktop (Type (u + 1))) ≅ ιd :=
    CategoryTheory.Functor.isoWhiskerLeft ιd ηiso
  let cSh : CategoryTheory.Limits.Cocone ιd :=
    (CategoryTheory.Limits.Cocone.precompose α.inv).obj
      ((presheafToSheaf Ktop (Type (u + 1))).mapCocone
        (CategoryTheory.Limits.colimit.cocone (ιd ⋙ Sfu)))
  have hcSh : CategoryTheory.Limits.IsColimit cSh :=
    (CategoryTheory.Limits.IsColimit.equivOfNatIsoOfIso α _ cSh (Iso.refl _))
      (CategoryTheory.Limits.isColimitOfPreserves _
        (CategoryTheory.Limits.colimit.isColimit (ιd ⋙ Sfu)))
  let isoLF : cSh.pt ≅ cLF.pt :=
    CategoryTheory.Limits.IsColimit.coconePointUniqueUpToIso hcSh hcLF
  have hreps : ∀ y : (L.obj F).obj.obj (op U), ∃ (T : Sieve U),
      T ∈ Ktop U ∧ ∀ ⦃C : SimplicialSpaceEtaleSite _⦄ (k : C ⟶ U), T k →
        ∃ (W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (x' : F.obj.obj (op W'))
          (q : (relativeCechEtalePullbackRepresentable hS f hf a W').obj (op C)),
          (L.obj F).obj.map k.op y =
            ((e W').inv ≫ (tr W' (η.hom.app (op W') x')).hom).app (op C) q := by
    intro y
    let y' : ((presheafToSheaf Ktop (Type (u + 1))).obj
        (CategoryTheory.Limits.colimit (ιd ⋙ Sfu))).obj.obj (op U) :=
      isoLF.inv.hom.app (op U) y
    refine ⟨CategoryTheory.Presheaf.imageSieve
        (CategoryTheory.toSheafify Ktop (CategoryTheory.Limits.colimit (ιd ⋙ Sfu))) y',
      CategoryTheory.Presheaf.imageSieve_mem _ _ _, ?_⟩
    intro C k hk
    obtain ⟨z, hz⟩ := hk
    have hcE : CategoryTheory.Limits.IsColimit
        (((CategoryTheory.evaluation _ _).obj (op C)).mapCocone
          (CategoryTheory.Limits.colimit.cocone (ιd ⋙ Sfu))) :=
      CategoryTheory.Limits.isColimitOfPreserves _
        (CategoryTheory.Limits.colimit.isColimit _)
    obtain ⟨i, q', hq'⟩ :=
      CategoryTheory.Limits.Types.jointly_surjective_of_isColimit hcE z
    let W' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := i.unop.obj.unop
    let x' : F.obj.obj (op W') := i.unop.val
    let q : (relativeCechEtalePullbackRepresentable hS f hf a W').obj (op C) :=
      (e W').hom.app (op C) (show ((L.obj (Y.obj W')).obj).obj (op C) from q')
    refine ⟨W', x', q, ?_⟩
    have hcancel : (e W').inv.app (op C) q = q' := by
      have h := CategoryTheory.ConcreteCategory.congr_hom
        (CategoryTheory.NatTrans.congr_app (e W').hom_inv_id (op C)) q'
      simp only [CategoryTheory.NatTrans.comp_app, CategoryTheory.ConcreteCategory.comp_apply,
        CategoryTheory.NatTrans.id_app, CategoryTheory.ConcreteCategory.id_apply] at h
      exact h
    have hcLFι : cLF.ι.app i = L.map ((eW W').symm x') := by
      have h1 : cLF.ι.app i = L.map (cF.ι.app i) := rfl
      rw [h1]
      congr 1
      ext1
      simp [cF, CategoryTheory.sheafificationIso, CategoryTheory.isoSheafify, x', W', eW,
        CategoryTheory.Adjunction.homEquiv_symm_apply,
        CategoryTheory.sheafificationAdjunction_counit_app_val,
        CategoryTheory.Functor.Elements.yonedaCocone_ι_app,
        CategoryTheory.ObjectProperty.FullSubcategory.comp_hom]
      apply CategoryTheory.sheafify_hom_ext J _ _
        ((CategoryTheory.presheafToSheaf J (Type (u + 1))).obj F.obj).property
      change CategoryTheory.toSheafify J (yoneda.obj W') ≫
          CategoryTheory.sheafifyMap J (yonedaEquiv.symm x') =
        CategoryTheory.toSheafify J (yoneda.obj W') ≫
          (CategoryTheory.toSheafify J (CategoryTheory.sheafify J (yoneda.obj W')) ≫
            CategoryTheory.sheafifyMap J
              (CategoryTheory.sheafifyLift J (yonedaEquiv.symm x') F.property))
      rw [← CategoryTheory.toSheafify_naturality J (yonedaEquiv.symm x'),
        ← CategoryTheory.toSheafify_naturality J
          (CategoryTheory.sheafifyLift J (yonedaEquiv.symm x') F.property),
        ← CategoryTheory.Category.assoc,
        CategoryTheory.toSheafify_sheafifyLift J (yonedaEquiv.symm x') F.property]
    have hcomp : cSh.ι.app i ≫ isoLF.hom = cLF.ι.app i :=
      CategoryTheory.Limits.IsColimit.comp_coconePointUniqueUpToIso_hom hcSh hcLF i
    have hy : isoLF.hom.hom.app (op U) y' = y := by
      have h := CategoryTheory.NatTrans.congr_app
        (congrArg (fun φ => φ.hom) isoLF.inv_hom_id) (op U)
      have h2 := CategoryTheory.ConcreteCategory.congr_hom h y
      simp only [CategoryTheory.ObjectProperty.FullSubcategory.comp_hom,
        CategoryTheory.NatTrans.comp_app, CategoryTheory.ConcreteCategory.comp_apply,
        CategoryTheory.Functor.id_obj, CategoryTheory.ConcreteCategory.id_apply] at h2
      exact h2
    have hα : (CategoryTheory.sheafificationIso (ιd.obj i)).hom.hom.app (op C) q' =
        ((CategoryTheory.toSheafify Ktop ((ιd ⋙ Sfu).obj i)).app (op C)) q' := by
      show (CategoryTheory.sheafificationIso (ιd.obj i)).hom.hom.app (op C) q' =
        ((CategoryTheory.toSheafify Ktop ((ιd.obj i).obj)).app (op C)) q'
      simp [CategoryTheory.sheafificationIso, CategoryTheory.sheafificationIso_hom_hom, Sfu]
    calc (L.obj F).obj.map k.op y
        = isoLF.hom.hom.app (op C)
            (((presheafToSheaf Ktop (Type (u + 1))).obj
              (CategoryTheory.Limits.colimit (ιd ⋙ Sfu))).obj.map k.op y') := by
          rw [← hy]
          exact (isoLF.hom.hom.naturality_apply k.op y').symm
      _ = isoLF.hom.hom.app (op C)
            ((CategoryTheory.toSheafify Ktop
              (CategoryTheory.Limits.colimit (ιd ⋙ Sfu))).app (op C) z) := by
          rw [← hz]
      _ = isoLF.hom.hom.app (op C) ((cSh.ι.app i).hom.app (op C) q') := by
          congr 1
          rw [← hq']
          show (CategoryTheory.toSheafify Ktop (CategoryTheory.Limits.colimit (ιd ⋙ Sfu))).app
              (op C)
              (((CategoryTheory.Limits.colimit.cocone (ιd ⋙ Sfu)).ι.app i).app (op C) q') =
            (cSh.ι.app i).hom.app (op C) q'
          have hn := CategoryTheory.toSheafify_naturality Ktop
            ((CategoryTheory.Limits.colimit.cocone (ιd ⋙ Sfu)).ι.app i)
          have h2 : (CategoryTheory.toSheafify Ktop
                (CategoryTheory.Limits.colimit (ιd ⋙ Sfu))).app (op C)
              (((CategoryTheory.Limits.colimit.cocone (ιd ⋙ Sfu)).ι.app i).app (op C) q') =
              ((CategoryTheory.sheafifyMap Ktop
                ((CategoryTheory.Limits.colimit.cocone (ιd ⋙ Sfu)).ι.app i)).app (op C))
                (((CategoryTheory.toSheafify Ktop ((ιd ⋙ Sfu).obj i)).app (op C)) q') :=
            CategoryTheory.ConcreteCategory.congr_hom
              (CategoryTheory.NatTrans.congr_app hn (op C)) q'
          rw [h2, ← hα]
          simp [cSh, α, ηiso, CategoryTheory.Limits.Cocone.precompose_obj_ι,
            CategoryTheory.sheafifyMap, CategoryTheory.Functor.isoWhiskerLeft]
      _ = (cLF.ι.app i).hom.app (op C) q' := by
          simp only [← hcomp, CategoryTheory.ObjectProperty.FullSubcategory.comp_hom,
            CategoryTheory.NatTrans.comp_app, CategoryTheory.ConcreteCategory.comp_apply]
      _ = ((e W').inv ≫ (tr W' (η.hom.app (op W') x')).hom).app (op C) q := by
          rw [hcLFι, htr W' x']
          simp only [CategoryTheory.NatTrans.comp_app, CategoryTheory.ConcreteCategory.comp_apply,
            hcancel]
  obtain ⟨T, hT, hTk⟩ := hreps y
  refine ⟨T, hT, ?_⟩
  intro C k hk
  obtain ⟨W', x', q, hEq⟩ := hTk k hk
  refine ⟨W', (eW W').symm x', q, ?_⟩
  rw [← htr W' x']
  exact hEq

end HodgeAtoms.Stack
