module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_target_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_lift_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.categoricalPullbackULift_eq_of_hom
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_chart_level_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_chart_level_target.api

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u


set_option backward.isDefEq.respectTransparency false in
/-- The target level map from the fibre product to `X ×_S V'_n` obtained from `rA`
and `q` is representable étale when `rA` realizes the source augmentation square. -/
@[blueprint "relative_dm_cotangent_etale_level_target"]
theorem relativeDmCotangentEtale_level_target
    {X Y S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom Y X}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation (g.vcomp f)}
    (P : RelativeDmCotangentPresentationMap A B g (𝟙 S.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := Y.toSchPseudofunctor) (b := S.toSchPseudofunctor)
        (g.vcomp f)).symm)
    (n : SemiSimplexCategoryᵒᵖ) :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdS := stackIdentity_isRepresentable S
    let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u})
        (𝟙 S.toSchPseudofunctor)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u})
        (𝟙 S.toSchPseudofunctor)).symm
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let q := relativeCechSquareSourceMap hS hS idS idS
      hIdS hIdS (𝟙 S.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) cellS
      A.base B.base P.baseMap P.baseComm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let α := relativeCechSourceAugmentation hX.isAlgebraicStack idX hIdX A.source n
    let π := relativeCechSourceAugmentation hS idS hIdS A.base n
    let π' := relativeCechSourceAugmentation hS idS hIdS B.base n
    let cellA := relativeCechSquareSourceAugmentationCell hS hX.isAlgebraicStack
      idS idX hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm n
    let cellQ := relativeCechSquareSourceAugmentationCell hS hS
      idS idS hIdS hIdS (𝟙 S.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) cellS
      A.base B.base P.baseMap P.baseComm n
    let hpd : (HodgeAtoms.Stack.ofPresheafHom (pullback.fst (d.app n).hom (q.app n).hom) ≫
        HodgeAtoms.Stack.ofPresheafHom (d.app n).hom) ≅
        (HodgeAtoms.Stack.ofPresheafHom (pullback.snd (d.app n).hom (q.app n).hom) ≫
          HodgeAtoms.Stack.ofPresheafHom (q.app n).hom) :=
      Pseudofunctor.ofPresheafMapCompIsoOfEq
        (pullback.condition (f := (d.app n).hom) (g := (q.app n).hom))
    let ρC : ((Pseudofunctor.StrongTrans.vcomp
        (G := (ofAlgSpace ((strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX A.source.map)
          (fun m => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX
            A.source m).1.1)
          (fun m => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX
            A.source m).1.2)).obj n)).toSchPseudofunctor)
        (HodgeAtoms.Stack.ofPresheafHom (pullback.fst (d.app n).hom (q.app n).hom))
        (relativeCechSourceAugmentation hX.isAlgebraicStack idX hIdX A.source n)) ≫ f) ≅
        HodgeAtoms.Stack.ofPresheafHom (pullback.snd (d.app n).hom (q.app n).hom) ≫
          (π'.vcomp (𝟙 S.toSchPseudofunctor)) :=
      Bicategory.associator (B := SchPseudofunctor.{u}) _ _ f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _
        cellA.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) _ _ π).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hpd π ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) _ _ π ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) _ cellQ
    ∀ (rA : (ofAlgSpace ((strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX A.source.map)
          (fun m => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source m).1.1)
          (fun m => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source m).1.2)).obj n)).toSchPseudofunctor ⟶
        (twoFibreProductStack f π).toSchPseudofunctor)
      (hrA : IsRepresentableWith (HoldsViaSome @Etale) rA)
      (er1 : rA ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π ≅ α)
      (er2 : rA ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π ≅
        HodgeAtoms.Stack.ofPresheafHom (d.app n).hom)
      (hrAComm : er1.hom ▷ f ≫ cellA.inv =
        (Bicategory.associator (B := SchPseudofunctor.{u}) rA
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π) f).hom ≫
        rA ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f π).hom ≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) rA
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π) π).inv ≫ er2.hom ▷ π),
      let Z : AlgSpace.{u} :=
        ⟨pullback (d.app n).hom (q.app n).hom,
          isAlgebraicSpace_pullback (d.app n).hom (q.app n).hom
            ((relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source n).1.1).property
            ((relativeCechAlgebraicSpaceModels hS idS hIdS B.base n).1.1).property
            ((relativeCechAlgebraicSpaceModels hS idS hIdS A.base n).1.1).property⟩
      ∃ c : (ofAlgSpace Z).toSchPseudofunctor ⟶ (twoFibreProductStack f (π'.vcomp (𝟙 S.toSchPseudofunctor))).toSchPseudofunctor,
        IsRepresentableWith (HoldsViaSome @Etale) c ∧
        ∃ (ec1 : c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) ≅
          (Pseudofunctor.StrongTrans.vcomp (G := (ofAlgSpace ((strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX A.source.map) (fun m => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source m).1.1) (fun m => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX A.source m).1.2)).obj n)).toSchPseudofunctor) (HodgeAtoms.Stack.ofPresheafHom (pullback.fst (d.app n).hom (q.app n).hom)) (relativeCechSourceAugmentation hX.isAlgebraicStack idX hIdX A.source n)))
          (ec2 : c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) ≅
          HodgeAtoms.Stack.ofPresheafHom (pullback.snd (d.app n).hom (q.app n).hom)),
          ec1.hom ▷ f ≫ ρC.hom =
            (Bicategory.associator (B := SchPseudofunctor.{u}) c
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))) f).hom ≫
            c ◁ (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))).hom ≫
            (Bicategory.associator (B := SchPseudofunctor.{u}) c
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)))
              (π'.vcomp (𝟙 S.toSchPseudofunctor))).inv ≫ ec2.hom ▷ (π'.vcomp (𝟙 S.toSchPseudofunctor)) := by
  intro idX idS hIdX hIdS cellS cellF q d α π π' cellA cellQ hpd ρC rA hrA er1 er2 hrAComm Z
  let c := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) _ _ ρC
  have hc : IsRepresentableWith (HoldsViaSome @Etale) c := by
    let dHom := HodgeAtoms.Stack.ofPresheafHom (d.app n).hom
    let qHom := HodgeAtoms.Stack.ofPresheafHom (q.app n).hom
    have hXg : IsGroupoidValued X.toSchPseudofunctor := fun T => X.isGroupoid T
    have hVg : IsGroupoidValued
        (ofAlgSpace ((strictifyRepresentedDiagram
            (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idS B.base.map)
            (fun m => (relativeCechAlgebraicSpaceModels hS idS hIdS B.base m).1.1)
            (fun m => (relativeCechAlgebraicSpaceModels hS idS hIdS B.base m).1.2)).obj n)).toSchPseudofunctor :=
      fun T => (ofAlgSpace _).isGroupoid T
    let mm := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (qHom.vcomp π)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} dHom qHom ≫ rA ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} dHom qHom)
      ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} dHom qHom)
          (rA ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π) f) ≪≫
        Bicategory.whiskerLeftIso _
          ((α_ _ _ _) ≪≫
            Bicategory.whiskerLeftIso _
              (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f π)) ≪≫
        Bicategory.whiskerLeftIso _ (α_ _ _ _).symm ≪≫
        Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso er2 π) ≪≫
        (α_ _ _ _).symm ≪≫
        Bicategory.whiskerRightIso
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} dHom qHom) π ≪≫
        (α_ _ _ _))
    have hm : IsRepresentableWith (HoldsViaSome @Etale) mm :=
      cechLevelLift_repEtale qHom rA hrA er2 hXg hVg
    let fstZ := HodgeAtoms.Stack.ofPresheafHom
      (pullback.fst (d.app n).hom (q.app n).hom)
    let sndZ := HodgeAtoms.Stack.ofPresheafHom
      (pullback.snd (d.app n).hom (q.app n).hom)
    let z := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} dHom qHom fstZ sndZ hpd
    have hzFibre : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (z.app b).toFunctor.IsEquivalence := by
      intro b
      rw [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor]
      let dH := (d.app n).hom
      let qH := (q.app n).hom
      let T := b.as
      haveI : IsDiscrete ((ofAlgSpace Z).toSchPseudofunctor.obj b) := by
        rw [ofAlgSpace_toSchPseudofunctor]
        exact CategoryTheory.Pseudofunctor.isDiscrete_ofPresheaf_obj Z.obj b
      let F := TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} dHom qHom fstZ sndZ hpd b
      let ev := (CategoryTheory.evaluation Scheme.{u}ᵒᵖ (Type u)).obj T
      let isoEv := PreservesPullback.iso ev dH qH
      have hext {x y : (pullback dH qH).obj T}
          (h₁ : (pullback.fst dH qH).app T x = (pullback.fst dH qH).app T y)
          (h₂ : (pullback.snd dH qH).app T x = (pullback.snd dH qH).app T y) : x = y := by
        apply isoEv.toEquiv.injective
        apply PullbackCone.IsLimit.type_ext (pullbackIsPullback (ev.map dH) (ev.map qH))
        · have hx := ConcreteCategory.congr_hom (PreservesPullback.iso_hom_fst ev dH qH) x
          have hy := ConcreteCategory.congr_hom (PreservesPullback.iso_hom_fst ev dH qH) y
          simp only [ConcreteCategory.comp_apply] at hx hy
          change (pullback.fst (ev.map dH) (ev.map qH)) (isoEv.hom x) =
            (pullback.fst (ev.map dH) (ev.map qH)) (isoEv.hom y)
          rw [hx, hy]
          exact h₁
        · have hx := ConcreteCategory.congr_hom (PreservesPullback.iso_hom_snd ev dH qH) x
          have hy := ConcreteCategory.congr_hom (PreservesPullback.iso_hom_snd ev dH qH) y
          simp only [ConcreteCategory.comp_apply] at hx hy
          change (pullback.snd (ev.map dH) (ev.map qH)) (isoEv.hom x) =
            (pullback.snd (ev.map dH) (ev.map qH)) (isoEv.hom y)
          rw [hx, hy]
          exact h₂
      refine ⟨?_, ?_, ?_⟩
      · exact ⟨fun {_ _} _ _ _ => Subsingleton.elim _ _⟩
      · refine ⟨fun {x y} φ => ?_⟩
        have hobj : F.obj x = F.obj y := categoricalPullbackULift_eq_of_hom φ
        have hfst : (fstZ.app b).toFunctor.obj x = (fstZ.app b).toFunctor.obj y := by
          simpa [F, TauCeti.Stack.twoFiberProduct.liftApp_obj_fst] using
            congrArg CategoricalPullback.fst hobj
        have hsnd : (sndZ.app b).toFunctor.obj x = (sndZ.app b).toFunctor.obj y := by
          simpa [F, TauCeti.Stack.twoFiberProduct.liftApp_obj_snd] using
            congrArg CategoricalPullback.snd hobj
        have hfstEl : (pullback.fst dH qH).app T
            (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv T x) =
            (pullback.fst dH qH).app T
            (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv T y) :=
          (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
              (pullback.fst dH qH) x).symm.trans
            ((congrArg (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv T) hfst).trans
              (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
                (pullback.fst dH qH) y))
        have hsndEl : (pullback.snd dH qH).app T
            (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv T x) =
            (pullback.snd dH qH).app T
            (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv T y) :=
          (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
              (pullback.snd dH qH) x).symm.trans
            ((congrArg (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv T) hsnd).trans
              (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
                (pullback.snd dH qH) y))
        have hxy : CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv T x =
            CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv T y := hext hfstEl hsndEl
        refine ⟨CategoryTheory.Pseudofunctor.ofPresheaf.homMk hxy, ?_⟩
        apply Subsingleton.elim
      · refine ⟨fun p => ?_⟩
        let a0 := CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv T p.fst
        let c0 := CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv T p.snd
        have hcond : dH.app T a0 = qH.app T c0 :=
          (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
              dH p.fst).symm.trans
            ((CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom (X := T) p.iso.hom).trans
              (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
                qH p.snd))
        let raw : Types.PullbackObj (dH.app T) (qH.app T) := ⟨(a0, c0), hcond⟩
        let pb := (Types.pullbackIsoPullback (dH.app T) (qH.app T)).inv raw
        let elem : (pullback dH qH).obj T := isoEv.inv pb
        let x := (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := Z.obj) T).symm elem
        have hfstApp : (pullback.fst dH qH).app T elem = a0 := by
          have h1 := ConcreteCategory.congr_hom (PreservesPullback.iso_inv_fst ev dH qH) pb
          simp only [ConcreteCategory.comp_apply] at h1
          refine h1.trans ?_
          change (pullback.fst (dH.app T) (qH.app T)) pb = a0
          exact Types.pullbackIsoPullback_inv_fst_apply (dH.app T) (qH.app T) raw
        have hsndApp : (pullback.snd dH qH).app T elem = c0 := by
          have h1 := ConcreteCategory.congr_hom (PreservesPullback.iso_inv_snd ev dH qH) pb
          simp only [ConcreteCategory.comp_apply] at h1
          refine h1.trans ?_
          change (pullback.snd (dH.app T) (qH.app T)) pb = c0
          exact Types.pullbackIsoPullback_inv_snd_apply (dH.app T) (qH.app T) raw
        have hx : CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv T x = elem :=
          (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := Z.obj) T).apply_symm_apply
            elem
        have hFstObj : (F.obj x).fst = p.fst := by
          apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv T).injective
          rw [TauCeti.Stack.twoFiberProduct.liftApp_obj_fst,
            CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
            hx, hfstApp]
        have hSndObj : (F.obj x).snd = p.snd := by
          apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv T).injective
          rw [TauCeti.Stack.twoFiberProduct.liftApp_obj_snd,
            CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj,
            hx, hsndApp]
        let φ : F.obj x ⟶ p := ⟨eqToHom hFstObj, eqToHom hSndObj, Subsingleton.elim _ _⟩
        exact ⟨x, ⟨eqToIso (categoricalPullbackULift_eq_of_hom φ)⟩⟩
    haveI : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (z.app b).toFunctor.IsEquivalence := hzFibre
    let eZ := z.equivalenceOfIsEquivalence
    let eT := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (qHom.vcomp π))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (qHom.vcomp π))
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (qHom.vcomp π) ≪≫
        Bicategory.whiskerLeftIso
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (qHom.vcomp π)) cellQ)
    have hEquiv : ∀ {P Q R : SchPseudofunctor.{u}} (g : P ⟶ R)
        {φ ψ : Q ⟶ R} (e : @Iso (Q ⟶ R) (Bicategory.homCategory Q R) φ ψ)
        (b : LocallyDiscrete Scheme.{u}ᵒᵖ),
        ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} g ψ
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g φ)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g φ)
            (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g φ ≪≫
              Bicategory.whiskerLeftIso
                (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g φ) e)).app b).toFunctor.IsEquivalence := by
      intro P Q R g φ ψ e b
      rw [TauCeti.Stack.twoFiberProduct.lift_app_toFunctor]
      let src := TauCeti.Stack.twoFiberProduct.{u + 1, u} g φ
      let srcFst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g φ
      let srcSnd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g φ
      let cell := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} g φ ≪≫
        Bicategory.whiskerLeftIso srcSnd e
      let F := TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} g ψ
        srcFst srcSnd cell b
      have hApp_hom_inv : ∀ z : Q.obj b, (e.hom.as.app b).toNatTrans.app z ≫
          (e.inv.as.app b).toNatTrans.app z = 𝟙 _ :=
        fun z => congrArg (fun m => (m.as.app b).toNatTrans.app z) e.hom_inv_id
      have hApp_inv_hom : ∀ z : Q.obj b, (e.inv.as.app b).toNatTrans.app z ≫
          (e.hom.as.app b).toNatTrans.app z = 𝟙 _ :=
        fun z => congrArg (fun m => (m.as.app b).toNatTrans.app z) e.inv_hom_id
      have hγ (k : src.obj b) :
          (F.obj k).iso.hom =
            k.iso.hom ≫ ((e.hom.as.app b).toNatTrans.app k.snd) := by
        rfl
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨fun {k k'} φ₁ φ₂ h => ?_⟩
        apply CategoricalPullback.hom_ext
        · have hfst := congrArg CategoricalPullback.Hom.fst h
          simp only [TauCeti.Stack.twoFiberProduct.liftApp_map_fst,
            TauCeti.Stack.twoFiberProduct.fst_app_toFunctor,
            CategoricalPullback.π₁_map] at hfst
          exact hfst
        · have hsnd := congrArg CategoricalPullback.Hom.snd h
          simp only [TauCeti.Stack.twoFiberProduct.liftApp_map_snd,
            TauCeti.Stack.twoFiberProduct.snd_app_toFunctor,
            CategoricalPullback.π₂_map] at hsnd
          exact hsnd
      · refine ⟨fun {k k'} θ => ?_⟩
        have hw : ((g.app b).toFunctor.map θ.fst) ≫ k'.iso.hom =
            k.iso.hom ≫ ((φ.app b).toFunctor.map θ.snd) := by
          have hψ := θ.w
          rw [hγ k, hγ k'] at hψ
          have hinv_nat : (ψ.app b).toFunctor.map θ.snd ≫
                (e.inv.as.app b).toNatTrans.app k'.snd =
              (e.inv.as.app b).toNatTrans.app k.snd ≫
                (φ.app b).toFunctor.map θ.snd :=
            (e.inv.as.app b).toNatTrans.naturality θ.snd
          have hhom_inv₁ : (e.hom.as.app b).toNatTrans.app k.snd ≫
              (e.inv.as.app b).toNatTrans.app k.snd = 𝟙 _ :=
            congrArg (fun m => (m.as.app b).toNatTrans.app k.snd) e.hom_inv_id
          have hhom_inv₂ : (e.hom.as.app b).toNatTrans.app k'.snd ≫
              (e.inv.as.app b).toNatTrans.app k'.snd = 𝟙 _ :=
            congrArg (fun m => (m.as.app b).toNatTrans.app k'.snd) e.hom_inv_id
          calc (g.app b).toFunctor.map θ.fst ≫ k'.iso.hom
              = ((g.app b).toFunctor.map θ.fst ≫
                  (k'.iso.hom ≫ (e.hom.as.app b).toNatTrans.app k'.snd)) ≫
                (e.inv.as.app b).toNatTrans.app k'.snd := by
                simp [Category.assoc, hhom_inv₂]
            _ = ((k.iso.hom ≫ (e.hom.as.app b).toNatTrans.app k.snd) ≫
                  (ψ.app b).toFunctor.map θ.snd) ≫
                (e.inv.as.app b).toNatTrans.app k'.snd := by rw [hψ]
            _ = k.iso.hom ≫ ((e.hom.as.app b).toNatTrans.app k.snd ≫
                  ((ψ.app b).toFunctor.map θ.snd ≫
                    (e.inv.as.app b).toNatTrans.app k'.snd)) := by
                simp only [Category.assoc]
            _ = k.iso.hom ≫ ((e.hom.as.app b).toNatTrans.app k.snd ≫
                  ((e.inv.as.app b).toNatTrans.app k.snd ≫
                    (φ.app b).toFunctor.map θ.snd)) := by rw [hinv_nat]
            _ = k.iso.hom ≫ (φ.app b).toFunctor.map θ.snd := by
                rw [← Category.assoc ((e.hom.as.app b).toNatTrans.app k.snd)
                  ((e.inv.as.app b).toNatTrans.app k.snd)
                  ((φ.app b).toFunctor.map θ.snd), hhom_inv₁, Category.id_comp]
        refine ⟨⟨θ.fst, θ.snd, hw⟩, ?_⟩
        apply CategoricalPullback.hom_ext
        · rfl
        · rfl
      · refine ⟨fun t => ?_⟩
        let eS : ((g.app b).toFunctor.obj t.fst) ≅
            ((φ.app b).toFunctor.obj t.snd) :=
          { hom := t.iso.hom ≫ (e.inv.as.app b).toNatTrans.app t.snd
            inv := (e.hom.as.app b).toNatTrans.app t.snd ≫ t.iso.inv
            hom_inv_id := by
              calc (t.iso.hom ≫ (e.inv.as.app b).toNatTrans.app t.snd) ≫
                    ((e.hom.as.app b).toNatTrans.app t.snd ≫ t.iso.inv)
                  = t.iso.hom ≫ (((e.inv.as.app b).toNatTrans.app t.snd ≫
                      (e.hom.as.app b).toNatTrans.app t.snd) ≫ t.iso.inv) := by
                    simp only [Category.assoc]
                _ = t.iso.hom ≫ t.iso.inv := by
                    rw [hApp_inv_hom t.snd, Category.id_comp]
                _ = 𝟙 _ := t.iso.hom_inv_id
            inv_hom_id := by
              calc ((e.hom.as.app b).toNatTrans.app t.snd ≫ t.iso.inv) ≫
                    (t.iso.hom ≫ (e.inv.as.app b).toNatTrans.app t.snd)
                  = (e.hom.as.app b).toNatTrans.app t.snd ≫
                      ((t.iso.inv ≫ t.iso.hom) ≫
                        (e.inv.as.app b).toNatTrans.app t.snd) := by
                    simp only [Category.assoc]
                _ = (e.hom.as.app b).toNatTrans.app t.snd ≫
                      (e.inv.as.app b).toNatTrans.app t.snd := by
                    rw [t.iso.inv_hom_id, Category.id_comp]
                _ = 𝟙 _ := hApp_hom_inv t.snd }
        let s : src.obj b := ⟨t.fst, t.snd, eS⟩
        refine ⟨s, ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩⟩
        erw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        rw [hγ s]
        show t.iso.hom = (t.iso.hom ≫ (e.inv.as.app b).toNatTrans.app t.snd) ≫
          (e.hom.as.app b).toNatTrans.app t.snd
        rw [Category.assoc, hApp_inv_hom t.snd, Category.comp_id]
    have heTFibre : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (eT.app b).toFunctor.IsEquivalence :=
      fun b => hEquiv (φ := qHom.vcomp π) (ψ := π'.vcomp (𝟙 S.toSchPseudofunctor)) f cellQ b
    haveI : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (eT.app b).toFunctor.IsEquivalence := heTFibre
    let eTe := eT.equivalenceOfIsEquivalence
    have hm0 : IsRepresentableWith (HoldsViaSome @Etale)
        ((eZ.hom.vcomp mm).vcomp eTe.hom) :=
      (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale) eTe
          (eZ.hom.vcomp mm)).mp
        (IsRepresentableWith.comp_equivalence eZ hm)
    have hm' : IsRepresentableWith (HoldsViaSome @Etale)
        (eZ.hom.vcomp (mm.vcomp eTe.hom)) :=
      isRepresentableWith_of_iso
        (Bicategory.associator (B := SchPseudofunctor.{u}) eZ.hom mm eTe.hom) hm0
    have hiso : c ≅ eZ.hom.vcomp (mm.vcomp eTe.hom) := by
      rw [show eZ.hom = z from Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom (η := z),
        show eTe.hom = eT from Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom (η := eT)]
      show c ≅ z ≫ mm ≫ eT
      let fstT := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
      let sndT := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
      let fstQ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (qHom.vcomp π)
      let sndQ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (qHom.vcomp π)
      let fstP := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} dHom qHom
      let sndP := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} dHom qHom
      let fstS := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π
      let c' := z ≫ mm ≫ eT
      let chainFst : c' ≫ fstT ≅ fstZ.vcomp α :=
        (Bicategory.associator (B := SchPseudofunctor.{u}) z (mm.vcomp eT) fstT) ≪≫
        Bicategory.whiskerLeftIso z
          (Bicategory.associator (B := SchPseudofunctor.{u}) mm eT fstT) ≪≫
        Bicategory.whiskerLeftIso z
          (Bicategory.whiskerLeftIso mm
            (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
              fstQ sndQ
              (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (qHom.vcomp π) ≪≫
                Bicategory.whiskerLeftIso
                  (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (qHom.vcomp π))
                  cellQ))) ≪≫
        Bicategory.whiskerLeftIso z
          (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (qHom.vcomp π)
            (fstP ≫ rA ≫ fstS) sndP
            ((α_ fstP (rA ≫ fstS) f) ≪≫
              Bicategory.whiskerLeftIso _
                ((α_ _ _ _) ≪≫
                  Bicategory.whiskerLeftIso _
                    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f π)) ≪≫
              Bicategory.whiskerLeftIso _ (α_ _ _ _).symm ≪≫
              Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso er2 π) ≪≫
              (α_ _ _ _).symm ≪≫
              Bicategory.whiskerRightIso
                (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} dHom qHom) π ≪≫
              (α_ _ _ _))) ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) z fstP (rA ≫ fstS)).symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) (z ≫ fstP) rA fstS).symm ≪≫
        Bicategory.whiskerRightIso
          (Bicategory.whiskerRightIso
            (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} dHom qHom
              fstZ sndZ hpd) rA) fstS ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) fstZ rA fstS) ≪≫
        Bicategory.whiskerLeftIso fstZ er1
      let chainSnd : c' ≫ sndT ≅ sndZ :=
        (Bicategory.associator (B := SchPseudofunctor.{u}) z (mm.vcomp eT) sndT) ≪≫
        Bicategory.whiskerLeftIso z
          (Bicategory.associator (B := SchPseudofunctor.{u}) mm eT sndT) ≪≫
        Bicategory.whiskerLeftIso z
          (Bicategory.whiskerLeftIso mm
            (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
              fstQ sndQ
              (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (qHom.vcomp π) ≪≫
                Bicategory.whiskerLeftIso
                  (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (qHom.vcomp π))
                  cellQ))) ≪≫
        Bicategory.whiskerLeftIso z
          (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (qHom.vcomp π)
            (fstP ≫ rA ≫ fstS) sndP
            ((α_ fstP (rA ≫ fstS) f) ≪≫
              Bicategory.whiskerLeftIso _
                ((α_ _ _ _) ≪≫
                  Bicategory.whiskerLeftIso _
                    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f π)) ≪≫
              Bicategory.whiskerLeftIso _ (α_ _ _ _).symm ≪≫
              Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso er2 π) ≪≫
              (α_ _ _ _).symm ≪≫
              Bicategory.whiskerRightIso
                (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} dHom qHom) π ≪≫
              (α_ _ _ _))) ≪≫
        TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} dHom qHom fstZ sndZ hpd
      let ecfst : c ≫ fstT ≅ c' ≫ fstT :=
        TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) _ _ ρC ≪≫
          chainFst.symm
      let ecsnd : c ≫ sndT ≅ c' ≫ sndT :=
        TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) _ _ ρC ≪≫
          chainSnd.symm
      refine TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) ecfst ecsnd ?_
      let mmCell : (fstP ≫ rA ≫ fstS) ≫ f ≅ sndP ≫ qHom ≫ π :=
        ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} dHom qHom)
            (rA ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π) f) ≪≫
          Bicategory.whiskerLeftIso _
            ((α_ _ _ _) ≪≫
              Bicategory.whiskerLeftIso _
                (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f π)) ≪≫
          Bicategory.whiskerLeftIso _ (α_ _ _ _).symm ≪≫
          Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso er2 π) ≪≫
          (α_ _ _ _).symm ≪≫
          Bicategory.whiskerRightIso
            (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} dHom qHom) π ≪≫
          (α_ _ _ _))
      let cellT : fstQ ≫ f ≅ sndQ ≫ π' ≫ (𝟙 S.toSchPseudofunctor) :=
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (qHom.vcomp π) ≪≫
          Bicategory.whiskerLeftIso
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (qHom.vcomp π)) cellQ)
      exact relativeDmCotangentChart_pasting
        (W := (ofAlgSpace Z).toSchPseudofunctor)
        (P := TauCeti.Stack.twoFiberProduct.{u + 1, u} dHom qHom)
        (Q := TauCeti.Stack.twoFiberProduct.{u + 1, u} f (qHom.vcomp π))
        (T := TauCeti.Stack.twoFiberProduct.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)))
        (A1 := (ofAlgSpace ((strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idX A.source.map)
          (fun m => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX
            A.source m).1.1)
          (fun m => (relativeCechAlgebraicSpaceModels hX.isAlgebraicStack idX hIdX
            A.source m).1.2)).obj n)).toSchPseudofunctor)
        (B1 := (ofAlgSpace ((strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idS B.base.map)
          (fun m => (relativeCechAlgebraicSpaceModels hS idS hIdS B.base m).1.1)
          (fun m => (relativeCechAlgebraicSpaceModels hS idS hIdS B.base m).1.2)).obj
            n)).toSchPseudofunctor)
        (X := X.toSchPseudofunctor) (S := S.toSchPseudofunctor)
        (V := S.toSchPseudofunctor)
        (S1 := (ofAlgSpace ((strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idS A.base.map)
          (fun m => (relativeCechAlgebraicSpaceModels hS idS hIdS A.base m).1.1)
          (fun m => (relativeCechAlgebraicSpaceModels hS idS hIdS A.base m).1.2)).obj
            n)).toSchPseudofunctor)
        (Qsrc := TauCeti.Stack.twoFiberProduct.{u + 1, u} f π)
        (fstZ := fstZ) (sndZ := sndZ) (αa := α) (dHom := dHom) (qHom := qHom)
        (πa := π) (πb := π') (vv := 𝟙 S.toSchPseudofunctor) (ff := f) (rA := rA)
        (fstS := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f π)
        (sndS := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f π)
        (fstP := fstP) (sndP := sndP) (fstQ := fstQ) (sndQ := sndQ)
        (fstT := fstT) (sndT := sndT) (z := z) (mm := mm) (eT := eT) (c := c)
        (isoP := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} dHom qHom)
        (isoQ := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (qHom.vcomp π))
        (isoT := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)))
        (isoS := TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f π)
        (hpd := hpd) (cellQ := cellQ) (cellA := cellA) (er1 := er1) (er2 := er2)
        (zF := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} dHom qHom fstZ sndZ hpd)
        (zS := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} dHom qHom fstZ sndZ hpd)
        (mmF := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (qHom.vcomp π)
          (fstP ≫ rA ≫ fstS) sndP
          mmCell)
        (mmS := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (qHom.vcomp π)
          (fstP ≫ rA ≫ fstS) sndP
          mmCell)
        (eTF := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
          fstQ sndQ
          cellT)
        (eTS := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor))
          fstQ sndQ
          cellT)
        (cF := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) _ _ ρC)
        (cS := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f (π'.vcomp (𝟙 S.toSchPseudofunctor)) _ _ ρC)
        (θmm := mmCell)
        (θeT := cellT)
        (θc := ρC)
        (hzW := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u}
          dHom qHom fstZ sndZ hpd)
        (hmW := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u}
          f (qHom.vcomp π) (fstP ≫ rA ≫ fstS) sndP
          mmCell)
        (heTW := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u}
          f (π'.vcomp (𝟙 S.toSchPseudofunctor)) fstQ sndQ
          cellT)
        (hcW := TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u}
          f (π'.vcomp (𝟙 S.toSchPseudofunctor)) _ _ ρC)
        (ecfst := ecfst) (ecsnd := ecsnd) (hecfst := rfl) (hecSnd := rfl)
        (hrAComm := hrAComm)
        (hθmm := by dsimp only [mmCell, fstP, fstS])
        (hθeT := by dsimp only [cellT, sndQ])
        (hθc := by dsimp only [ρC, fstZ, α, dHom, qHom, π, d, q])
    exact isRepresentableWith_of_iso hiso.symm hm'
  refine ⟨c, hc, TauCeti.Stack.twoFiberProduct.liftCompFst f (π'.vcomp (𝟙 S.toSchPseudofunctor)) _ _ ρC,
    TauCeti.Stack.twoFiberProduct.liftCompSnd f (π'.vcomp (𝟙 S.toSchPseudofunctor)) _ _ ρC, ?_⟩
  dsimp only [c]
  rw [TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom]
  simp

end HodgeAtoms.Stack
