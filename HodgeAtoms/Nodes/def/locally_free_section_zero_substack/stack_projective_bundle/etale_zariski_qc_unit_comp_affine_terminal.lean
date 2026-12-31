module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.AffineScheme
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_lifted_qc_affine_exact_presentation
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_geometric_affine_sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_pullback_ring_map_bijective_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_module_over_right_adjoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.TensorQuasicoherent
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleCounit

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits MonoidalCategory Opposite
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u w

set_option backward.isDefEq.respectTransparency false in
/-- For any morphism of small ringed topoi `φ : (Sh(D, K), S) → (Sh(C, J), R)`,
if the adjoint ring map `R → φ_* S` is bijective on sections over `X`, then the
composite module-pullback adjunction unit at the unit sheaf of `R`-modules is
bijective on sections over `X`. -/
private theorem modulePullbackUnitBijectiveOfRingMapAux
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) (X : C)
    (hrm : Function.Bijective
      ((((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R S)
        φ.structureMap).hom.app (op X)).hom) :
    Function.Bijective
      (((Sheaf.modulePullbackCompAdjunction R S φ).unit.app
        (SheafOfModules.unit (ringCatSheaf R))).val.app (op X)) := by
  let P_fun := Sheaf.modulePullback R S φ
  let adjDir := Sheaf.modulePullbackDirectImageAdjunction R S φ
  let adjComp := Sheaf.modulePullbackCompAdjunction R S φ
  let : (Sheaf.moduleDirectImage φ).LaxMonoidal :=
    Sheaf.moduleDirectImageLaxMonoidal R S φ
  let : P_fun.OplaxMonoidal := adjDir.leftAdjointOplaxMonoidal
  have : IsIso (Functor.OplaxMonoidal.η P_fun) :=
    (Sheaf.modulePullbackOplaxMonoidalIsIso R S φ).1
  let M0 : SheafOfModules.{w} (ringCatSheaf R) := 𝟙_ (SheafOfModules.{w} (ringCatSheaf R))
  have hε_eq :
      adjDir.unit.app M0 ≫ (Sheaf.moduleDirectImage φ).map (Functor.OplaxMonoidal.η P_fun) =
        Sheaf.moduleDirectImageLaxMonoidalEpsilon φ := by
    have h := congrArg (adjDir.homEquiv M0 (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))))
      (Adjunction.leftAdjointOplaxMonoidal_η adjDir)
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit] at h
    exact h
  have hεBij : Function.Bijective
      ((Sheaf.moduleDirectImageLaxMonoidalEpsilon φ).val.app (op X)) := by
    have heq_fn :
        ⇑((Sheaf.moduleDirectImageLaxMonoidalEpsilon φ).val.app (op X)) =
        ⇑((((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R S)
          φ.structureMap).hom.app (op X)).hom := by
      funext x
      have h1 : ((Sheaf.moduleDirectImageLaxMonoidalEpsilon φ).val.app (op X)) x =
          ((Sheaf.moduleDirectImageRingMap φ).hom.app (op X)).hom x := rfl
      rw [h1, Sheaf.moduleDirectImageRingMap_def]
      rfl
    rw [heq_fn]
    exact hrm
  have hmapIso : Function.Bijective
      (((Sheaf.moduleDirectImage φ).map (Functor.OplaxMonoidal.η P_fun)).val.app (op X)) :=
    (ConcreteCategory.isIso_iff_bijective _).mp
      (Stacks.Root.SheafOfModules.isIso_val_app_of_isIso _ inferInstance _)
  have hdirUnitBij : Function.Bijective ((adjDir.unit.app M0).val.app (op X)) := by
    have hcomp_fn :
        ⇑(((Sheaf.moduleDirectImage φ).map (Functor.OplaxMonoidal.η P_fun)).val.app (op X)) ∘
          ⇑((adjDir.unit.app M0).val.app (op X)) =
        ⇑((Sheaf.moduleDirectImageLaxMonoidalEpsilon φ).val.app (op X)) := by
      funext x
      exact ConcreteCategory.congr_hom (congrArg (fun k => k.val.app (op X)) hε_eq) x
    have hcomp_bij : Function.Bijective
        (⇑(((Sheaf.moduleDirectImage φ).map (Functor.OplaxMonoidal.η P_fun)).val.app (op X)) ∘
          ⇑((adjDir.unit.app M0).val.app (op X))) := by
      rw [hcomp_fn]
      exact hεBij
    exact (Function.Bijective.of_comp_iff' hmapIso _).mp hcomp_bij
  have hgen : ∀ {P Q Tmod : SheafOfModules.{w} (ringCatSheaf R)}
      (f : P ⟶ Q) (e : Q = Tmod),
      Function.Bijective ((f ≫ eqToHom e).val.app (op X)) →
      Function.Bijective (f.val.app (op X)) := by
    intro P Q Tmod f e hf
    subst e
    simpa only [eqToHom_refl, Category.comp_id] using hf
  have hdir' : Function.Bijective
      ((adjComp.unit.app M0 ≫
        eqToHom (Sheaf.modulePullbackDirectImageComparisonObj φ (P_fun.obj M0))).val.app (op X)) := by
    rw [← Sheaf.modulePullbackDirectImageUnitApp_eq R S φ M0]
    exact hdirUnitBij
  exact hgen (adjComp.unit.app M0)
    (Sheaf.modulePullbackDirectImageComparisonObj φ (P_fun.obj M0)) hdir'

set_option backward.isDefEq.respectTransparency false in
/-- Over an affine scheme `T`, the composite pullback-direct-image adjunction
unit at the unit sheaf of modules along `etaleZariskiRingedToposMorphism T` is
bijective on global sections over `⊤`. -/
private theorem etaleZariskiTerminalUnitBijectiveAux (T : Scheme.{u}) (hT : IsAffine T) :
    Function.Bijective
      (((Sheaf.modulePullbackCompAdjunction
          (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
          (etaleZariskiRingedToposMorphism T)).unit.app
        (SheafOfModules.unit (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1))).val.app
        (Opposite.op (AsSmall.equiv.functor.obj (⊤ : T.Opens)))) := by
  classical
  have : IsAffine T := hT
  have htopAff : IsAffine (⊤ : T.Opens).toScheme := isAffineOpen_top T
  let A := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let Y := (schemeStack T).toSchPseudofunctor
  let B := structureSheafCommRing Y
  let K := etaleTopology Y
  let chartT := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
  let G := zariskiRestrictionSiteFunctor Y T chartT.v chartT.isEtale
  let U0 : AlgebraicSpaceEtaleObject Y := G.obj (⊤ : T.Opens)
  let φ := etaleZariskiRingedToposMorphism T
  let ψ := Sheaf.modulePullbackRingMap φ
  let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  let J₀ := Opens.grothendieckTopology T
  let J := e.inverse.inducedTopology J₀
  let M0 : SheafOfModules.{u + 1} (ringCatSheaf A) := SheafOfModules.unit (ringCatSheaf A)
  have hM0 : SheafOfModules.isQuasicoherent (ringCatSheaf A) M0 := by
    apply SheafOfModules.Presentation.isQuasicoherent
    exact SheafOfModules.presentationOfIsCokernelFree
      (0 : SheafOfModules.free PUnit.{u + 2} ⟶ SheafOfModules.free PUnit.{u + 2})
      (TauCeti.SheafOfModules.freePUnitIsoUnit (ringCatSheaf A)).hom (by simp)
      (Stacks.CategoryTheory.Limits.isColimitCokernelCoforkOfIso
        (TauCeti.SheafOfModules.freePUnitIsoUnit (ringCatSheaf A)))
  have hgeo := etaleZariskiQcUnitGeometricAffineSections T ⊤ htopAff M0 hM0
  have hkU : Function.Bijective
      ((((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).unit.app A).hom.app
        (op (e.functor.obj ⊤))).hom) := by
    let : @BraidedCategory (Sheaf J (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf K (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    have hagree := (RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement
      φ.geometric A ((ringedInverseImage φ.geometric).obj A)).1 (𝟙 _)
    have hid : (RingedToposMorphism.underlyingDirectImageIdentification φ.geometric).inv.app
        ((ringedInverseImage φ.geometric).obj A) = 𝟙 _ := rfl
    have hfunEq : ⇑((((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).unit.app A).hom.app
          (op (e.functor.obj ⊤))).hom) =
        ⇑(((Sheaf.moduleInverseImageDirectImageAdjunction φ).unit.app M0).val.app
          (op (e.functor.obj ⊤))) := by
      rw [Adjunction.homEquiv_id, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_id, hid] at hagree
      funext a
      have happ := ConcreteCategory.congr_hom
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hagree) (op (e.functor.obj ⊤))) a
      with_unfolding_all
        exact happ
    rw [hfunEq]
    exact hgeo
  have hstrMap : Function.Bijective
      ((((ringedDirectImage φ.geometric).map φ.structureMap).hom.app
        (op (e.functor.obj ⊤))).hom) := by
    let F := e.inverse ⋙ G
    let : G.IsContinuous J₀ K :=
      openRestriction_isContinuous Y T G
        (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
    let : F.IsContinuous J K := Functor.isContinuous_comp e.inverse G J J₀ K
    let : @BraidedCategory (Sheaf J (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : @BraidedCategory (Sheaf K (Type (u + 1))) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    obtain ⟨δ, -⟩ := ringedDirectImage_precomposition F φ.geometric rfl
    have hψiso : IsIso (ψ.hom.app (op U0)) :=
      (etaleZariskiPullbackRingMapBijectiveAffine T ⊤ htopAff).some
    have hψbij : Function.Bijective (φ.structureMap.hom.app (op U0)).hom :=
      (ConcreteCategory.isIso_iff_bijective (ψ.hom.app (op U0))).mp hψiso
    have hnat := δ.hom.naturality φ.structureMap
    have hnat_app :
        ((F.sheafPushforwardContinuous CommRingCat.{u + 1} J K).map φ.structureMap).hom.app
            (op (e.functor.obj ⊤)) ≫
          (δ.hom.app B).hom.app (op (e.functor.obj ⊤)) =
        (δ.hom.app ((ringedInverseImage φ.geometric).obj A)).hom.app (op (e.functor.obj ⊤)) ≫
          ((ringedDirectImage φ.geometric).map φ.structureMap).hom.app (op (e.functor.obj ⊤)) :=
      congrArg (fun k => k.hom.app (op (e.functor.obj ⊤))) hnat
    have hδA : Function.Bijective
        (((δ.hom.app ((ringedInverseImage φ.geometric).obj A)).hom.app (op (e.functor.obj ⊤))).hom) :=
      (ConcreteCategory.isIso_iff_bijective
        ((δ.hom.app ((ringedInverseImage φ.geometric).obj A)).hom.app (op (e.functor.obj ⊤)))).mp
        inferInstance
    have hδB : Function.Bijective
        (((δ.hom.app B).hom.app (op (e.functor.obj ⊤))).hom) :=
      (ConcreteCategory.isIso_iff_bijective
        ((δ.hom.app B).hom.app (op (e.functor.obj ⊤)))).mp inferInstance
    have hlhs : Function.Bijective
        (⇑(((δ.hom.app B).hom.app (op (e.functor.obj ⊤))).hom) ∘
          ⇑((φ.structureMap.hom.app (op U0)).hom)) := hδB.comp hψbij
    have heq_fn :
        ⇑(((δ.hom.app B).hom.app (op (e.functor.obj ⊤))).hom) ∘
          ⇑((φ.structureMap.hom.app (op U0)).hom) =
        ⇑((((ringedDirectImage φ.geometric).map φ.structureMap).hom.app
            (op (e.functor.obj ⊤))).hom) ∘
          ⇑(((δ.hom.app ((ringedInverseImage φ.geometric).obj A)).hom.app
            (op (e.functor.obj ⊤))).hom) := by
      funext x
      exact ConcreteCategory.congr_hom hnat_app x
    rw [heq_fn] at hlhs
    exact (Function.Bijective.of_comp_iff _ hδA).mp hlhs
  have hrmBij : Function.Bijective
      ((((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv A B)
        φ.structureMap).hom.app (op (e.functor.obj ⊤))).hom := by
    have hrm :
        ((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv A B)
          φ.structureMap =
        (RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).unit.app A ≫
          (ringedDirectImage φ.geometric).map φ.structureMap :=
      (RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv_unit A B φ.structureMap
    have heq_fn :
        ⇑((((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv A B)
          φ.structureMap).hom.app (op (e.functor.obj ⊤))).hom =
        ⇑((((ringedDirectImage φ.geometric).map φ.structureMap).hom.app
            (op (e.functor.obj ⊤))).hom) ∘
          ⇑((((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).unit.app A).hom.app
            (op (e.functor.obj ⊤))).hom) := by
      funext x
      exact ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app (op (e.functor.obj ⊤))) hrm) x
    rw [heq_fn]
    exact hstrMap.comp hkU
  let : HasSheafify J AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1} J
  let : J.WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u + 1} J
  exact modulePullbackUnitBijectiveOfRingMapAux A B φ (e.functor.obj ⊤) hrmBij

/-- Addition on global sections over `⊤` of the direct image of the pushforward
of an étale module along `etaleZariskiRingedToposMorphism T` agrees with
addition in the étale module at the chart of `⊤`. -/
private theorem etaleZariskiTerminalDirectImageAddAux (T : Scheme.{u})
    (Q : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (x y : Q.val.obj (op ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
      (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v)
      (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale)).obj (⊤ : T.Opens)))) :
    let φ := etaleZariskiRingedToposMorphism T
    let ψ := Sheaf.modulePullbackRingMap φ
    let R_fun := SheafOfModules.pushforward.{u + 1} ψ ⋙
      Sheaf.moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }
    @HAdd.hAdd ((R_fun.obj Q).val.obj (op (AsSmall.equiv.functor.obj (⊤ : T.Opens))))
      ((R_fun.obj Q).val.obj (op (AsSmall.equiv.functor.obj (⊤ : T.Opens))))
      ((R_fun.obj Q).val.obj (op (AsSmall.equiv.functor.obj (⊤ : T.Opens)))) _ x y = x + y := by
  let φ := etaleZariskiRingedToposMorphism T
  let ψ := Sheaf.modulePullbackRingMap φ
  let A := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let A' := (ringedInverseImage φ.geometric).obj A
  let K := etaleTopology (schemeStack T).toSchPseudofunctor
  let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  let P := (SheafOfModules.pushforward.{u + 1} ψ).obj Q
  let : @BraidedCategory (Sheaf (e.inverse.inducedTopology (Opens.grothendieckTopology T))
      (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let _ : PreservesLimitsOfSize.{0, 0} φ.geometric.R :=
    φ.geometric.adj.rightAdjoint_preservesLimits
  let hPfin : PreservesFiniteProducts φ.geometric.R := inferInstance
  let hF := @Functor.Monoidal.ofChosenFiniteProducts _ _ _ _ _ _ φ.geometric.R hPfin
  let XM := (SheafOfModules.toSheaf (ringCatSheaf A') ⋙
    sheafCompose K (forget AddCommGrpCat.{u + 1})).obj P
  let μXX := @Functor.LaxMonoidal.μ _ _ _ _ _ _ φ.geometric.R hF.toLaxMonoidal XM XM
  have hμfst : (μXX.hom.app (op (e.functor.obj ⊤)) (x, y)).1 = x :=
    congrArg (fun m => m.hom.app (op (e.functor.obj ⊤)) (x, y))
      (@Functor.Monoidal.μ_fst _ _ _ _ _ _ φ.geometric.R hF XM XM)
  have hμsnd : (μXX.hom.app (op (e.functor.obj ⊤)) (x, y)).2 = y :=
    congrArg (fun m => m.hom.app (op (e.functor.obj ⊤)) (x, y))
      (@Functor.Monoidal.μ_snd _ _ _ _ _ _ φ.geometric.R hF XM XM)
  have hμ : μXX.hom.app (op (e.functor.obj ⊤)) (x, y) = (x, y) := Prod.ext hμfst hμsnd
  have h1 := Sheaf.moduleDirectImage_add_app
    { geometric := φ.geometric, structureMap := 𝟙 _ } P (op (e.functor.obj ⊤)) hPfin x y
  dsimp only at h1
  refine h1.trans ?_
  change ((φ.geometric.R.map (Sheaf.moduleSheafAdditiveObject A' P).toAddMonObj.add).hom.app
    (op (e.functor.obj ⊤)) (μXX.hom.app (op (e.functor.obj ⊤)) (x, y))) = x + y
  rw [hμ]
  rfl

/-- If a natural transformation `τ : G₁ ⟶ G₂` between `AddCommGrpCat`-valued
functors is an isomorphism at `U`, and both `G₁` and `G₂` preserve the two
coproducts of copies of `U` and the cokernel `f : ∐_I U ⟶ ∐_J U`,
`p : ∐_J U ⟶ N`, then `τ` is an isomorphism at `N`. -/
private theorem natTransIsIsoOfPresentationColimitsAux
    {𝒞 : Type*} [Category.{w} 𝒞] [HasZeroMorphisms 𝒞]
    {U N : 𝒞} {I J : Type w}
    [HasCoproduct fun _ : I => U] [HasCoproduct fun _ : J => U]
    {f : (∐ fun _ : I => U) ⟶ (∐ fun _ : J => U)}
    {p : (∐ fun _ : J => U) ⟶ N}
    {G₁ G₂ : 𝒞 ⥤ AddCommGrpCat.{w}}
    (τ : G₁ ⟶ G₂)
    (hτU : IsIso (τ.app U))
    {hfp₁ : G₁.map f ≫ G₁.map p = 0}
    {hfp₂ : G₂.map f ≫ G₂.map p = 0}
    (hcok₁ : IsColimit (CokernelCofork.ofπ (f := G₁.map f) (G₁.map p) hfp₁))
    (hcok₂ : IsColimit (CokernelCofork.ofπ (f := G₂.map f) (G₂.map p) hfp₂))
    (hcopI₁ : IsColimit (Cofan.mk (G₁.obj (∐ fun _ : I => U))
      (fun i => G₁.map (Sigma.ι (fun _ : I => U) i))))
    (hcopJ₁ : IsColimit (Cofan.mk (G₁.obj (∐ fun _ : J => U))
      (fun j => G₁.map (Sigma.ι (fun _ : J => U) j))))
    (hcopI₂ : IsColimit (Cofan.mk (G₂.obj (∐ fun _ : I => U))
      (fun i => G₂.map (Sigma.ι (fun _ : I => U) i))))
    (hcopJ₂ : IsColimit (Cofan.mk (G₂.obj (∐ fun _ : J => U))
      (fun j => G₂.map (Sigma.ι (fun _ : J => U) j)))) :
    IsIso (τ.app N) := by
  have hτCoprod : ∀ (Idx : Type w) [HasCoproduct fun _ : Idx => U],
      IsColimit (Cofan.mk (G₁.obj (∐ fun _ : Idx => U))
        (fun k => G₁.map (Sigma.ι (fun _ : Idx => U) k))) →
      IsColimit (Cofan.mk (G₂.obj (∐ fun _ : Idx => U))
        (fun k => G₂.map (Sigma.ι (fun _ : Idx => U) k))) →
      IsIso (τ.app (∐ fun _ : Idx => U)) := by
    intro Idx _ hZ hE
    let e0 : G₁.obj U ≅ G₂.obj U := asIso (τ.app U)
    let hZ' : IsColimit (Cofan.mk (G₁.obj (∐ fun _ : Idx => U))
        (fun k => e0.inv ≫ G₁.map (Sigma.ι (fun _ : Idx => U) k))) := by
      refine IsColimit.equivOfNatIsoOfIso (Discrete.natIso (fun _ => e0)) _ _ ?_ hZ
      exact Cocone.ext (Iso.refl _) (fun ⟨k⟩ => by simp)
    let isoC := IsColimit.coconePointUniqueUpToIso hZ' hE
    have heq : τ.app (∐ fun _ : Idx => U) = isoC.hom := by
      refine hZ'.hom_ext (fun ⟨k⟩ => ?_)
      have hfac := IsColimit.comp_coconePointUniqueUpToIso_hom hZ' hE ⟨k⟩
      change (e0.inv ≫ G₁.map (Sigma.ι (fun _ : Idx => U) k)) ≫ isoC.hom =
        G₂.map (Sigma.ι (fun _ : Idx => U) k) at hfac
      change (e0.inv ≫ G₁.map (Sigma.ι (fun _ : Idx => U) k)) ≫ τ.app _ =
        (e0.inv ≫ G₁.map (Sigma.ι (fun _ : Idx => U) k)) ≫ isoC.hom
      rw [hfac, Category.assoc, τ.naturality (Sigma.ι (fun _ : Idx => U) k), ← Category.assoc]
      change (e0.inv ≫ e0.hom) ≫ _ = _
      rw [e0.inv_hom_id, Category.id_comp]
    rw [heq]
    infer_instance
  have hτI : IsIso (τ.app (∐ fun _ : I => U)) := hτCoprod I hcopI₁ hcopI₂
  have hτJ : IsIso (τ.app (∐ fun _ : J => U)) := hτCoprod J hcopJ₁ hcopJ₂
  let eI : G₁.obj (∐ fun _ : I => U) ≅ G₂.obj (∐ fun _ : I => U) :=
    asIso (τ.app (∐ fun _ : I => U))
  let eJ : G₁.obj (∐ fun _ : J => U) ≅ G₂.obj (∐ fun _ : J => U) :=
    asIso (τ.app (∐ fun _ : J => U))
  have hf_nat : G₁.map f ≫ eJ.hom = eI.hom ≫ G₂.map f := τ.naturality f
  have h1 : G₂.map f ≫ eJ.inv = eI.inv ≫ G₁.map f := by
    rw [Iso.comp_inv_eq, Category.assoc, hf_nat, Iso.inv_hom_id_assoc]
  have h0Z' : G₂.map f ≫ eJ.inv ≫ G₁.map p = 0 := by
    rw [← Category.assoc, h1, Category.assoc, hfp₁, comp_zero]
  let hZ' : IsColimit (CokernelCofork.ofπ (f := G₂.map f) (eJ.inv ≫ G₁.map p) h0Z') := by
    refine IsColimit.equivOfNatIsoOfIso (parallelPairIsoMk eI eJ hf_nat (by simp)) _ _ ?_ hcok₁
    exact Cocone.ext (Iso.refl _) (by
      rintro (_ | _)
      · change (eI.inv ≫ G₁.map f ≫ G₁.map p) ≫ 𝟙 _ = G₂.map f ≫ eJ.inv ≫ G₁.map p
        rw [Category.comp_id, hfp₁, comp_zero, h0Z']
      · change (eJ.inv ≫ G₁.map p) ≫ 𝟙 _ = eJ.inv ≫ G₁.map p
        simp)
  let isoN := IsColimit.coconePointUniqueUpToIso hZ' hcok₂
  have heq : τ.app N = isoN.hom := by
    refine hZ'.hom_ext (fun j => ?_)
    rcases j with (_ | _)
    · change (G₂.map f ≫ eJ.inv ≫ G₁.map p) ≫ τ.app N =
        (G₂.map f ≫ eJ.inv ≫ G₁.map p) ≫ isoN.hom
      rw [h0Z', zero_comp, zero_comp]
    · have hfac := IsColimit.comp_coconePointUniqueUpToIso_hom hZ' hcok₂ WalkingParallelPair.one
      change (eJ.inv ≫ G₁.map p) ≫ isoN.hom = G₂.map p at hfac
      change (eJ.inv ≫ G₁.map p) ≫ τ.app N = (eJ.inv ≫ G₁.map p) ≫ isoN.hom
      rw [hfac, Category.assoc, τ.naturality p, ← Category.assoc]
      change (eJ.inv ≫ eJ.hom) ≫ _ = _
      rw [eJ.inv_hom_id, Category.id_comp]
  rw [heq]
  infer_instance

/-- Given a fully faithful colimit-preserving functor `L : ModuleCat R ⥤ 𝒟`,
a colimit-preserving functor `H : 𝒞 ⥤ 𝒟` identifying `L(M₀) ≅ H(U)`, and an
evaluation `Γ : 𝒟 ⥤ AddCommGrpCat` such that `G₂ ≅ H ⋙ Γ` and `L ⋙ Γ ≅ forget₂`,
the functor `G₂` sends the free coproducts and cokernel of a presentation
`f : ∐_I U ⟶ ∐_J U`, `p : ∐_J U ⟶ N` to colimits in `AddCommGrpCat`. -/
private theorem presentationColimitsViaFullyFaithfulAux
    {𝒞 𝒟 : Type*} [Category.{w} 𝒞] [Category.{w} 𝒟]
    [HasZeroMorphisms 𝒞] [HasZeroMorphisms 𝒟]
    [HasCoproducts.{w} 𝒟]
    {R : RingCat.{w}} {M₀ : ModuleCat.{w} R}
    {U N : 𝒞} {I J : Type w}
    [HasCoproduct fun _ : I => U] [HasCoproduct fun _ : J => U]
    {f : (∐ fun _ : I => U) ⟶ (∐ fun _ : J => U)}
    {p : (∐ fun _ : J => U) ⟶ N}
    {hfp : f ≫ p = 0}
    (hcok : IsColimit (CokernelCofork.ofπ (f := f) p hfp))
    {L : ModuleCat.{w} R ⥤ 𝒟} (hff : L.FullyFaithful)
    [PreservesColimitsOfSize.{w, w} L] [L.PreservesZeroMorphisms]
    {H : 𝒞 ⥤ 𝒟} [PreservesColimitsOfSize.{w, w} H] [H.PreservesZeroMorphisms]
    {Γ : 𝒟 ⥤ AddCommGrpCat.{w}} {G₂ : 𝒞 ⥤ AddCommGrpCat.{w}}
    (isoΓ : G₂ ≅ H ⋙ Γ)
    (isoLΓ : L ⋙ Γ ≅ forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})
    (eUnitH : L.obj M₀ ≅ H.obj U) :
    Nonempty (IsColimit (Cofan.mk (G₂.obj (∐ fun _ : I => U))
      (fun i => G₂.map (Sigma.ι (fun _ : I => U) i)))) ∧
    Nonempty (IsColimit (Cofan.mk (G₂.obj (∐ fun _ : J => U))
      (fun j => G₂.map (Sigma.ι (fun _ : J => U) j)))) ∧
    ∃ hfp₂ : G₂.map f ≫ G₂.map p = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (f := G₂.map f) (G₂.map p) hfp₂)) := by
  let U_et : ModuleCat.{w} R ⥤ AddCommGrpCat.{w} :=
    forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}
  have : PreservesColimitsOfSize.{w, w} U_et :=
    ModuleCat.forget₂PreservesColimitsOfSize.{w, w, w, w} R
  have hcoprod : ∀ (Idx : Type w) [HasCoproduct fun _ : Idx => U],
      IsColimit (Cofan.mk (G₂.obj (∐ fun _ : Idx => U))
        (fun k => G₂.map (Sigma.ι (fun _ : Idx => U) k))) := by
    intro Idx _
    let freeIdx : ModuleCat.{w} R := ∐ fun _ : Idx => M₀
    let eIdx : L.obj freeIdx ≅ H.obj (∐ fun _ : Idx => U) :=
      PreservesCoproduct.iso L (fun _ : Idx => M₀) ≪≫
      Sigma.mapIso (fun _ => eUnitH) ≪≫
      (PreservesCoproduct.iso H (fun _ : Idx => U)).symm
    let hU : IsColimit (U_et.mapCocone (Cofan.mk freeIdx (fun k => Sigma.ι (fun _ : Idx => M₀) k))) :=
      isColimitOfPreserves U_et (coproductIsCoproduct (fun _ : Idx => M₀))
    let αIdx : U_et.obj freeIdx ≅ G₂.obj (∐ fun _ : Idx => U) :=
      isoLΓ.symm.app freeIdx ≪≫ Γ.mapIso eIdx ≪≫ isoΓ.symm.app (∐ fun _ : Idx => U)
    let α0 : U_et.obj M₀ ≅ G₂.obj U :=
      isoLΓ.symm.app M₀ ≪≫ Γ.mapIso eUnitH ≪≫ isoΓ.symm.app U
    refine IsColimit.equivOfNatIsoOfIso (Discrete.natIso (fun _ => α0)) _ _ ?_ hU
    refine Cocone.ext αIdx (fun ⟨k⟩ => ?_)
    change (α0.inv ≫ U_et.map (Sigma.ι (fun _ : Idx => M₀) k)) ≫ αIdx.hom =
      G₂.map (Sigma.ι (fun _ : Idx => U) k)
    rw [Category.assoc]
    refine (Iso.inv_comp_eq α0).mpr ?_
    have hcommH : L.map (Sigma.ι (fun _ : Idx => M₀) k) ≫ eIdx.hom =
        eUnitH.hom ≫ H.map (Sigma.ι (fun _ : Idx => U) k) := by
      have hιL : L.map (Sigma.ι (fun _ : Idx => M₀) k) ≫
          (PreservesCoproduct.iso L (fun _ : Idx => M₀)).hom =
          Sigma.ι (fun _ : Idx => L.obj M₀) k :=
        ((Iso.comp_inv_eq (PreservesCoproduct.iso L (fun _ : Idx => M₀))).mp
          (by simp [PreservesCoproduct.iso_inv, sigmaComparison])).symm
      have hιH : H.map (Sigma.ι (fun _ : Idx => U) k) ≫
          (PreservesCoproduct.iso H (fun _ : Idx => U)).hom =
          Sigma.ι (fun _ : Idx => H.obj U) k :=
        ((Iso.comp_inv_eq (PreservesCoproduct.iso H (fun _ : Idx => U))).mp
          (by simp [PreservesCoproduct.iso_inv, sigmaComparison])).symm
      have hιS : Sigma.ι (fun _ : Idx => L.obj M₀) k ≫ (Sigma.mapIso (fun _ : Idx => eUnitH)).hom =
          eUnitH.hom ≫ Sigma.ι (fun _ : Idx => H.obj U) k := by
        simp [Sigma.mapIso]
      dsimp only [eIdx, Iso.trans_hom, Iso.symm_hom]
      rw [← Category.assoc, ← Category.assoc, hιL, hιS, Category.assoc]
      congr 1
      rw [Iso.comp_inv_eq]
      exact hιH.symm
    have hnatL : U_et.map (Sigma.ι (fun _ : Idx => M₀) k) ≫ isoLΓ.inv.app freeIdx =
        isoLΓ.inv.app M₀ ≫ Γ.map (L.map (Sigma.ι (fun _ : Idx => M₀) k)) :=
      isoLΓ.inv.naturality (Sigma.ι (fun _ : Idx => M₀) k)
    have hnatΓ : Γ.map (H.map (Sigma.ι (fun _ : Idx => U) k)) ≫ isoΓ.inv.app (∐ fun _ : Idx => U) =
        isoΓ.inv.app U ≫ G₂.map (Sigma.ι (fun _ : Idx => U) k) :=
      isoΓ.inv.naturality (Sigma.ι (fun _ : Idx => U) k)
    change U_et.map (Sigma.ι (fun _ : Idx => M₀) k) ≫
        (isoLΓ.inv.app freeIdx ≫ Γ.map eIdx.hom) ≫ isoΓ.inv.app (∐ fun _ : Idx => U) =
      ((isoLΓ.inv.app M₀ ≫ Γ.map eUnitH.hom) ≫ isoΓ.inv.app U) ≫
        G₂.map (Sigma.ι (fun _ : Idx => U) k)
    rw [← Category.assoc, ← Category.assoc, hnatL, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc]
    refine congrArg (isoLΓ.inv.app M₀ ≫ ·) ?_
    rw [← Category.assoc, ← Γ.map_comp, hcommH, Γ.map_comp, Category.assoc, hnatΓ]
  -- Cokernel preservation
  let freeI : ModuleCat.{w} R := ∐ fun _ : I => M₀
  let freeJ : ModuleCat.{w} R := ∐ fun _ : J => M₀
  let eI : L.obj freeI ≅ H.obj (∐ fun _ : I => U) :=
    PreservesCoproduct.iso L (fun _ : I => M₀) ≪≫
    Sigma.mapIso (fun _ => eUnitH) ≪≫
    (PreservesCoproduct.iso H (fun _ : I => U)).symm
  let eJ : L.obj freeJ ≅ H.obj (∐ fun _ : J => U) :=
    PreservesCoproduct.iso L (fun _ : J => M₀) ≪≫
    Sigma.mapIso (fun _ => eUnitH) ≪≫
    (PreservesCoproduct.iso H (fun _ : J => U)).symm
  let d0 : freeI ⟶ freeJ := hff.preimage (eI.hom ≫ H.map f ≫ eJ.inv)
  have hd0 : L.map d0 = eI.hom ≫ H.map f ≫ eJ.inv := hff.map_preimage _
  have hcokH : IsColimit (CokernelCofork.ofπ (f := H.map f) (H.map p)
      (by rw [← H.map_comp, hfp]; exact H.map_zero _ _)) :=
    CokernelCofork.mapIsColimit (CokernelCofork.ofπ p hfp) hcok H
  have h0L : L.map d0 ≫ L.map (cokernel.π d0) = 0 := by
    rw [← L.map_comp, cokernel.condition]; exact L.map_zero _ _
  have hcokL : IsColimit (CokernelCofork.ofπ (f := L.map d0) (L.map (cokernel.π d0)) h0L) :=
    CokernelCofork.mapIsColimit (CokernelCofork.ofπ (cokernel.π d0) (cokernel.condition d0))
      (cokernelIsCokernel d0) L
  have hf_eq : L.map d0 ≫ eJ.hom = eI.hom ≫ H.map f := by
    rw [hd0, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h1 : H.map f ≫ eJ.inv = eI.inv ≫ L.map d0 := by
    rw [hd0, Iso.inv_hom_id_assoc]
  have h0L' : H.map f ≫ eJ.inv ≫ L.map (cokernel.π d0) = 0 := by
    rw [← Category.assoc, h1, Category.assoc, h0L, comp_zero]
  let hcokL' : IsColimit (CokernelCofork.ofπ (f := H.map f) (eJ.inv ≫ L.map (cokernel.π d0)) h0L') := by
    refine IsColimit.equivOfNatIsoOfIso (parallelPairIsoMk eI eJ hf_eq (by simp)) _ _ ?_ hcokL
    exact Cocone.ext (Iso.refl _) (by
      rintro (_ | _)
      · change (eI.inv ≫ L.map d0 ≫ L.map (cokernel.π d0)) ≫ 𝟙 _ =
          H.map f ≫ eJ.inv ≫ L.map (cokernel.π d0)
        rw [Category.comp_id, h0L, comp_zero, h0L']
      · change (eJ.inv ≫ L.map (cokernel.π d0)) ≫ 𝟙 _ = eJ.inv ≫ L.map (cokernel.π d0)
        simp)
  let eN : L.obj (cokernel d0) ≅ H.obj N := IsColimit.coconePointUniqueUpToIso hcokL' hcokH
  have heN_comm : L.map (cokernel.π d0) ≫ eN.hom = eJ.hom ≫ H.map p := by
    have hfac := IsColimit.comp_coconePointUniqueUpToIso_hom hcokL' hcokH WalkingParallelPair.one
    change (eJ.inv ≫ L.map (cokernel.π d0)) ≫ eN.hom = H.map p at hfac
    rw [Category.assoc] at hfac
    exact (Iso.inv_comp_eq eJ).mp hfac
  have h0U : U_et.map d0 ≫ U_et.map (cokernel.π d0) = 0 := by
    rw [← U_et.map_comp, cokernel.condition]; exact U_et.map_zero _ _
  have hcokU : IsColimit (CokernelCofork.ofπ (f := U_et.map d0) (U_et.map (cokernel.π d0)) h0U) :=
    CokernelCofork.mapIsColimit (CokernelCofork.ofπ (cokernel.π d0) (cokernel.condition d0))
      (cokernelIsCokernel d0) U_et
  let βI : U_et.obj freeI ≅ G₂.obj (∐ fun _ : I => U) :=
    isoLΓ.symm.app freeI ≪≫ Γ.mapIso eI ≪≫ isoΓ.symm.app (∐ fun _ : I => U)
  let βJ : U_et.obj freeJ ≅ G₂.obj (∐ fun _ : J => U) :=
    isoLΓ.symm.app freeJ ≪≫ Γ.mapIso eJ ≪≫ isoΓ.symm.app (∐ fun _ : J => U)
  let βN : U_et.obj (cokernel d0) ≅ G₂.obj N :=
    isoLΓ.symm.app (cokernel d0) ≪≫ Γ.mapIso eN ≪≫ isoΓ.symm.app N
  have hf_comm : U_et.map d0 ≫ βJ.hom = βI.hom ≫ G₂.map f := by
    change U_et.map d0 ≫ (isoLΓ.inv.app freeJ ≫ Γ.map eJ.hom) ≫ isoΓ.inv.app _ =
      ((isoLΓ.inv.app freeI ≫ Γ.map eI.hom) ≫ isoΓ.inv.app _) ≫ G₂.map f
    have hnatL : U_et.map d0 ≫ isoLΓ.inv.app freeJ =
        isoLΓ.inv.app freeI ≫ Γ.map (L.map d0) := isoLΓ.inv.naturality d0
    have hnatΓ : Γ.map (H.map f) ≫ isoΓ.inv.app _ =
        isoΓ.inv.app _ ≫ G₂.map f := isoΓ.inv.naturality f
    rw [← Category.assoc, ← Category.assoc, hnatL, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc]
    refine congrArg (isoLΓ.inv.app freeI ≫ ·) ?_
    rw [← Category.assoc, ← Γ.map_comp, hd0, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Γ.map_comp, Category.assoc, hnatΓ]
  have hp_comm : U_et.map (cokernel.π d0) ≫ βN.hom = βJ.hom ≫ G₂.map p := by
    change U_et.map (cokernel.π d0) ≫ (isoLΓ.inv.app (cokernel d0) ≫ Γ.map eN.hom) ≫ isoΓ.inv.app N =
      ((isoLΓ.inv.app freeJ ≫ Γ.map eJ.hom) ≫ isoΓ.inv.app _) ≫ G₂.map p
    have hnatL : U_et.map (cokernel.π d0) ≫ isoLΓ.inv.app (cokernel d0) =
        isoLΓ.inv.app freeJ ≫ Γ.map (L.map (cokernel.π d0)) :=
      isoLΓ.inv.naturality (cokernel.π d0)
    have hnatΓ : Γ.map (H.map p) ≫ isoΓ.inv.app N =
        isoΓ.inv.app _ ≫ G₂.map p := isoΓ.inv.naturality p
    rw [← Category.assoc, ← Category.assoc, hnatL, Category.assoc, Category.assoc, Category.assoc,
      Category.assoc]
    refine congrArg (isoLΓ.inv.app freeJ ≫ ·) ?_
    rw [← Category.assoc, ← Γ.map_comp, heN_comm, Γ.map_comp, Category.assoc, hnatΓ]
  have hfp₂ : G₂.map f ≫ G₂.map p = 0 := by
    refine (Iso.cancel_iso_hom_left βI _ _).mp ?_
    rw [← Category.assoc, ← hf_comm, Category.assoc, ← hp_comm, ← Category.assoc, h0U,
      zero_comp, comp_zero]
  have hcok₂ : IsColimit (CokernelCofork.ofπ (f := G₂.map f) (G₂.map p) hfp₂) := by
    refine IsColimit.equivOfNatIsoOfIso (parallelPairIsoMk βI βJ hf_comm (by simp)) _ _ ?_ hcokU
    exact Cocone.ext βN (by
      rintro (_ | _)
      · change (βI.inv ≫ U_et.map d0 ≫ U_et.map (cokernel.π d0)) ≫ βN.hom = G₂.map f ≫ G₂.map p
        rw [h0U, comp_zero, zero_comp, hfp₂]
      · change (βJ.inv ≫ U_et.map (cokernel.π d0)) ≫ βN.hom = G₂.map p
        rw [Category.assoc]
        exact (Iso.inv_comp_eq βJ).mpr hp_comm)
  exact ⟨⟨hcoprod I⟩, ⟨hcoprod J⟩, hfp₂, ⟨hcok₂⟩⟩

/-- Transporting a global presentation through a left adjoint `P_fun` into
modules over `O`, restricting to the slice over `U0`, changing rings along
`isoS : S ≅ O`, and comparing with the associated sheaf functor on `S.over U0`
whose unit is an isomorphism, evaluation at `U0` sends both free coproducts and
the cokernel of the presentation to colimits in `AddCommGrpCat`. -/
private theorem sliceColimitsOfRingIsoAux
    {𝒞 : Type*} [Category.{u + 1} 𝒞] [HasZeroMorphisms 𝒞]
    {D : Type (u + 1)} [SmallCategory D]
    {K : GrothendieckTopology D}
    {S O : Sheaf K RingCat.{u + 1}} (isoS : S ≅ O) (U0 : D)
    {U N : 𝒞} {I J : Type (u + 1)}
    [HasCoproduct fun _ : I => U] [HasCoproduct fun _ : J => U]
    {f : (∐ fun _ : I => U) ⟶ (∐ fun _ : J => U)}
    {p : (∐ fun _ : J => U) ⟶ N}
    {hfp : f ≫ p = 0}
    (hcok : IsColimit (CokernelCofork.ofπ (f := f) p hfp))
    (P_fun : 𝒞 ⥤ SheafOfModules.{u + 1} O) [P_fun.IsLeftAdjoint]
    (ePUnitH : P_fun.obj U ≅ SheafOfModules.unit O)
    [HasSheafify (K.over U0) AddCommGrpCat.{u + 1}]
    [(K.over U0).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (hIsoL : IsIso (associatedSheafAdjunction (S.over U0) Over.mkIdTerminal).unit) :
    let ΓEt : SheafOfModules.{u + 1} O ⥤ AddCommGrpCat.{u + 1} :=
      SheafOfModules.evaluation O (op U0) ⋙ forget₂ _ AddCommGrpCat.{u + 1}
    Nonempty (IsColimit (Cofan.mk ((P_fun ⋙ ΓEt).obj (∐ fun _ : I => U))
      (fun i => (P_fun ⋙ ΓEt).map (Sigma.ι (fun _ : I => U) i)))) ∧
    Nonempty (IsColimit (Cofan.mk ((P_fun ⋙ ΓEt).obj (∐ fun _ : J => U))
      (fun j => (P_fun ⋙ ΓEt).map (Sigma.ι (fun _ : J => U) j)))) ∧
    ∃ hfp₂ : (P_fun ⋙ ΓEt).map f ≫ (P_fun ⋙ ΓEt).map p = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ (f := (P_fun ⋙ ΓEt).map f) ((P_fun ⋙ ΓEt).map p) hfp₂)) := by
  let ΓEt : SheafOfModules.{u + 1} O ⥤ AddCommGrpCat.{u + 1} :=
    SheafOfModules.evaluation O (op U0) ⋙ forget₂ _ AddCommGrpCat.{u + 1}
  let φS : S.over U0 ≅ O.over U0 :=
    ((Over.forget U0).sheafPushforwardContinuous RingCat.{u + 1} (K.over U0) K).mapIso isoS
  let P_slice : SheafOfModules.{u + 1} (O.over U0) ⥤ SheafOfModules.{u + 1} (S.over U0) :=
    SheafOfModules.restrictScalars.{u + 1} φS.hom
  let Q_slice : SheafOfModules.{u + 1} (S.over U0) ⥤ SheafOfModules.{u + 1} (O.over U0) :=
    SheafOfModules.restrictScalars.{u + 1} φS.inv
  let H : 𝒞 ⥤ SheafOfModules.{u + 1} (S.over U0) :=
    P_fun ⋙ SheafOfModules.overFunctor O U0 ⋙ P_slice
  have hOver : (SheafOfModules.overFunctor.{u + 1} O U0).IsLeftAdjoint :=
    HodgeAtoms.Stack.sheafModuleOverRightAdjoint.{u + 1, u + 1, u + 1} O U0
  let eSlicePush : SheafOfModules.{u + 1} (O.over U0) ≌ SheafOfModules.{u + 1} (S.over U0) :=
    CategoryTheory.Equivalence.mk P_slice Q_slice
      (NatIso.ofComponents
        (fun M =>
          { hom :=
              { val :=
                  { app := fun V => ModuleCat.homMk
                      (𝟙 ((forget₂ _ AddCommGrpCat.{u + 1}).obj (M.val.obj V)))
                      (fun r => by
                        apply ConcreteCategory.hom_ext
                        intro (m : M.val.obj V)
                        change (φS.hom.hom.app V).hom ((φS.inv.hom.app V).hom r) • m = r • m
                        have hlr : (φS.hom.hom.app V).hom ((φS.inv.hom.app V).hom r) = r :=
                          ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app V) φS.inv_hom_id) r
                        rw [hlr])
                    naturality := fun _ => by apply ConcreteCategory.hom_ext; intro m; rfl } }
            inv :=
              { val :=
                  { app := fun V => ModuleCat.homMk
                      (𝟙 ((forget₂ _ AddCommGrpCat.{u + 1}).obj (M.val.obj V)))
                      (fun r => by
                        apply ConcreteCategory.hom_ext
                        intro (m : M.val.obj V)
                        change r • m = (φS.hom.hom.app V).hom ((φS.inv.hom.app V).hom r) • m
                        have hlr : (φS.hom.hom.app V).hom ((φS.inv.hom.app V).hom r) = r :=
                          ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app V) φS.inv_hom_id) r
                        rw [hlr])
                    naturality := fun _ => by apply ConcreteCategory.hom_ext; intro m; rfl } }
            hom_inv_id := by
              apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
              apply ConcreteCategory.hom_ext; intro m; rfl
            inv_hom_id := by
              apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
              apply ConcreteCategory.hom_ext; intro m; rfl })
        (fun _ => by
          apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
          apply ConcreteCategory.hom_ext; intro m; rfl))
      (NatIso.ofComponents
        (fun N =>
          { hom :=
              { val :=
                  { app := fun V => ModuleCat.homMk
                      (𝟙 ((forget₂ _ AddCommGrpCat.{u + 1}).obj (N.val.obj V)))
                      (fun r => by
                        apply ConcreteCategory.hom_ext
                        intro (m : N.val.obj V)
                        change r • m = (φS.inv.hom.app V).hom ((φS.hom.hom.app V).hom r) • m
                        have hlr : (φS.inv.hom.app V).hom ((φS.hom.hom.app V).hom r) = r :=
                          ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app V) φS.hom_inv_id) r
                        rw [hlr])
                    naturality := fun _ => by apply ConcreteCategory.hom_ext; intro m; rfl } }
            inv :=
              { val :=
                  { app := fun V => ModuleCat.homMk
                      (𝟙 ((forget₂ _ AddCommGrpCat.{u + 1}).obj (N.val.obj V)))
                      (fun r => by
                        apply ConcreteCategory.hom_ext
                        intro (m : N.val.obj V)
                        change (φS.inv.hom.app V).hom ((φS.hom.hom.app V).hom r) • m = r • m
                        have hlr : (φS.inv.hom.app V).hom ((φS.hom.hom.app V).hom r) = r :=
                          ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app V) φS.hom_inv_id) r
                        rw [hlr])
                    naturality := fun _ => by apply ConcreteCategory.hom_ext; intro m; rfl } }
            hom_inv_id := by
              apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
              apply ConcreteCategory.hom_ext; intro m; rfl
            inv_hom_id := by
              apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
              apply ConcreteCategory.hom_ext; intro m; rfl })
        (fun _ => by
          apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro V
          apply ConcreteCategory.hom_ext; intro m; rfl))
  have hSlice : P_slice.IsLeftAdjoint := eSlicePush.toAdjunction.isLeftAdjoint
  have hComp1 : (SheafOfModules.overFunctor.{u + 1} O U0 ⋙ P_slice).IsLeftAdjoint :=
    @Functor.isLeftAdjoint_comp _ _ _ _ _ _ _ _ hOver hSlice
  have : H.IsLeftAdjoint :=
    @Functor.isLeftAdjoint_comp _ _ _ _ _ _ _ _ ‹P_fun.IsLeftAdjoint› hComp1
  let ηSUnit : P_slice.obj ((SheafOfModules.overFunctor O U0).obj (SheafOfModules.unit O)) ≅
      SheafOfModules.unit (S.over U0) :=
    { hom :=
        { val :=
            { app := fun V => ModuleCat.homMk ((forget₂ RingCat AddCommGrpCat).map (φS.inv.hom.app V))
                (fun r => by
                  apply ConcreteCategory.hom_ext
                  intro (m : (O.over U0).obj.obj V)
                  change r * (φS.inv.hom.app V).hom m =
                    (φS.inv.hom.app V).hom ((φS.hom.hom.app V).hom r * m)
                  rw [map_mul]
                  have hlr : (φS.inv.hom.app V).hom ((φS.hom.hom.app V).hom r) = r :=
                    ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app V) φS.hom_inv_id) r
                  rw [hlr])
              naturality := fun {V W} g => by
                apply ConcreteCategory.hom_ext
                intro (m : (O.over U0).obj.obj V)
                exact ConcreteCategory.congr_hom (φS.inv.hom.naturality g) m } }
      inv :=
        { val :=
            { app := fun V => ModuleCat.homMk ((forget₂ RingCat AddCommGrpCat).map (φS.hom.hom.app V))
                (fun r => by
                  apply ConcreteCategory.hom_ext
                  intro (m : (S.over U0).obj.obj V)
                  change (φS.hom.hom.app V).hom r * (φS.hom.hom.app V).hom m =
                    (φS.hom.hom.app V).hom (r * m)
                  rw [map_mul])
              naturality := fun {V W} g => by
                apply ConcreteCategory.hom_ext
                intro (m : (S.over U0).obj.obj V)
                exact ConcreteCategory.congr_hom (φS.hom.hom.naturality g) m } }
      hom_inv_id := by
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro V
        apply ConcreteCategory.hom_ext
        intro (m : (O.over U0).obj.obj V)
        exact ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app V) φS.inv_hom_id) m
      inv_hom_id := by
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro V
        apply ConcreteCategory.hom_ext
        intro (m : (S.over U0).obj.obj V)
        exact ConcreteCategory.congr_hom (congrArg (fun k => k.hom.app V) φS.hom_inv_id) m }
  let L := associatedSheafFunctor (S.over U0) Over.mkIdTerminal
  let adjL := associatedSheafAdjunction (S.over U0) Over.mkIdTerminal
  have : L.IsLeftAdjoint := adjL.isLeftAdjoint
  have : IsIso adjL.unit := hIsoL
  let hff := adjL.fullyFaithfulLOfIsIsoUnit
  let R_et : RingCat.{u + 1} := (S.over U0).obj.obj (op (Over.mk (𝟙 U0)))
  let M₀ : ModuleCat.{u + 1} R_et := ModuleCat.of R_et R_et
  let U_et : ModuleCat.{u + 1} R_et ⥤ AddCommGrpCat.{u + 1} :=
    forget₂ (ModuleCat.{u + 1} R_et) AddCommGrpCat.{u + 1}
  let ePUnitM₀ : M₀ ≅ ∐ fun _ : PUnit.{u + 2} => M₀ :=
    { hom := Sigma.ι (fun _ : PUnit.{u + 2} => M₀) PUnit.unit
      inv := Sigma.desc (fun _ => 𝟙 M₀)
      hom_inv_id := Sigma.ι_comp_desc _ PUnit.unit
      inv_hom_id := by
        apply Sigma.hom_ext
        intro ⟨⟩
        rw [Sigma.ι_comp_desc_assoc, Category.id_comp, Category.comp_id] }
  let eUnitH : L.obj M₀ ≅ H.obj U :=
    L.mapIso ePUnitM₀ ≪≫
    associatedSheafFreeIso (S.over U0) Over.mkIdTerminal PUnit.{u + 2} ≪≫
    TauCeti.SheafOfModules.freePUnitIsoUnit (S.over U0) ≪≫
    ηSUnit.symm ≪≫
    (SheafOfModules.overFunctor O U0 ⋙ P_slice).mapIso ePUnitH.symm
  let ΓSlice : SheafOfModules.{u + 1} (S.over U0) ⥤ AddCommGrpCat.{u + 1} :=
    SheafOfModules.evaluation (S.over U0) (op (Over.mk (𝟙 U0))) ⋙ U_et
  let isoΓEt : P_fun ⋙ ΓEt ≅ H ⋙ ΓSlice :=
    NatIso.ofComponents
      (fun M => (AddEquiv.mk' (Equiv.refl ((P_fun.obj M).val.obj (op U0)))
        (fun _ _ => rfl)).toAddCommGrpIso)
      (fun _ => by ext x; rfl)
  let isoLΓ : L ⋙ ΓSlice ≅ U_et :=
    (Functor.associator L (SheafOfModules.evaluation (S.over U0) (op (Over.mk (𝟙 U0)))) U_et).symm ≪≫
    Functor.isoWhiskerRight (asIso adjL.unit).symm U_et ≪≫
    Functor.leftUnitor U_et
  exact presentationColimitsViaFullyFaithfulAux hcok hff isoΓEt isoLΓ eUnitH

set_option backward.isDefEq.respectTransparency false in
/-- Over an affine scheme `T`, the composite pullback-direct-image adjunction
unit along `etaleZariskiRingedToposMorphism T` is bijective on global sections
over `⊤` for every quasi-coherent module `N` in universe `u + 1`. -/
@[blueprint "etale_zariski_qc_unit_comp_affine_terminal"]
theorem etaleZariskiQcUnitCompAffineTerminal (T : Scheme.{u}) (hT : IsAffine T)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1))
    (hN : SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T).1) N) :
    Function.Bijective
      (((Sheaf.modulePullbackCompAdjunction
          (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
          (etaleZariskiRingedToposMorphism T)).unit.app N).val.app
        (Opposite.op (AsSmall.equiv.functor.obj (⊤ : T.Opens)))) := by
  classical
  have : IsAffine T := hT
  have htopAff : IsAffine (⊤ : T.Opens).toScheme := isAffineOpen_top T
  let A := (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let Y := (schemeStack T).toSchPseudofunctor
  let K := etaleTopology Y
  let chartT := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
  let G := zariskiRestrictionSiteFunctor Y T chartT.v chartT.isEtale
  let U0 : AlgebraicSpaceEtaleObject Y := G.obj (⊤ : T.Opens)
  let φ := etaleZariskiRingedToposMorphism T
  let ψ := Sheaf.modulePullbackRingMap φ
  let Oet := ringCatSheaf (structureSheafCommRing Y)
  let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  let P_fun : SheafOfModules.{u + 1} (ringCatSheaf A) ⥤ SheafOfModules.{u + 1} Oet :=
    Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
      (structureSheafCommRing Y) φ
  let R_fun : SheafOfModules.{u + 1} Oet ⥤ SheafOfModules.{u + 1} (ringCatSheaf A) :=
    SheafOfModules.pushforward.{u + 1} ψ ⋙
      Sheaf.moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }
  let adj : P_fun ⊣ R_fun :=
    Sheaf.modulePullbackCompAdjunction (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
      (structureSheafCommRing Y) φ
  let ΓZar : SheafOfModules.{u + 1} (ringCatSheaf A) ⥤ AddCommGrpCat.{u + 1} :=
    SheafOfModules.evaluation (ringCatSheaf A) (op (e.functor.obj (⊤ : T.Opens))) ⋙
      forget₂ _ AddCommGrpCat.{u + 1}
  let ΓEt : SheafOfModules.{u + 1} Oet ⥤ AddCommGrpCat.{u + 1} :=
    SheafOfModules.evaluation Oet (op U0) ⋙ forget₂ _ AddCommGrpCat.{u + 1}
  let isoR : R_fun ⋙ ΓZar ≅ ΓEt :=
    NatIso.ofComponents
      (fun Q =>
        let eQ : (R_fun ⋙ ΓZar).obj Q ≃+ ΓEt.obj Q :=
          AddEquiv.mk' (Equiv.refl _) (fun x y => etaleZariskiTerminalDirectImageAddAux T Q x y)
        eQ.toAddCommGrpIso)
      (fun {Q₁ Q₂} g => by
        ext x
        rfl)
  let τ : ΓZar ⟶ P_fun ⋙ ΓEt :=
    Functor.whiskerRight adj.unit ΓZar ≫ Functor.whiskerLeft P_fun isoR.hom
  have hτUnit : IsIso (τ.app (SheafOfModules.unit (ringCatSheaf A))) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact etaleZariskiTerminalUnitBijectiveAux T hT
  obtain ⟨I, J, f, p, hfp, ⟨hcok⟩, ⟨hcokΓZar⟩, ⟨hcoprodI_Zar⟩, ⟨hcoprodJ_Zar⟩⟩ :=
    zariskiLiftedQcAffineExactPresentation T hT N hN
  -- Build the opaque inputs for `sliceColimitsOfRingIsoAux`.
  let : HasSheafify (e.inverse.inducedTopology (Opens.grothendieckTopology T))
      AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1}
      (e.inverse.inducedTopology (Opens.grothendieckTopology T))
  let : (e.inverse.inducedTopology (Opens.grothendieckTopology T)).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u + 1}
      (e.inverse.inducedTopology (Opens.grothendieckTopology T))
  let : (Sheaf.moduleDirectImage φ).LaxMonoidal :=
    Sheaf.moduleDirectImageLaxMonoidal (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
      (structureSheafCommRing Y) φ
  let : P_fun.OplaxMonoidal :=
    (Sheaf.modulePullbackDirectImageAdjunction (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
      (structureSheafCommRing Y) φ).leftAdjointOplaxMonoidal
  have : IsIso (Functor.OplaxMonoidal.η P_fun) :=
    (Sheaf.modulePullbackOplaxMonoidalIsIso (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
      (structureSheafCommRing Y) φ).1
  have : P_fun.IsLeftAdjoint := adj.isLeftAdjoint
  have hsheafComm : Presheaf.IsSheaf K (structurePresheaf Y) :=
    (Presheaf.isSheaf_iff_isSheaf_comp K (structurePresheaf Y)
      (forget₂ CommRingCat RingCat.{u + 1})).mpr (structurePresheaf_isSheaf (schemeStack T))
  let Cpre : Sheaf K CommRingCat.{u + 1} := ⟨structurePresheaf Y, hsheafComm⟩
  let Rpre : Sheaf K RingCat.{u + 1} :=
    (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).obj Cpre
  let isoS1 : structureSheaf Y ≅ Rpre :=
    ObjectProperty.isoMk _ (isoSheafify K (structurePresheaf_isSheaf (schemeStack T))).symm
  let isoS2 : Rpre ≅ Oet :=
    (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).mapIso
      (ObjectProperty.isoMk (Presheaf.IsSheaf K) (isoSheafify K Cpre.property))
  have hisoS : Nonempty (structureSheaf Y ≅ Oet) := ⟨isoS1 ≪≫ isoS2⟩
  obtain ⟨isoS⟩ := hisoS
  have hePUnitH : Nonempty (P_fun.obj (SheafOfModules.unit (ringCatSheaf A)) ≅ SheafOfModules.unit Oet) :=
    ⟨asIso (Functor.OplaxMonoidal.η P_fun)⟩
  obtain ⟨ePUnitH⟩ := hePUnitH
  have hU0 : IsAffineEtaleObject U0 :=
    (isAffineEtaleObject_iff U0).mpr ⟨(⊤ : T.Opens).toScheme, htopAff, ⟨Iso.refl _⟩⟩
  let : HasSheafify (K.over U0) AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1} (K.over U0)
  let : (K.over U0).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u + 1} (K.over U0)
  have hIsoL : IsIso (associatedSheafAdjunction ((structureSheaf Y).over U0) Over.mkIdTerminal).unit :=
    affineSlice_associatedSheaf_unit_isIso (schemeStack T) (schemeStack_isDeligneMumford T) U0 hU0
  obtain ⟨⟨hcopI_Et⟩, ⟨hcopJ_Et⟩, _, ⟨hcokEt⟩⟩ :=
    sliceColimitsOfRingIsoAux isoS U0 hcok P_fun ePUnitH hIsoL
  have hτN : IsIso (τ.app N) :=
    natTransIsIsoOfPresentationColimitsAux τ hτUnit hcokΓZar hcokEt
      hcoprodI_Zar hcoprodJ_Zar hcopI_Et hcopJ_Et
  have hbi : Function.Bijective (τ.app N) :=
    (ConcreteCategory.isIso_iff_bijective (τ.app N)).mp hτN
  have heq : (τ.app N : _ → _) =
      ((adj.unit.app N).val.app (op (e.functor.obj (⊤ : T.Opens))) : _ → _) := by
    funext x
    rfl
  rw [heq] at hbi
  exact hbi

end HodgeAtoms.SchemeEtaleZariski
