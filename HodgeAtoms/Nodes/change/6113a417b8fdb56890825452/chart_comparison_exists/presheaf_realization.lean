module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.restricted_differential_presheaf
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.ordinaryModule
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.site
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_scheme_map_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.presheaf_realization_derivation
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.presheaf_realization_forward
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_mem_range
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.AlgebraicGeometry.Modules.Tilde
import StacksFrontier.AlgebraicGeometry.Spaces.SheafOfDifferentialsBaseChange
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.AlgebraicGeometry.Modules.Differentials.Spec
import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open PresheafOfModulesOfCommRing PresheafOfModulesOfCommRing.DifferentialsConstruction
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
private lemma chartPresheaf_d_vanish_base_of_affine
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY))
    (R A : CommRingCat.{u})
    (T'obj : AlgebraicSpaceEtaleObject (ofAlgSpace c.source.object.V).toSchPseudofunctor)
    (T'chart : T'obj.V ≅ AlgSpace.ofScheme.obj (Spec A))
    (j : Spec R ⟶ c.target.U) [Etale j]
    (qR : Spec A ⟶ Spec R)
    (hfac :
      let T' : c.site := (⟨T'obj, Spec A, T'chart⟩ : SchemeChartEtaleObjectData _)
      schemeChartToBase T' (HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom) ≫
        c.schemeMap = qR ≫ j)
    (r : R) (a : globalFunctions T'obj.V.obj)
    (ha : (Scheme.ΓSpecIso A).hom.hom
        (representedGlobalSectionsEvaluation (Spec A) (globalFunctionsMap T'chart.inv.hom a)) =
      (Spec.preimage qR).hom r) :
    let T' : c.site := (⟨T'obj, Spec A, T'chart⟩ : SchemeChartEtaleObjectData _)
    (derivation' (inducedEtaleRingedToposMorphism f hY hX).structureMap.hom).d
      (X := op ((relativeChartSiteFunctor c.source.object).obj T'))
      ((toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app
        (op ((relativeChartSiteFunctor c.source.object).obj T')) a) = 0 := by
  intro T'
  let F := relativeChartSiteFunctor c.source.object
  let α := (inducedEtaleRingedToposMorphism f hY hX).structureMap
  let φRA : R ⟶ A := Spec.preimage qR
  have hqR : Spec.map φRA = qR := Spec.map_preimage qR
  have hcTgtInv_et : IsEtaleSpaceHom c.target.chart.inv := iso_isEtaleSpaceHom c.target.chart.symm
  let φWU : AlgSpace.ofScheme.obj (Spec R) ⟶ c.target.object.V :=
    AlgSpace.ofScheme.map j ≫ c.target.chart.inv
  have hφWU : IsEtaleSpaceHom φWU :=
    isEtaleSpaceHom_comp _ _ ((schemeYoneda_morphism_isEtale_iff c.target.U (Spec R) j).1
      inferInstance) hcTgtInv_et
  let WU : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj (Spec R),
      (HodgeAtoms.Stack.ofPresheafHom φWU.hom).vcomp c.target.object.v,
      compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff φWU).1 hφWU)
        c.target.object.isEtale⟩
  let uT' : F.obj T' ⟶ c.source.object := relativeChartToSource c.source.object T'
  let qc : ((sectionPairFunctor f hY hX).obj c.target.object).obj.obj (op (F.obj T')) :=
    ((sectionPairFunctor f hY hX).obj c.target.object).obj.map uT'.op c.square
  let φqUV : (F.obj T').V ⟶ WU.V := T'.chart.hom ≫ AlgSpace.ofScheme.map qR
  have hφqUV_comp : φqUV ≫ φWU = qc.1 := by
    apply ObjectProperty.hom_ext
    change (T'.chart.hom.hom ≫ yoneda.map qR) ≫ (yoneda.map j ≫ c.target.chart.inv.hom) =
      uT'.φ.hom ≫ c.square.1.hom
    rw [Category.assoc, ← Category.assoc (yoneda.map qR), ← Functor.map_comp, ← hfac,
      Functor.map_comp, schemeChartToBase_yonedaMap c.source T', relativeChartMap_yonedaMap]
    have h1 : T'.chart.hom.hom ≫ T'.chart.inv.hom = 𝟙 _ :=
      congrArg InducedCategory.Hom.hom T'.chart.hom_inv_id
    have h2 : c.source.chart.hom.hom ≫ c.source.chart.inv.hom = 𝟙 _ :=
      congrArg InducedCategory.Hom.hom c.source.chart.hom_inv_id
    have h3 : c.target.chart.hom.hom ≫ c.target.chart.inv.hom = 𝟙 _ :=
      congrArg InducedCategory.Hom.hom c.target.chart.hom_inv_id
    simp only [Category.assoc, h3, Category.comp_id]
    rw [← Category.assoc, h1, Category.id_comp, ← Category.assoc c.source.chart.hom.hom, h2,
      Category.id_comp]
  let mcomp : (Pseudofunctor.ofPresheaf.{u + 1} (F.obj T').V.obj : SchPseudofunctor.{u}) ⟶
      Pseudofunctor.ofPresheaf.{u + 1} c.target.object.V.obj :=
    (HodgeAtoms.Stack.ofPresheafHom φqUV.hom :
        (Pseudofunctor.ofPresheaf.{u + 1} (F.obj T').V.obj : SchPseudofunctor.{u}) ⟶
          Pseudofunctor.ofPresheaf.{u + 1} WU.V.obj) ≫
      (HodgeAtoms.Stack.ofPresheafHom φWU.hom :
        (Pseudofunctor.ofPresheaf.{u + 1} WU.V.obj : SchPseudofunctor.{u}) ⟶
          Pseudofunctor.ofPresheaf.{u + 1} c.target.object.V.obj)
  have hmcomp_eq : homOfStrongTrans mcomp = qc.1.hom :=
    ((homOfStrongTrans_functorial (C := Scheme.{u})).2.1
      (HodgeAtoms.Stack.ofPresheafHom φqUV.hom)
      (HodgeAtoms.Stack.ofPresheafHom φWU.hom)).trans
      (congrArg InducedCategory.Hom.hom hφqUV_comp)
  let qUV_iso :
      (HodgeAtoms.Stack.ofPresheafHom φqUV.hom) ≫ WU.v ≅ (F.obj T').v ≫ f :=
    (Bicategory.associator (B := SchPseudofunctor.{u})
      (HodgeAtoms.Stack.ofPresheafHom φqUV.hom)
      (HodgeAtoms.Stack.ofPresheafHom φWU.hom) c.target.object.v).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      ((mapNatTransHomOfStrongTransIso mcomp).symm ≪≫
        eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom hmcomp_eq))
      c.target.object.v ≪≫
    qc.2
  let qUV : ((sectionPairFunctor f hY hX).obj WU).obj.obj (op (F.obj T')) := ⟨φqUV, qUV_iso⟩
  let sr : globalFunctions WU.V.obj :=
    (representedGlobalSectionsEvaluation (Spec R)).symm ((Scheme.ΓSpecIso R).inv.hom r)
  let ur : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op WU) :=
    (toSheafify (etaleTopology Y.toSchPseudofunctor)
      (structurePresheaf Y.toSchPseudofunctor)).app (op WU) sr
  obtain ⟨t, ht⟩ := structureSheafRingMap_mem_range_structureMap f hY hX WU (F.obj T') ur qUV
  have hmap_ur : (structureSheafRingMap f hY hX).hom.app (op WU) ur =
      sectionwiseValue f hY hX WU sr :=
    structureSheafRingMap_toSheafify_app f hY hX WU sr
  have hstr_t : α.hom.app (op (F.obj T')) t =
      ((toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op (F.obj T'))).hom a := by
    refine ht.trans ?_
    refine (congrArg (fun m : (sectionPairFunctor f hY hX).obj WU ⟶
        (sheafCompose (etaleTopology X.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj
          (structureSheafCommRing X.toSchPseudofunctor) => m.hom.app (op (F.obj T')) qUV)
        hmap_ur).trans ?_
    change ((toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)).app (op (F.obj T'))).hom
        (globalFunctionsMap φqUV.hom sr) = _
    congr 1
    have hbij_inv : Function.Injective (globalFunctionsMap T'.chart.inv.hom) := by
      intro x₁ x₂ hx
      have h := congrArg (globalFunctionsMap T'.chart.hom.hom) hx
      erw [globalFunctionsMap_comp_apply, globalFunctionsMap_comp_apply] at h
      have hc : T'.chart.hom.hom ≫ T'.chart.inv.hom = 𝟙 _ :=
        congrArg InducedCategory.Hom.hom T'.chart.hom_inv_id
      rw [hc, globalFunctionsMap_id_apply, globalFunctionsMap_id_apply] at h
      exact h
    apply hbij_inv
    apply (representedGlobalSectionsEvaluation (Spec A)).injective
    apply (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.injective
    refine Eq.trans ?_ ha.symm
    change (Scheme.ΓSpecIso A).hom.hom (representedGlobalSectionsEvaluation (Spec A)
        (globalFunctionsMap T'.chart.inv.hom
          (globalFunctionsMap (T'.chart.hom.hom ≫ yoneda.map qR) sr))) = φRA.hom r
    erw [globalFunctionsMap_comp_apply]
    have hc : T'.chart.inv.hom ≫ T'.chart.hom.hom = 𝟙 _ :=
      congrArg InducedCategory.Hom.hom T'.chart.inv_hom_id
    rw [← Category.assoc, hc, Category.id_comp]
    have htr := representedGlobalSectionsEvaluation_transport (Spec R) (Spec A) qR
      ((Scheme.ΓSpecIso R).inv.hom r)
    dsimp only [sr]
    erw [htr, RingEquiv.apply_symm_apply, ← hqR]
    have hnat : (Scheme.ΓSpecIso A).hom.hom
          ((Spec.map φRA).appTop.hom ((Scheme.ΓSpecIso R).inv.hom r)) =
        φRA.hom ((Scheme.ΓSpecIso R).hom.hom ((Scheme.ΓSpecIso R).inv.hom r)) :=
      ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality φRA)
        ((Scheme.ΓSpecIso R).inv.hom r)
    exact hnat.trans (congrArg φRA.hom (ConcreteCategory.congr_hom (Scheme.ΓSpecIso R).inv_hom_id r))
  rw [← hstr_t]
  exact (derivation' α.hom).d_app (X := op (F.obj T')) t

set_option backward.isDefEq.respectTransparency false in
private lemma chartPresheafForwardMap_bijective_of_affine
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY))
    (R A : CommRingCat.{u})
    (T'obj : AlgebraicSpaceEtaleObject (ofAlgSpace c.source.object.V).toSchPseudofunctor)
    (T'chart : T'obj.V ≅ AlgSpace.ofScheme.obj (Spec A))
    (j : Spec R ⟶ c.target.U) [Etale j]
    (qR : Spec A ⟶ Spec R)
    (hfac :
      let T' : c.site := (⟨T'obj, Spec A, T'chart⟩ : SchemeChartEtaleObjectData _)
      schemeChartToBase T' (HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom) ≫
        c.schemeMap = qR ≫ j) :
    let T' : c.site := (⟨T'obj, Spec A, T'chart⟩ : SchemeChartEtaleObjectData _)
    Function.Bijective ((chartPresheafForwardMap c).app (op T')) := by
  intro T'
  let _ := isIso_toSheafify_structurePresheaf X
  let ηIso : structurePresheaf X.toSchPseudofunctor ≅
      (structureSheafCommRing X.toSchPseudofunctor).obj :=
    asIso (toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor))
  let F := relativeChartSiteFunctor c.source.object
  let α := (inducedEtaleRingedToposMorphism f hY hX).structureMap
  let kT' : Spec A ⟶ c.source.U :=
    schemeChartToBase T' (HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom)
  have : Etale kT' := schemeChartToBase_etale c.source.chart T'
  -- Put the `Algebra R A` structure induced by `qR : Spec A ⟶ Spec R`.
  let φRA : R ⟶ A := Spec.preimage qR
  have hqR : Spec.map φRA = qR := Spec.map_preimage qR
  let _ : Algebra R A := φRA.hom.toAlgebra
  have hSpecOver : qR = (Spec A) ↘ (Spec R) := hqR.symm
  -- Step 1: Identify `c.ordinaryModule.val.obj (op T')` with `Ω[A⁄R]` compatibly with derivations.
  let eT' := (schemeDifferentialPair_etaleComparison c.schemeMap (kT' ≫ c.schemeMap) kT'
    (𝟙 c.target.U) (Category.comp_id _).symm).exists.choose
  obtain ⟨eB, heB⟩ := schemeDifferentialPair_etaleBase_iso_top (kT' ≫ c.schemeMap) qR j hfac
  obtain ⟨eSp, heSp⟩ := HodgeAtoms.schemeDifferentialPair_overSpec_iso_relativeDifferentials
    (R := R) (Spec A) qR hSpecOver
  let eTil := TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso R A
  let eToOpen := asIso (AlgebraicGeometry.tilde.toOpen (ModuleCat.of A Ω[A⁄R]) ⊤)
  -- Scalar ring equivalence `Rchart(op T') ≃+* A`.
  let ρ : globalFunctions T'.object.V.obj ≃+* A :=
    ((RingEquiv.ofBijective (globalFunctionsMap T'.chart.inv.hom)
      (by
        refine ⟨?_, ?_⟩
        · intro a b hab
          have h := congrArg (globalFunctionsMap T'.chart.hom.hom) hab
          erw [globalFunctionsMap_comp_apply, globalFunctionsMap_comp_apply] at h
          have hc : T'.chart.hom.hom ≫ T'.chart.inv.hom = 𝟙 _ :=
            congrArg InducedCategory.Hom.hom T'.chart.hom_inv_id
          rw [hc, globalFunctionsMap_id_apply, globalFunctionsMap_id_apply] at h
          exact h
        · intro b
          refine ⟨globalFunctionsMap T'.chart.hom.hom b, ?_⟩
          erw [globalFunctionsMap_comp_apply]
          have hc : T'.chart.inv.hom ≫ T'.chart.hom.hom = 𝟙 _ :=
            congrArg InducedCategory.Hom.hom T'.chart.inv_hom_id
          rw [hc, globalFunctionsMap_id_apply])).trans
      (representedGlobalSectionsEvaluation (Spec A))).trans
      ((Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv)
  have hρ_apply : ∀ a : globalFunctions T'.object.V.obj,
      (Scheme.ΓSpecIso A).inv.hom (ρ a) =
        representedGlobalSectionsEvaluation (Spec A) (globalFunctionsMap T'.chart.inv.hom a) := by
    intro a
    change (Scheme.ΓSpecIso A).inv.hom ((Scheme.ΓSpecIso A).hom.hom
      (representedGlobalSectionsEvaluation (Spec A) (globalFunctionsMap T'.chart.inv.hom a))) = _
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso A).hom_inv_id _
  -- Composite bijection `Φ : c.ordinaryModule.val.obj (op T') ≃ Ω[A⁄R]`.
  let ΦFun (m : c.ordinaryModule.val.obj (op T')) : Ω[A⁄R] :=
    eToOpen.inv ((eTil.hom.val.app (op ⊤)) ((eSp.hom.val.app (op ⊤))
      ((eB.hom.val.app (op ⊤)) ((eT'.hom.val.app (op ⊤)) m.down))))
  have hΦ_bij : Function.Bijective ΦFun := by
    have h1 : Function.Bijective (fun m : c.ordinaryModule.val.obj (op T') => m.down) :=
      Equiv.ulift.bijective
    have h2 : Function.Bijective (eT'.hom.val.app (op ⊤)) :=
      Stacks.SheafOfModules.bijective_app_of_isIso eT'.hom (op ⊤)
    have h3 : Function.Bijective (eB.hom.val.app (op ⊤)) :=
      Stacks.SheafOfModules.bijective_app_of_isIso eB.hom (op ⊤)
    have h4 : Function.Bijective (eSp.hom.val.app (op ⊤)) :=
      Stacks.SheafOfModules.bijective_app_of_isIso eSp.hom (op ⊤)
    have h5 : Function.Bijective (eTil.hom.val.app (op ⊤)) :=
      Stacks.SheafOfModules.bijective_app_of_isIso eTil.hom (op ⊤)
    have h6 : Function.Bijective eToOpen.inv :=
      ConcreteCategory.bijective_of_isIso eToOpen.inv
    exact h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))
  have hΦ_add : ∀ m₁ m₂, ΦFun (m₁ + m₂) = ΦFun m₁ + ΦFun m₂ := fun m₁ m₂ => by
    dsimp only [ΦFun]
    rw [show (m₁ + m₂).down = m₁.down + m₂.down from rfl,
      map_add, map_add, map_add, map_add, map_add]
  have hΦ_smul : ∀ (a : ((chartRealizationStructureRingPresheaf
        (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat).obj
        (op T'))) (m : c.ordinaryModule.val.obj (op T')),
      ΦFun (a • m) = ρ a • ΦFun m := by
    intro a m
    let m' : ((Scheme.Modules.pullback kT').obj (schemeDifferentialPair c.schemeMap).1).val.obj
        (op ⊤) := m.down
    have hsm : (a • m).down =
        (representedGlobalSectionsEvaluation (Spec A) (globalFunctionsMap T'.chart.inv.hom a)) •
          m' := rfl
    dsimp only [ΦFun]
    rw [hsm, map_smul, map_smul, map_smul, map_smul, ← hρ_apply a]
    exact eToOpen.inv.hom.map_smul (ρ a) _
  have hΦ_D : ∀ a : globalFunctions T'.object.V.obj,
      ΦFun (ordinaryChartDerivationValue c.source.chart c.schemeMap T'
        (schemeChartToBase_etale c.source.chart T') a) = KaehlerDifferential.D R A (ρ a) := by
    intro a
    rw [ordinaryChartDerivationValue_def]
    dsimp only [ΦFun]
    have hinv : (eT'.hom.val.app (op ⊤)) ((eT'.inv.app ⊤)
        ((schemeDifferentialPair (kT' ≫ c.schemeMap)).2.d
          (representedGlobalSectionsEvaluation (Spec A)
            (globalFunctionsMap T'.chart.inv.hom a)))) =
        (schemeDifferentialPair (kT' ≫ c.schemeMap)).2.d
          (representedGlobalSectionsEvaluation (Spec A)
            (globalFunctionsMap T'.chart.inv.hom a)) :=
      congrArg (fun f : (schemeDifferentialPair (kT' ≫ c.schemeMap)).1 ⟶
          (schemeDifferentialPair (kT' ≫ c.schemeMap)).1 =>
        f.val.app (op ⊤) ((schemeDifferentialPair (kT' ≫ c.schemeMap)).2.d
          (representedGlobalSectionsEvaluation (Spec A)
            (globalFunctionsMap T'.chart.inv.hom a)))) eT'.inv_hom_id
    rw [hinv, heB, heSp (op ⊤), ← hρ_apply a]
    have htil := TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso_hom_app_d R A ⊤ (ρ a)
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id,
      RingHom.id_apply] at htil
    rw [htil]
    exact ConcreteCategory.congr_hom eToOpen.hom_inv_id (KaehlerDifferential.D R A (ρ a))
  -- Step 2: Show `(derivation' α.hom).d` at `F.obj T'` vanishes on `R`.
  have hR_vanish : ∀ r : R,
      (derivation' α.hom).d (X := op (F.obj T'))
        ((ηIso.hom.app (op (F.obj T'))).hom (ρ.symm (algebraMap R A r))) = 0 := fun r =>
    chartPresheaf_d_vanish_base_of_affine c R A T'obj T'chart j qR hfac r
      (ρ.symm (algebraMap R A r)) (RingEquiv.apply_symm_apply ρ (algebraMap R A r))
  -- Step 3: Conclude bijectivity from the pure-algebra comparison lemma.
  let eB := (forget₂ CommRingCat RingCat).mapIso (ηIso.app (op (F.obj T')))
  exact bijective_of_kaehler_comparison (α.hom.app (op (F.obj T'))) eB ρ
    ((chartPresheafForwardMap c).app (op T')) ΦFun hΦ_bij hΦ_add hΦ_smul
    (fun a =>
      (congrArg ΦFun (chartPresheafForwardMap_apply_d c T' a)).trans (hΦ_D a))
    hR_vanish

/-! ### Helper 8: Local bijectivity of `chartPresheafForwardMap` on `c.site` -/

private lemma isLocallyBijective_of_cover_bijective
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {F₁ F₂ : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}} (φ : F₁ ⟶ F₂)
    (hcov : ∀ T : C, ∃ (Rcov : Presieve T),
      Sieve.generate Rcov ∈ J T ∧
      ∀ ⦃T' : C⦄ (g : T' ⟶ T), Rcov g → Function.Bijective (φ.app (op T'))) :
    Presheaf.IsLocallyInjective J φ ∧ Presheaf.IsLocallySurjective J φ := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · intro T x y hxy
    obtain ⟨Rcov, hRcov, hbij⟩ := hcov T.unop
    refine J.superset_covering ?_ hRcov
    rw [Sieve.generate_le_iff]
    intro T' g hg
    apply (hbij g hg).1
    have hnat1 := ConcreteCategory.congr_hom (φ.naturality g.op) x
    have hnat2 := ConcreteCategory.congr_hom (φ.naturality g.op) y
    exact hnat1.trans ((congrArg (F₂.map g.op) hxy).trans hnat2.symm)
  · intro T s
    obtain ⟨Rcov, hRcov, hbij⟩ := hcov T
    refine J.superset_covering ?_ hRcov
    rw [Sieve.generate_le_iff]
    intro T' g hg
    exact (hbij g hg).2 (F₂.map g.op s)

set_option backward.isDefEq.respectTransparency false in
private lemma chartPresheafForwardMap_isLocallyBijective
    {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
    {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}
    (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY)) :
    let Rchart : Sheaf (schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor)
        RingCat.{u + 1} :=
      ⟨_, chartRealizationStructureRingPresheaf_isSheaf c.source.object.V⟩
    Presheaf.IsLocallyInjective (schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor)
        ((PresheafOfModules.toPresheaf Rchart.obj).map (chartPresheafForwardMap c)) ∧
      Presheaf.IsLocallySurjective (schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor)
        ((PresheafOfModules.toPresheaf Rchart.obj).map (chartPresheafForwardMap c)) := by
  let A := (ofAlgSpace c.source.object.V).toSchPseudofunctor
  let JV := schemeObjectSite A
  let Rchart : Sheaf JV RingCat.{u + 1} :=
    ⟨_, chartRealizationStructureRingPresheaf_isSheaf c.source.object.V⟩
  let φ := (PresheafOfModules.toPresheaf Rchart.obj).map (chartPresheafForwardMap c)
  refine isLocallyBijective_of_cover_bijective φ ?_
  intro T
  let kT := schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom)
  let qT : T.U ⟶ c.target.U := kT ≫ c.schemeMap
  let Idx := Σ (U : c.target.U.affineOpens) (V : T.U.affineOpens), PLift (V.1 ≤ qT ⁻¹ᵁ U.1)
  let S (i : Idx) : Scheme.{u} := Spec Γ(T.U, i.2.1.1)
  let fS (i : Idx) : S i ⟶ T.U := i.2.1.2.fromSpec
  have hfS_open : ∀ i : Idx, IsOpenImmersion (fS i) := fun i =>
    i.2.1.2.isOpenImmersion_fromSpec
  have hTchart_inv_et : IsEtaleSpaceHom T.chart.inv := iso_isEtaleSpaceHom T.chart.symm
  let φi (i : Idx) : AlgSpace.ofScheme.obj (S i) ⟶ T.object.V :=
    AlgSpace.ofScheme.map (fS i) ≫ T.chart.inv
  have hφi : ∀ i : Idx, IsEtaleSpaceHom (φi i) := fun i => by
    have : IsOpenImmersion (fS i) := hfS_open i
    exact isEtaleSpaceHom_comp _ _
      ((schemeYoneda_morphism_isEtale_iff T.U (S i) (fS i)).1 inferInstance) hTchart_inv_et
  let TiObj (i : Idx) : AlgebraicSpaceEtaleObject A :=
    ⟨AlgSpace.ofScheme.obj (S i),
      (HodgeAtoms.Stack.ofPresheafHom (φi i).hom).vcomp T.object.v,
      compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff (φi i)).1 (hφi i))
        T.object.isEtale⟩
  let Ti (i : Idx) : c.site :=
    (⟨TiObj i, S i, Iso.refl _⟩ : SchemeChartEtaleObjectData A)
  let gi (i : Idx) : Ti i ⟶ T :=
    InducedCategory.homMk (⟨φi i, Iso.refl _⟩ : EtaleSiteHom (Ti i).object T.object)
  refine ⟨Presieve.ofArrows Ti gi, ?_, ?_⟩
  · dsimp only [JV, schemeObjectSite]
    refine Precoverage.generate_mem_toGrothendieck (Precoverage.mem_comap_iff.mpr ?_)
    rw [etalePrecoverage_mem_iff]
    refine ⟨?_, ?_⟩
    · intro Z m hm
      cases hm with
      | of h =>
        cases h with
        | mk i => exact hφi i
    · intro x
      have hTinv_iso : IsIso (T.chart.inv.hom : yoneda.obj T.U ⟶ T.object.V.obj) :=
        ⟨T.chart.hom.hom, congrArg InducedCategory.Hom.hom T.chart.inv_hom_id,
          congrArg InducedCategory.Hom.hom T.chart.hom_inv_id⟩
      have hcovU : ∀ s : T.U, ∃ (i : Idx) (t : S i), fS i t = s := by
        intro s
        obtain ⟨U, hUaff, hUs, _⟩ :=
          (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens c.target.U))
            (show qT s ∈ (⊤ : c.target.U.Opens) from trivial)
        obtain ⟨V, hVaff, hVs, hVU⟩ :=
          (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens T.U))
            (show s ∈ qT ⁻¹ᵁ U from hUs)
        let i : Idx := ⟨⟨U, hUaff⟩, ⟨V, hVaff⟩, ⟨hVU⟩⟩
        have hmem : s ∈ Set.range (fS i) := by
          rw [IsAffineOpen.range_fromSpec]
          exact hVs
        obtain ⟨t, ht⟩ := hmem
        exact ⟨i, t, ht⟩
      obtain ⟨i, y, hy⟩ := HodgeAtoms.Stack.EtaleDiffLF.exists_openFamily_point_lift
        (@EtaleAtlas.of_isIso _ _ (T.chart.inv.hom : yoneda.obj T.U ⟶ T.object.V.obj) hTinv_iso)
        S fS hfS_open hcovU x
      exact ⟨(Ti i).object, (gi i).hom, Presieve.map.of (Presieve.ofArrows.mk i), y, hy⟩
  · intro T' g hg
    cases hg with
    | mk i =>
      have : IsOpenImmersion i.1.2.fromSpec := i.1.2.isOpenImmersion_fromSpec
      have hbase : fS i ≫ kT =
          schemeChartToBase (Ti i) (HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom) := by
        have h1 : AlgSpace.ofScheme.preimage ((Ti i).chart.inv ≫ (gi i).hom.φ ≫ T.chart.hom) =
            fS i := by
          apply AlgSpace.ofScheme.map_injective
          rw [Functor.map_preimage]
          dsimp only [Ti, gi, φi]
          simp [Category.assoc]
          exact Category.id_comp (AlgSpace.ofScheme.map (fS i))
        rw [← h1]
        exact chartRealizationRestrictionBaseCompatibility _ c.source.U (op T) (op (Ti i))
          (gi i).op _
      have hfac : schemeChartToBase (Ti i)
            (HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom) ≫ c.schemeMap =
          Spec.map (qT.appLE i.1.1 i.2.1.1 i.2.2.down) ≫ i.1.2.fromSpec := by
        rw [← hbase, Category.assoc]
        exact (i.1.2.SpecMap_appLE_fromSpec qT i.2.1.2 i.2.2.down).symm
      exact chartPresheafForwardMap_bijective_of_affine c Γ(c.target.U, i.1.1)
        Γ(T.U, i.2.1.1) (TiObj i) (Iso.refl _) i.1.2.fromSpec
        (Spec.map (qT.appLE i.1.1 i.2.1.1 i.2.2.down)) hfac

/-! ### Main theorem -/

variable {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
  {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}

/-- After sheafification on the chart site, the chart differential presheaf of the
structure map of a relative chart is the sheafification of the chart's ordinary module,
compatibly with the derivations on global functions. No presheaf isomorphism before
sheafification is claimed. -/
@[blueprint "stack_relative_differential_chart_presheaf_realization"]
theorem chartPresheaf_realization (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY)) :
    ∃ e : (PresheafOfModules.sheafification
          (R := ⟨_, chartRealizationStructureRingPresheaf_isSheaf c.source.object.V⟩)
          (𝟙 (chartRealizationStructureRingPresheaf (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat))).obj
          (relativeChartDifferentialPresheaf c.source.object
            (inducedEtaleRingedToposMorphism f hY hX).structureMap) ≅
        (PresheafOfModules.sheafification
          (R := ⟨_, chartRealizationStructureRingPresheaf_isSheaf c.source.object.V⟩)
          (𝟙 (chartRealizationStructureRingPresheaf (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat))).obj c.ordinaryModule.val,
      ∀ (T : c.site) (a : globalFunctions T.object.V.obj),
        (e.hom.val.app (op T))
          (((PresheafOfModules.sheafificationAdjunction
              (R := ⟨_, chartRealizationStructureRingPresheaf_isSheaf c.source.object.V⟩)
              (𝟙 (chartRealizationStructureRingPresheaf (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙
                forget₂ CommRingCat RingCat))).unit.app
            (relativeChartDifferentialPresheaf c.source.object
              (inducedEtaleRingedToposMorphism f hY hX).structureMap)).app (op T)
            ((derivation' (inducedEtaleRingedToposMorphism f hY hX).structureMap.hom).d
              (X := op ((relativeChartSiteFunctor c.source.object).obj T))
              ((toSheafify (etaleTopology X.toSchPseudofunctor)
                (structurePresheaf X.toSchPseudofunctor)).app
                (op ((relativeChartSiteFunctor c.source.object).obj T)) a))) =
        (((PresheafOfModules.sheafificationAdjunction
            (R := ⟨_, chartRealizationStructureRingPresheaf_isSheaf c.source.object.V⟩)
            (𝟙 (chartRealizationStructureRingPresheaf (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙
              forget₂ CommRingCat RingCat))).unit.app c.ordinaryModule.val).app (op T))
          (ordinaryChartDerivationValue c.source.chart c.schemeMap T
            (schemeChartToBase_etale c.source.chart T) a) := by
  let Rchart : Sheaf (schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor)
      RingCat.{u + 1} :=
    ⟨_, chartRealizationStructureRingPresheaf_isSheaf c.source.object.V⟩
  let fwd := chartPresheafForwardMap c
  have hbij := chartPresheafForwardMap_isLocallyBijective c
  have : IsIso ((PresheafOfModules.sheafification (𝟙 Rchart.obj)).map fwd) := by
    change ((MorphismProperty.isomorphisms _).inverseImage
      (PresheafOfModules.sheafification (𝟙 Rchart.obj))) fwd
    rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms]
    exact (GrothendieckTopology.W_iff_isLocallyBijective _ _).mpr hbij
  refine ⟨asIso ((PresheafOfModules.sheafification (𝟙 Rchart.obj)).map fwd), ?_⟩
  intro T a
  have hnat := (PresheafOfModules.sheafificationAdjunction (𝟙 Rchart.obj)).unit.naturality fwd
  have happ := congrArg (fun m => m.app (op T)
    ((derivation' (inducedEtaleRingedToposMorphism f hY hX).structureMap.hom).d
      (X := op ((relativeChartSiteFunctor c.source.object).obj T))
      ((toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app
        (op ((relativeChartSiteFunctor c.source.object).obj T)) a))) hnat
  exact happ.symm.trans (congrArg _ (chartPresheafForwardMap_apply_d c T a))

end HodgeAtoms.Stack
