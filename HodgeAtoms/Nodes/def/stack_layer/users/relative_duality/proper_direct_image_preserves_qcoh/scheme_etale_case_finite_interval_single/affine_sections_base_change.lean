module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.presented_modules_closure
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_local_vanishing_mv
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.OverTerminal
import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.VanishingFromSectionsFormula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_affine_sections_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.affine_etale_object_is_scheme_etale_obj
import StacksFrontier.AlgebraicGeometry.TwistBaseChange.DegreewiseIso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The identity étale chart of a scheme is terminal in its small étale site. -/
def schemeEtaleObjIdentityIsTerminal (U : Scheme.{u}) :
    IsTerminal (schemeEtaleObj U (𝟙 U)) := by
  have hsub : ∀ (C : Scheme.{u}ᵒᵖ) (M N : (schemeStack U).toSchPseudofunctor.obj ⟨C⟩),
      Subsingleton (M ⟶ N) := fun C M N => inferInstanceAs
    (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  have hUpt : ∀ (C : Scheme.{u}ᵒᵖ) (z : C.unop ⟶ U),
      pt (yoneda.obj U) (((schemeEtaleObj U (𝟙 U)).v.app ⟨C⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (C.unop ⟶ U)) from ⟨⟨z⟩⟩)) = z := by
    intro C z
    change z ≫ 𝟙 U = z
    exact Category.comp_id z
  have isoOf : ∀ {C : Scheme.{u}ᵒᵖ} {M N : (schemeStack U).toSchPseudofunctor.obj ⟨C⟩},
      pt (yoneda.obj U) M = pt (yoneda.obj U) N → (M ≅ N) :=
    fun h => ⟨homOfEq _ h, homOfEq _ h.symm, (hsub _ _ _).elim _ _, (hsub _ _ _).elim _ _⟩
  apply IsTerminal.ofUniqueHom (fun A => EtaleSiteHom.ofComponents
    (U := A) (V := schemeEtaleObj U (𝟙 U))
    ⟨homOfStrongTrans A.v⟩ (fun C x => isoOf (by
      have h1 : pt (yoneda.obj U) ((A.v.app ⟨C⟩).toFunctor.obj (ULift.up (Discrete.mk x))) =
          (homOfStrongTrans A.v).app C x := homOfStrongTrans_app A.v C x
      rw [h1]
      exact (hUpt C ((⟨homOfStrongTrans A.v⟩ :
        A.V ⟶ (schemeEtaleObj U (𝟙 U)).V).hom.app C x)).symm))
      (fun _ _ => (hsub _ _ _).elim _ _))
  intro A f
  have hφ : f.φ = ⟨homOfStrongTrans A.v⟩ := by
    apply ObjectProperty.hom_ext
    ext C x
    exact ((hom_eq (yoneda.obj U) (f.α C x).hom).trans
      (hUpt C (f.φ.hom.app C x))).symm
  exact EtaleSiteHom.ext_α hφ (fun C x => by
    rcases f with ⟨φ, iso⟩
    dsimp at hφ
    subst hφ
    exact heq_of_eq ((hsub _ _ _).elim _ _))

set_option backward.isDefEq.respectTransparency false in
/-- The unit of the associated-sheaf adjunction at the identity chart of an affine scheme
`T`, for the ring-valued structure sheaf, is an isomorphism. -/
theorem associatedSheafUnitIsIsoStructureSheaf {T : Scheme.{u}} (hT : IsAffine T) :
    IsIso (associatedSheafAdjunction (structureSheaf (schemeStack T).toSchPseudofunctor)
      (schemeEtaleObjIdentityIsTerminal T)).unit := by
  classical
  let T₀ := schemeEtaleObj T (𝟙 T)
  let hT₀ := schemeEtaleObjIdentityIsTerminal T
  let O := structureSheaf (schemeStack T).toSchPseudofunctor
  let B := associatedSheafFunctor (O.over T₀) Over.mkIdTerminal
  let E := Stacks.SheafOfModules.overTerminalEquivalence O hT₀
  have hA : IsAffineEtaleObject T₀ := (isAffineEtaleObject_iff T₀).2 ⟨T, hT, ⟨Iso.refl _⟩⟩
  have hunitB : IsIso (associatedSheafAdjunction (O.over T₀) Over.mkIdTerminal).unit :=
    affineSlice_associatedSheaf_unit_isIso (schemeStack T) (schemeStack_isDeligneMumford T)
      T₀ hA
  let adjS := associatedSheafAdjunction (O.over T₀) Over.mkIdTerminal
  let adj := associatedSheafAdjunction O hT₀
  let adj2 : B ⋙ E.inverse ⊣ SheafOfModules.evaluation O (op T₀) :=
    adjS.comp E.symm.toAdjunction
  let comparison : associatedSheafFunctor O hT₀ ≅ B ⋙ E.inverse :=
    Adjunction.leftAdjointUniq adj adj2
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro M
  haveI : IsIso adjS.unit := hunitB
  haveI h2 : IsIso (adj2.unit.app M) := by
    change IsIso ((adjS.comp E.symm.toAdjunction).unit.app M)
    rw [Adjunction.comp_unit_app]
    infer_instance
  have hh := Adjunction.unit_leftAdjointUniq_hom_app adj adj2 M
  haveI : IsIso (adj.unit.app M ≫
      (SheafOfModules.evaluation O (op T₀)).map (comparison.hom.app M)) := by
    rw [hh]
    infer_instance
  exact (isIso_comp_right_iff (adj.unit.app M)
    ((SheafOfModules.evaluation O (op T₀)).map (comparison.hom.app M))).1 inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- The unit of the associated-sheaf adjunction at the identity chart of an affine scheme
`T`, for the underlying ring sheaf of the commutative structure sheaf, is an isomorphism:
transport of `associatedSheafUnitIsIsoStructureSheaf` along the comparison isomorphism of
ring sheaves. -/
theorem associatedSheafUnitIsIsoRingCatSheaf {T : Scheme.{u}} (hT : IsAffine T) :
    IsIso (associatedSheafAdjunction
      (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
      (schemeEtaleObjIdentityIsTerminal T)).unit := by
  classical
  let T₀ := schemeEtaleObj T (𝟙 T)
  let hT₀ := schemeEtaleObjIdentityIsTerminal T
  let R := ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
  let O := structureSheaf (schemeStack T).toSchPseudofunctor
  let e : R ≅ O := structureSheafComparison (schemeStack T)
  let sEquiv : SheafOfModules.{u + 1} O ≌ SheafOfModules.{u + 1} R := sheafRestrictEquiv e
  let eT₀ : R.obj.obj (op T₀) ≃+* O.obj.obj (op T₀) :=
    ringEquivAt ((sheafToPresheaf _ RingCat.{u + 1}).mapIso e) (op T₀)
  let mEquiv : ModuleCat.{u + 1} (O.obj.obj (op T₀)) ≌ ModuleCat.{u + 1} (R.obj.obj (op T₀)) :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv eT₀
  haveI hunitO : IsIso (associatedSheafAdjunction O hT₀).unit :=
    associatedSheafUnitIsIsoStructureSheaf hT
  let adjO := associatedSheafAdjunction O hT₀
  let adjR := associatedSheafAdjunction R hT₀
  let adj' : (mEquiv.inverse ⋙ associatedSheafFunctor O hT₀ ⋙ sEquiv.functor) ⊣
      (sEquiv.inverse ⋙ SheafOfModules.evaluation O (op T₀) ⋙ mEquiv.functor) :=
    (mEquiv.symm.toAdjunction.comp adjO).comp sEquiv.toAdjunction
  have hobjEq : ∀ G : SheafOfModules.{u + 1} R,
      mEquiv.inverse.obj ((SheafOfModules.evaluation R (op T₀)).obj G) =
        (SheafOfModules.evaluation O (op T₀)).obj (sEquiv.inverse.obj G) := fun G => rfl
  let θ : (sEquiv.inverse ⋙ SheafOfModules.evaluation O (op T₀) ⋙ mEquiv.functor) ≅
      SheafOfModules.evaluation R (op T₀) :=
    NatIso.ofComponents (fun G =>
      (mEquiv.functor.mapIso (eqToIso (hobjEq G).symm)) ≪≫
        (mEquiv.counitIso.app ((SheafOfModules.evaluation R (op T₀)).obj G)))
      (by
        intro G H φ
        apply ModuleCat.hom_ext
        ext x
        rfl)
  haveI hunit' : IsIso adj'.unit := by
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro M
    haveI h1 : IsIso ((mEquiv.symm.toAdjunction.comp adjO).unit.app M) := by
      rw [Adjunction.comp_unit_app]
      infer_instance
    change IsIso (((mEquiv.symm.toAdjunction.comp adjO).comp sEquiv.toAdjunction).unit.app M)
    rw [Adjunction.comp_unit_app]
    infer_instance
  haveI hunit'' : IsIso (adj'.ofNatIsoRight θ).unit := by
    rw [Adjunction.ofNatIsoRight_unit]
    infer_instance
  let comparison := Adjunction.leftAdjointUniq adjR (adj'.ofNatIsoRight θ)
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro M
  have hh := Adjunction.unit_leftAdjointUniq_hom_app adjR (adj'.ofNatIsoRight θ) M
  haveI : IsIso (adjR.unit.app M ≫
      (SheafOfModules.evaluation R (op T₀)).map (comparison.hom.app M)) := by
    rw [hh]
    infer_instance
  exact (isIso_comp_right_iff (adjR.unit.app M)
    ((SheafOfModules.evaluation R (op T₀)).map (comparison.hom.app M))).1 inferInstance

instance hasSheafifyEtaleOverSchemeStack {T : Scheme.{u}}
    (X : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor) :
    HasSheafify (((etaleTopology (schemeStack T).toSchPseudofunctor).over X))
      AddCommGrpCat.{u + 1} :=
  Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1} _

instance wEqualsEtaleOverSchemeStack {T : Scheme.{u}}
    (X : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor) :
    (((etaleTopology (schemeStack T).toSchPseudofunctor).over X)).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1} :=
  Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u + 1} _

/-- **Converse criterion on an affine base (Lemma C):** let `T` be an affine scheme and `G`
a module on its small étale site. If for every étale morphism `e : S ⟶ T` from an affine
scheme `S`, restriction of sections along the terminal map from the chart `schemeEtaleObj T e`
to `T₀` exhibits the sections at that chart as the base change of `G(T₀)` along
`O(T₀) ⟶ O(chart)`, then `G` is quasi-coherent. The proof compares `G` with the associated
sheaf of `G(T₀)` at `T₀`: the counit is an isomorphism on every affine object (both sides are
base changes of `G(T₀)`, the left by the hypothesis transported along the isomorphism of an
affine object with a scheme chart, and the unit at `T₀` is an isomorphism), hence an
isomorphism by the covering-family epi/mono criteria, and associated sheaves are
quasi-coherent. -/
theorem isQuasicoherent_of_affineSectionsBaseChange {T : Scheme.{u}} (hT : IsAffine T)
    (G : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))
    (hc : ∀ (S : Scheme.{u}) (hS : IsAffine S) (e : S ⟶ T) [Etale e],
      let O := (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj
      letI : Algebra (O.obj (op (schemeEtaleObj T (𝟙 T)))) (O.obj (op (schemeEtaleObj T e))) :=
        (O.map ((schemeEtaleObjIdentityIsTerminal T).from (schemeEtaleObj T e)).op).hom.toAlgebra
      letI : Module (O.obj (op (schemeEtaleObj T (𝟙 T)))) (G.val.obj (op (schemeEtaleObj T e))) :=
        Module.compHom _ (O.map ((schemeEtaleObjIdentityIsTerminal T).from (schemeEtaleObj T e)).op).hom
      ∀ [IsScalarTower (O.obj (op (schemeEtaleObj T (𝟙 T)))) (O.obj (op (schemeEtaleObj T e))) (G.val.obj (op (schemeEtaleObj T e)))],
        IsBaseChange (O.obj (op (schemeEtaleObj T e)))
          (show G.val.obj (op (schemeEtaleObj T (𝟙 T))) →ₗ[O.obj (op (schemeEtaleObj T (𝟙 T)))] G.val.obj (op (schemeEtaleObj T e)) from
            (G.val.map ((schemeEtaleObjIdentityIsTerminal T).from (schemeEtaleObj T e)).op).hom)) :
    SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)) G := by
  classical
  haveI : HasSheafify (etaleTopology (schemeStack T).toSchPseudofunctor) AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1} _
  haveI : (etaleTopology (schemeStack T).toSchPseudofunctor).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat.{u + 1, u + 1, u + 1} _
  let T₀ := schemeEtaleObj T (𝟙 T)
  let hT₀ := schemeEtaleObjIdentityIsTerminal T
  let R := ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
  let O := (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj
  let adj := associatedSheafAdjunction R hT₀
  haveI hunit : IsIso adj.unit := associatedSheafUnitIsIsoRingCatSheaf hT
  let A := associatedSheafFunctor R hT₀
  let M₀ : ModuleCat.{u + 1} (R.obj.obj (op T₀)) :=
    (SheafOfModules.evaluation R (op T₀)).obj G
  obtain ⟨hpres⟩ := nonempty_presentation_associatedSheaf (R := R) (hT := hT₀) M₀
  have hAqc : (A.obj M₀).IsQuasicoherent := isQuasicoherent_of_presentation hT₀ hpres
  let α := adj.counit.app G
  have hT₀aff : IsAffineEtaleObject T₀ :=
    (isAffineEtaleObject_iff T₀).2 ⟨T, hT, ⟨Iso.refl _⟩⟩
  -- The counit is bijective at the terminal object.
  have hαTiso : IsIso (α.val.app (op T₀)) := by
    have htri := adj.right_triangle_components G
    haveI : IsIso (adj.unit.app M₀ ≫
        (SheafOfModules.evaluation R (op T₀)).map α) := by
      rw [htri]
      infer_instance
    haveI : IsIso (adj.unit.app M₀) :=
      (CategoryTheory.NatTrans.isIso_iff_isIso_app adj.unit).1 hunit M₀
    exact (isIso_comp_left_iff (adj.unit.app M₀)
      ((SheafOfModules.evaluation R (op T₀)).map α)).1 inferInstance
  -- Hence the counit is bijective on every affine étale object.
  have hαbij : ∀ (V : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)
      (hV : IsAffineEtaleObject V), Function.Bijective (α.val.app (op V)) := by
    intro V hV
    set f : V ⟶ T₀ := hT₀.from V with hfdef
    letI : Algebra (O.obj (op T₀)) (O.obj (op V)) := (O.map f.op).hom.toAlgebra
    letI : Module (O.obj (op T₀)) ((A.obj M₀).val.obj (op V)) :=
      Module.compHom _ (O.map f.op).hom
    letI : Module (O.obj (op T₀)) (G.val.obj (op V)) :=
      Module.compHom _ (O.map f.op).hom
    haveI htowerA : IsScalarTower (O.obj (op T₀)) (O.obj (op V)) ((A.obj M₀).val.obj (op V)) :=
      ⟨fun r s x => by
        show ((algebraMap (O.obj (op T₀)) (O.obj (op V)) r) * s) • x =
          (algebraMap (O.obj (op T₀)) (O.obj (op V)) r) • (s • x)
        exact mul_smul _ _ _⟩
    haveI htowerG : IsScalarTower (O.obj (op T₀)) (O.obj (op V)) (G.val.obj (op V)) :=
      ⟨fun r s x => by
        show ((algebraMap (O.obj (op T₀)) (O.obj (op V)) r) * s) • x =
          (algebraMap (O.obj (op T₀)) (O.obj (op V)) r) • (s • x)
        exact mul_smul _ _ _⟩
    let resA : (A.obj M₀).val.obj (op T₀) →ₗ[O.obj (op T₀)] (A.obj M₀).val.obj (op V) :=
      ((A.obj M₀).val.map f.op).hom
    let resG : G.val.obj (op T₀) →ₗ[O.obj (op T₀)] G.val.obj (op V) :=
      (G.val.map f.op).hom
    have hbcA : IsBaseChange (O.obj (op V)) resA :=
      etaleAffineSectionsBaseChange (schemeStack_isDeligneMumford T) hAqc hT₀aff hV f
    have hbcG : IsBaseChange (O.obj (op V)) resG := by
      obtain ⟨S, hS, e, he, ⟨φ⟩⟩ := exists_schemeEtaleObj_iso_of_isAffineEtaleObject V hV
      haveI : Etale e := he
      set Ve := schemeEtaleObj T e with hVedef
      set fe : Ve ⟶ T₀ := hT₀.from Ve with hfedef
      have hfe : f = φ.hom ≫ fe := (hT₀.hom_ext _ _).symm
      letI : Algebra (O.obj (op T₀)) (O.obj (op Ve)) := (O.map fe.op).hom.toAlgebra
      letI : Module (O.obj (op T₀)) (G.val.obj (op Ve)) :=
        Module.compHom _ (O.map fe.op).hom
      haveI htowerGe : IsScalarTower (O.obj (op T₀)) (O.obj (op Ve)) (G.val.obj (op Ve)) :=
        ⟨fun r s x => by
          show ((algebraMap (O.obj (op T₀)) (O.obj (op Ve)) r) * s) • x =
            (algebraMap (O.obj (op T₀)) (O.obj (op Ve)) r) • (s • x)
          exact mul_smul _ _ _⟩
      have hcVe : IsBaseChange (O.obj (op Ve))
          (show G.val.obj (op T₀) →ₗ[O.obj (op T₀)] G.val.obj (op Ve) from
            (G.val.map fe.op).hom) :=
        hc S hS e
      let eS : O.obj (op Ve) ≃+* O.obj (op V) := (O.mapIso φ.op).commRingCatIsoToRingEquiv
      have hbij : Function.Bijective
          (fun x : G.val.obj (op Ve) => (G.val.map φ.hom.op).hom x) := by
        have key1 : ∀ x : G.val.obj (op Ve),
            (G.val.map φ.inv.op).hom ((G.val.map φ.hom.op).hom x) = x := by
          intro x
          have step1 : (G.val.map φ.inv.op).hom ((G.val.map φ.hom.op).hom x) =
              G.val.map (φ.hom.op ≫ φ.inv.op) x :=
            (G.val.map_comp_apply φ.hom.op φ.inv.op x).symm
          have step2 : G.val.map (φ.hom.op ≫ φ.inv.op) x = G.val.map (𝟙 (op Ve)) x :=
            G.val.congr_map_apply (by rw [← op_comp, Iso.inv_hom_id]; rfl) x
          have step3 : G.val.map (𝟙 (op Ve)) x = x := by simp only [G.val.map_id]; rfl
          exact step1.trans (step2.trans step3)
        have key2 : ∀ y : G.val.obj (op V),
            (G.val.map φ.hom.op).hom ((G.val.map φ.inv.op).hom y) = y := by
          intro y
          have step1 : (G.val.map φ.hom.op).hom ((G.val.map φ.inv.op).hom y) =
              G.val.map (φ.inv.op ≫ φ.hom.op) y :=
            (G.val.map_comp_apply φ.inv.op φ.hom.op y).symm
          have step2 : G.val.map (φ.inv.op ≫ φ.hom.op) y = G.val.map (𝟙 (op V)) y :=
            G.val.congr_map_apply (by rw [← op_comp, Iso.hom_inv_id]; rfl) y
          have step3 : G.val.map (𝟙 (op V)) y = y := by simp only [G.val.map_id]; rfl
          exact step1.trans (step2.trans step3)
        exact ⟨fun a b h => by
          have h' : (G.val.map φ.inv.op).hom ((G.val.map φ.hom.op).hom a) =
              (G.val.map φ.inv.op).hom ((G.val.map φ.hom.op).hom b) := congrArg _ h
          rwa [key1 a, key1 b] at h',
          fun b => ⟨(G.val.map φ.inv.op).hom b, key2 b⟩⟩
      let eNadd : G.val.obj (op Ve) →+ G.val.obj (op V) :=
        { toFun := fun x => (G.val.map φ.hom.op).hom x
          map_zero' := map_zero _
          map_add' := fun x y => map_add _ x y }
      let eN : G.val.obj (op Ve) ≃+ G.val.obj (op V) :=
        AddEquiv.ofBijective eNadd hbij
      have heS : ∀ s : O.obj (op Ve), eS s = (O.map φ.hom.op).hom s := by
        intro s
        show ((O.mapIso φ.op).commRingCatIsoToRingEquiv : O.obj (op Ve) →+* O.obj (op V)) s = _
        rw [Iso.commRingCatIsoToRingEquiv_toRingHom]
        rfl
      refine Stacks.AlgebraicGeometry.TwistBaseChange.isBaseChange_of_ringEquiv
        (RingEquiv.refl _) eS ?_ (AddEquiv.refl _) (fun r m => rfl) eN ?_ ?_ hcVe
      · intro r
        show (O.map f.op).hom r = eS ((O.map fe.op).hom r)
        rw [heS, hfe]
        show (O.map (φ.hom ≫ fe).op).hom r = (O.map φ.hom.op).hom ((O.map fe.op).hom r)
        rw [op_comp]
        exact ConcreteCategory.congr_hom (O.map_comp fe.op φ.hom.op) r
      · intro s n
        show (G.val.map φ.hom.op).hom (s • n) = eS s • (G.val.map φ.hom.op).hom n
        rw [heS]
        exact G.val.map_smul φ.hom.op s n
      · intro m
        show (G.val.map f.op).hom m = (G.val.map φ.hom.op).hom ((G.val.map fe.op).hom m)
        rw [hfe, op_comp]
        exact ConcreteCategory.congr_hom (G.val.map_comp fe.op φ.hom.op) m
    let αT : (A.obj M₀).val.obj (op T₀) →ₗ[O.obj (op T₀)] G.val.obj (op T₀) :=
      (α.val.app (op T₀)).hom
    let αV : (A.obj M₀).val.obj (op V) →ₗ[O.obj (op V)] G.val.obj (op V) :=
      (α.val.app (op V)).hom
    have hbijT : Function.Bijective αT :=
      CategoryTheory.ConcreteCategory.bijective_of_isIso (α.val.app (op T₀))
    let eT : (A.obj M₀).val.obj (op T₀) ≃ₗ[O.obj (op T₀)] G.val.obj (op T₀) :=
      LinearEquiv.ofBijective αT hbijT
    have hαVeq : (αV.restrictScalars (O.obj (op T₀))).comp resA = resG.comp αT := by
      ext x
      exact PresheafOfModules.naturality_apply α.val f.op x
    obtain ⟨ψG, hψG, hψGuniq⟩ := (IsBaseChange.iff_lift_unique.1 hbcG) _
      (resA.comp eT.symm.toLinearMap)
    obtain ⟨uId, huId, huIduniq⟩ := (IsBaseChange.iff_lift_unique.1 hbcA) _ resA
    have hψα : ψG.comp αV = LinearMap.id := by
      have key1 : ψG.comp αV = uId := huIduniq _ (by
        ext x
        have e1 := LinearMap.congr_fun hαVeq x
        have e2 := LinearMap.congr_fun hψG (αT x)
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at *
        rw [e1, e2]
        exact congrArg (fun y => resA y) (LinearEquiv.symm_apply_apply eT x))
      have key2 : LinearMap.id = uId := huIduniq _ (by
        ext x
        simp)
      rw [key1, ← key2]
    obtain ⟨uG, huG, huGuniq⟩ := (IsBaseChange.iff_lift_unique.1 hbcG) _ resG
    have hαψ : αV.comp ψG = LinearMap.id := by
      have key1 : αV.comp ψG = uG := huGuniq _ (by
        ext x
        have e1 := LinearMap.congr_fun hψG x
        have e2 := LinearMap.congr_fun hαVeq (eT.symm x)
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
        simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at e1 e2
        rw [e1]
        exact e2.trans (congrArg (fun y => resG y) (LinearEquiv.apply_symm_apply eT x)))
      have key2 : LinearMap.id = uG := huGuniq _ (by
        ext x
        simp)
      rw [key1, ← key2]
    exact ⟨fun a b hab => by
      have h1 := LinearMap.congr_fun hψα a
      have h2 := LinearMap.congr_fun hψα b
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
      rw [← h1, ← h2, hab], fun b => ⟨ψG b, LinearMap.congr_fun hαψ b⟩⟩
  -- Affine objects cover, so the counit is both epi and mono, hence an isomorphism.
  have hB : ∀ (U : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor)
      (S : Sieve U), (∀ ⦃V⦄ (f : V ⟶ U), IsAffineEtaleObject V → S f) →
      S ∈ etaleTopology (schemeStack T).toSchPseudofunctor U := by
    intro U S hS
    refine (etaleTopology _).superset_covering ?_ (affineEtale_coversByProperty _ U)
    intro Z g hg
    obtain ⟨W, h, e, hgW, rfl⟩ := hg
    exact Sieve.downward_closed _ (hS e hgW) h
  haveI hepi : Epi α := Stacks.SheafOfModules.epi_of_surjective_on_covering_objects
    (fun V => IsAffineEtaleObject V) hB α (fun V hV => (hαbij V hV).2)
  haveI hmono : Mono α := Stacks.SheafOfModules.mono_of_injective_on_covering_objects
    (fun V => IsAffineEtaleObject V) hB α (fun V hV => (hαbij V hV).1)
  haveI : IsIso α := CategoryTheory.isIso_of_mono_of_epi α
  exact (SheafOfModules.isQuasicoherent _).prop_of_iso (asIso α) hAqc

end HodgeAtoms.Stack
