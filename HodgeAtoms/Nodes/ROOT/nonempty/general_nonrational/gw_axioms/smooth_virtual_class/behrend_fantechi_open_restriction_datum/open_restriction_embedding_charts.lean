module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_embedding_chart
public import HodgeAtoms.Nodes.def.stack_layer.scheme_point
public import HodgeAtoms.Nodes.def.stack_layer.points.map
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.def.stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.def.stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Restrict
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Shift.Adjunction
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_iso_equiv

public section

open CategoryTheory CategoryTheory.Limits Bicategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private noncomputable def openChartToSource
    {X U B : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B}
    (j : StackInGroupoids.Hom U X)
    (W : RelativeConeEmbeddingChart p)
    (RW : SpaceRep j W.toSource)
    (UW : Scheme.{u})
    (eUW : RW.space ≅ yoneda.obj UW) :
    StackInGroupoids.Hom (schemeStack UW) U :=
  (HodgeAtoms.Stack.ofPresheafHom eUW.inv).vcomp
    (RW.bicategoricalEquivalence.hom.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j W.toSource))

private noncomputable def openChartEta
    {X U B : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B}
    (j : StackInGroupoids.Hom U X)
    (W : RelativeConeEmbeddingChart p)
    (RW : SpaceRep j W.toSource)
    (UW : Scheme.{u})
    (eUW : RW.space ≅ yoneda.obj UW)
    (uW : UW ⟶ W.U)
    (huW_eq : yoneda.map uW = eUW.inv ≫ RW.toBase) :
    (openChartToSource j W RW UW eUW ≫ j :
      (schemeStack UW).toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
        schemeStackMap uW ≫ W.toSource :=
  let mapComp : (HodgeAtoms.Stack.ofPresheafHom eUW.inv ≫
      HodgeAtoms.Stack.ofPresheafHom RW.toBase :
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj UW) ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W.U)) ≅
      HodgeAtoms.Stack.ofPresheafHom (eUW.inv ≫ RW.toBase) :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} eUW.inv RW.toBase).symm
  (α_ (HodgeAtoms.Stack.ofPresheafHom eUW.inv)
    (RW.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j W.toSource) j) ≪≫
  Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom eUW.inv)
    ((α_ RW.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j W.toSource) j) ≪≫
      Bicategory.whiskerLeftIso RW.bicategoricalEquivalence.hom
        (twoFibreProductComm.{u, u + 1} j W.toSource) ≪≫
      (α_ RW.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} j W.toSource) W.toSource).symm ≪≫
      Bicategory.whiskerRightIso RW.bicategoricalEquivalenceToBase W.toSource) ≪≫
  (α_ (HodgeAtoms.Stack.ofPresheafHom eUW.inv)
    (HodgeAtoms.Stack.ofPresheafHom RW.toBase) W.toSource).symm ≪≫
  Bicategory.whiskerRightIso
    (mapComp ≪≫
      eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) huW_eq.symm))
    W.toSource

private noncomputable def openRestrictionChart
    {X U B : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B}
    (j : StackInGroupoids.Hom U X)
    (W : RelativeConeEmbeddingChart p)
    (RW : SpaceRep j W.toSource)
    (UW : Scheme.{u})
    (eUW : RW.space ≅ yoneda.obj UW)
    (uW : UW ⟶ W.U)
    (huW_open : IsOpenImmersion uW)
    (huW_eq : yoneda.map uW = eUW.inv ≫ RW.toBase) :
    RelativeConeEmbeddingChart (j.vcomp p) :=
  let VW : W.U.Opens := uW.opensRange
  let hClosedImg : IsClosed (W.i '' (VW : Set W.U)ᶜ) :=
    W.isClosedImmersion.isClosedEmbedding.isClosedMap _ VW.2.isClosed_compl
  let P_open : W.P.Opens := ⟨(W.i '' (VW : Set W.U)ᶜ)ᶜ, hClosedImg.isOpen_compl⟩
  let hPre : W.i ⁻¹ᵁ P_open = VW := by
    ext z
    constructor
    · intro hz
      by_contra hnot
      exact hz ⟨z, hnot, rfl⟩
    · intro hz ⟨z', hz', heq⟩
      exact hz' ((W.isClosedImmersion.isClosedEmbedding.injective heq) ▸ hz)
  let P' : Scheme.{u} := P_open.toScheme
  let ιP : P' ⟶ W.P := P_open.ι
  let ePre : (W.i ⁻¹ᵁ P_open).toScheme ≅ VW.toScheme := eqToIso (congrArg Scheme.Opens.toScheme hPre)
  let hePre_ι : ePre.inv ≫ (W.i ⁻¹ᵁ P_open).ι = VW.ι := by
    have aux : ∀ {U₁ U₂ : W.U.Opens} (h : U₁ = U₂),
        (eqToIso (congrArg Scheme.Opens.toScheme h)).inv ≫ U₁.ι = U₂.ι := by
      rintro _ _ rfl; simp
    exact aux hPre
  let i' : UW ⟶ P' := uW.isoOpensRange.hom ≫ ePre.inv ≫ (W.i ∣_ P_open)
  let hi'_closed : IsClosedImmersion i' := by
    have : IsClosedImmersion (W.i ∣_ P_open) :=
      IsZariskiLocalAtTarget.restrict W.isClosedImmersion P_open
    dsimp [i']
    infer_instance
  let hi'_comm : i' ≫ ιP = uW ≫ W.i := by
    calc i' ≫ ιP
        = uW.isoOpensRange.hom ≫ ePre.inv ≫ ((W.i ∣_ P_open) ≫ P_open.ι) := by
          simp [i', ιP, Category.assoc]
      _ = uW.isoOpensRange.hom ≫ (ePre.inv ≫ (W.i ⁻¹ᵁ P_open).ι) ≫ W.i := by
          rw [morphismRestrict_ι, Category.assoc]
      _ = uW.isoOpensRange.hom ≫ VW.ι ≫ W.i := by rw [hePre_ι]
      _ = (uW.isoOpensRange.hom ≫ uW.opensRange.ι) ≫ W.i := by simp [VW]
      _ = uW ≫ W.i := by rw [uW.isoOpensRange_hom_ι]
  let toSource' : (schemeStack UW).toSchPseudofunctor ⟶ U.toSchPseudofunctor :=
    openChartToSource j W RW UW eUW
  let htoSource'_etale : IsRepresentableWith (HoldsViaSome @Etale) toSource' := by
    have hhom : (presheafIsoEquiv.{u + 1} eUW.symm).hom =
        HodgeAtoms.Stack.ofPresheafHom eUW.inv :=
      presheafIsoEquiv_hom.{u + 1} eUW.symm
    have heq : (presheafIsoEquiv.{u + 1} eUW.symm).hom.vcomp
        (RW.bicategoricalEquivalence.hom.vcomp
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j W.toSource)) = toSource' := by
      rw [hhom]
      exact rfl
    exact heq ▸ IsRepresentableWith.comp_equivalence (presheafIsoEquiv.{u + 1} eUW.symm)
      (RW.firstProjection_isRepresentableWith U.isGroupoid W.etale)
  let mapI' : (schemeStack UW).toSchPseudofunctor ⟶ (schemeStack P').toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map i')
  let mapιP : (schemeStack P').toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map ιP)
  let mapUW : (schemeStack UW).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map uW)
  let mapWi : (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map W.i)
  let toTarget' : (schemeStack P').toSchPseudofunctor ⟶ B.toSchPseudofunctor :=
    mapιP ≫ (W.toTarget : (schemeStack W.P).toSchPseudofunctor ⟶ B.toSchPseudofunctor)
  let hιP_etale : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap ιP) := by
    refine ⟨fun T => (schemeStack P').isGroupoid T, fun T => (schemeStack W.P).isGroupoid T,
      fun T t => ?_⟩
    let τ : T ⟶ W.P := yoneda.preimage (homOfStrongTrans t)
    have hpb : IsPullback (yoneda.map (pullback.fst ιP τ)) (yoneda.map (pullback.snd ιP τ))
        (yoneda.map ιP) (homOfStrongTrans t) := by
      rw [← yoneda.map_preimage (homOfStrongTrans t)]
      exact (IsPullback.of_hasPullback ιP τ).map yoneda
    obtain ⟨R_ι, e_ι, hb_ι⟩ := exists_spaceRep_toBase_eq
      (X := AlgSpace.ofScheme.obj P') (Y := AlgSpace.ofScheme.obj W.P)
      (m := schemeStackMap ιP) (t := t)
      (IsAlgebraicSpace.yoneda_obj (pullback ιP τ)) hpb
    refine ⟨R_ι, ?_⟩
    have hE : Etale (pullback.snd ιP τ) := inferInstance
    have key : ∀ {S : SchemePresheaf.{u}} (e : S = yoneda.obj (pullback ιP τ)),
        HoldsViaSome @Etale (eqToHom e ≫ yoneda.map (pullback.snd ιP τ)) := by
      rintro S rfl
      rw [eqToHom_refl, Category.id_comp]
      exact (holdsViaSome_etale_iff_scheme_etale_component _).2 hE
    exact hb_ι.symm ▸ key e_ι
  let htoTarget'_smooth : IsRepresentableWith (HoldsViaSome @Smooth) toTarget' :=
    compositionRepresentableEtaleSmooth (schemeStackMap ιP) W.toTarget hιP_etale W.smooth
  let η := openChartEta j W RW UW eUW uW huW_eq
  let hmap_eq : yoneda.map i' ≫ yoneda.map ιP = yoneda.map uW ≫ yoneda.map W.i := by
    rw [← yoneda.map_comp, hi'_comm, yoneda.map_comp]
  let mkComp : ∀ {S₁ S₂ S₃ : SchemePresheaf.{u}} (α : S₁ ⟶ S₂) (β : S₂ ⟶ S₃),
      (HodgeAtoms.Stack.ofPresheafHom α ≫
        HodgeAtoms.Stack.ofPresheafHom β :
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S₁ ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S₃) ≅
        HodgeAtoms.Stack.ofPresheafHom (α ≫ β) :=
    fun α β => (CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} α β).symm
  let hi'Iso : (mapI' ≫ mapιP) ≅ (mapUW ≫ mapWi) :=
    mkComp (yoneda.map i') (yoneda.map ιP) ≪≫
    eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) hmap_eq) ≪≫
    (mkComp (yoneda.map uW) (yoneda.map W.i)).symm
  let overTarget' :
      (mapI' ≫ toTarget') ≅
        toSource' ≫ ((j : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≫
          (p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)) :=
    (α_ mapI' mapιP (W.toTarget : (schemeStack W.P).toSchPseudofunctor ⟶ B.toSchPseudofunctor)).symm ≪≫
    Bicategory.whiskerRightIso hi'Iso
      (W.toTarget : (schemeStack W.P).toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≪≫
    (α_ mapUW mapWi (W.toTarget : (schemeStack W.P).toSchPseudofunctor ⟶ B.toSchPseudofunctor)) ≪≫
    Bicategory.whiskerLeftIso mapUW W.overTarget ≪≫
    (α_ mapUW (W.toSource : (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor)).symm ≪≫
    Bicategory.whiskerRightIso η.symm (p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≪≫
    (α_ toSource' (j : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor))
  { U := UW
    toSource := toSource'
    etale := htoSource'_etale
    P := P'
    toTarget := toTarget'
    smooth := htoTarget'_smooth
    i := i'
    isClosedImmersion := hi'_closed
    overTarget := overTarget' }

private noncomputable def openChartEtaApp
    {X U B : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B}
    (j : StackInGroupoids.Hom U X)
    (W : RelativeConeEmbeddingChart p)
    (RW : SpaceRep j W.toSource)
    (UW : Scheme.{u})
    (eUW : RW.space ≅ yoneda.obj UW)
    (uW : UW ⟶ W.U)
    (huW_eq : yoneda.map uW = eUW.inv ≫ RW.toBase)
    (b : Scheme.{u}ᵒᵖ) (s : (schemeStack UW).toSchPseudofunctor.obj ⟨b⟩) :
    (j.app ⟨b⟩).toFunctor.obj (((openChartToSource j W RW UW eUW).app ⟨b⟩).toFunctor.obj s) ≅
      (W.toSource.app ⟨b⟩).toFunctor.obj (((schemeStackMap uW).app ⟨b⟩).toFunctor.obj s) :=
  let η := openChartEta j W RW UW eUW uW huW_eq
  { hom := (η.hom.as.app ⟨b⟩).toNatTrans.app s
    inv := (η.inv.as.app ⟨b⟩).toNatTrans.app s
    hom_inv_id := congrArg (fun α => (α.as.app ⟨b⟩).toNatTrans.app s) η.hom_inv_id
    inv_hom_id := congrArg (fun α => (α.as.app ⟨b⟩).toNatTrans.app s) η.inv_hom_id }

private noncomputable def openChartPhi
    {X U B : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B}
    (j : StackInGroupoids.Hom U X)
    (W : RelativeConeEmbeddingChart p)
    (RW : SpaceRep j W.toSource)
    (UW : Scheme.{u})
    (eUW : RW.space ≅ yoneda.obj UW)
    (uW : UW ⟶ W.U)
    (huW_eq : yoneda.map uW = eUW.inv ≫ RW.toBase)
    {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) U)
    (b : Scheme.{u}ᵒᵖ) :
    CategoricalPullback ((openChartToSource j W RW UW eUW).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback (W.toSource.app ⟨b⟩).toFunctor ((t.vcomp j).app ⟨b⟩).toFunctor :=
  let η := openChartEta j W RW UW eUW uW huW_eq
  let ηApp : ∀ s : (schemeStack UW).toSchPseudofunctor.obj ⟨b⟩,
      (j.app ⟨b⟩).toFunctor.obj (((openChartToSource j W RW UW eUW).app ⟨b⟩).toFunctor.obj s) ≅
        (W.toSource.app ⟨b⟩).toFunctor.obj (((schemeStackMap uW).app ⟨b⟩).toFunctor.obj s) :=
    fun s => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨b⟩)).app s
  { obj c :=
      { fst := ((schemeStackMap uW).app ⟨b⟩).toFunctor.obj c.fst
        snd := c.snd
        iso := (ηApp c.fst).symm ≪≫ (j.app ⟨b⟩).toFunctor.mapIso c.iso }
    map {c₁ c₂} k :=
      { fst := ((schemeStackMap uW).app ⟨b⟩).toFunctor.map k.fst
        snd := k.snd
        w := by
          have hnat := (Pseudofunctor.StrongTrans.isoApp η ⟨b⟩).inv.toNatTrans.naturality k.fst
          have hkw := congrArg ((j.app ⟨b⟩).toFunctor.map) k.w
          rw [(j.app ⟨b⟩).toFunctor.map_comp, (j.app ⟨b⟩).toFunctor.map_comp] at hkw
          change (W.toSource.app ⟨b⟩).toFunctor.map (((schemeStackMap uW).app ⟨b⟩).toFunctor.map k.fst) ≫
              (ηApp c₂.fst).inv ≫ (j.app ⟨b⟩).toFunctor.map c₂.iso.hom =
            ((ηApp c₁.fst).inv ≫ (j.app ⟨b⟩).toFunctor.map c₁.iso.hom) ≫
              (j.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map k.snd)
          change (W.toSource.app ⟨b⟩).toFunctor.map (((schemeStackMap uW).app ⟨b⟩).toFunctor.map k.fst) ≫
              (ηApp c₂.fst).inv =
            (ηApp c₁.fst).inv ≫
              (j.app ⟨b⟩).toFunctor.map (((openChartToSource j W RW UW eUW).app ⟨b⟩).toFunctor.map k.fst) at hnat
          rw [← Category.assoc, hnat, Category.assoc, Category.assoc]
          exact congrArg ((ηApp c₁.fst).inv ≫ ·) hkw }
    map_id c := CategoricalPullback.hom_ext
      (((schemeStackMap uW).app ⟨b⟩).toFunctor.map_id c.fst) rfl
    map_comp k l := CategoricalPullback.hom_ext
      (((schemeStackMap uW).app ⟨b⟩).toFunctor.map_comp k.fst l.fst) rfl }

set_option backward.isDefEq.respectTransparency false in
private theorem openChartPhi_isEquiv
    {X U B : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B}
    (j : StackInGroupoids.Hom U X)
    (openImmersion : representableOpenImmersion X.toSchPseudofunctor U.toSchPseudofunctor j)
    (W : RelativeConeEmbeddingChart p)
    (RW : SpaceRep j W.toSource)
    (UW : Scheme.{u})
    (eUW : RW.space ≅ yoneda.obj UW)
    (uW : UW ⟶ W.U)
    (huW_open : IsOpenImmersion uW)
    (huW_eq : yoneda.map uW = eUW.inv ≫ RW.toBase)
    {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) U)
    (b : Scheme.{u}ᵒᵖ) :
    (openChartPhi j W RW UW eUW uW huW_eq t b).IsEquivalence := by
  let toSource' := openChartToSource j W RW UW eUW
  let η := openChartEta j W RW UW eUW uW huW_eq
  let ηApp : ∀ s : (schemeStack UW).toSchPseudofunctor.obj ⟨b⟩,
      (j.app ⟨b⟩).toFunctor.obj (((openChartToSource j W RW UW eUW).app ⟨b⟩).toFunctor.obj s) ≅
        (W.toSource.app ⟨b⟩).toFunctor.obj (((schemeStackMap uW).app ⟨b⟩).toFunctor.obj s) :=
    fun s => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨b⟩)).app s
  let Φb := openChartPhi j W RW UW eUW uW huW_eq t b
  have : (j.app ⟨b⟩).toFunctor.Faithful := ⟨by
    intro u₁ u₂ φ₁ φ₂ h
    let t₂ := pointTrans X.toSchPseudofunctor b.unop ((j.app ⟨b⟩).toFunctor.obj u₂)
    obtain ⟨R, _, _, _⟩ := openImmersion.2.2 b.unop t₂
    let idB : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj b.unop)).obj ⟨b⟩ :=
      ULift.up (Discrete.mk (𝟙 b.unop))
    let η₂ : (j.app ⟨b⟩).toFunctor.obj u₂ ≅ (t₂.app ⟨b⟩).toFunctor.obj idB :=
      (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨b⟩)).symm.app ((j.app ⟨b⟩).toFunctor.obj u₂)
    exact R.map_injective_of_groupoid U.isGroupoid ⟨u₂, idB, η₂⟩ φ₁ φ₂ h⟩
  have : Φb.Faithful := ⟨fun {c₁ c₂} k₁ k₂ hk => CategoricalPullback.hom_ext
    (Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _)
    (congrArg (fun m : Φb.obj c₁ ⟶ Φb.obj c₂ => m.snd) hk)⟩
  have : Φb.Full := ⟨fun {c₁ c₂} m => by
    have huW_eq_pts : pt (yoneda.obj UW) c₁.fst ≫ uW = pt (yoneda.obj UW) c₂.fst ≫ uW :=
      hom_eq (yoneda.obj W.U) m.fst
    have hfst_eq : pt (yoneda.obj UW) c₁.fst = pt (yoneda.obj UW) c₂.fst :=
      (cancel_mono uW).1 huW_eq_pts
    let k₁ : c₁.fst ⟶ c₂.fst := Discrete.eqToHom hfst_eq
    have hkw : (toSource'.app ⟨b⟩).toFunctor.map k₁ ≫ c₂.iso.hom =
        c₁.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map m.snd := by
      apply (j.app ⟨b⟩).toFunctor.map_injective
      rw [(j.app ⟨b⟩).toFunctor.map_comp, (j.app ⟨b⟩).toFunctor.map_comp]
      have hnat := (Pseudofunctor.StrongTrans.isoApp η ⟨b⟩).inv.toNatTrans.naturality k₁
      change (W.toSource.app ⟨b⟩).toFunctor.map (((schemeStackMap uW).app ⟨b⟩).toFunctor.map k₁) ≫
          (ηApp c₂.fst).inv =
        (ηApp c₁.fst).inv ≫
          (j.app ⟨b⟩).toFunctor.map ((toSource'.app ⟨b⟩).toFunctor.map k₁) at hnat
      have hm1 : ((schemeStackMap uW).app ⟨b⟩).toFunctor.map k₁ = m.fst :=
        Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
      have hmw := m.w
      change (W.toSource.app ⟨b⟩).toFunctor.map m.fst ≫
          (ηApp c₂.fst).inv ≫ (j.app ⟨b⟩).toFunctor.map c₂.iso.hom =
        ((ηApp c₁.fst).inv ≫ (j.app ⟨b⟩).toFunctor.map c₁.iso.hom) ≫
          (j.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map m.snd) at hmw
      rw [← hm1, ← Category.assoc, hnat, Category.assoc] at hmw
      exact (cancel_epi (ηApp c₁.fst).inv).1 (hmw.trans (Category.assoc _ _ _))
    exact ⟨⟨k₁, m.snd, hkw⟩, CategoricalPullback.hom_ext (Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _) rfl⟩⟩
  have : Φb.EssSurj := ⟨fun z => by
    let obj_pb : CategoricalPullback (j.app ⟨b⟩).toFunctor (W.toSource.app ⟨b⟩).toFunctor :=
      ⟨(t.app ⟨b⟩).toFunctor.obj z.snd, z.fst, z.iso.symm⟩
    let s₀ : b.unop ⟶ UW := eUW.hom.app b (RW.pointOf obj_pb)
    let s : (schemeStack UW).toSchPseudofunctor.obj ⟨b⟩ := ULift.up (Discrete.mk s₀)
    have hs_inv : eUW.inv.app b s₀ = RW.pointOf obj_pb :=
      ConcreteCategory.congr_hom (NatTrans.congr_app eUW.hom_inv_id b) _
    obtain ⟨e_pb⟩ := (RW.pointOf_eq_iff (c := RW.objOf (eUW.inv.app b s₀)) (d := obj_pb)).1
      (by rw [RW.pointOf_objOf, hs_inv])
    let α : (toSource'.app ⟨b⟩).toFunctor.obj s ≅ (t.app ⟨b⟩).toFunctor.obj z.snd :=
      { hom := e_pb.hom.fst
        inv := e_pb.inv.fst
        hom_inv_id := congrArg CategoricalPullback.Hom.fst e_pb.hom_inv_id
        inv_hom_id := congrArg CategoricalPullback.Hom.fst e_pb.inv_hom_id }
    have hsnd_eq : pt (yoneda.obj W.U) (((schemeStackMap uW).app ⟨b⟩).toFunctor.obj s) =
        pt (yoneda.obj W.U) z.fst := by
      have h1 : pt (yoneda.obj W.U) (((schemeStackMap uW).app ⟨b⟩).toFunctor.obj s) =
          RW.toBase.app b (eUW.inv.app b s₀) := by
        change s₀ ≫ uW = _
        exact ConcreteCategory.congr_hom (NatTrans.congr_app huW_eq b) s₀
      have h2 : RW.toBase.app b (eUW.inv.app b s₀) =
          pt (yoneda.obj W.U) (RW.objOf (eUW.inv.app b s₀)).snd := rfl
      exact h1.trans (h2.trans (hom_eq (yoneda.obj W.U) e_pb.hom.snd))
    let γfst : ((schemeStackMap uW).app ⟨b⟩).toFunctor.obj s ≅ z.fst :=
      { hom := Discrete.eqToHom hsnd_eq
        inv := Discrete.eqToHom hsnd_eq.symm
        hom_inv_id := Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
        inv_hom_id := Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _ }
    refine ⟨⟨s, z.snd, α⟩, ⟨CategoricalPullback.mkIso γfst (Iso.refl z.snd) ?_⟩⟩
    change (W.toSource.app ⟨b⟩).toFunctor.map γfst.hom ≫ z.iso.hom =
      ((ηApp s).inv ≫ (j.app ⟨b⟩).toFunctor.map α.hom) ≫
        (j.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map (𝟙 z.snd))
    rw [(t.app ⟨b⟩).toFunctor.map_id, (j.app ⟨b⟩).toFunctor.map_id, Category.comp_id]
    have hw := e_pb.hom.w
    change (j.app ⟨b⟩).toFunctor.map α.hom ≫ z.iso.inv =
      (RW.objOf (eUW.inv.app b s₀)).iso.hom ≫
        (W.toSource.app ⟨b⟩).toFunctor.map e_pb.hom.snd at hw
    let m₀ : (RW.objOf (eUW.inv.app b s₀)).snd ⟶ ((schemeStackMap uW).app ⟨b⟩).toFunctor.obj s :=
      Discrete.eqToHom (by
        change RW.toBase.app b (eUW.inv.app b s₀) = s₀ ≫ uW
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app huW_eq b) s₀).symm)
    have hη_eq : (ηApp s).hom =
        (RW.objOf (eUW.inv.app b s₀)).iso.hom ≫ (W.toSource.app ⟨b⟩).toFunctor.map m₀ := by
      let eqIso : (HodgeAtoms.Stack.ofPresheafHom (eUW.inv ≫ RW.toBase) :
          (schemeStack UW).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor) ≅
            schemeStackMap uW :=
        eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) huW_eq.symm)
      have h1 : ((openChartEta j W RW UW eUW uW huW_eq).hom.as.app ⟨b⟩).toNatTrans.app s =
          𝟙 _ ≫ (𝟙 _ ≫ (RW.objOf (eUW.inv.app b s₀)).iso.hom ≫ 𝟙 _ ≫ (W.toSource.app ⟨b⟩).toFunctor.map (𝟙 _)) ≫
            𝟙 _ ≫ (W.toSource.app ⟨b⟩).toFunctor.map (𝟙 _ ≫ (eqIso.hom.as.app ⟨b⟩).toNatTrans.app s) := rfl
      change (Pseudofunctor.StrongTrans.isoApp η ⟨b⟩).hom.toNatTrans.app s = _
      rw [Pseudofunctor.StrongTrans.isoApp_hom]
      change ((openChartEta j W RW UW eUW uW huW_eq).hom.as.app ⟨b⟩).toNatTrans.app s = _
      rw [h1]
      simp only [Category.id_comp, Category.comp_id, (W.toSource.app ⟨b⟩).toFunctor.map_id]
      congr 2
      exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
    rw [← cancel_epi (ηApp s).hom, Iso.hom_inv_id_assoc, hη_eq, Category.assoc,
      ← (W.toSource.app ⟨b⟩).toFunctor.map_comp_assoc]
    have hm_eq : m₀ ≫ γfst.hom = e_pb.hom.snd := Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
    rw [hm_eq, ← cancel_mono z.iso.inv, Category.assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
    exact hw.symm⟩
  exact {}

set_option backward.isDefEq.respectTransparency false in
private noncomputable def openChartPhi_naturality
    {X U B : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B}
    (j : StackInGroupoids.Hom U X)
    (W : RelativeConeEmbeddingChart p)
    (RW : SpaceRep j W.toSource)
    (UW : Scheme.{u})
    (eUW : RW.space ≅ yoneda.obj UW)
    (uW : UW ⟶ W.U)
    (huW_eq : yoneda.map uW = eUW.inv ≫ RW.toBase)
    {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) U)
    {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') :
    ((TauCeti.Stack.twoFiberProduct.{u + 1, u} (openChartToSource j W RW UW eUW) t).map v.toLoc).toFunctor ⋙
        openChartPhi j W RW UW eUW uW huW_eq t b' ≅
      openChartPhi j W RW UW eUW uW huW_eq t b ⋙
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} W.toSource (t.vcomp j)).map v.toLoc).toFunctor := by
  let toSource' : (schemeStack UW).toSchPseudofunctor ⟶ U.toSchPseudofunctor :=
    openChartToSource j W RW UW eUW
  let j' : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor := j
  let t' : (schemeStack T).toSchPseudofunctor ⟶ U.toSchPseudofunctor := t
  let uW' : (schemeStack UW).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor :=
    schemeStackMap uW
  let ws' : (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.toSource
  let η := openChartEta j W RW UW eUW uW huW_eq
  let ηApp : ∀ (b : Scheme.{u}ᵒᵖ) (s : (schemeStack UW).toSchPseudofunctor.obj ⟨b⟩),
      (j.app ⟨b⟩).toFunctor.obj (((openChartToSource j W RW UW eUW).app ⟨b⟩).toFunctor.obj s) ≅
        (W.toSource.app ⟨b⟩).toFunctor.obj (((schemeStackMap uW).app ⟨b⟩).toFunctor.obj s) :=
    fun b s => (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨b⟩)).app s
  let Φ := openChartPhi j W RW UW eUW uW huW_eq t
  refine NatIso.ofComponents (fun c => CategoricalPullback.mkIso
    (Iso.refl _) (Iso.refl _) (by
      have h1 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} toSource' t v c
      have h2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} W.toSource (t.vcomp j) v ((Φ b).obj c)
      have hnatη := congrArg (fun α => α.toNatTrans.app c.fst) (η.inv.as.naturality v.toLoc)
      have hcomp_tj := Pseudofunctor.StrongTrans.comp_naturality_hom_app t' j' v.toLoc c.snd
      have hcomp_s'j := Pseudofunctor.StrongTrans.comp_naturality_hom_app toSource' j' v.toLoc c.fst
      have hcomp_uW := Pseudofunctor.StrongTrans.comp_naturality_hom_app uW' ws' v.toLoc c.fst
      change (W.toSource.app ⟨b'⟩).toFunctor.map (𝟙 _) ≫
          (((TauCeti.Stack.twoFiberProduct.{u + 1, u} W.toSource (t.vcomp j)).map v.toLoc).toFunctor.obj ((Φ b).obj c)).iso.hom =
        ((ηApp b' (((schemeStack UW).toSchPseudofunctor.map v.toLoc).toFunctor.obj c.fst)).inv ≫
          (j.app ⟨b'⟩).toFunctor.map (((TauCeti.Stack.twoFiberProduct.{u + 1, u} toSource' t).map v.toLoc).toFunctor.obj c).iso.hom) ≫
          (j.app ⟨b'⟩).toFunctor.map ((t.app ⟨b'⟩).toFunctor.map (𝟙 _))
      rw [(W.toSource.app ⟨b'⟩).toFunctor.map_id, Category.id_comp,
        (t.app ⟨b'⟩).toFunctor.map_id, (j.app ⟨b'⟩).toFunctor.map_id, Category.comp_id, h1, h2]
      simp only [Φ, openChartPhi, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
        (j.app ⟨b'⟩).toFunctor.map_comp, Category.assoc,
        (X.toSchPseudofunctor.map v.toLoc).toFunctor.map_comp]
      have hnat_j := (j.naturality v.toLoc).hom.toNatTrans.naturality c.iso.hom
      change (j.app ⟨b'⟩).toFunctor.map ((U.toSchPseudofunctor.map v.toLoc).toFunctor.map c.iso.hom) ≫
          (j.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) =
        (j.naturality v.toLoc).hom.toNatTrans.app ((toSource'.app ⟨b⟩).toFunctor.obj c.fst) ≫
          (X.toSchPseudofunctor.map v.toLoc).toFunctor.map ((j.app ⟨b⟩).toFunctor.map c.iso.hom) at hnat_j
      have hcomp_tj_inv : ((t.vcomp j).naturality v.toLoc).inv.toNatTrans.app c.snd =
          (j.naturality v.toLoc).inv.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) ≫
            (j.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app c.snd) := by
        have hhi := Cat.Hom.hom_inv_id_toNatTrans_app ((t.vcomp j).naturality v.toLoc) c.snd
        have hhi_j := Cat.Hom.hom_inv_id_toNatTrans_app (j.naturality v.toLoc) ((t.app ⟨b⟩).toFunctor.obj c.snd)
        have hhi_t := Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality v.toLoc) c.snd
        rw [← cancel_epi (((t.vcomp j).naturality v.toLoc).hom.toNatTrans.app c.snd), hhi]
        change _ = ((t' ≫ j').naturality v.toLoc).hom.toNatTrans.app c.snd ≫ _
        rw [hcomp_tj, Category.assoc, reassoc_of% hhi_j, ← (j.app ⟨b'⟩).toFunctor.map_comp,
          hhi_t, (j.app ⟨b'⟩).toFunctor.map_id]
        rfl
      have hstep_tj : (j.app ⟨b'⟩).toFunctor.map ((t.naturality v.toLoc).inv.toNatTrans.app c.snd) =
          (j.naturality v.toLoc).hom.toNatTrans.app ((t.app ⟨b⟩).toFunctor.obj c.snd) ≫
            ((t.vcomp j).naturality v.toLoc).inv.toNatTrans.app c.snd := by
        rw [hcomp_tj_inv]
        have hhi := Cat.Hom.hom_inv_id_toNatTrans_app (j.naturality v.toLoc) ((t.app ⟨b⟩).toFunctor.obj c.snd)
        rw [← Category.assoc, hhi, Category.id_comp]
      rw [hstep_tj, reassoc_of% hnat_j]
      have hstep_η : (W.toSource.naturality v.toLoc).hom.toNatTrans.app
            (((schemeStackMap uW).app ⟨b⟩).toFunctor.obj c.fst) ≫
            (X.toSchPseudofunctor.map v.toLoc).toFunctor.map (ηApp b c.fst).inv =
          (ηApp b' (((schemeStack UW).toSchPseudofunctor.map v.toLoc).toFunctor.obj c.fst)).inv ≫
            (j.app ⟨b'⟩).toFunctor.map ((toSource'.naturality v.toLoc).hom.toNatTrans.app c.fst) ≫
            (j.naturality v.toLoc).hom.toNatTrans.app ((toSource'.app ⟨b⟩).toFunctor.obj c.fst) := by
        rw [← Pseudofunctor.StrongTrans.isoApp_inv η ⟨b'⟩,
          ← Pseudofunctor.StrongTrans.isoApp_inv η ⟨b⟩] at hnatη
        change (ηApp b' (((schemeStack UW).toSchPseudofunctor.map v.toLoc).toFunctor.obj c.fst)).inv ≫
            ((toSource' ≫ j').naturality v.toLoc).hom.toNatTrans.app c.fst =
          ((uW' ≫ ws').naturality v.toLoc).hom.toNatTrans.app c.fst ≫
            (X.toSchPseudofunctor.map v.toLoc).toFunctor.map (ηApp b c.fst).inv at hnatη
        rw [hcomp_s'j, hcomp_uW] at hnatη
        have huW_id : (uW'.naturality v.toLoc).hom.toNatTrans.app c.fst = 𝟙 _ :=
          Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
        rw [huW_id, (W.toSource.app ⟨b'⟩).toFunctor.map_id, Category.id_comp] at hnatη
        exact hnatη.symm
      change (W.toSource.naturality v.toLoc).hom.toNatTrans.app
          (((schemeStackMap uW).app ⟨b⟩).toFunctor.obj c.fst) ≫
          (X.toSchPseudofunctor.map v.toLoc).toFunctor.map (ηApp b c.fst).inv ≫ _ = _
      rw [reassoc_of% (reassoc_of% hstep_η)])) ?_
  intro c₁ c₂ k
  apply CategoricalPullback.hom_ext
  · exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

private theorem openRestrictionChartSpaceRep_point
    {X U B : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom X B}
    (j : StackInGroupoids.Hom U X)
    (openImmersion : representableOpenImmersion X.toSchPseudofunctor U.toSchPseudofunctor j)
    (W : RelativeConeEmbeddingChart p)
    (RW : SpaceRep j W.toSource)
    (UW : Scheme.{u})
    (eUW : RW.space ≅ yoneda.obj UW)
    (uW : UW ⟶ W.U)
    (huW_open : IsOpenImmersion uW)
    (huW_eq : yoneda.map uW = eUW.inv ≫ RW.toBase)
    {T : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack T) U)
    (x : T)
    (R : SpaceRep W.toSource (t.vcomp j))
    (y : Points R.space)
    (hy : Points.map R.toBase y = schemePoint T x) :
    ∃ (R' : SpaceRep (openChartToSource j W RW UW eUW) t) (y' : Points R'.space),
      Points.map R'.toBase y' = schemePoint T x := by
  let toSource' := openChartToSource j W RW UW eUW
  let Φ := openChartPhi j W RW UW eUW uW huW_eq t
  have hΦ_equiv : ∀ b, (Φ b).IsEquivalence := fun b =>
    openChartPhi_isEquiv j openImmersion W RW UW eUW uW huW_open huW_eq t b
  let Ψ (b : Scheme.{u}ᵒᵖ) :=
    letI := hΦ_equiv b
    (Φ b).asEquivalence.inverse
  have hΨ_equiv : ∀ b, (Ψ b).IsEquivalence := fun b => by
    have := hΦ_equiv b
    exact (Φ b).asEquivalence.symm.isEquivalence_functor
  have hnatΨ : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b'),
      ((TauCeti.Stack.twoFiberProduct.{u + 1, u} W.toSource (t.vcomp j)).map v.toLoc).toFunctor ⋙ Ψ b' ≅
        Ψ b ⋙ ((TauCeti.Stack.twoFiberProduct.{u + 1, u} toSource' t).map v.toLoc).toFunctor := fun {b b'} v => by
    letI := hΦ_equiv b
    letI := hΦ_equiv b'
    exact Functor.isoWhiskerRight (Functor.leftUnitor _).symm (Ψ b') ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerRight (Φ b).asEquivalence.counitIso.symm _) (Ψ b') ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _) (Ψ b') ≪≫
      Functor.isoWhiskerRight
        (Functor.isoWhiskerLeft (Ψ b) (openChartPhi_naturality j W RW UW eUW uW huW_eq t v).symm)
        (Ψ b') ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _).symm (Ψ b') ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (Ψ b ⋙ ((TauCeti.Stack.twoFiberProduct.{u + 1, u} toSource' t).map v.toLoc).toFunctor)
        (Φ b').asEquivalence.unitIso.symm ≪≫
      Functor.rightUnitor _
  let R' : SpaceRep toSource' t :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ Ψ b
      isEquivalence := fun b => by
        have := R.isEquivalence b
        have := hΨ_equiv b
        exact Functor.isEquivalence_trans _ _
      naturality := fun {b b'} v =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality v) (Ψ b') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b) (hnatΨ v) ≪≫
          (Functor.associator _ _ _).symm }
  have htoBase : R'.toBase = R.toBase := by
    ext b z
    have := hΦ_equiv b
    let c := (R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨z⟩⟩)
    exact hom_eq (yoneda.obj T) ((Φ b).asEquivalence.counitIso.app c).hom.snd
  exact ⟨R', y, by rw [htoBase]; exact hy⟩

/-- Jointly surjective relative cone embedding charts restrict along a representable open
immersion. -/
@[blueprint "smooth_virtual_class_bf_open_restriction_embedding_charts"]
theorem openRestriction_embeddingCharts
    {X U B : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X B)
    (j : StackInGroupoids.Hom U X)
    (openImmersion : representableOpenImmersion X.toSchPseudofunctor U.toSchPseudofunctor j)
    (hCharts : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (W : RelativeConeEmbeddingChart p) (R : SpaceRep W.toSource t)
        (y : Points R.space), Points.map R.toBase y = schemePoint T x) :
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) U) (x : T),
      ∃ (W : RelativeConeEmbeddingChart (j.vcomp p)) (R : SpaceRep W.toSource t)
        (y : Points R.space), Points.map R.toBase y = schemePoint T x := by
  intro T t x
  obtain ⟨W, R, y, hy⟩ := hCharts T (t.vcomp j) x
  obtain ⟨RW, UW, eUW, hOpenW⟩ := openImmersion.2.2 W.U W.toSource
  let uW : UW ⟶ W.U := yoneda.preimage (eUW.inv ≫ RW.toBase)
  have huW_eq : yoneda.map uW = eUW.inv ≫ RW.toBase := yoneda.map_preimage _
  obtain ⟨R', y', hy'⟩ :=
    openRestrictionChartSpaceRep_point j openImmersion W RW UW eUW uW hOpenW huW_eq t x R y hy
  refine ⟨openRestrictionChart j W RW UW eUW uW hOpenW huW_eq, ?_⟩
  dsimp [openRestrictionChart]
  exact ⟨R', y', hy'⟩

end HodgeAtoms.Stack
