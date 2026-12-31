module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.def.stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_hom_section_presentation
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

/-!
# Sections of the structure presheaf on affine étale objects

For an object `(V, v)` of the small étale site of a Deligne--Mumford stack whose algebraic space
is identified with an affine scheme `A`, the ring of global functions `O(V)` is `Γ(A, O_A)`, and
restriction along a morphism of such objects is the map on global sections of the induced étale
morphism of schemes.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private theorem globalFunctionsMap_comp_aux {V'' V' V : Scheme.{u}ᵒᵖ ⥤ Type u}
    (a : V'' ⟶ V') (b : V' ⟶ V) :
    (globalFunctionsMap a).comp (globalFunctionsMap b) = globalFunctionsMap (a ≫ b) :=
  globalFunctionsMap_comp a b

private theorem globalFunctionsMap_id_aux (V : Scheme.{u}ᵒᵖ ⥤ Type u) :
    globalFunctionsMap (𝟙 V) = RingHom.id _ :=
  globalFunctionsMap_id V

/-- The ring isomorphism `O(V) ≃ Γ(A, O_A)` induced by an identification `e : V ≅ h_A`. -/
def globalFunctionsEquivOfIso {W : Scheme.{u}ᵒᵖ ⥤ Type u} {A : Scheme.{u}}
    (e : W ≅ yoneda.obj A) : globalFunctions W ≃+* Γ(A, ⊤) :=
  (RingEquiv.ofRingHom (globalFunctionsMap e.inv) (globalFunctionsMap e.hom)
    (by rw [globalFunctionsMap_comp_aux, e.inv_hom_id, globalFunctionsMap_id_aux])
    (by rw [globalFunctionsMap_comp_aux, e.hom_inv_id, globalFunctionsMap_id_aux])).trans
    (representedGlobalSectionsEvaluation A)

/-- The ring equivalence first pulls global functions back along the inverse isomorphism
and then evaluates them at the identity point of the representing scheme. -/
theorem globalFunctionsEquivOfIso_apply {W : Scheme.{u}ᵒᵖ ⥤ Type u} {A : Scheme.{u}}
    (e : W ≅ yoneda.obj A) (s : globalFunctions W) :
    globalFunctionsEquivOfIso e s =
      representedGlobalSectionsEvaluation A (globalFunctionsMap e.inv s) := by
  rfl

/-- An arrow of `X_et` between objects identified with schemes gives an étale morphism of schemes
(the argument of the private `affine_hom_etale_of_iso` in `dm_stack_qcoh_derived_category`). -/
theorem affineEtaleObject_hom_etale (X : SchPseudofunctor.{u})
    {W' W : AlgebraicSpaceEtaleObject X}
    {A' A : Scheme.{u}} (e' : W'.V ≅ AlgSpace.ofScheme.obj A')
    (e : W.V ≅ AlgSpace.ofScheme.obj A) (g : W' ⟶ W) :
    Etale (yoneda.preimage (e'.inv.hom ≫ (EtaleSiteHom.φ g).hom ≫ e.hom.hom)) := by
  let f : A' ⟶ A := yoneda.preimage (e'.inv.hom ≫ (EtaleSiteHom.φ g).hom ≫ e.hom.hom)
  have hf : yoneda.map f = e'.inv.hom ≫ (EtaleSiteHom.φ g).hom ≫ e.hom.hom := yoneda.map_preimage _
  have hEt : IsEtaleSpaceHom (EtaleSiteHom.φ g) := by
    rw [isEtaleSpaceHom_iff]
    refine ⟨fun T => (ofAlgSpace W'.V).isGroupoid T, fun T => (ofAlgSpace W.V).isGroupoid T,
      fun T t => ?_⟩
    let tX : (schemeStack T).toSchPseudofunctor ⟶ X :=
      t ≫ (W.v : (ofAlgSpace W.V).toSchPseudofunctor ⟶ X)
    obtain ⟨RU, hU⟩ := W'.isEtale.2.2 T tX
    obtain ⟨RV, hV⟩ := W.isEtale.2.2 T tX
    obtain ⟨ψ, σ, eP, h₁, h₂, h₃⟩ := chartHom_sectionPresentation
      (W'.v : (ofAlgSpace W'.V).toSchPseudofunctor ⟶ X)
      (W.v : (ofAlgSpace W.V).toSchPseudofunctor ⟶ X)
      (EtaleSiteHom.φ g) (EtaleSiteHom.α g) (fun k x => EtaleSiteHom.α_naturality g k x) t RU RV
    have hq := holdsViaSome_etale_of_section_pullback RV.isAlgebraicSpace RU.toBase RV.toBase
      ψ σ _ eP h₁ h₂ h₃ hU hV
    obtain ⟨R, e, hb⟩ := exists_spaceRep_toBase_eq (X := W'.V) (Y := W.V)
      (m := CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ g).hom) (t := t)
      (isAlgebraicSpace_pullback (EtaleSiteHom.φ g).hom (homOfStrongTrans t)
        W'.V.property (IsAlgebraicSpace.yoneda_obj T) W.V.property)
      (IsPullback.of_hasPullback (EtaleSiteHom.φ g).hom (homOfStrongTrans t))
    refine ⟨R, ?_⟩
    have key : ∀ {S : SchemePresheaf.{u}}
        (e : S = pullback (EtaleSiteHom.φ g).hom (homOfStrongTrans t)),
        HoldsViaSome @Etale (eqToHom e ≫ pullback.snd (EtaleSiteHom.φ g).hom
          (homOfStrongTrans t)) := by
      rintro S rfl
      rw [eqToHom_refl, Category.id_comp]
      exact hq
    rw [hb]
    exact key e
  obtain ⟨R, hR⟩ := ((isEtaleSpaceHom_iff _).1 hEt).2.2 A (CategoryTheory.Pseudofunctor.ofPresheafMap e.inv.hom)
  obtain ⟨k, hk⟩ := SpaceRep.exists_isPullback
    (m := CategoryTheory.Pseudofunctor.ofPresheafMap (EtaleSiteHom.φ g).hom) R
  have hk' : IsPullback k R.toBase (EtaleSiteHom.φ g).hom e.inv.hom := hk
  let e_inv : yoneda.obj A ⟶ W.V.obj := e.inv.hom
  let e_hom : W.V.obj ⟶ yoneda.obj A := e.hom.hom
  let e'_inv : yoneda.obj A' ⟶ W'.V.obj := e'.inv.hom
  let e'_hom : W'.V.obj ⟶ yoneda.obj A' := e'.hom.hom
  have hpb_f : IsPullback e'_inv (yoneda.map f) (EtaleSiteHom.φ g).hom e_inv := by
    have he_hi : e_hom ≫ e_inv = 𝟙 W.V.obj := congrArg InducedCategory.Hom.hom e.hom_inv_id
    have he_ih : e_inv ≫ e_hom = 𝟙 (yoneda.obj A) := by
      change e.inv.hom ≫ e.hom.hom = 𝟙 (AlgSpace.ofScheme.obj A).obj
      exact congrArg InducedCategory.Hom.hom e.inv_hom_id
    have he'_hi : e'_hom ≫ e'_inv = 𝟙 W'.V.obj := congrArg InducedCategory.Hom.hom e'.hom_inv_id
    have he'_ih : e'_inv ≫ e'_hom = 𝟙 (yoneda.obj A') := by
      change e'.inv.hom ≫ e'.hom.hom = 𝟙 (AlgSpace.ofScheme.obj A').obj
      exact congrArg InducedCategory.Hom.hom e'.inv_hom_id
    have hcomm : e'_inv ≫ (EtaleSiteHom.φ g).hom = yoneda.map f ≫ e_inv := by
      rw [hf]
      calc e'_inv ≫ (EtaleSiteHom.φ g).hom
          = e'_inv ≫ (EtaleSiteHom.φ g).hom ≫ 𝟙 W.V.obj := by simp
        _ = e'_inv ≫ (EtaleSiteHom.φ g).hom ≫ (e_hom ≫ e_inv) := by rw [he_hi]
        _ = (e'_inv ≫ (EtaleSiteHom.φ g).hom ≫ e_hom) ≫ e_inv := by
            simp only [Category.assoc]
    have : IsIso e_inv := ⟨e_hom, he_ih, he_hi⟩
    have : IsIso e'_inv := ⟨e'_hom, he'_ih, he'_hi⟩
    exact IsPullback.of_horiz_isIso ⟨hcomm⟩
  let isoR : R.space ≅ yoneda.obj A' := hk'.isoIsPullback _ _ hpb_f
  have hfac : isoR.inv ≫ R.toBase = yoneda.map f := hk'.isoIsPullback_inv_snd _ _ hpb_f
  have hHVS : HoldsViaSome @Etale (yoneda.map f) := by
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).1 hR
    refine (holdsViaSome_iff_exists (yoneda.map f)).2
      ⟨⟨π.U, π.a ≫ isoR.hom, π.isEtaleAtlas.comp_iso isoR⟩, ?_⟩
    have heq : (π.a ≫ isoR.hom) ≫ yoneda.map f = π.a ≫ R.toBase := by
      rw [Category.assoc, ← hfac, Iso.hom_inv_id_assoc]
    show Etale (yoneda.preimage ((π.a ≫ isoR.hom) ≫ yoneda.map f))
    rw [heq]
    exact hπ
  exact (holdsViaSome_etale_iff_scheme_etale_component f).1 hHVS

/-- On a Deligne--Mumford stack, for a morphism `f : V ⟶ U` of the small étale site whose source
and target are identified with schemes `A'` and `A`, the ring of global functions of each is the
ring of global sections of its scheme, and under these identifications restriction along `f` is the
map on global sections of an étale morphism of schemes `A' ⟶ A` corresponding to `f`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections"]
theorem affineEtaleObject_structurePresheaf_sections (X : StackInGroupoids.{u})
    (hX : IsDeligneMumford X)
    {V U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} {A' A : Scheme.{u}}
    (e' : V.V ≅ AlgSpace.ofScheme.obj A') (e : U.V ≅ AlgSpace.ofScheme.obj A) (f : V ⟶ U) :
    ∃ (σU : (structurePresheaf X.toSchPseudofunctor).obj (op U) ≃+* Γ(A, ⊤))
      (σV : (structurePresheaf X.toSchPseudofunctor).obj (op V) ≃+* Γ(A', ⊤))
      (g : A' ⟶ A),
      Etale g ∧ yoneda.map g = e'.inv.hom ≫ (EtaleSiteHom.φ f).hom ≫ e.hom.hom ∧
      ∀ s, σV (((structurePresheaf X.toSchPseudofunctor).map f.op).hom s) =
        g.appTop.hom (σU s) := by
  let pU : U.V.obj ≅ yoneda.obj A :=
    { hom := e.hom.hom, inv := e.inv.hom
      hom_inv_id := congrArg InducedCategory.Hom.hom e.hom_inv_id
      inv_hom_id := by
        change e.inv.hom ≫ e.hom.hom = 𝟙 (AlgSpace.ofScheme.obj A).obj
        exact congrArg InducedCategory.Hom.hom e.inv_hom_id }
  let pV : V.V.obj ≅ yoneda.obj A' :=
    { hom := e'.hom.hom, inv := e'.inv.hom
      hom_inv_id := congrArg InducedCategory.Hom.hom e'.hom_inv_id
      inv_hom_id := by
        change e'.inv.hom ≫ e'.hom.hom = 𝟙 (AlgSpace.ofScheme.obj A').obj
        exact congrArg InducedCategory.Hom.hom e'.inv_hom_id }
  let g : A' ⟶ A := yoneda.preimage (e'.inv.hom ≫ (EtaleSiteHom.φ f).hom ≫ e.hom.hom)
  have hg : yoneda.map g = e'.inv.hom ≫ (EtaleSiteHom.φ f).hom ≫ e.hom.hom :=
    yoneda.map_preimage _
  refine ⟨globalFunctionsEquivOfIso pU, globalFunctionsEquivOfIso pV, g,
    affineEtaleObject_hom_etale X.toSchPseudofunctor e' e f, hg, fun s => ?_⟩
  have key : U.V.obj.map g.op (e.inv.hom.app (op A) (𝟙 A)) =
      (EtaleSiteHom.φ f).hom.app (op A') (e'.inv.hom.app (op A') (𝟙 A')) := by
    have h1 : U.V.obj.map g.op (e.inv.hom.app (op A) (𝟙 A)) =
        e.inv.hom.app (op A') ((yoneda.obj A).map g.op (𝟙 A)) :=
      (NatTrans.naturality_apply (F := yoneda.obj A) (G := U.V.obj) e.inv.hom g.op (𝟙 A)).symm
    rw [h1]
    have h2 : (yoneda.map g).app (op A') (𝟙 A') =
        e.hom.hom.app (op A') ((EtaleSiteHom.φ f).hom.app (op A') (e'.inv.hom.app (op A') (𝟙 A'))) := by
      rw [hg]; rfl
    have h3 : ∀ y, e.inv.hom.app (op A') (e.hom.hom.app (op A') y) = y := fun y => by
      have := congrArg InducedCategory.Hom.hom e.hom_inv_id
      change e.hom.hom ≫ e.inv.hom = 𝟙 _ at this
      exact congrArg (fun t => t.app (op A') y) this
    have h4 : (yoneda.obj A).map g.op (𝟙 A) = (yoneda.map g).app (op A') (𝟙 A') := by
      simp
    rw [h4, h2, h3]
  have hs := s.2 (j := Functor.elementsMk U.V.obj (op A) (e.inv.hom.app (op A) (𝟙 A)))
    (j' := Functor.elementsMk U.V.obj (op A')
      ((EtaleSiteHom.φ f).hom.app (op A') (e'.inv.hom.app (op A') (𝟙 A'))))
    { hom := g.op, map_val := key }
  change (globalFunctionsMap pV.inv (globalFunctionsMap (EtaleSiteHom.φ f).hom s)).1
      (Functor.elementsMk (yoneda.obj A') (op A') (𝟙 A')) =
    g.appTop.hom ((globalFunctionsMap pU.inv s).1
      (Functor.elementsMk (yoneda.obj A) (op A) (𝟙 A)))
  erw [globalFunctionsMap_apply_val, globalFunctionsMap_apply_val, globalFunctionsMap_apply_val]
  change s.1 (Functor.elementsMk U.V.obj (op A')
      ((EtaleSiteHom.φ f).hom.app (op A') (e'.inv.hom.app (op A') (𝟙 A')))) =
    g.appTop.hom (s.1 (Functor.elementsMk U.V.obj (op A) (e.inv.hom.app (op A) (𝟙 A))))
  rw [← hs]
  simp
  rfl

end HodgeAtoms.Stack
