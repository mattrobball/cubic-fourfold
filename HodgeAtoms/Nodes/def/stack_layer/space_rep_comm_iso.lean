module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Any two arrows in a discrete presheaf fibre are equal. -/
private lemma subDisc {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
    {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩}
    (p q : x ⟶ y) : p = q := by
  rcases p with ⟨p⟩; rcases q with ⟨q⟩; rfl

/-- An arrow in a discrete presheaf fibre identifies its endpoints. -/
private lemma eqOfDiscHom {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
    {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩}
    (h : x ⟶ y) : x = y := by
  rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
  cases h with
  | mk h => cases h; rfl

/-- Commutation 2-isomorphism `q ≫ pL ≅ schemeStackMap h ≫ a` for a `SpaceRep pL a`
with scheme representation `e : yoneda.obj U' ≅ R.space`.

The component at a test map `x : T ⟶ U'` is the structure isomorphism of the
2-fibre-product object `R.equiv(e(x))`, followed by `a` applied to the
identification of its second projection with `x ≫ h`. -/
@[blueprint "space_rep_comm_iso"]
noncomputable def spaceRep_commIso {X Y : StackInGroupoids.{u}}
    (pL : StackInGroupoids.Hom X Y) {U₀ U'₀ : Scheme.{u}}
    (a₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (R₀ : SpaceRep pL a₀) (e₀ : yoneda.obj U'₀ ≅ R₀.space) :
    let h₀ : U'₀ ⟶ U₀ := yoneda.preimage (e₀.hom ≫ R₀.toBase)
    let q₀ : StackInGroupoids.Hom (schemeStack U'₀) X :=
      (HodgeAtoms.Stack.ofPresheafHom e₀.hom :
        (schemeStack U'₀).toSchPseudofunctor ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space) ≫
      R₀.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pL a₀
    (show (schemeStack U'₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor from q₀) ≫ pL ≅
      HodgeAtoms.schemeStackMap h₀ ≫ a₀ := by
  intro h₀ q₀
  have hh₀_yoneda : e₀.hom ≫ R₀.toBase = yoneda.map h₀ := (yoneda.map_preimage _).symm
  have hcomm₀_app : ∀ (b : Scheme.{u}ᵒᵖ) (x : b.unop ⟶ U'₀),
      ((R₀.equiv b).obj ⟨⟨e₀.hom.app b x⟩⟩).snd = ⟨⟨x ≫ h₀⟩⟩ := fun b x => by
    apply pt_injective
    exact congrArg (fun φ : yoneda.obj U'₀ ⟶ yoneda.obj U₀ => φ.app b x) hh₀_yoneda
  let e₀PS : (schemeStack U'₀).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R₀.space :=
    HodgeAtoms.Stack.ofPresheafHom e₀.hom
  refine Pseudofunctor.StrongTrans.isoMk
    (fun b => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x =>
        ((R₀.equiv b.as).obj ⟨⟨e₀.hom.app b.as x.down.as⟩⟩).iso ≪≫
          (a₀.app b).toFunctor.mapIso (eqToIso (hcomm₀_app b.as x.down.as)))
      (fun {x y} k => by
        obtain rfl := eqOfDiscHom k
        rw [subDisc k (𝟙 x), CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]))) ?_
  intro b b' m
  rcases b with ⟨b₀⟩; rcases b' with ⟨b'₀⟩; rcases m with ⟨m₀⟩
  apply Cat.Hom₂.ext
  ext x
  let η : (R₀.equiv b'₀).obj ⟨⟨e₀.hom.app b'₀ (m₀.unop ≫ x.down.as)⟩⟩ ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pL a₀ m₀).obj
        ((R₀.equiv b₀).obj ⟨⟨e₀.hom.app b₀ x.down.as⟩⟩) :=
    (R₀.equiv b'₀).mapIso ((Cat.Hom.toNatIso (e₀PS.naturality m₀.toLoc)).app x) ≪≫
      (R₀.naturality m₀).app ((e₀PS.app ⟨b₀⟩).toFunctor.obj x)
  have hqnat : (q₀.naturality m₀.toLoc).hom.toNatTrans.app x = η.hom.fst := by
    dsimp only [q₀, η, Iso.trans_hom, Functor.mapIso_hom]
    rw [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
      Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom]
    simp only [Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv]
    change (𝟙 _ ≫ ((R₀.equiv b'₀).map ((e₀PS.naturality m₀.toLoc).hom.toNatTrans.app x)).fst ≫
      𝟙 _ ≫ (𝟙 _ ≫ ((R₀.naturality m₀).hom.app ((e₀PS.app ⟨b₀⟩).toFunctor.obj x)).fst ≫
        𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
    rfl
  have hηw := η.hom.w
  have h2fp := twoFibreProduct_map_obj_iso_hom.{u, u + 1} pL a₀ m₀
    ((R₀.equiv b₀).obj ⟨⟨e₀.hom.app b₀ x.down.as⟩⟩)
  simp only [Pseudofunctor.StrongTrans.categoryStruct_comp_naturality_hom,
    Strict.associator_eqToIso, eqToIso_refl, Iso.refl_hom, Iso.refl_inv]
  symm
  change ((𝟙 _ ≫ (pL.app ⟨b'₀⟩).toFunctor.map ((q₀.naturality m₀.toLoc).hom.toNatTrans.app x) ≫
      𝟙 _ ≫ (pL.naturality m₀.toLoc).hom.toNatTrans.app ((q₀.app ⟨b₀⟩).toFunctor.obj x) ≫ 𝟙 _) ≫
      (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
        (((R₀.equiv b₀).obj ⟨⟨e₀.hom.app b₀ x.down.as⟩⟩).iso.hom ≫
          (a₀.app ⟨b₀⟩).toFunctor.map (eqToHom (hcomm₀_app b₀ x.down.as)))) =
    (((R₀.equiv b'₀).obj ⟨⟨e₀.hom.app b'₀ (m₀.unop ≫ x.down.as)⟩⟩).iso.hom ≫
      (a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (hcomm₀_app b'₀ (m₀.unop ≫ x.down.as)))) ≫
      𝟙 _ ≫ (a₀.app ⟨b'₀⟩).toFunctor.map (eqToHom (by
        change (⟨⟨(m₀.unop ≫ x.down.as) ≫ h₀⟩⟩ : ULift.{u + 1} (Discrete (b'₀.unop ⟶ U₀))) =
          ⟨⟨m₀.unop ≫ x.down.as ≫ h₀⟩⟩
        rw [Category.assoc])) ≫
      𝟙 _ ≫ (a₀.naturality m₀.toLoc).hom.toNatTrans.app ⟨⟨x.down.as ≫ h₀⟩⟩ ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  have hnat_a := (Cat.Hom.toNatIso (a₀.naturality m₀.toLoc)).hom.naturality
    (eqToHom (hcomm₀_app b₀ x.down.as))
  have hL : (pL.app ⟨b'₀⟩).toFunctor.map η.hom.fst ≫
        (pL.naturality m₀.toLoc).hom.toNatTrans.app ((q₀.app ⟨b₀⟩).toFunctor.obj x) ≫
        (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
          (((R₀.equiv b₀).obj ⟨⟨e₀.hom.app b₀ x.down.as⟩⟩).iso.hom) =
      ((R₀.equiv b'₀).obj ⟨⟨e₀.hom.app b'₀ (m₀.unop ≫ x.down.as)⟩⟩).iso.hom ≫
        (a₀.app ⟨b'₀⟩).toFunctor.map η.hom.snd ≫
        (a₀.naturality m₀.toLoc).hom.toNatTrans.app
          ((R₀.equiv b₀).obj ⟨⟨e₀.hom.app b₀ x.down.as⟩⟩).snd := by
    have h1 := congrArg (· ≫ (a₀.naturality m₀.toLoc).hom.toNatTrans.app
      ((R₀.equiv b₀).obj ⟨⟨e₀.hom.app b₀ x.down.as⟩⟩).snd) hηw
    erw [h2fp] at h1
    have hca : (a₀.naturality m₀.toLoc).inv.toNatTrans.app
        ((R₀.equiv b₀).obj ⟨⟨e₀.hom.app b₀ x.down.as⟩⟩).snd ≫
        (a₀.naturality m₀.toLoc).hom.toNatTrans.app
          ((R₀.equiv b₀).obj ⟨⟨e₀.hom.app b₀ x.down.as⟩⟩).snd = 𝟙 _ :=
      Cat.Hom.inv_hom_id_toNatTrans_app _ _
    erw [Category.assoc, Category.assoc, Category.assoc, hca, Category.comp_id, Category.assoc] at h1
    exact h1
  rw [hqnat]
  have hYmap : (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
        (((R₀.equiv b₀).obj ⟨⟨e₀.hom.app b₀ x.down.as⟩⟩).iso.hom ≫
          (a₀.app ⟨b₀⟩).toFunctor.map (eqToHom (hcomm₀_app b₀ x.down.as))) =
      (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
        (((R₀.equiv b₀).obj ⟨⟨e₀.hom.app b₀ x.down.as⟩⟩).iso.hom) ≫
      (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
        ((a₀.app ⟨b₀⟩).toFunctor.map (eqToHom (hcomm₀_app b₀ x.down.as))) :=
    CategoryTheory.Functor.map_comp _ _ _
  erw [hYmap]
  have hL' := congrArg (· ≫ (Y.toSchPseudofunctor.map m₀.toLoc).toFunctor.map
    ((a₀.app ⟨b₀⟩).toFunctor.map (eqToHom (hcomm₀_app b₀ x.down.as)))) hL
  erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc] at hL'
  refine hL'.trans ?_
  congr 1
  dsimp at hnat_a
  erw [← hnat_a, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    ← Category.assoc, ← CategoryTheory.Functor.map_comp]
  congr 2
  exact subDisc _ _

end HodgeAtoms.Stack
