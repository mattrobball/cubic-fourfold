module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import Hironaka.Scheme.ProjectiveBundle.Proper
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The functor from the 2-fibre product of `a, b` in `P` to that of `π, b.vcomp π`,
sending `(u, v, α)` to `(a(u), v, α)`. -/
private def tripleFstFunctor {T : Scheme.{u}} {P Q : SchPseudofunctor.{u}}
    (a b : (schemeStack T).toSchPseudofunctor.StrongTrans P)
    (π : P.StrongTrans Q) (s : Scheme.{u}ᵒᵖ) :
    Limits.CategoricalPullback ((a.vcomp π).app ⟨s⟩).toFunctor
        ((b.vcomp π).app ⟨s⟩).toFunctor ⥤
      Limits.CategoricalPullback (π.app ⟨s⟩).toFunctor
        ((b.vcomp π).app ⟨s⟩).toFunctor where
  obj c := ⟨(a.app ⟨s⟩).toFunctor.obj c.fst, c.snd, c.iso⟩
  map k := ⟨(a.app ⟨s⟩).toFunctor.map k.fst, k.snd, k.w⟩
  map_id c := by
    apply Limits.CategoricalPullback.hom_ext <;> simp <;> rfl
  map_comp k l := by
    apply Limits.CategoricalPullback.hom_ext <;> simp <;> rfl

/-- The functor from the 2-fibre product of `a, b` in `P` to that of `π, b.vcomp π`,
sending `(u, v, α)` to `(b(v), v, id)`. -/
private def tripleSndFunctor {T : Scheme.{u}} {P Q : SchPseudofunctor.{u}}
    (a b : (schemeStack T).toSchPseudofunctor.StrongTrans P)
    (π : P.StrongTrans Q) (s : Scheme.{u}ᵒᵖ) :
    Limits.CategoricalPullback ((a.vcomp π).app ⟨s⟩).toFunctor
        ((b.vcomp π).app ⟨s⟩).toFunctor ⥤
      Limits.CategoricalPullback (π.app ⟨s⟩).toFunctor
        ((b.vcomp π).app ⟨s⟩).toFunctor where
  obj c := ⟨(b.app ⟨s⟩).toFunctor.obj c.snd, c.snd, Iso.refl _⟩
  map k := ⟨(b.app ⟨s⟩).toFunctor.map k.snd, k.snd, by
    exact (Category.comp_id _).trans (Category.id_comp _).symm⟩
  map_id c := by
    apply Limits.CategoricalPullback.hom_ext <;> simp <;> rfl
  map_comp k l := by
    apply Limits.CategoricalPullback.hom_ext <;> simp <;> rfl

/-- Restricting the first triple along `v` is, up to the naturality iso of `a`, the
restriction of the triple. -/
private lemma tripleFstFunctor_restrict {T : Scheme.{u}} {P Q : SchPseudofunctor.{u}}
    (a b : (schemeStack T).toSchPseudofunctor.StrongTrans P)
    (π : P.StrongTrans Q) {s s' : Scheme.{u}ᵒᵖ} (v : s ⟶ s')
    (c : Limits.CategoricalPullback ((a.vcomp π).app ⟨s⟩).toFunctor
      ((b.vcomp π).app ⟨s⟩).toFunctor) :
    Nonempty ((tripleFstFunctor a b π s').obj
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a.vcomp π) (b.vcomp π) v).obj c) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π (b.vcomp π) v).obj
        ((tripleFstFunctor a b π s).obj c)) := by
  let fstIso : ((tripleFstFunctor a b π s').obj
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a.vcomp π) (b.vcomp π) v).obj c)).fst ≅
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π (b.vcomp π) v).obj
        ((tripleFstFunctor a b π s).obj c)).fst :=
    (Cat.Hom.toNatIso (a.naturality v.toLoc)).app c.fst
  refine ⟨Limits.CategoricalPullback.mkIso fstIso (Iso.refl _) ?_⟩
  have h₁ : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π (b.vcomp π) v).obj
      ((tripleFstFunctor a b π s).obj c)).iso.hom) =
      (π.naturality v.toLoc).hom.toNatTrans.app ((tripleFstFunctor a b π s).obj c).fst ≫
        (Q.map v.toLoc).toFunctor.map ((tripleFstFunctor a b π s).obj c).iso.hom ≫
        ((b.vcomp π).naturality v.toLoc).inv.toNatTrans.app
          ((tripleFstFunctor a b π s).obj c).snd :=
    twoFibreProduct_map_obj_iso_hom.{u, u + 1} π (b.vcomp π) v
      ((tripleFstFunctor a b π s).obj c)
  have h₂ : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a.vcomp π) (b.vcomp π) v).obj
      c).iso.hom) =
      ((a.vcomp π).naturality v.toLoc).hom.toNatTrans.app c.fst ≫
        (Q.map v.toLoc).toFunctor.map c.iso.hom ≫
        ((b.vcomp π).naturality v.toLoc).inv.toNatTrans.app c.snd :=
    twoFibreProduct_map_obj_iso_hom.{u, u + 1} (a.vcomp π) (b.vcomp π) v c
  have h₃ : ((a.vcomp π).naturality v.toLoc).hom.toNatTrans.app c.fst =
      (π.app ⟨s'⟩).toFunctor.map ((a.naturality v.toLoc).hom.toNatTrans.app c.fst) ≫
        (π.naturality v.toLoc).hom.toNatTrans.app ((a.app ⟨s⟩).toFunctor.obj c.fst) :=
    Pseudofunctor.StrongTrans.comp_naturality_hom_app a π v.toLoc c.fst
  change (π.app ⟨s'⟩).toFunctor.map
      ((a.naturality v.toLoc).hom.toNatTrans.app c.fst) ≫
      (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π (b.vcomp π) v).obj
        ((tripleFstFunctor a b π s).obj c)).iso.hom) =
    (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a.vcomp π) (b.vcomp π) v).obj
      c).iso.hom) ≫
      ((b.vcomp π).app ⟨s'⟩).toFunctor.map (𝟙 _)
  rw [h₁, h₂]
  change (π.app ⟨s'⟩).toFunctor.map
      ((a.naturality v.toLoc).hom.toNatTrans.app c.fst) ≫
      ((π.naturality v.toLoc).hom.toNatTrans.app ((a.app ⟨s⟩).toFunctor.obj c.fst) ≫
        (Q.map v.toLoc).toFunctor.map c.iso.hom ≫
        ((b.vcomp π).naturality v.toLoc).inv.toNatTrans.app c.snd) =
    (((a.vcomp π).naturality v.toLoc).hom.toNatTrans.app c.fst ≫
      (Q.map v.toLoc).toFunctor.map c.iso.hom ≫
      ((b.vcomp π).naturality v.toLoc).inv.toNatTrans.app c.snd) ≫
      ((b.vcomp π).app ⟨s'⟩).toFunctor.map (𝟙 _)
  rw [h₃]
  exact ((Category.assoc _ _ _).symm.trans (Category.comp_id _).symm).trans
    (congrArg (fun x => _ ≫ x) (CategoryTheory.Functor.map_id _ _).symm)

/-- Restricting the second triple along `v` is, up to the naturality iso of `b`, the
restriction of the triple. -/
private lemma tripleSndFunctor_restrict {T : Scheme.{u}} {P Q : SchPseudofunctor.{u}}
    (a b : (schemeStack T).toSchPseudofunctor.StrongTrans P)
    (π : P.StrongTrans Q) {s s' : Scheme.{u}ᵒᵖ} (v : s ⟶ s')
    (c : Limits.CategoricalPullback ((a.vcomp π).app ⟨s⟩).toFunctor
      ((b.vcomp π).app ⟨s⟩).toFunctor) :
    Nonempty ((tripleSndFunctor a b π s').obj
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a.vcomp π) (b.vcomp π) v).obj c) ≅
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π (b.vcomp π) v).obj
        ((tripleSndFunctor a b π s).obj c)) := by
  let fstIso : ((tripleSndFunctor a b π s').obj
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a.vcomp π) (b.vcomp π) v).obj c)).fst ≅
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π (b.vcomp π) v).obj
        ((tripleSndFunctor a b π s).obj c)).fst :=
    (Cat.Hom.toNatIso (b.naturality v.toLoc)).app c.snd
  refine ⟨Limits.CategoricalPullback.mkIso fstIso (Iso.refl _) ?_⟩
  have h₁ : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π (b.vcomp π) v).obj
      ((tripleSndFunctor a b π s).obj c)).iso.hom) =
      (π.naturality v.toLoc).hom.toNatTrans.app ((tripleSndFunctor a b π s).obj c).fst ≫
        (Q.map v.toLoc).toFunctor.map ((tripleSndFunctor a b π s).obj c).iso.hom ≫
        ((b.vcomp π).naturality v.toLoc).inv.toNatTrans.app
          ((tripleSndFunctor a b π s).obj c).snd :=
    twoFibreProduct_map_obj_iso_hom.{u, u + 1} π (b.vcomp π) v
      ((tripleSndFunctor a b π s).obj c)
  have hinv : ((b.vcomp π).naturality v.toLoc).inv.toNatTrans.app c.snd =
      (π.naturality v.toLoc).inv.toNatTrans.app ((b.app ⟨s⟩).toFunctor.obj c.snd) ≫
        (π.app ⟨s'⟩).toFunctor.map ((b.naturality v.toLoc).inv.toNatTrans.app c.snd) :=
    Pseudofunctor.StrongTrans.comp_naturality_inv_app b π v.toLoc c.snd
  change (π.app ⟨s'⟩).toFunctor.map
      ((b.naturality v.toLoc).hom.toNatTrans.app c.snd) ≫
      (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π (b.vcomp π) v).obj
        ((tripleSndFunctor a b π s).obj c)).iso.hom) =
    𝟙 _ ≫ ((b.vcomp π).app ⟨s'⟩).toFunctor.map (𝟙 _)
  rw [h₁]
  change (π.app ⟨s'⟩).toFunctor.map
      ((b.naturality v.toLoc).hom.toNatTrans.app c.snd) ≫
      ((π.naturality v.toLoc).hom.toNatTrans.app ((b.app ⟨s⟩).toFunctor.obj c.snd) ≫
        (Q.map v.toLoc).toFunctor.map (𝟙 _) ≫
        ((b.vcomp π).naturality v.toLoc).inv.toNatTrans.app c.snd) =
    𝟙 _ ≫ ((b.vcomp π).app ⟨s'⟩).toFunctor.map (𝟙 _)
  rw [hinv]
  have hπ := Cat.Hom.hom_inv_id_toNatTrans_app (π.naturality v.toLoc)
    ((b.app ⟨s⟩).toFunctor.obj c.snd)
  have hb := Cat.Hom.hom_inv_id_toNatTrans_app (b.naturality v.toLoc) c.snd
  have hπ' : (π.naturality v.toLoc).hom.toNatTrans.app
        ((b.app ⟨s⟩).toFunctor.obj c.snd) ≫
      ((π.naturality v.toLoc).inv.toNatTrans.app ((b.app ⟨s⟩).toFunctor.obj c.snd) ≫
        (π.app ⟨s'⟩).toFunctor.map ((b.naturality v.toLoc).inv.toNatTrans.app c.snd)) =
      (π.app ⟨s'⟩).toFunctor.map ((b.naturality v.toLoc).inv.toNatTrans.app c.snd) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hπ).trans (Category.id_comp _))
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, hπ',
    ← CategoryTheory.Functor.map_comp, hb, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id]
  rfl

/-- The natural map from the representing space of the images in the base stack to the
chart space, classifying `(a(u), v, α)`. -/
private noncomputable def chartMapFst {T : Scheme.{u}} {P Q : SchPseudofunctor.{u}}
    (a b : (schemeStack T).toSchPseudofunctor.StrongTrans P)
    (π : P.StrongTrans Q) {E : SpaceRep π (b.vcomp π)}
    (RY : SpaceRep (a.vcomp π) (b.vcomp π)) :
    RY.space ⟶ E.space where
  app s := TypeCat.ofHom fun z => E.pointOf ((tripleFstFunctor a b π s).obj (RY.objOf z))
  naturality {s s'} v := by
    ext z
    change E.pointOf ((tripleFstFunctor a b π s').obj (RY.objOf (RY.space.map v z))) =
      E.space.map v (E.pointOf ((tripleFstFunctor a b π s).obj (RY.objOf z)))
    have hrestr : E.space.map v
        (E.pointOf ((tripleFstFunctor a b π s).obj (RY.objOf z))) =
        E.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π (b.vcomp π) v).obj
          ((tripleFstFunctor a b π s).obj (RY.objOf z))) :=
      (E.pointOf_restrict v _).symm
    rw [hrestr]
    have hR : Nonempty (RY.objOf (RY.space.map v z) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a.vcomp π) (b.vcomp π) v).obj
          (RY.objOf z)) := by
      apply (RY.pointOf_eq_iff).1
      calc
        RY.pointOf (RY.objOf (RY.space.map v z)) = RY.space.map v z := RY.pointOf_objOf _
        _ = RY.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
            (a.vcomp π) (b.vcomp π) v).obj (RY.objOf z)) := by
          rw [RY.pointOf_restrict, RY.pointOf_objOf]
    obtain ⟨e₁⟩ := hR
    obtain ⟨e₂⟩ := tripleFstFunctor_restrict a b π v (RY.objOf z)
    exact (E.pointOf_eq_iff).2 ⟨(tripleFstFunctor a b π s').mapIso e₁ ≪≫ e₂⟩

/-- The natural map from the representing space of the images in the base stack to the
chart space, classifying `(b(v), v, id)`. -/
private noncomputable def chartMapSnd {T : Scheme.{u}} {P Q : SchPseudofunctor.{u}}
    (a b : (schemeStack T).toSchPseudofunctor.StrongTrans P)
    (π : P.StrongTrans Q) {E : SpaceRep π (b.vcomp π)}
    (RY : SpaceRep (a.vcomp π) (b.vcomp π)) :
    RY.space ⟶ E.space where
  app s := TypeCat.ofHom fun z => E.pointOf ((tripleSndFunctor a b π s).obj (RY.objOf z))
  naturality {s s'} v := by
    ext z
    change E.pointOf ((tripleSndFunctor a b π s').obj (RY.objOf (RY.space.map v z))) =
      E.space.map v (E.pointOf ((tripleSndFunctor a b π s).obj (RY.objOf z)))
    have hrestr : E.space.map v
        (E.pointOf ((tripleSndFunctor a b π s).obj (RY.objOf z))) =
        E.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} π (b.vcomp π) v).obj
          ((tripleSndFunctor a b π s).obj (RY.objOf z))) :=
      (E.pointOf_restrict v _).symm
    rw [hrestr]
    have hR : Nonempty (RY.objOf (RY.space.map v z) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a.vcomp π) (b.vcomp π) v).obj
          (RY.objOf z)) := by
      apply (RY.pointOf_eq_iff).1
      calc
        RY.pointOf (RY.objOf (RY.space.map v z)) = RY.space.map v z := RY.pointOf_objOf _
        _ = RY.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
            (a.vcomp π) (b.vcomp π) v).obj (RY.objOf z)) := by
          rw [RY.pointOf_restrict, RY.pointOf_objOf]
    obtain ⟨e₁⟩ := hR
    obtain ⟨e₂⟩ := tripleSndFunctor_restrict a b π v (RY.objOf z)
    exact (E.pointOf_eq_iff).2 ⟨(tripleSndFunctor a b π s').mapIso e₁ ≪≫ e₂⟩

/-- Morphisms in a chart fibre are unique, since the representing equivalence has
discrete source. -/
private lemma chartHom_unique {T : Scheme.{u}} {P Q : SchPseudofunctor.{u}}
    (π : P.StrongTrans Q)
    (b : (schemeStack T).toSchPseudofunctor.StrongTrans P)
    {E : SpaceRep π (b.vcomp π)} (s : Scheme.{u}ᵒᵖ)
    {c d : Limits.CategoricalPullback (π.app ⟨s⟩).toFunctor
      ((b.vcomp π).app ⟨s⟩).toFunctor} (f g : c ⟶ d) : f = g := by
  haveI := E.isEquivalence s
  let e := (E.equiv s).asEquivalence
  apply e.inverse.map_injective
  exact Discrete.hom_eq

/-- From a lift `x` of `z` along the postcomposition map, transport its isomorphism
to one over `z` whose image under `π` is the comparison iso of `z`. -/
private lemma exists_iso_mapIso_eq_of_map_eq {T : Scheme.{u}} {P Q : SchPseudofunctor.{u}}
    (a b : (schemeStack T).toSchPseudofunctor.StrongTrans P)
    (π : P.StrongTrans Q)
    {R : SpaceRep a b} {RY : SpaceRep (a.vcomp π) (b.vcomp π)}
    {q : R.space ⟶ RY.space}
    (hq : ∀ (s : Scheme.{u}ᵒᵖ) (x : R.space.obj s),
      q.app s x = RY.pointOf ⟨(R.objOf x).fst, (R.objOf x).snd,
        (π.app ⟨s⟩).toFunctor.mapIso (R.objOf x).iso⟩)
    (s : Scheme.{u}ᵒᵖ) {x : R.space.obj s} {z : RY.space.obj s} (hx : q.app s x = z) :
    ∃ β : (a.app ⟨s⟩).toFunctor.obj (RY.objOf z).fst ≅
        (b.app ⟨s⟩).toFunctor.obj (RY.objOf z).snd,
      (π.app ⟨s⟩).toFunctor.mapIso β = (RY.objOf z).iso ∧
      ∃ (h₁ : (R.objOf x).fst = (RY.objOf z).fst)
        (h₂ : (R.objOf x).snd = (RY.objOf z).snd),
        β.hom = (a.app ⟨s⟩).toFunctor.map (eqToHom h₁.symm) ≫ (R.objOf x).iso.hom ≫
          (b.app ⟨s⟩).toFunctor.map (eqToHom h₂) := by
  have hpt : RY.pointOf ⟨(R.objOf x).fst, (R.objOf x).snd,
      (π.app ⟨s⟩).toFunctor.mapIso (R.objOf x).iso⟩ =
      RY.pointOf (RY.objOf z) := by
    rw [← hq s x, hx, RY.pointOf_objOf]
  obtain ⟨e⟩ := (RY.pointOf_eq_iff).1 hpt
  have h₁ : (R.objOf x).fst = (RY.objOf z).fst :=
    ULift.ext (Discrete.ext (Discrete.eq_of_hom e.hom.fst))
  have h₂ : (R.objOf x).snd = (RY.objOf z).snd :=
    ULift.ext (Discrete.ext (Discrete.eq_of_hom e.hom.snd))
  have hf : e.hom.fst = eqToHom h₁ := Discrete.hom_eq
  have hs : e.hom.snd = eqToHom h₂ := Discrete.hom_eq
  refine ⟨(a.app ⟨s⟩).toFunctor.mapIso (eqToIso h₁.symm) ≪≫ (R.objOf x).iso ≪≫
    (b.app ⟨s⟩).toFunctor.mapIso (eqToIso h₂), ?_, h₁, h₂, rfl⟩
  have hw := e.hom.w
  rw [hf, hs] at hw
  change ((a.vcomp π).app ⟨s⟩).toFunctor.map (eqToHom h₁) ≫ (RY.objOf z).iso.hom =
    (π.app ⟨s⟩).toFunctor.map (R.objOf x).iso.hom ≫
      ((b.vcomp π).app ⟨s⟩).toFunctor.map (eqToHom h₂) at hw
  apply CategoryTheory.Iso.ext
  simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Functor.map_comp]
  change ((a.vcomp π).app ⟨s⟩).toFunctor.map (eqToHom h₁.symm) ≫
      (π.app ⟨s⟩).toFunctor.map (R.objOf x).iso.hom ≫
      ((b.vcomp π).app ⟨s⟩).toFunctor.map (eqToHom h₂) = (RY.objOf z).iso.hom
  erw [← hw]
  have hcancel : ((a.vcomp π).app ⟨s⟩).toFunctor.map (eqToHom h₁.symm) ≫
      ((a.vcomp π).app ⟨s⟩).toFunctor.map (eqToHom h₁) = 𝟙 _ :=
    (CategoryTheory.Functor.map_comp _ _ _).symm.trans
      ((congrArg _ ((eqToHom_trans h₁.symm h₁).symm.trans
        (eqToHom_refl _ (h₁.symm.trans h₁)))).trans (CategoryTheory.Functor.map_id _ _))
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (RY.objOf z).iso.hom) hcancel)).trans (Category.id_comp _)

/-- Existence in the fibre of the postcomposition map over `z` iff the two chart
classes of `z` agree. -/
private lemma exists_map_eq_iff_chartMap_eq {T : Scheme.{u}} {P Q : SchPseudofunctor.{u}}
    (a b : (schemeStack T).toSchPseudofunctor.StrongTrans P)
    (π : P.StrongTrans Q) {E : SpaceRep π (b.vcomp π)}
    {R : SpaceRep a b} {RY : SpaceRep (a.vcomp π) (b.vcomp π)}
    {q : R.space ⟶ RY.space}
    (hq : ∀ (s : Scheme.{u}ᵒᵖ) (x : R.space.obj s),
      q.app s x = RY.pointOf ⟨(R.objOf x).fst, (R.objOf x).snd,
        (π.app ⟨s⟩).toFunctor.mapIso (R.objOf x).iso⟩)
    (s : Scheme.{u}ᵒᵖ) (z : RY.space.obj s) :
    (∃ x : R.space.obj s, q.app s x = z) ↔
      (chartMapFst (E := E) a b π RY).app s z =
        (chartMapSnd (E := E) a b π RY).app s z := by
  have hΦ₁app : (chartMapFst (E := E) a b π RY).app s z =
      E.pointOf ((tripleFstFunctor a b π s).obj (RY.objOf z)) := rfl
  have hΦ₂app : (chartMapSnd (E := E) a b π RY).app s z =
      E.pointOf ((tripleSndFunctor a b π s).obj (RY.objOf z)) := rfl
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨β, hπβ, -⟩ := exists_iso_mapIso_eq_of_map_eq a b π hq s hx
    have hmk : (tripleFstFunctor a b π s).obj (RY.objOf z) ≅
        (tripleSndFunctor a b π s).obj (RY.objOf z) :=
      Limits.CategoricalPullback.mkIso β (Iso.refl _) (by
        change (π.app ⟨s⟩).toFunctor.map β.hom ≫ 𝟙 _ = (RY.objOf z).iso.hom ≫
          ((b.vcomp π).app ⟨s⟩).toFunctor.map (𝟙 _)
        simp only [CategoryTheory.Functor.map_id, Category.comp_id]
        exact congrArg CategoryTheory.Iso.hom hπβ)
    rw [hΦ₁app, hΦ₂app]
    exact (E.pointOf_eq_iff).2 ⟨hmk⟩
  · intro hΦ
    rw [hΦ₁app, hΦ₂app] at hΦ
    obtain ⟨ε⟩ := (E.pointOf_eq_iff).1 hΦ
    let β' : (a.app ⟨s⟩).toFunctor.obj (RY.objOf z).fst ≅
        (b.app ⟨s⟩).toFunctor.obj (RY.objOf z).snd :=
      ⟨ε.hom.fst, ε.inv.fst,
        congrArg (fun k => k.fst) ε.hom_inv_id,
        congrArg (fun k => k.fst) ε.inv_hom_id⟩
    have hπβ' : (π.app ⟨s⟩).toFunctor.mapIso β' = (RY.objOf z).iso := by
      apply CategoryTheory.Iso.ext
      have hw := ε.hom.w
      have hs : ε.hom.snd = 𝟙 _ := Discrete.hom_eq
      change (π.app ⟨s⟩).toFunctor.map ε.hom.fst ≫ 𝟙 _ =
        (RY.objOf z).iso.hom ≫
          ((b.vcomp π).app ⟨s⟩).toFunctor.map ε.hom.snd at hw
      erw [hs, CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at hw
      exact hw
    refine ⟨R.pointOf ⟨(RY.objOf z).fst, (RY.objOf z).snd, β'⟩, ?_⟩
    obtain ⟨εx⟩ := (R.pointOf_eq_iff).1 (R.pointOf_objOf _)
    have hf : (R.objOf (R.pointOf ⟨(RY.objOf z).fst, (RY.objOf z).snd, β'⟩)).fst =
        (RY.objOf z).fst := ULift.ext (Discrete.ext (Discrete.eq_of_hom εx.hom.fst))
    have hs : (R.objOf (R.pointOf ⟨(RY.objOf z).fst, (RY.objOf z).snd, β'⟩)).snd =
        (RY.objOf z).snd := ULift.ext (Discrete.ext (Discrete.eq_of_hom εx.hom.snd))
    have hfx : εx.hom.fst = eqToHom hf := Discrete.hom_eq
    have hsx : εx.hom.snd = eqToHom hs := Discrete.hom_eq
    have hw := congrArg (π.app ⟨s⟩).toFunctor.map εx.hom.w
    rw [hfx, hsx] at hw
    have hπβ'hom : (π.app ⟨s⟩).toFunctor.map β'.hom = (RY.objOf z).iso.hom :=
      congrArg CategoryTheory.Iso.hom hπβ'
    have hpt : RY.pointOf
        ⟨(R.objOf (R.pointOf ⟨(RY.objOf z).fst, (RY.objOf z).snd, β'⟩)).fst,
          (R.objOf (R.pointOf ⟨(RY.objOf z).fst, (RY.objOf z).snd, β'⟩)).snd,
          (π.app ⟨s⟩).toFunctor.mapIso
            (R.objOf (R.pointOf ⟨(RY.objOf z).fst, (RY.objOf z).snd, β'⟩)).iso⟩ =
        RY.pointOf (RY.objOf z) := by
      refine (RY.pointOf_eq_iff).2 ⟨Limits.CategoricalPullback.mkIso (eqToIso hf)
        (eqToIso hs) ?_⟩
      simp only [CategoryTheory.Functor.map_comp] at hw
      rw [← hπβ'hom]
      exact hw
    rw [hq s _]
    exact hpt.trans (RY.pointOf_objOf z)

/-- The fibre of the postcomposition map over any point has at most one point. -/
private lemma map_eq_unique {T : Scheme.{u}} {P Q : SchPseudofunctor.{u}}
    (a b : (schemeStack T).toSchPseudofunctor.StrongTrans P)
    (π : P.StrongTrans Q) {E : SpaceRep π (b.vcomp π)}
    {R : SpaceRep a b} {RY : SpaceRep (a.vcomp π) (b.vcomp π)}
    {q : R.space ⟶ RY.space}
    (hq : ∀ (s : Scheme.{u}ᵒᵖ) (x : R.space.obj s),
      q.app s x = RY.pointOf ⟨(R.objOf x).fst, (R.objOf x).snd,
        (π.app ⟨s⟩).toFunctor.mapIso (R.objOf x).iso⟩)
    (s : Scheme.{u}ᵒᵖ) {x y : R.space.obj s} {z : RY.space.obj s}
    (hx : q.app s x = z) (hy : q.app s y = z) : x = y := by
  obtain ⟨βx, hπβx, h₁x, h₂x, hβx⟩ := exists_iso_mapIso_eq_of_map_eq a b π hq s hx
  obtain ⟨βy, hπβy, h₁y, h₂y, hβy⟩ := exists_iso_mapIso_eq_of_map_eq a b π hq s hy
  have hβeq : βx = βy := by
    apply CategoryTheory.Iso.ext
    have h1 := chartHom_unique (E := E) π b s
      ((Limits.CategoricalPullback.mkIso βx (Iso.refl _) (by
        change (π.app ⟨s⟩).toFunctor.map βx.hom ≫ 𝟙 _ = (RY.objOf z).iso.hom ≫
          ((b.vcomp π).app ⟨s⟩).toFunctor.map (𝟙 _)
        simp only [CategoryTheory.Functor.map_id, Category.comp_id]
        exact congrArg CategoryTheory.Iso.hom hπβx)) :
        (tripleFstFunctor a b π s).obj (RY.objOf z) ≅
          (tripleSndFunctor a b π s).obj (RY.objOf z)).hom
      ((Limits.CategoricalPullback.mkIso βy (Iso.refl _) (by
        change (π.app ⟨s⟩).toFunctor.map βy.hom ≫ 𝟙 _ = (RY.objOf z).iso.hom ≫
          ((b.vcomp π).app ⟨s⟩).toFunctor.map (𝟙 _)
        simp only [CategoryTheory.Functor.map_id, Category.comp_id]
        exact congrArg CategoryTheory.Iso.hom hπβy)) :
        (tripleFstFunctor a b π s).obj (RY.objOf z) ≅
          (tripleSndFunctor a b π s).obj (RY.objOf z)).hom
    have h2 := congrArg (fun k => k.fst) h1
    change βx.hom = βy.hom at h2
    exact h2
  have hx_eq : (R.objOf x).iso.hom =
      (a.app ⟨s⟩).toFunctor.map (eqToHom h₁x) ≫ βx.hom ≫
        (b.app ⟨s⟩).toFunctor.map (eqToHom h₂x.symm) := by
    rw [hβx]
    simp [Category.assoc, ← CategoryTheory.Functor.map_comp]
  have hy_eq : (R.objOf y).iso.hom =
      (a.app ⟨s⟩).toFunctor.map (eqToHom h₁y) ≫ βy.hom ≫
        (b.app ⟨s⟩).toFunctor.map (eqToHom h₂y.symm) := by
    rw [hβy]
    simp [Category.assoc, ← CategoryTheory.Functor.map_comp]
  have hiso : Nonempty (R.objOf x ≅ R.objOf y) := by
    refine ⟨Limits.CategoricalPullback.mkIso (eqToIso (h₁x.trans h₁y.symm))
      (eqToIso (h₂x.trans h₂y.symm)) ?_⟩
    rw [hx_eq, hy_eq, hβeq]
    simp [Category.assoc, ← CategoryTheory.Functor.map_comp]
  have hpt : R.pointOf (R.objOf x) = R.pointOf (R.objOf y) :=
    (R.pointOf_eq_iff).2 hiso
  rwa [R.pointOf_objOf, R.pointOf_objOf] at hpt

/-- For the projective bundle `P_Y(F)` over a Deligne-Mumford stack `Y`, objects `a` and `b` over
a scheme `T`, representations `R` of their 2-fibre product in `P_Y(F)` and `RY` of the images in
`Y`, and the map of representing spaces induced by the bundle projection (pointwise the image of
the represented isomorphism), both relative isomorphism presheaves are algebraic spaces and the
map `Isom_T(a, b) ⟶ Isom_T(a_Y, b_Y)` induced on the equalizers is a closed immersion over `T`. -/
theorem stackProjectiveBundle_isomMap_exists_closedImmersion
    {S : Scheme.{u}} {Y : StackOver S} (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r)
    (T : Scheme.{u})
    (a b : StackInGroupoids.Hom (schemeStack T) (stackProjectiveBundleStack Y hY F hF).X)
    (R : SpaceRep a b)
    (RY : SpaceRep (a.vcomp (stackProjectiveBundleProj Y hY F hF).left)
      (b.vcomp (stackProjectiveBundleProj Y hY F hF).left))
    (q : R.space ⟶ RY.space)
    (hq : ∀ (b' : Scheme.{u}ᵒᵖ) (x : R.space.obj b'),
      q.app b' x = RY.pointOf
        ⟨(R.objOf x).fst,
          (R.objOf x).snd,
          ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b'⟩).toFunctor.mapIso (R.objOf x).iso⟩) :
    IsAlgebraicSpace R.isomSpace ∧ IsAlgebraicSpace RY.isomSpace ∧
    ∃ i : R.isomSpace ⟶ RY.isomSpace,
      i ≫ RY.isomToBase = R.isomToBase ∧
      MorphismProperty.presheaf @IsClosedImmersion i ∧
      (eqToHom R.isomSpace_eq ≫ Limits.equalizer.ι R.toSource R.toBase) ≫ q =
        i ≫ (eqToHom RY.isomSpace_eq ≫ Limits.equalizer.ι RY.toSource RY.toBase) := by
  classical
  let π : StackOver.Hom (stackProjectiveBundleStack Y hY F hF) Y :=
    stackProjectiveBundleProj Y hY F hF
  have hAlg1 : IsAlgebraicSpace R.isomSpace := relativeDiagonalTest_isomSpace_algebraic R
  have hAlg2 : IsAlgebraicSpace RY.isomSpace := relativeDiagonalTest_isomSpace_algebraic RY
  obtain ⟨E, e, hEbase⟩ :=
    stackProjectiveBundle_chart Y hY F hF (b.vcomp (stackProjectiveBundleProj Y hY F hF).left)
  -- `q` preserves both projections (from `hq` and the point formulas).
  have hqBase : q ≫ RY.toBase = R.toBase := by
    ext s x
    change RY.toBase.app s (q.app s x) = R.toBase.app s x
    rw [hq s x, RY.toBase_pointOf, SpaceRep.toBase_app]
  have hqSource : q ≫ RY.toSource = R.toSource := by
    ext s x
    change RY.toSource.app s (q.app s x) = R.toSource.app s x
    rw [hq s x, RY.toSource_pointOf, SpaceRep.toSource_app]
    rfl
  -- The two natural maps `RY.space ⟶ E.space` classifying the two triples.
  let Φ₁ : RY.space ⟶ E.space := chartMapFst a b π.left (E := E) RY
  let Φ₂ : RY.space ⟶ E.space := chartMapSnd a b π.left (E := E) RY
  have hΦ₁base : Φ₁ ≫ E.toBase = RY.toBase := by
    ext s z
    exact (E.toBase_pointOf
      ((tripleFstFunctor a b π.left s).obj (RY.objOf z))).trans
      (SpaceRep.toBase_app RY s z).symm
  have hΦ₂base : Φ₂ ≫ E.toBase = RY.toBase := by
    ext s z
    exact (E.toBase_pointOf
      ((tripleSndFunctor a b π.left s).obj (RY.objOf z))).trans
      (SpaceRep.toBase_app RY s z).symm
  -- The induced map on equalizers.
  let i : R.isomSpace ⟶ RY.isomSpace :=
    eqToHom R.isomSpace_eq ≫
      Limits.equalizer.lift (f := RY.toSource) (g := RY.toBase)
        ((eqToHom R.isomSpace_eq ≫ Limits.equalizer.ι R.toSource R.toBase) ≫ q)
        (by simp only [Category.assoc, hqSource, hqBase, Limits.equalizer.condition]) ≫
      eqToHom RY.isomSpace_eq.symm
  -- The transports by `isomSpace_eq` are identities (its proof is `rfl`).
  have heqR : eqToHom R.isomSpace_eq = 𝟙 R.isomSpace := rfl
  have heqR' : eqToHom R.isomSpace_eq.symm = 𝟙 _ := rfl
  have heqRY : eqToHom RY.isomSpace_eq = 𝟙 RY.isomSpace := rfl
  have heqRY' : eqToHom RY.isomSpace_eq.symm = 𝟙 _ := rfl
  let ιR : R.isomSpace ⟶ R.space :=
    eqToHom R.isomSpace_eq ≫ Limits.equalizer.ι R.toSource R.toBase
  let ιY : RY.isomSpace ⟶ RY.space :=
    eqToHom RY.isomSpace_eq ≫ Limits.equalizer.ι RY.toSource RY.toBase
  have hι : i ≫ Limits.equalizer.ι RY.toSource RY.toBase = ιR ≫ q := by
    simp only [ιR, i, heqR, heqRY']
    erw [Category.id_comp, Category.comp_id, Limits.equalizer.lift_ι]
    erw [heqR]
    rfl
  have hsq : ιR ≫ q = i ≫ ιY := by
    rw [← hι]
    simp only [ιY, heqRY]
    erw [Category.id_comp]
  have hfactor : i ≫ RY.isomToBase = R.isomToBase := by
    calc i ≫ RY.isomToBase
        = (i ≫ Limits.equalizer.ι RY.toSource RY.toBase) ≫ RY.toBase := by
          rw [SpaceRep.isomToBase_eq]
          exact (Category.assoc _ _ _).symm
      _ = ιR ≫ R.toBase := by
          rw [hι]
          exact (Category.assoc _ _ _).trans (congrArg _ hqBase)
      _ = R.isomToBase := by
          rw [SpaceRep.isomToBase_eq]
          simp only [ιR, heqR]
          erw [Category.id_comp]
          rfl
  refine ⟨hAlg1, hAlg2, i, hfactor, ?_, hsq⟩
  -- Closed immersion: base change along a scheme test map is the equalizer of the two
  -- sections of the scheme projective bundle.
  apply MorphismProperty.relative.of_exists
  intro U w
  let z : yoneda.obj U ⟶ RY.space := w ≫ ιY
  let s' := yoneda.preimage (z ≫ Φ₁ ≫ e.hom)
  let t' := yoneda.preimage (z ≫ Φ₂ ≫ e.hom)
  have hs' : yoneda.map s' = z ≫ Φ₁ ≫ e.hom := yoneda.map_preimage _
  have ht' : yoneda.map t' = z ≫ Φ₂ ≫ e.hom := yoneda.map_preimage _
  have hsd : s' ≫ ((projectiveBundleTestModule hY F hF
        (b.vcomp (stackProjectiveBundleProj Y hY F hF).left)).dual).obj.projectiveBundleπ =
      t' ≫ ((projectiveBundleTestModule hY F hF
        (b.vcomp (stackProjectiveBundleProj Y hY F hF).left)).dual).obj.projectiveBundleπ := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp, hs', ht']
    simp only [Category.assoc, ← hEbase, hΦ₁base, hΦ₂base]
  haveI : IsProper ((projectiveBundleTestModule hY F hF
      (b.vcomp (stackProjectiveBundleProj Y hY F hF).left)).dual).obj.projectiveBundleπ :=
    Scheme.Modules.isProper_projectiveBundleπ _
  haveI : IsSeparated ((projectiveBundleTestModule hY F hF
      (b.vcomp (stackProjectiveBundleProj Y hY F hF).left)).dual).obj.projectiveBundleπ :=
    IsProper.toIsSeparated
  have hj : IsClosedImmersion (Limits.equalizer.ι s' t') :=
    AlgebraicGeometry.isClosedImmersion_equalizer_ι _ hsd
  have hinjY : ∀ (W : Scheme.{u}ᵒᵖ), Function.Injective (ιY.app W) := by
    intro W
    rw [← mono_iff_injective]
    exact (NatTrans.mono_iff_mono_app _).mp inferInstance W
  have hine : ∀ (W : Scheme.{u}ᵒᵖ), Function.Injective (e.hom.app W) := by
    intro W
    rw [← mono_iff_injective]
    exact (NatTrans.mono_iff_mono_app _).mp inferInstance W
  -- Pointwise key: a lift to `Isom_T(a, b)` over `v` iff `v` equalizes `s'` and `t'`.
  have hkey : ∀ (W : Scheme.{u}) (v : W ⟶ U),
      (∃ r : R.isomSpace.obj (Opposite.op W), i.app (Opposite.op W) r =
        w.app (Opposite.op W) v) ↔ v ≫ s' = v ≫ t' := by
    intro W v
    have hΦeq : Φ₁.app (Opposite.op W) (z.app (Opposite.op W) v) =
        Φ₂.app (Opposite.op W) (z.app (Opposite.op W) v) ↔ v ≫ s' = v ≫ t' := by
      constructor
      · intro h
        have h' : (yoneda.map s').app (Opposite.op W) v =
            (yoneda.map t').app (Opposite.op W) v := by
          rw [hs', ht']
          exact congrArg (e.hom.app (Opposite.op W)) h
        exact h'
      · intro h
        have h' : (yoneda.map s').app (Opposite.op W) v =
            (yoneda.map t').app (Opposite.op W) v := h
        rw [hs', ht'] at h'
        exact (hine (Opposite.op W)) h'
    constructor
    · rintro ⟨r, hr⟩
      have hqx : q.app (Opposite.op W) (ιR.app (Opposite.op W) r) =
          z.app (Opposite.op W) v := by
        have h1 : ιY.app (Opposite.op W) (i.app (Opposite.op W) r) =
            q.app (Opposite.op W) (ιR.app (Opposite.op W) r) :=
          congrArg (fun τ => τ.app (Opposite.op W) r) hsq.symm
        have h2 : ιY.app (Opposite.op W) (i.app (Opposite.op W) r) =
            z.app (Opposite.op W) v := by
          rw [hr]
          rfl
        exact h1.symm.trans h2
      exact hΦeq.1 ((exists_map_eq_iff_chartMap_eq a b π.left hq
        (Opposite.op W) (z.app (Opposite.op W) v)).1
        ⟨ιR.app (Opposite.op W) r, hqx⟩)
    · intro hv
      have hΦ : Φ₁.app (Opposite.op W) (z.app (Opposite.op W) v) =
          Φ₂.app (Opposite.op W) (z.app (Opposite.op W) v) := hΦeq.2 hv
      obtain ⟨x, hx⟩ := (exists_map_eq_iff_chartMap_eq a b π.left hq
        (Opposite.op W) (z.app (Opposite.op W) v)).2 hΦ
      have hxsrc : R.toSource.app (Opposite.op W) x = R.toBase.app (Opposite.op W) x := by
        have h1 : RY.toSource.app (Opposite.op W) (z.app (Opposite.op W) v) =
            RY.toBase.app (Opposite.op W) (z.app (Opposite.op W) v) :=
          congrArg (fun τ => τ.app (Opposite.op W) v)
            (congrArg (w ≫ ·) (Limits.equalizer.condition RY.toSource RY.toBase))
        have h2 : RY.toSource.app (Opposite.op W) (q.app (Opposite.op W) x) =
            R.toSource.app (Opposite.op W) x :=
          congrArg (fun τ => τ.app (Opposite.op W) x) hqSource
        have h3 : RY.toBase.app (Opposite.op W) (q.app (Opposite.op W) x) =
            R.toBase.app (Opposite.op W) x :=
          congrArg (fun τ => τ.app (Opposite.op W) x) hqBase
        rw [hx] at h2 h3
        exact h2.symm.trans (h1.trans h3)
      let x_hom : yoneda.obj W ⟶ R.space := yonedaEquiv.symm x
      have hxapp : x_hom.app (Opposite.op W) (𝟙 W) = x :=
        Equiv.apply_symm_apply yonedaEquiv x
      let r_hom : yoneda.obj W ⟶ R.isomSpace :=
        Limits.equalizer.lift x_hom (by
          apply yonedaEquiv.injective
          simp only [yonedaEquiv_comp, x_hom, Equiv.apply_symm_apply]
          exact hxsrc) ≫ eqToHom R.isomSpace_eq.symm
      refine ⟨r_hom.app (Opposite.op W) (𝟙 W), ?_⟩
      apply (hinjY (Opposite.op W))
      have hb : ιR.app (Opposite.op W) (r_hom.app (Opposite.op W) (𝟙 W)) = x := by
        have hcomp : r_hom ≫ ιR = x_hom := by
          simp only [r_hom, ιR, heqR, heqR']
          erw [Category.id_comp, Category.comp_id, Limits.equalizer.lift_ι]
        have h1 := congrArg (fun τ => τ.app (Opposite.op W) (𝟙 W)) hcomp
        exact h1.trans hxapp
      have ha : ιY.app (Opposite.op W) (i.app (Opposite.op W)
          (r_hom.app (Opposite.op W) (𝟙 W))) = q.app (Opposite.op W) x := by
        have h2 : ιY.app (Opposite.op W) (i.app (Opposite.op W)
            (r_hom.app (Opposite.op W) (𝟙 W))) =
            q.app (Opposite.op W) (ιR.app (Opposite.op W)
              (r_hom.app (Opposite.op W) (𝟙 W))) :=
          congrArg (fun τ => τ.app (Opposite.op W) (r_hom.app (Opposite.op W) (𝟙 W))) hsq.symm
        exact h2.trans (congrArg (q.app (Opposite.op W)) hb)
      rw [ha, hx]
      rfl
  obtain ⟨r_Z, hr_Z⟩ := (hkey _ (Limits.equalizer.ι s' t')).2
    (Limits.equalizer.condition s' t')
  let fst' : yoneda.obj (Limits.equalizer s' t') ⟶ R.isomSpace := yonedaEquiv.symm r_Z
  have hcomm : fst' ≫ i = yoneda.map (Limits.equalizer.ι s' t') ≫ w := by
    apply yonedaEquiv.injective
    simp only [yonedaEquiv_comp, fst', Equiv.apply_symm_apply]
    have hgj : yonedaEquiv (yoneda.map (Limits.equalizer.ι s' t') ≫ w) =
        w.app (Opposite.op _) (Limits.equalizer.ι s' t') :=
      congrArg (w.app (Opposite.op _)) (Category.id_comp _)
    exact hr_Z.trans hgj.symm
  let lift' : ∀ (s : Limits.PullbackCone i w), s.pt ⟶ yoneda.obj (Limits.equalizer s' t') :=
    fun s =>
      { app := fun W => TypeCat.ofHom fun x =>
          Limits.equalizer.lift (s.snd.app W x)
            ((hkey W.unop (s.snd.app W x)).mp ⟨s.fst.app W x,
              congrArg (fun τ => τ.app W x) s.condition⟩)
        naturality := fun {W₁ W₂} u => by
          ext x
          apply (cancel_mono (Limits.equalizer.ι s' t')).mp
          change Limits.equalizer.lift _ _ ≫ Limits.equalizer.ι s' t' =
            (u.unop ≫ Limits.equalizer.lift _ _) ≫ Limits.equalizer.ι s' t'
          erw [Limits.equalizer.lift_ι, Category.assoc, Limits.equalizer.lift_ι]
          exact congrArg (fun φ => φ x) (s.snd.naturality u) }
  have hright : ∀ (s : Limits.PullbackCone i w),
      lift' s ≫ yoneda.map (Limits.equalizer.ι s' t') = s.snd := by
    intro s
    ext W x
    exact Limits.equalizer.lift_ι _ _
  have hi_mono : Mono i := by
    rw [NatTrans.mono_iff_mono_app]
    intro W
    rw [mono_iff_injective]
    intro x₁ x₂ hx
    have h1 : ιY.app W (i.app W x₁) = q.app W (ιR.app W x₁) :=
      congrArg (fun τ => τ.app W x₁) hsq.symm
    have h2 : ιY.app W (i.app W x₂) = q.app W (ιR.app W x₂) :=
      congrArg (fun τ => τ.app W x₂) hsq.symm
    have hqeq : q.app W (ιR.app W x₁) = q.app W (ιR.app W x₂) := by
      rw [← h1, ← h2, hx]
    have hιinj : Function.Injective (ιR.app W) := by
      rw [← mono_iff_injective]
      exact (NatTrans.mono_iff_mono_app _).mp inferInstance W
    exact hιinj (map_eq_unique (E := E) a b π.left hq W hqeq rfl)
  refine ⟨Limits.equalizer s' t', fst', Limits.equalizer.ι s' t', ?_, hj⟩
  refine IsPullback.of_isLimit (Limits.PullbackCone.IsLimit.mk hcomm (fun s => lift' s)
    (fun s => ?_) (fun s => ?_) (fun s m hm₁ hm₂ => ?_))
  · apply (cancel_mono i).mp
    erw [Category.assoc, hcomm, ← Category.assoc, hright s, s.condition]
  · exact hright s
  · ext W x
    apply (cancel_mono (Limits.equalizer.ι s' t')).mp
    have h1 := congrArg (fun τ => τ.app W x) hm₂
    change (m.app W x) ≫ Limits.equalizer.ι s' t' =
      Limits.equalizer.lift _ _ ≫ Limits.equalizer.ι s' t'
    erw [Limits.equalizer.lift_ι]
    exact h1

end HodgeAtoms.Stack
