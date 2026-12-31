module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise

/-! # Isomorphism spaces are unchanged by morphisms that are bijective on isomorphisms -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

open StacksBridge

attribute [local instance] CategoryTheory.uliftCategory

/-- Cancelling a naturality isomorphism against its inverse inside a composite. -/
private theorem conjugate_of_naturality {C : Type*} [Category C]
    {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : C} (e₁ : X₀ ⟶ X₁) (A : X₁ ⟶ X₂) (N : X₂ ⟶ X₃) (M : X₃ ⟶ X₄)
    (N' : X₄ ⟶ X₅) (B : X₅ ⟶ X₆) (e₂ : X₆ ⟶ X₇) (g : X₂ ⟶ X₅) (N'' : X₅ ⟶ X₄)
    (hn : g ≫ N'' = N ≫ M) (hc : N'' ≫ N' = 𝟙 X₅) :
    (e₁ ≫ A ≫ N) ≫ M ≫ (N' ≫ B) ≫ e₂ = (e₁ ≫ A) ≫ g ≫ B ≫ e₂ := by
  simp only [Category.assoc]
  rw [← reassoc_of% hn, reassoc_of% hc]

/-- Restriction of fibre isomorphisms commutes with applying a strong transformation. -/
theorem transpIso_vcomp_mapIso {G H : SchPseudofunctor.{u}} {T X Z : Scheme.{u}}
    {α β : (schemeStack T).toSchPseudofunctor.StrongTrans G} (F : G.StrongTrans H)
    (f : Z ⟶ X) (p : X ⟶ T)
    (i : (α.app (.mk (op X))).toFunctor.obj (mapObj p) ≅
      (β.app (.mk (op X))).toFunctor.obj (mapObj p)) :
    transpIso (α := α.vcomp F) (β := β.vcomp F) f (p := p) (q := p)
        ((F.app (.mk (op X))).toFunctor.mapIso i) =
      (F.app (.mk (op Z))).toFunctor.mapIso (transpIso f i) := by
  apply Iso.ext
  have h1 : ∀ x, ((α.vcomp F).naturality f.op.toLoc).hom.toNatTrans.app x =
      (F.app (.mk (op Z))).toFunctor.map ((α.naturality f.op.toLoc).hom.toNatTrans.app x) ≫
        (F.naturality f.op.toLoc).hom.toNatTrans.app ((α.app (.mk (op X))).toFunctor.obj x) := by
    intro x
    simp [Pseudofunctor.StrongTrans.vcomp]
    change 𝟙 _ ≫ (F.app (.mk (op Z))).toFunctor.map
        ((α.naturality f.op.toLoc).hom.toNatTrans.app x) ≫
      (F.naturality f.op.toLoc).hom.toNatTrans.app ((α.app (.mk (op X))).toFunctor.obj x) ≫ 𝟙 _ = _
    rw [Category.id_comp]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  have h2 : ∀ x, ((β.vcomp F).naturality f.op.toLoc).inv.toNatTrans.app x =
      (F.naturality f.op.toLoc).inv.toNatTrans.app ((β.app (.mk (op X))).toFunctor.obj x) ≫
        (F.app (.mk (op Z))).toFunctor.map ((β.naturality f.op.toLoc).inv.toNatTrans.app x) := by
    intro x
    simp [Pseudofunctor.StrongTrans.vcomp]
    change 𝟙 _ ≫ (F.naturality f.op.toLoc).inv.toNatTrans.app
        ((β.app (.mk (op X))).toFunctor.obj x) ≫
      (F.app (.mk (op Z))).toFunctor.map ((β.naturality f.op.toLoc).inv.toNatTrans.app x) ≫ 𝟙 _ = _
    rw [Category.id_comp]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  have hn : (F.app (.mk (op Z))).toFunctor.map ((G.map f.op.toLoc).toFunctor.map i.hom) ≫
        (F.naturality f.op.toLoc).hom.toNatTrans.app
          ((β.app (.mk (op X))).toFunctor.obj (mapObj p)) =
      (F.naturality f.op.toLoc).hom.toNatTrans.app
          ((α.app (.mk (op X))).toFunctor.obj (mapObj p)) ≫
        (H.map f.op.toLoc).toFunctor.map ((F.app (.mk (op X))).toFunctor.map i.hom) :=
    (F.naturality f.op.toLoc).hom.toNatTrans.naturality i.hom
  have hcancel : (F.naturality f.op.toLoc).hom.toNatTrans.app
          ((β.app (.mk (op X))).toFunctor.obj (mapObj p)) ≫
        (F.naturality f.op.toLoc).inv.toNatTrans.app
          ((β.app (.mk (op X))).toFunctor.obj (mapObj p)) = 𝟙 _ :=
    Cat.Hom.hom_inv_id_toNatTrans_app (F.naturality f.op.toLoc) _
  refine (transpIso_hom (α := α.vcomp F) (β := β.vcomp F) f _).trans ?_
  change _ = (F.app (.mk (op Z))).toFunctor.map (transpIso f i).hom
  rw [transpIso_hom, appCompIso_hom, appCompIso_inv, appCompIso_hom, appCompIso_inv,
    h1, h2]
  simp only [Functor.map_comp, eqToHom_map]
  exact conjugate_of_naturality _ _ _ _ _ _ _ _ _ hn hcancel

/-- The pointwise isomorphism presheaf is unchanged by a transformation bijective on the
isomorphisms between the two given objects. -/
private theorem isomPointwise_iso_of_bijective_mapIso {G H : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {α β : (schemeStack T).toSchPseudofunctor.StrongTrans G} (F : G.StrongTrans H)
    (hF : ∀ (U : Scheme.{u}) (p : U ⟶ T), Function.Bijective
      (fun i : (α.app (.mk (op U))).toFunctor.obj ⟨⟨p⟩⟩ ≅
          (β.app (.mk (op U))).toFunctor.obj ⟨⟨p⟩⟩ =>
        (F.app (.mk (op U))).toFunctor.mapIso i)) :
    ∃ m : isomPointwise α β ≅ isomPointwise (α.vcomp F) (β.vcomp F),
      m.hom ≫ isomPointwiseToBase (α.vcomp F) (β.vcomp F) = isomPointwiseToBase α β := by
  have hF' : ∀ (U : Scheme.{u}) (p : U ⟶ T), Function.Bijective
      (fun i : (α.app (.mk (op U))).toFunctor.obj (mapObj p) ≅
          (β.app (.mk (op U))).toFunctor.obj (mapObj p) =>
        (F.app (.mk (op U))).toFunctor.mapIso i) := by
    intro U p
    rw [mapObj_eq]
    exact hF U p
  let m : isomPointwise α β ≅ isomPointwise (α.vcomp F) (β.vcomp F) :=
    NatIso.ofComponents
      (fun X => (Equiv.sigmaCongrRight fun p : X.unop ⟶ T =>
        Equiv.ofBijective _ (hF' X.unop p)).toIso)
      (by
        intro X Y f
        refine ConcreteCategory.ext_apply fun ⟨p, i⟩ => ?_
        change (⟨f.unop ≫ p, (F.app (.mk Y)).toFunctor.mapIso (transpIso f.unop i)⟩ :
            isomPointwiseObj (α.vcomp F) (β.vcomp F) Y) =
          ⟨f.unop ≫ p, transpIso f.unop ((F.app (.mk X)).toFunctor.mapIso i)⟩
        exact congrArg (Sigma.mk _) (transpIso_vcomp_mapIso F f.unop p i).symm)
  have hm : m.hom ≫ isomPointwiseToBase (α.vcomp F) (β.vcomp F) = isomPointwiseToBase α β := by
    apply CategoryTheory.NatTrans.ext
    funext X
    refine ConcreteCategory.ext_apply fun s => ?_
    show (isomPointwiseToBase (α.vcomp F) (β.vcomp F)).app X (m.hom.app X s) =
      (isomPointwiseToBase α β).app X s
    rw [isomPointwiseToBase_app, isomPointwiseToBase_app]
    rfl
  exact ⟨m, hm⟩

/-- Two transformations out of a common source which are bijective on the isomorphisms between
two given objects give isomorphic isomorphism spaces over the base. -/
@[blueprint "stack_isom_space_bijective_transfer"]
theorem isomSpace_iso_of_bijective_mapIso {K G H : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {α β : (schemeStack T).toSchPseudofunctor.StrongTrans K} (F : K.StrongTrans G)
    (F' : K.StrongTrans H)
    (hF : ∀ (U : Scheme.{u}) (p : U ⟶ T), Function.Bijective
      (fun i : (α.app (.mk (op U))).toFunctor.obj ⟨⟨p⟩⟩ ≅
          (β.app (.mk (op U))).toFunctor.obj ⟨⟨p⟩⟩ =>
        (F.app (.mk (op U))).toFunctor.mapIso i))
    (hF' : ∀ (U : Scheme.{u}) (p : U ⟶ T), Function.Bijective
      (fun i : (α.app (.mk (op U))).toFunctor.obj ⟨⟨p⟩⟩ ≅
          (β.app (.mk (op U))).toFunctor.obj ⟨⟨p⟩⟩ =>
        (F'.app (.mk (op U))).toFunctor.mapIso i))
    (R : SpaceRep (α.vcomp F) (β.vcomp F)) (R' : SpaceRep (α.vcomp F') (β.vcomp F')) :
    ∃ e : R.isomSpace ≅ R'.isomSpace, e.hom ≫ R'.isomToBase = R.isomToBase := by
  have hbase : ∀ {K : SchPseudofunctor.{u}} {γ δ : (schemeStack T).toSchPseudofunctor.StrongTrans K}
      (Q : SpaceRep γ δ), ∃ e : Q.isomSpace ≅ isomPointwise γ δ,
        e.hom ≫ isomPointwiseToBase γ δ = Q.isomToBase := by
    intro K γ δ Q
    obtain ⟨e, h1, -⟩ := isomSpace_iso_isomPointwise Q
    refine ⟨e, ?_⟩
    apply CategoryTheory.NatTrans.ext
    funext X
    refine ConcreteCategory.ext_apply fun s => ?_
    obtain ⟨i, hi⟩ := h1 X s
    show (isomPointwiseToBase γ δ).app X (e.hom.app X s) = Q.isomToBase.app X s
    rw [hi, isomPointwiseToBase_app]
  obtain ⟨m, hm⟩ := isomPointwise_iso_of_bijective_mapIso F hF
  obtain ⟨m', hm'⟩ := isomPointwise_iso_of_bijective_mapIso F' hF'
  obtain ⟨e₁, h₁⟩ := hbase R
  obtain ⟨e₂, h₂⟩ := hbase R'
  refine ⟨e₁ ≪≫ m.symm ≪≫ m' ≪≫ e₂.symm, ?_⟩
  have h₃ : e₂.inv ≫ R'.isomToBase = isomPointwiseToBase (α.vcomp F') (β.vcomp F') := by
    rw [← h₂, Iso.inv_hom_id_assoc]
  have h₄ : m.inv ≫ isomPointwiseToBase α β = isomPointwiseToBase (α.vcomp F) (β.vcomp F) := by
    rw [← hm, Iso.inv_hom_id_assoc]
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
    Category.assoc, Category.assoc, h₃, hm', h₄, h₁]

end HodgeAtoms.Stack
