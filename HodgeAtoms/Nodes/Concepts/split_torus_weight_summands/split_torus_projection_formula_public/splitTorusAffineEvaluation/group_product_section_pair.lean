module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProjectionPseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_of_pointwise

/-!
# Cartesian section pairs for the projection `G ×_S Y ⟶ Y`

An étale chart of `G ×_S Y` whose points are the pairs of a point of `G` and a point of an étale
chart `V` of `Y` with the same image in `S` carries a cartesian section pair over `V`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- An étale chart `w : Z ⟶ G ×_S Y` with a section pair `s` over an étale chart `V` of `Y` is
cartesian when points of `Z` are the pairs of a point of `G` and a point of `V` with the same
image in `S`. -/
theorem groupProduct_sectionPair_cartesian {S : Scheme.{u}} (G : Over S) (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (hP : IsDeligneMumford (groupSchemeActionProduct G Y).X)
    (V : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor)
    (Z : AlgebraicSpaceEtaleObject (groupSchemeActionProduct G Y).X.toSchPseudofunctor)
    (s : (sectionPairPresheaf (groupSchemeActionProjectionPseudofunctor G Y) V hY hP).obj (op Z))
    (hinj : ∀ (B : Scheme.{u}ᵒᵖ) (q q' : Z.V.obj.obj B),
      ((Z.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q))).fst.down.as =
        ((Z.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q'))).fst.down.as →
      s.1.hom.app B q = s.1.hom.app B q' → q = q')
    (hex : ∀ (B : Scheme.{u}ᵒᵖ) (t : B.unop ⟶ G.left) (y : V.V.obj.obj B),
      t ≫ G.hom = ((Y.toBase.app ⟨B⟩).toFunctor.obj
        ((V.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk y)))).down.as →
      ∃ q : Z.V.obj.obj B,
        ((Z.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q))).fst.down.as = t ∧
          s.1.hom.app B q = y) :
    ∀ W : AlgebraicSpaceEtaleObject (groupSchemeActionProduct G Y).X.toSchPseudofunctor,
      Function.Bijective (fun a : W ⟶ Z =>
        (sectionPairPresheaf (groupSchemeActionProjectionPseudofunctor G Y) V hY hP).map a.op
          s) := by
  refine sectionPair_cartesian_of_pointwise _ hY hP V Z s fun W τ B x => ?_
  -- the two comparison isomorphisms in the fibre of `Y`
  let τx : (V.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk (τ.1.hom.app B x))) ≅
      ((W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x))).snd :=
    { hom := (τ.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x))
      inv := (τ.2.inv.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x))
      hom_inv_id := congrArg
        (fun m => (m.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x))) τ.2.hom_inv_id
      inv_hom_id := congrArg
        (fun m => (m.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x))) τ.2.inv_hom_id }
  let σ : ∀ q : Z.V.obj.obj B,
      (V.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk (s.1.hom.app B q))) ≅
      ((Z.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q))).snd := fun q =>
    { hom := (s.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk q))
      inv := (s.2.inv.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk q))
      hom_inv_id := congrArg
        (fun m => (m.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk q))) s.2.hom_inv_id
      inv_hom_id := congrArg
        (fun m => (m.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk q))) s.2.inv_hom_id }
  obtain ⟨q, hq1, hq2⟩ := hex B
    ((W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x))).fst.down.as (τ.1.hom.app B x)
    ((Discrete.eq_of_hom
      ((W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x))).iso.hom).trans
      (Discrete.eq_of_hom ((Y.toBase.app ⟨B⟩).toFunctor.map τx.hom)).symm)
  let g : (V.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk (s.1.hom.app B q))) ≅
      (V.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk (τ.1.hom.app B x))) :=
    (V.v.app ⟨B⟩).toFunctor.mapIso (eqToIso (congrArg
      (fun t : V.V.obj.obj B => (ULift.up (Discrete.mk t) :
        (ofAlgSpace V.V).toSchPseudofunctor.obj ⟨B⟩)) hq2))
  obtain ⟨e, -, he⟩ : ∃ e : (W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
      (Z.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q)),
      e.hom.snd = ((g ≪≫ τx).symm ≪≫ σ q).hom ∧ e.inv.snd = ((g ≪≫ τx).symm ≪≫ σ q).inv :=
    ⟨CategoricalPullback.mkIso (eqToIso (ULift.ext (Discrete.ext hq1.symm)))
      ((g ≪≫ τx).symm ≪≫ σ q) Discrete.hom_eq, rfl, rfl⟩
  have hcomp : g.hom ≫ τx.hom = (σ q).hom ≫ e.inv.snd := by
    rw [he]
    exact ((σ q).hom_inv_id_assoc (g.hom ≫ τx.hom)).symm
  refine ⟨⟨q, e⟩, ⟨hq2, hcomp⟩, ?_⟩
  rintro ⟨q', e'⟩ ⟨h1', h2'⟩
  have hqq : q' = q := hinj B q' q
    ((Discrete.eq_of_hom e'.hom.fst).symm.trans hq1.symm) (h1'.trans hq2.symm)
  subst hqq
  have h3 : (σ q').hom ≫ e'.inv.snd = (σ q').hom ≫ e.inv.snd := h2'.symm.trans hcomp
  have h4 : e'.inv.snd = e.inv.snd := (cancel_epi (σ q').hom).mp h3
  have h5 : e'.inv = e.inv := CategoricalPullback.hom_ext Discrete.hom_eq h4
  have h6 : e' = e := Iso.symm_eq_iff.mp (Iso.ext h5)
  rw [h6]

end HodgeAtoms.Stack
