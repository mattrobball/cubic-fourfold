module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.def.stack_layer.space_representation_lift
import HodgeAtoms.Nodes.def.stack_layer.of_alg_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep.space_rep_desc_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep.space_rep_desc_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep.coproduct_theta_naturality

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The algebraic space representing the fibre of the glued transformation over `t` is the
coproduct, in algebraic spaces, of the algebraic spaces representing the fibres of the summands,
by legs compatible with the projections to `h_T`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep_space_rep_coproduct"]
theorem coproduct_spaceRep_isCoproduct (X : SchPseudofunctor.{u}) {I : Type} [Small.{u} I]
    (A : I → Scheme.{u})
    (q : ∀ i, (schemeStack (A i)).toSchPseudofunctor.StrongTrans X)
    (qσ : (schemeStack (∐ A)).toSchPseudofunctor.StrongTrans X)
    (hcompat : ∀ i, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (A i)).toSchPseudofunctor) (G := X))
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι A i)) qσ) (q i)))
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans X)
    (R : SpaceRep qσ t) (Ri : ∀ i, SpaceRep (q i) t) :
    ∃ ι : ∀ i, (⟨(Ri i).space, (Ri i).isAlgebraicSpace⟩ : AlgSpace.{u}) ⟶
        (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}),
      Nonempty (IsColimit (Cofan.mk (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}) ι)) ∧
        ∀ i, (ι i).hom ≫ R.toBase = (Ri i).toBase := by
  classical
  -- The first projection of each summand representation, to `h_{A i}`.
  let src : ∀ i, (Ri i).space ⟶ yoneda.obj (A i) := fun i =>
    { app := fun b => TypeCat.ofHom fun z =>
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (A i)) b
          (((Ri i).equiv b).obj (show ULift.{u + 1} (Discrete ((Ri i).space.obj b)) from ⟨⟨z⟩⟩)).fst
      naturality := fun {b b'} u => by
        ext z
        exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj (A i))
          (((Ri i).naturality u).hom.app
            (show ULift.{u + 1} (Discrete ((Ri i).space.obj b)) from ⟨⟨z⟩⟩)).fst).trans
          (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj (A i)) u.toLoc _) }
  -- The compatibility isomorphisms at points, from `hcompat`.
  let e : ∀ i, @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack (A i)).toSchPseudofunctor) (G := X))
      (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι A i)) qσ) (q i) :=
    fun i => Classical.choice (hcompat i)
  let α : ∀ (i : I) (b : Scheme.{u}ᵒᵖ) (x : (yoneda.obj (A i)).obj b),
      ((q i).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (qσ.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (x ≫ Limits.Sigma.ι A i))) := by
    intro i b x
    exact ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (e i) ⟨b⟩)).app
      (ULift.up (Discrete.mk x))).symm
  -- Naturality of `α`.
  have hα : ∀ (i : I) {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b') (x : (yoneda.obj (A i)).obj b),
      ((q i).naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (X.map w.toLoc).toFunctor.map (α i b x).hom =
        (α i b' ((yoneda.obj (A i)).map w x)).hom ≫
          (qσ.app ⟨b'⟩).toFunctor.map
            (⟨by exact NatTrans.naturality_apply (yoneda.map (Limits.Sigma.ι A i)) w x⟩ :
              (ULift.up (Discrete.mk ((yoneda.map (Limits.Sigma.ι A i)).app b'
                ((yoneda.obj (A i)).map w x)))) ⟶
                (ULift.up (Discrete.mk ((yoneda.obj (∐ A)).map w
                  ((yoneda.map (Limits.Sigma.ι A i)).app b x))))) ≫
          (qσ.naturality w.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((yoneda.map (Limits.Sigma.ι A i)).app b x))) := by
    intro i b b' w x
    have hmod : ((e i).inv.as.app ⟨b'⟩).toNatTrans.app
          (((schemeStack (A i)).toSchPseudofunctor.map w.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk x))) ≫
        (((Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι A i)) qσ).naturality
            w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x))) =
      ((q i).naturality w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
        (X.map w.toLoc).toFunctor.map
          (((e i).inv.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x))) := by
      have h := congrArg (fun τ => τ.toNatTrans.app (ULift.up (Discrete.mk x)))
        ((e i).inv.as.naturality w.toLoc)
      exact h
    have hcomp : ((Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι A i)) qσ).naturality
          w.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
        (qσ.app ⟨b'⟩).toFunctor.map
            (((schemeStackMap (Limits.Sigma.ι A i)).naturality w.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk x))) ≫
          (qσ.naturality w.toLoc).hom.toNatTrans.app
            (((schemeStackMap (Limits.Sigma.ι A i)).app ⟨b⟩).toFunctor.obj
              (ULift.up (Discrete.mk x))) :=
      Pseudofunctor.StrongTrans.comp_naturality_hom_app _ _ _ _
    have hdisc : ((schemeStackMap (Limits.Sigma.ι A i)).naturality w.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk x)) =
        (⟨by exact NatTrans.naturality_apply (yoneda.map (Limits.Sigma.ι A i)) w x⟩ :
          (ULift.up (Discrete.mk ((yoneda.map (Limits.Sigma.ι A i)).app b'
              ((yoneda.obj (A i)).map w x))) :
            (schemeStack (∐ A)).toSchPseudofunctor.obj ⟨b'⟩) ⟶
            (ULift.up (Discrete.mk ((yoneda.obj (∐ A)).map w
              ((yoneda.map (Limits.Sigma.ι A i)).app b x))) :
            (schemeStack (∐ A)).toSchPseudofunctor.obj ⟨b'⟩)) :=
      (@IsDiscrete.subsingleton _ _
        (TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ ⟨b'⟩) _ _).elim _ _
    have hαb : (α i b x).hom =
        ((e i).inv.as.app ⟨b⟩).toNatTrans.app (ULift.up (Discrete.mk x)) := by
      show (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (e i) ⟨b⟩)).inv.app
          (ULift.up (Discrete.mk x)) = _
      rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
    have hαb' : (α i b' ((yoneda.obj (A i)).map w x)).hom =
        ((e i).inv.as.app ⟨b'⟩).toNatTrans.app
          (((schemeStack (A i)).toSchPseudofunctor.map w.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk x))) := by
      show (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (e i) ⟨b'⟩)).inv.app
          (ULift.up (Discrete.mk ((yoneda.obj (A i)).map w x))) = _
      rw [Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_inv]
      rfl
    rw [hαb, hαb']
    refine hmod.symm.trans ?_
    rw [hcomp, hdisc]
    rfl
  -- The composite of the first projection with the coproduct inclusion, and `θ`.
  let k : ∀ i, (Ri i).space ⟶ yoneda.obj (∐ A) :=
    fun i => src i ≫ yoneda.map (Limits.Sigma.ι A i)
  have hk : ∀ (i : I) (b : Scheme.{u}ᵒᵖ) (z : (Ri i).space.obj b),
      (k i).app b z =
        (yoneda.map (Limits.Sigma.ι A i)).app b
          (pt (yoneda.obj (A i)) (T := b.unop)
            (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).fst) :=
    fun i b z => rfl
  let θ : ∀ (i : I) (b : Scheme.{u}ᵒᵖ) (z : (Ri i).space.obj b),
      (qσ.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk ((k i).app b z))) ≅
        (t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (((Ri i).toBase).app b z))) :=
    fun i b z =>
      cast (congrArg (fun p =>
          (qσ.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk p)) ≅
            (t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (((Ri i).toBase).app b z))))
          ((hk i b z).symm))
        ((α i b (pt (yoneda.obj (A i)) (T := b.unop)
            (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).fst)).symm ≪≫
          (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).iso)
  -- The legs `l i : (Ri i).space ⟶ R.space`, from the universal property of `R`.
  have hex : ∀ i, ∃ l : (Ri i).space ⟶ R.space, ∀ (b : Scheme.{u}ᵒᵖ) (z : (Ri i).space.obj b),
      Nonempty ((R.equiv b).obj (ULift.up (Discrete.mk (l.app b z))) ≅
        (⟨ULift.up (Discrete.mk ((k i).app b z)), ULift.up (Discrete.mk (((Ri i).toBase).app b z)),
          θ i b z⟩ :
          CategoricalPullback (qσ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)) :=
    fun i => SpaceRep.exists_lift (A := AlgSpace.ofScheme.obj (∐ A)) (v := qσ) R (k i)
      ((Ri i).toBase) (θ i)
      (coproduct_theta_naturality (q i) qσ (Limits.Sigma.ι A i) (α i) (hα i) t (Ri i) (k i)
        (hk i) (θ i) (fun b z => rfl))
  choose l hl using hex
  have htoBase : ∀ i, l i ≫ R.toBase = (Ri i).toBase := by
    intro i
    ext b z
    obtain ⟨eiso⟩ := hl i b z
    exact hom_eq (yoneda.obj T) eiso.hom.snd
  -- The legs condition in the form used by the descent lemmas.
  have hl' : ∀ (i : I) (b : Scheme.{u}ᵒᵖ) (z : (Ri i).space.obj b),
      Nonempty ((R.equiv b).obj (ULift.up (Discrete.mk ((l i).app b z))) ≅
        (⟨ULift.up (Discrete.mk
            ((pt (yoneda.obj (A i)) (T := b.unop)
              (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).fst) ≫ Limits.Sigma.ι A i)),
          ULift.up (Discrete.mk
            (pt (yoneda.obj T) (T := b.unop)
              (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).snd)),
          (α i b (pt (yoneda.obj (A i)) (T := b.unop)
            (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).fst)).symm ≪≫
            (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).iso⟩ :
          CategoricalPullback (qσ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)) :=
    fun i b z => hl i b z
  refine ⟨fun i => ObjectProperty.homMk (l i), ⟨?_⟩, fun i => htoBase i⟩
  refine Cofan.IsColimit.mk (Cofan.mk _ (fun i => ObjectProperty.homMk (l i)))
    (fun s => Classical.choose (coproduct_spaceRep_desc_exists α l hl' s.inj)) ?_ ?_
  · intro s j
    exact Classical.choose_spec (coproduct_spaceRep_desc_exists α l hl' s.inj) j
  · intro s m hm
    exact coproduct_spaceRep_desc_unique α l hl' s.inj m _
      hm (Classical.choose_spec (coproduct_spaceRep_desc_exists α l hl' s.inj))

end HodgeAtoms.Stack
