module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep.coproduct_incl_presheaf_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep.coproduct_atlas_jointly_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono.algspace_coproduct_mono
import StacksFrontier.CategoryTheory.Sites.Descent.StrongTransDescentData
import Mathlib.AlgebraicGeometry.Sites.Fpqc

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private theorem chartCharPull {X : StackInGroupoids.{u}}
    {U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} {n : ℕ} {W' : Fin n → Over U}
    {S : AlgSpace.{u}} {inj : ∀ k, (W' k).left.V ⟶ S}
    {Vchart : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} {leg : ∀ k, (W' k).left ⟶ Vchart}
    {ψ : Vchart.V ≅ S} {Z' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {g : ∀ k, (W' k).left ⟶ Z'} {θ : S ⟶ Z'.V}
    (hj : ∀ k, MorphismProperty.presheaf @Etale (inj k).hom)
    (hinjwk : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n)
      {Y : Scheme.{u}} (f : Y ⟶ (hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))),
      (inj k).hom.app _ ((W' k).left.V.obj.map f.op (((hj k).rep.fst _).app _ (𝟙 _))) =
        S.obj.map (f ≫ (hj k).rep.snd _).op (ψ.hom.hom.app T x))
    (hgood : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n),
      Vchart.V.obj.map ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))).op x =
        (leg k).φ.hom.app _ (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))
    (hgpoint : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n),
      Z'.V.obj.map ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))).op
          ((ψ.hom ≫ θ).hom.app T x) =
        (g k).φ.hom.app _ (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))
    (hsecEq : ∀ (k : Fin n) {Y : Scheme.{u}} {s1 s2 : (W' k).left.V.obj.obj (op Y)},
      (inj k).hom.app _ s1 = (inj k).hom.app _ s2 → s1 = s2)
    (hxYfun : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n)
      {Y : Scheme.{u}} (f : Y ⟶ (hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))
      (wY : (W' k).left.V.obj.obj (op Y)),
      (inj k).hom.app _ wY =
        S.obj.map (f ≫ (hj k).rep.snd _).op (ψ.hom.hom.app T x) →
      Vchart.V.obj.map (f ≫ (hj k).rep.snd _).op x = (leg k).φ.hom.app _ wY)
    (hzYfun : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n)
      {Y : Scheme.{u}} (f : Y ⟶ (hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))
      (wY : (W' k).left.V.obj.obj (op Y)),
      (inj k).hom.app _ wY =
        S.obj.map (f ≫ (hj k).rep.snd _).op (ψ.hom.hom.app T x) →
      Z'.V.obj.map (f ≫ (hj k).rep.snd _).op ((ψ.hom ≫ θ).hom.app T x) =
        (g k).φ.hom.app _ wY)
    (dIso : ∀ {A : AlgSpace.{u}} {S' : Scheme.{u}ᵒᵖ} {a b : A.obj.obj S'} (h : a = b),
      (ULift.up (Discrete.mk a) : ULift.{u+1} (Discrete (A.obj.obj S'))) ≅
        (ULift.up (Discrete.mk b) : ULift.{u+1} (Discrete (A.obj.obj S'))))
    (α : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T),
      (Vchart.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))
    (hchar : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n),
      (X.toSchPseudofunctor.map
        ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))).op.toLoc).toFunctor.map (α T x).hom =
        (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
            (ULift.up (Discrete.mk x))).symm ≪≫
          (Vchart.v.app _).toFunctor.mapIso (dIso (hgood T x k)) ≪≫
          (EtaleSiteHom.α (leg k)
            (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app
              (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 _))).symm ≪≫
          (EtaleSiteHom.α (g k)
            (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app
              (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 _))) ≪≫
          (Z'.v.app _).toFunctor.mapIso (dIso (hgpoint T x k).symm) ≪≫
          ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom) :
    ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n)
        {Y : Scheme.{u}}
        (f : Y ⟶ (hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))
        (wY : (W' k).left.V.obj.obj (op Y)),
        (hw : (inj k).hom.app _ wY =
          S.obj.map (f ≫ (hj k).rep.snd _).op (ψ.hom.hom.app T x)) →
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom
            ((X.toSchPseudofunctor.map ((hj k).rep.snd _).op.toLoc).toFunctor.map
              (α T x).hom) f (f ≫ (hj k).rep.snd _) (f ≫ (hj k).rep.snd _) rfl rfl =
          ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ (hj k).rep.snd _)
              (ULift.up (Discrete.mk x))).inv ≫
            (Vchart.v.app _).toFunctor.map (dIso (hxYfun T x k f wY hw)).hom ≫
            (EtaleSiteHom.α (leg k) _ wY).inv ≫
            (EtaleSiteHom.α (g k) _ wY).hom ≫
            (Z'.v.app _).toFunctor.map (dIso (hzYfun T x k f wY hw).symm).hom ≫
            ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd _)
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom := by

  intro T x k Y f wY hw
  have hwk : wY = (W' k).left.V.obj.map f.op
      (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)) :=
    hsecEq k (hw.trans (hinjwk T x k f).symm)
  subst hwk
  have hlegnat' : ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso (W' k).left.v) f
        (ULift.up (Discrete.mk
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))).hom ≫
      (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        (EtaleSiteHom.α (leg k)
          (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))).hom =
    (EtaleSiteHom.α (leg k) _ ((W' k).left.V.obj.map f.op
        (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫
      (Vchart.v.app _).toFunctor.map
        (⟨NatTrans.naturality_apply (leg k).φ.hom f.op
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))⟩ :
          (ULift.up (Discrete.mk ((leg k).φ.hom.app _
            ((W' k).left.V.obj.map f.op
              (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ⟶
            ULift.up (Discrete.mk (Vchart.V.obj.map f.op
              ((leg k).φ.hom.app _
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ≫
      ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) f (ULift.up (Discrete.mk ((leg k).φ.hom.app _
        (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))).hom :=
    EtaleSiteHom.α_naturality (leg k) f.op
      (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app
        (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
        (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))))
  have hgnat' : ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso (W' k).left.v) f
        (ULift.up (Discrete.mk
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))).hom ≫
      (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        (EtaleSiteHom.α (g k)
          (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))).hom =
    (EtaleSiteHom.α (g k) _ ((W' k).left.V.obj.map f.op
        (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫
      (Z'.v.app _).toFunctor.map
        (⟨NatTrans.naturality_apply (g k).φ.hom f.op
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))⟩ :
          (ULift.up (Discrete.mk ((g k).φ.hom.app _
            ((W' k).left.V.obj.map f.op
              (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ⟶
            ULift.up (Discrete.mk (Z'.V.obj.map f.op
              ((g k).φ.hom.app _
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ≫
      ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) f (ULift.up (Discrete.mk ((g k).φ.hom.app _
        (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))).hom :=
    EtaleSiteHom.α_naturality (g k) f.op
      (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app
        (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
        (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))))
  have hleghom : (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        (EtaleSiteHom.α (leg k)
          (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))).hom =
      ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso (W' k).left.v) f (ULift.up (Discrete.mk
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))).inv ≫
        (EtaleSiteHom.α (leg k) _ ((W' k).left.V.obj.map f.op
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫
        (Vchart.v.app _).toFunctor.map
          (⟨NatTrans.naturality_apply (leg k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))⟩ :
            (ULift.up (Discrete.mk ((leg k).φ.hom.app _
              ((W' k).left.V.obj.map f.op
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ⟶
              ULift.up (Discrete.mk (Vchart.V.obj.map f.op
                ((leg k).φ.hom.app _
                  (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) f (ULift.up (Discrete.mk ((leg k).φ.hom.app _
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))).hom := by
    apply (cancel_epi ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso (W' k).left.v) f (ULift.up (Discrete.mk
        (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))).hom).mp
    rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact hlegnat'
  have hiso : (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso
        (EtaleSiteHom.α (leg k)
          (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))) =
      ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso (W' k).left.v) f (ULift.up (Discrete.mk
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))).symm ≪≫
        EtaleSiteHom.α (leg k) _ ((W' k).left.V.obj.map f.op
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))) ≪≫
        (Vchart.v.app _).toFunctor.mapIso
          (dIso (NatTrans.naturality_apply (leg k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))) ≪≫
        (Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) f _ :=
    Iso.ext hleghom
  have hleginv : (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        (EtaleSiteHom.α (leg k)
          (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))).inv =
      ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) f _).inv ≫
        (Vchart.v.app _).toFunctor.map
          (dIso (NatTrans.naturality_apply (leg k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (leg k) _ ((W' k).left.V.obj.map f.op
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso (W' k).left.v) f (ULift.up (Discrete.mk
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))).hom := by
    calc (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          (EtaleSiteHom.α (leg k)
            (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))).inv
        = ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso
            (EtaleSiteHom.α (leg k)
              (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
              (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv :=
          rfl
      _ = (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso (W' k).left.v) f (ULift.up (Discrete.mk
              (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))).symm ≪≫
            EtaleSiteHom.α (leg k) _ ((W' k).left.V.obj.map f.op
              (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))) ≪≫
            (Vchart.v.app _).toFunctor.mapIso
              (dIso (NatTrans.naturality_apply (leg k).φ.hom f.op
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))) ≪≫
            (Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) f _).inv := congrArg Iso.inv hiso
      _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) f _).inv ≫
          (Vchart.v.app _).toFunctor.map
            (dIso (NatTrans.naturality_apply (leg k).φ.hom f.op
              (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
          (EtaleSiteHom.α (leg k) _ ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
          ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso (W' k).left.v) f (ULift.up (Discrete.mk
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))).hom := by
          dsimp only [Iso.trans]
          simp [Functor.mapIso_inv, Category.assoc]
          rfl
  have hgnat'' : ∀ {B : X.toSchPseudofunctor.obj ⟨op Y⟩} (w : (X.toSchPseudofunctor.map
        f.op.toLoc).toFunctor.obj ((Z'.v.app ⟨op ((hj k).rep.pullback
          (yonedaEquiv.symm (ψ.hom.hom.app T x)))⟩).toFunctor.obj
      (ULift.up (Discrete.mk ((g k).φ.hom.app _
        (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))))))) ⟶ B),
      (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso (W' k).left.v) f (ULift.up (Discrete.mk
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))))))).hom ≫
        (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          (EtaleSiteHom.α (g k)
            (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))))).hom) ≫
        w =
      ((EtaleSiteHom.α (g k) _ ((W' k).left.V.obj.map f.op
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))))).hom ≫
        (Z'.v.app _).toFunctor.map
          (⟨NatTrans.naturality_apply (g k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))))⟩ :
            (ULift.up (Discrete.mk ((g k).φ.hom.app _
              ((W' k).left.V.obj.map f.op
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))))))) ⟶
              ULift.up (Discrete.mk (Z'.V.obj.map f.op
                ((g k).φ.hom.app _
                  (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))))))) ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) f (ULift.up (Discrete.mk ((g k).φ.hom.app _
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))))))).hom) ≫
        w := by
    intro B w
    rw [hgnat']
    rfl
  have hgnat''' : ∀ {B : X.toSchPseudofunctor.obj ⟨op Y⟩} (w : (X.toSchPseudofunctor.map
        f.op.toLoc).toFunctor.obj ((Z'.v.app ⟨op ((hj k).rep.pullback
          (yonedaEquiv.symm (ψ.hom.hom.app T x)))⟩).toFunctor.obj
      (ULift.up (Discrete.mk ((g k).φ.hom.app _
        (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))))))) ⟶ B),
      ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso (W' k).left.v) f (ULift.up (Discrete.mk
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))))))).hom ≫
        ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          (EtaleSiteHom.α (g k)
            (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))))).hom ≫
          w) =
      (EtaleSiteHom.α (g k) _ ((W' k).left.V.obj.map f.op
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))))).hom ≫
        ((Z'.v.app _).toFunctor.map
          (⟨NatTrans.naturality_apply (g k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))))⟩ :
            (ULift.up (Discrete.mk ((g k).φ.hom.app _
              ((W' k).left.V.obj.map f.op
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))))))) ⟶
              ULift.up (Discrete.mk (Z'.V.obj.map f.op
                ((g k).φ.hom.app _
                  (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))))))) ≫
          (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) f (ULift.up (Discrete.mk ((g k).φ.hom.app _
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))))))).hom ≫
            w)) := by
    intro B w
    refine Eq.trans (Category.assoc _ _ _).symm (Eq.trans (hgnat'' w) ?_)
    exact Eq.trans (Category.assoc _ _ _) (congrArg (fun m => (EtaleSiteHom.α (g k) (op Y) ((W' k).left.V.obj.map f.op (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))))).hom ≫ m) (Category.assoc ((Z'.v.app ⟨op Y⟩).toFunctor.map (⟨NatTrans.naturality_apply (g k).φ.hom f.op (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))))⟩ : (ULift.up (Discrete.mk ((g k).φ.hom.app (op Y) ((W' k).left.V.obj.map f.op (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))))))) ⟶ ULift.up (Discrete.mk (Z'.V.obj.map f.op ((g k).φ.hom.app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))))))))) (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) f (ULift.up (Discrete.mk ((g k).φ.hom.app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))))))).hom) w))
  rw [Stacks.CategoryTheory.Pseudofunctor.pullHom_eq_mapCompIsoApp, hchar T x k]
  simp only [Functor.map_comp, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [show (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))) rfl (((Vchart.v).app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))).hom ≫ ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) (ULift.up (Discrete.mk x))).inv ≫ _) = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (ULift.up (Discrete.mk x))).inv ≫ ((Vchart.v.app ⟨op Y⟩).toFunctor.map (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))) rfl (ULift.up (Discrete.mk x))).hom ≫ (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) f (((ofAlgSpace Vchart.V).toSchPseudofunctor.map ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))).op.toLoc).toFunctor.obj (ULift.up (Discrete.mk x)))).hom ≫ _)) from Stacks.CategoryTheory.Pseudofunctor.StrongTrans.mapCompIsoApp_hom_comp_map_pullIso_inv_assoc _ _ _ _ _ _ _]
  erw [← Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso_naturality_assoc, hleginv]
  simp only [Iso.hom_inv_id_assoc, Category.comp_id, Category.assoc]
  erw [Category.assoc, hgnat''']
  simp only [Iso.trans_hom, Functor.map_comp, Category.assoc]
  have htail : ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) f (ULift.up (Discrete.mk ((g k).φ.hom.app _
        (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))).hom ≫
      (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        (((Z'.v.app ⟨op ((hj k).rep.pullback
            (yonedaEquiv.symm (ψ.hom.hom.app T x)))⟩).toFunctor.mapIso
          (dIso (hgpoint T x k).symm) ≪≫
          (Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom) ≫
      (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor
        ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
        (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
        (((Z'.v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))))).inv =
    (Z'.v.app ⟨op Y⟩).toFunctor.map
        (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          (dIso (hgpoint T x k).symm).hom) ≫
      (Z'.v.app ⟨op Y⟩).toFunctor.map
        (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor
          ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
          (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv ≫
      ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
        (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom := by
    rw [show (((Z'.v.app ⟨op ((hj k).rep.pullback
            (yonedaEquiv.symm (ψ.hom.hom.app T x)))⟩).toFunctor.mapIso
          (dIso (hgpoint T x k).symm) ≪≫
          (Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom =
        ((Z'.v.app ⟨op ((hj k).rep.pullback
            (yonedaEquiv.symm (ψ.hom.hom.app T x)))⟩).toFunctor.mapIso
          (dIso (hgpoint T x k).symm)).hom ≫
          ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom) from
      Iso.trans_hom _ _]
    calc ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) f (ULift.up (Discrete.mk ((g k).φ.hom.app _
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))).hom ≫
          (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (((Z'.v.app ⟨op ((hj k).rep.pullback
                (yonedaEquiv.symm (ψ.hom.hom.app T x)))⟩).toFunctor.mapIso
              (dIso (hgpoint T x k).symm)).hom ≫
              ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
                (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom) ≫
          (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (((Z'.v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))))).inv
        = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) f (ULift.up (Discrete.mk ((g k).φ.hom.app _
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))).hom ≫
            (((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              (((Z'.v.app ⟨op ((hj k).rep.pullback
                  (yonedaEquiv.symm (ψ.hom.hom.app T x)))⟩).toFunctor.mapIso
                (dIso (hgpoint T x k).symm)).hom) ≫
            (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
                (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom) ≫
            (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (((Z'.v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))))).inv) :=
          congrArg (fun t => ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) f (ULift.up (Discrete.mk ((g k).φ.hom.app _
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))).hom ≫ t ≫
            (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (((Z'.v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))))).inv)
            (Functor.map_comp _ _ _)
      _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) f (ULift.up (Discrete.mk ((g k).φ.hom.app _
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))).hom ≫
            (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              (((Z'.v.app ⟨op ((hj k).rep.pullback
                  (yonedaEquiv.symm (ψ.hom.hom.app T x)))⟩).toFunctor.mapIso
                (dIso (hgpoint T x k).symm)).hom) ≫
            (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
                (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫
            (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (((Z'.v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))))).inv := by
          simp only [Category.assoc]
      _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) f (ULift.up (Discrete.mk ((g k).φ.hom.app _
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))).hom ≫
            (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((Z'.v.app ⟨op ((hj k).rep.pullback
                  (yonedaEquiv.symm (ψ.hom.hom.app T x)))⟩).toFunctor.map
                (dIso (hgpoint T x k).symm).hom) ≫
            (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
                (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫
            (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (((Z'.v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))))).inv :=
          congrArg (fun t => ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) f (ULift.up (Discrete.mk ((g k).φ.hom.app _
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))).hom ≫ t ≫
            (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
                (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫
            (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (((Z'.v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))))).inv)
            (congrArg ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map)
              (Functor.mapIso_hom _ _))
      _ = (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) f (ULift.up (Discrete.mk ((g k).φ.hom.app _
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))).hom ≫
            (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((Z'.v.app ⟨op ((hj k).rep.pullback
                  (yonedaEquiv.symm (ψ.hom.hom.app T x)))⟩).toFunctor.map
                (dIso (hgpoint T x k).symm).hom)) ≫
            ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
                (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫
            (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (((Z'.v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))))).inv) := by
          simp only [Category.assoc]
      _ = ((Z'.v.app ⟨op Y⟩).toFunctor.map
            (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              (dIso (hgpoint T x k).symm).hom) ≫
            ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) f (ULift.up (Discrete.mk
              (Z'.V.obj.map ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))).op
                ((ψ.hom ≫ θ).hom.app T x))))).hom) ≫
            ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
                (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫
            (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (((Z'.v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))))).inv) :=
          congrArg (fun t => t ≫
            (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
                (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫
            (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (((Z'.v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))))).inv)
            (Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso_naturality Z'.v f
              (dIso (hgpoint T x k).symm).hom).symm
      _ = (Z'.v.app ⟨op Y⟩).toFunctor.map
            (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              (dIso (hgpoint T x k).symm).hom) ≫
            ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) f (ULift.up (Discrete.mk
              (Z'.V.obj.map ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))).op
                ((ψ.hom ≫ θ).hom.app T x))))).hom ≫
            (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
                (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫
            (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (((Z'.v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))))).inv := by
          simp only [Category.assoc]
      _ = (Z'.v.app ⟨op Y⟩).toFunctor.map
            (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              (dIso (hgpoint T x k).symm).hom) ≫
            (Z'.v.app ⟨op Y⟩).toFunctor.map
              (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor
                ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
                (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
                (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv ≫
            ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom :=
          congrArg (fun t => (Z'.v.app ⟨op Y⟩).toFunctor.map
            (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
              (dIso (hgpoint T x k).symm).hom) ≫ t)
            (Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso_hom_comp_map_pullIso_hom_comp_mapCompIsoApp_inv
              Z'.v ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
              (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))
  erw [htail]
  calc ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (ULift.up (Discrete.mk x))).inv ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map
          (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk x))).hom ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map
          (((ofAlgSpace Vchart.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgood T x k)).hom) ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map
          (dIso (NatTrans.naturality_apply (leg k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (leg k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (g k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (⟨NatTrans.naturality_apply (g k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))⟩ :
            (ULift.up (Discrete.mk ((g k).φ.hom.app (op Y)
              ((W' k).left.V.obj.map f.op
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ⟶
              (ULift.up (Discrete.mk (Z'.V.obj.map f.op ((g k).φ.hom.app _
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))))) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgpoint T x k).symm).hom) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom
      = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (ULift.up (Discrete.mk x))).inv ≫
        (((Vchart.v.app ⟨op Y⟩).toFunctor.map
          (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk x))).hom ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map
          (((ofAlgSpace Vchart.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgood T x k)).hom)) ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map
          (dIso (NatTrans.naturality_apply (leg k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (leg k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (g k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (⟨NatTrans.naturality_apply (g k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))⟩ :
            (ULift.up (Discrete.mk ((g k).φ.hom.app (op Y)
              ((W' k).left.V.obj.map f.op
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ⟶
              (ULift.up (Discrete.mk (Z'.V.obj.map f.op ((g k).φ.hom.app _
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))))) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgpoint T x k).symm).hom) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom) := by
        simp only [Category.assoc]
    _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (ULift.up (Discrete.mk x))).inv ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map
          ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk x))).hom ≫
          (((ofAlgSpace Vchart.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgood T x k)).hom)) ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map
          (dIso (NatTrans.naturality_apply (leg k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (leg k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (g k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (⟨NatTrans.naturality_apply (g k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))⟩ :
            (ULift.up (Discrete.mk ((g k).φ.hom.app (op Y)
              ((W' k).left.V.obj.map f.op
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ⟶
              (ULift.up (Discrete.mk (Z'.V.obj.map f.op ((g k).φ.hom.app _
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))))) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgpoint T x k).symm).hom) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom :=
        congrArg (fun t => ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (ULift.up (Discrete.mk x))).inv ≫ t ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map
          (dIso (NatTrans.naturality_apply (leg k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (leg k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (g k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (⟨NatTrans.naturality_apply (g k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))⟩ :
            (ULift.up (Discrete.mk ((g k).φ.hom.app (op Y)
              ((W' k).left.V.obj.map f.op
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ⟶
              (ULift.up (Discrete.mk (Z'.V.obj.map f.op ((g k).φ.hom.app _
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))))) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgpoint T x k).symm).hom) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom)
          (Functor.map_comp _ _ _).symm
    _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (ULift.up (Discrete.mk x))).inv ≫
        ((Vchart.v.app ⟨op Y⟩).toFunctor.map
          ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk x))).hom ≫
          (((ofAlgSpace Vchart.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgood T x k)).hom)) ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map
          (dIso (NatTrans.naturality_apply (leg k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv) ≫
        (EtaleSiteHom.α (leg k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (g k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (⟨NatTrans.naturality_apply (g k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))⟩ :
            (ULift.up (Discrete.mk ((g k).φ.hom.app (op Y)
              ((W' k).left.V.obj.map f.op
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ⟶
              (ULift.up (Discrete.mk (Z'.V.obj.map f.op ((g k).φ.hom.app _
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))))) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgpoint T x k).symm).hom) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom := by
        simp only [Category.assoc]
    _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (ULift.up (Discrete.mk x))).inv ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map
          (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk x))).hom ≫
          (((ofAlgSpace Vchart.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgood T x k)).hom)) ≫
          (dIso (NatTrans.naturality_apply (leg k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv) ≫
        (EtaleSiteHom.α (leg k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (g k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (⟨NatTrans.naturality_apply (g k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))⟩ :
            (ULift.up (Discrete.mk ((g k).φ.hom.app (op Y)
              ((W' k).left.V.obj.map f.op
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ⟶
              (ULift.up (Discrete.mk (Z'.V.obj.map f.op ((g k).φ.hom.app _
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))))) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgpoint T x k).symm).hom) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom :=
        congrArg (fun t => ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (ULift.up (Discrete.mk x))).inv ≫ t ≫
        (EtaleSiteHom.α (leg k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (g k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (⟨NatTrans.naturality_apply (g k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))⟩ :
            (ULift.up (Discrete.mk ((g k).φ.hom.app (op Y)
              ((W' k).left.V.obj.map f.op
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ⟶
              (ULift.up (Discrete.mk (Z'.V.obj.map f.op ((g k).φ.hom.app _
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))))) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgpoint T x k).symm).hom) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom)
          (Functor.map_comp _ _ _).symm
    _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (ULift.up (Discrete.mk x))).inv ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map
          (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk x))).hom ≫
          (((ofAlgSpace Vchart.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgood T x k)).hom)) ≫
          (dIso (NatTrans.naturality_apply (leg k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv) ≫
        (EtaleSiteHom.α (leg k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (g k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫
        (((Z'.v.app ⟨op Y⟩).toFunctor.map
          (⟨NatTrans.naturality_apply (g k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))⟩ :
            (ULift.up (Discrete.mk ((g k).φ.hom.app (op Y)
              ((W' k).left.V.obj.map f.op
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ⟶
              (ULift.up (Discrete.mk (Z'.V.obj.map f.op ((g k).φ.hom.app _
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))))) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgpoint T x k).symm).hom)) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom) := by
        simp only [Category.assoc]
    _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (ULift.up (Discrete.mk x))).inv ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map
          (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk x))).hom ≫
          (((ofAlgSpace Vchart.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgood T x k)).hom)) ≫
          (dIso (NatTrans.naturality_apply (leg k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv) ≫
        (EtaleSiteHom.α (leg k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (g k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          ((⟨NatTrans.naturality_apply (g k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))⟩ :
            (ULift.up (Discrete.mk ((g k).φ.hom.app (op Y)
              ((W' k).left.V.obj.map f.op
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ⟶
              (ULift.up (Discrete.mk (Z'.V.obj.map f.op ((g k).φ.hom.app _
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))))) ≫
          (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgpoint T x k).symm).hom)) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom :=
        congrArg (fun t => ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (ULift.up (Discrete.mk x))).inv ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map
          (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk x))).hom ≫
          (((ofAlgSpace Vchart.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgood T x k)).hom)) ≫
          (dIso (NatTrans.naturality_apply (leg k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv) ≫
        (EtaleSiteHom.α (leg k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (g k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫ t ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom)
          (Functor.map_comp _ _ _).symm
    _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (ULift.up (Discrete.mk x))).inv ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map
          (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk x))).hom ≫
          (((ofAlgSpace Vchart.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgood T x k)).hom)) ≫
          (dIso (NatTrans.naturality_apply (leg k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv) ≫
        (EtaleSiteHom.α (leg k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (g k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫
        ((Z'.v.app ⟨op Y⟩).toFunctor.map
          ((⟨NatTrans.naturality_apply (g k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))⟩ :
            (ULift.up (Discrete.mk ((g k).φ.hom.app (op Y)
              ((W' k).left.V.obj.map f.op
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ⟶
              (ULift.up (Discrete.mk (Z'.V.obj.map f.op ((g k).φ.hom.app _
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))))) ≫
          (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgpoint T x k).symm).hom)) ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv) ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom := by
        simp only [Category.assoc]
    _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (ULift.up (Discrete.mk x))).inv ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map
          (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk x))).hom ≫
          (((ofAlgSpace Vchart.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgood T x k)).hom)) ≫
          (dIso (NatTrans.naturality_apply (leg k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv) ≫
        (EtaleSiteHom.α (leg k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (g k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (((⟨NatTrans.naturality_apply (g k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))⟩ :
            (ULift.up (Discrete.mk ((g k).φ.hom.app (op Y)
              ((W' k).left.V.obj.map f.op
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ⟶
              (ULift.up (Discrete.mk (Z'.V.obj.map f.op ((g k).φ.hom.app _
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))))) ≫
          (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgpoint T x k).symm).hom)) ≫
          (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv) ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom :=
        congrArg (fun t => ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (ULift.up (Discrete.mk x))).inv ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map
          (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk x))).hom ≫
          (((ofAlgSpace Vchart.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgood T x k)).hom)) ≫
          (dIso (NatTrans.naturality_apply (leg k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv) ≫
        (EtaleSiteHom.α (leg k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (g k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫ t ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom)
          (Functor.map_comp _ _ _).symm
    _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (ULift.up (Discrete.mk x))).inv ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map (dIso (hxYfun T x k f _ hw)).hom ≫
        (EtaleSiteHom.α (leg k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (g k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (((⟨NatTrans.naturality_apply (g k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))⟩ :
            (ULift.up (Discrete.mk ((g k).φ.hom.app (op Y)
              ((W' k).left.V.obj.map f.op
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ⟶
              (ULift.up (Discrete.mk (Z'.V.obj.map f.op ((g k).φ.hom.app _
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))))) ≫
          (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgpoint T x k).symm).hom)) ≫
          (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv) ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom :=
        congrArg (fun t => ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (ULift.up (Discrete.mk x))).inv ≫ t ≫
        (EtaleSiteHom.α (leg k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (g k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map
          (((⟨NatTrans.naturality_apply (g k).φ.hom f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))⟩ :
            (ULift.up (Discrete.mk ((g k).φ.hom.app (op Y)
              ((W' k).left.V.obj.map f.op
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) ⟶
              (ULift.up (Discrete.mk (Z'.V.obj.map f.op ((g k).φ.hom.app _
                (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))))) ≫
          (((ofAlgSpace Z'.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            (dIso (hgpoint T x k).symm).hom)) ≫
          (Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) f
            (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) rfl
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv) ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom)
          (congrArg ((Vchart.v.app ⟨op Y⟩).toFunctor.map)
            (by exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton
              (((ULift.up (Discrete.mk (Vchart.V.obj.map
                (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))).op x))) :
                ULift.{u} (Discrete (Vchart.V.obj.obj (op Y)))) ⟶
              ((ULift.up (Discrete.mk ((leg k).φ.hom.app (op Y)
                ((W' k).left.V.obj.map f.op
                  (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) :
                ULift.{u} (Discrete (Vchart.V.obj.obj (op Y))))))) _ _))
    _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (ULift.up (Discrete.mk x))).inv ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map (dIso (hxYfun T x k f _ hw)).hom ≫
        (EtaleSiteHom.α (leg k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (g k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫
        (Z'.v.app ⟨op Y⟩).toFunctor.map (dIso (hzYfun T x k f _ hw).symm).hom ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom :=
        congrArg (fun t => ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (ULift.up (Discrete.mk x))).inv ≫
        (Vchart.v.app ⟨op Y⟩).toFunctor.map (dIso (hxYfun T x k f _ hw)).hom ≫
        (EtaleSiteHom.α (leg k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).inv ≫
        (EtaleSiteHom.α (g k) (op Y)
          ((W' k).left.V.obj.map f.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))).hom ≫ t ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (f ≫ (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom)
          (congrArg ((Z'.v.app ⟨op Y⟩).toFunctor.map)
            (by exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton
              (((ULift.up (Discrete.mk ((g k).φ.hom.app (op Y)
                ((W' k).left.V.obj.map f.op
                  (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))))) :
                ULift.{u} (Discrete (Z'.V.obj.obj (op Y)))) ⟶
              ((ULift.up (Discrete.mk (Z'.V.obj.map
                (f ≫ ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))).op
                ((ψ.hom ≫ θ).hom.app T x)))) :
                ULift.{u} (Discrete (Z'.V.obj.obj (op Y))))))) _ _))

private theorem chartAlphaNatAux {X : StackInGroupoids.{u}}
    {U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} {n : ℕ} {W' : Fin n → Over U}
    {S : AlgSpace.{u}} {inj : ∀ k, (W' k).left.V ⟶ S}
    {Vchart : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} {leg : ∀ k, (W' k).left ⟶ Vchart}
    {ψ : Vchart.V ≅ S} {Z' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {g : ∀ k, (W' k).left ⟶ Z'} {θ : S ⟶ Z'.V}
    (hj : ∀ k, MorphismProperty.presheaf @Etale (inj k).hom)
    (hinjwk0 : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n),
      (inj k).hom.app _
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)) =
        S.obj.map ((hj k).rep.snd _).op (ψ.hom.hom.app T x))
    (hinjwk : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n)
      {Y : Scheme.{u}} (f : Y ⟶ (hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))),
      (inj k).hom.app _ ((W' k).left.V.obj.map f.op (((hj k).rep.fst _).app _ (𝟙 _))) =
        S.obj.map (f ≫ (hj k).rep.snd _).op (ψ.hom.hom.app T x))
    (hgood : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n),
      Vchart.V.obj.map ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))).op x =
        (leg k).φ.hom.app _ (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))
    (hgpoint : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n),
      Z'.V.obj.map ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))).op
          ((ψ.hom ≫ θ).hom.app T x) =
        (g k).φ.hom.app _ (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))
    (hsecEq : ∀ (k : Fin n) {Y : Scheme.{u}} {s1 s2 : (W' k).left.V.obj.obj (op Y)},
      (inj k).hom.app _ s1 = (inj k).hom.app _ s2 → s1 = s2)
    (hxYfun : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n)
      {Y : Scheme.{u}} (f : Y ⟶ (hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))
      (wY : (W' k).left.V.obj.obj (op Y)),
      (inj k).hom.app _ wY =
        S.obj.map (f ≫ (hj k).rep.snd _).op (ψ.hom.hom.app T x) →
      Vchart.V.obj.map (f ≫ (hj k).rep.snd _).op x = (leg k).φ.hom.app _ wY)
    (hzYfun : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n)
      {Y : Scheme.{u}} (f : Y ⟶ (hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))
      (wY : (W' k).left.V.obj.obj (op Y)),
      (inj k).hom.app _ wY =
        S.obj.map (f ≫ (hj k).rep.snd _).op (ψ.hom.hom.app T x) →
      Z'.V.obj.map (f ≫ (hj k).rep.snd _).op ((ψ.hom ≫ θ).hom.app T x) =
        (g k).φ.hom.app _ wY)
    (dIso : ∀ {A : AlgSpace.{u}} {S' : Scheme.{u}ᵒᵖ} {a b : A.obj.obj S'} (h : a = b),
      (ULift.up (Discrete.mk a) : ULift.{u+1} (Discrete (A.obj.obj S'))) ≅
        (ULift.up (Discrete.mk b) : ULift.{u+1} (Discrete (A.obj.obj S'))))
    (α : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T),
      (Vchart.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))
    (hchar : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n),
      (X.toSchPseudofunctor.map
        ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))).op.toLoc).toFunctor.map (α T x).hom =
        (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
            (ULift.up (Discrete.mk x))).symm ≪≫
          (Vchart.v.app _).toFunctor.mapIso (dIso (hgood T x k)) ≪≫
          (EtaleSiteHom.α (leg k)
            (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app
              (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 _))).symm ≪≫
          (EtaleSiteHom.α (g k)
            (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app
              (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 _))) ≪≫
          (Z'.v.app _).toFunctor.mapIso (dIso (hgpoint T x k).symm) ≪≫
          ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom) :
    ∀ {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : Vchart.V.obj.obj T) (k : Fin n),
      (X.toSchPseudofunctor.map
        ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T' (Vchart.V.obj.map u x)))).op.toLoc).toFunctor.map
        ((Vchart.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (α T x).hom) =
      (X.toSchPseudofunctor.map
        ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T' (Vchart.V.obj.map u x)))).op.toLoc).toFunctor.map
        ((α T' (Vchart.V.obj.map u x)).hom ≫
          (Z'.v.app ⟨T'⟩).toFunctor.map
            (⟨by exact NatTrans.naturality_apply (ψ.hom ≫ θ).hom u x⟩ :
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T' (Vchart.V.obj.map u x)))) ⟶
                (ULift.up (Discrete.mk (Z'.V.obj.map u ((ψ.hom ≫ θ).hom.app T x))))) ≫
          (Z'.v.naturality u.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))) := by
  intro T T' u x k
  set x' : Vchart.V.obj.obj T' := Vchart.V.obj.map u x with hx'def
  set gx : yoneda.obj T.unop ⟶ S.obj := yonedaEquiv.symm (ψ.hom.hom.app T x) with hgx
  set gx' : yoneda.obj T'.unop ⟶ S.obj :=
    yonedaEquiv.symm (ψ.hom.hom.app T' x') with hgx'
  have hψnat : ψ.hom.hom.app T' x' = S.obj.map u (ψ.hom.hom.app T x) :=
    NatTrans.naturality_apply ψ.hom.hom u x
  have hgx'eq : gx' = yoneda.map u.unop ≫ gx := by
    rw [hgx', hgx, hψnat]
    exact (yonedaEquiv_symm_naturality_left u.unop S.obj (ψ.hom.hom.app T x)).symm
  set Px : Scheme.{u} := (hj k).rep.pullback gx with hPx
  set sx : Px ⟶ T.unop := (hj k).rep.snd gx with hsx
  set Px' : Scheme.{u} := (hj k).rep.pullback gx' with hPx'
  set sx' : Px' ⟶ T'.unop := (hj k).rep.snd gx' with hsx'
  set wx' : (W' k).left.V.obj.obj (op Px') :=
    ((hj k).rep.fst gx').app _ (𝟙 Px') with hwx'
  have hι : ((hj k).rep.fst gx') ≫ (inj k).hom =
      yoneda.map (sx' ≫ u.unop) ≫ gx := by
    calc ((hj k).rep.fst gx') ≫ (inj k).hom
        = yoneda.map sx' ≫ gx' := (hj k).rep.w gx'
      _ = yoneda.map sx' ≫ (yoneda.map u.unop ≫ gx) := by rw [hgx'eq]
      _ = yoneda.map (sx' ≫ u.unop) ≫ gx := by
          rw [← Category.assoc, ← yoneda.map_comp]
  set c : Px' ⟶ Px := (hj k).rep.lift ((hj k).rep.fst gx') (sx' ≫ u.unop) hι with hcdef
  have hc_snd : c ≫ sx = sx' ≫ u.unop := (hj k).rep.lift_snd _ _ _
  have hinjwk0' : (inj k).hom.app _ wx' =
      S.obj.map sx'.op (ψ.hom.hom.app T' x') := hinjwk0 T' x' k
  have hw : (inj k).hom.app _ wx' =
      S.obj.map (c ≫ sx).op (ψ.hom.hom.app T x) := by
    rw [hc_snd, hinjwk0', hψnat]
    exact (ConcreteCategory.congr_hom (S.obj.map_comp _ _) _).symm
  have hcp := chartCharPull hj hinjwk hgood hgpoint hsecEq hxYfun hzYfun dIso α hchar
    T x k c wx' hw
  have hpm : Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        ((X.toSchPseudofunctor.map sx.op.toLoc).toFunctor.map (α T x).hom)
        c (c ≫ sx) (c ≫ sx) rfl rfl =
      (X.toSchPseudofunctor.map (c ≫ sx).op.toLoc).toFunctor.map (α T x).hom := by
    have hnat := Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp_hom_naturality X.toSchPseudofunctor
      sx c (c ≫ sx) rfl (α T x).hom
    rw [Stacks.CategoryTheory.Pseudofunctor.pullHom_eq_mapCompIsoApp, ← Category.assoc, ← hnat,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hgfα : (X.toSchPseudofunctor.map (c ≫ sx).op.toLoc).toFunctor.map (α T x).hom =
      ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (c ≫ sx) (ULift.up (Discrete.mk x))).inv ≫
        (Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hxYfun T x k c wx' hw)).hom ≫
        (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫
        (EtaleSiteHom.α (g k) (op Px') wx').hom ≫
        (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx)
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom :=
    hpm.symm.trans hcp
  have hchar' : (X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map (α T' x').hom =
      (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).symm ≪≫
        (Vchart.v.app ⟨op Px'⟩).toFunctor.mapIso (dIso (hgood T' x' k)) ≪≫
        (EtaleSiteHom.α (leg k) (op Px') wx').symm ≪≫
        (EtaleSiteHom.α (g k) (op Px') wx') ≪≫
        (Z'.v.app ⟨op Px'⟩).toFunctor.mapIso (dIso (hgpoint T' x' k).symm) ≪≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) sx'
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T' x'))))).hom :=
    hchar T' x' k
  have hVnat : (Vchart.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) =
      ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) u.unop (ULift.up (Discrete.mk x))).hom := rfl
  have hZnat : (Z'.v.naturality u.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))) =
      ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) u.unop (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom := rfl
  have hVcomp := Stacks.CategoryTheory.Pseudofunctor.StrongTrans.map_pullIso_hom_comp_mapCompIsoApp_inv
    Vchart.v u.unop sx' (c ≫ sx) hc_snd.symm (ULift.up (Discrete.mk x))
  have hVcomp' : (X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) u.unop (ULift.up (Discrete.mk x))).hom ≫
      ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm
        ((Vchart.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))).inv =
    ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫
      (Vchart.v.app ⟨op Px'⟩).toFunctor.map
        (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor) u.unop sx' (c ≫ sx)
          hc_snd.symm (ULift.up (Discrete.mk x))).inv) ≫
      ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (c ≫ sx) (ULift.up (Discrete.mk x))).hom :=
    hVcomp
  have hZcomp := Stacks.CategoryTheory.Pseudofunctor.StrongTrans.map_pullIso_hom_comp_mapCompIsoApp_inv
    Z'.v u.unop sx' (c ≫ sx) hc_snd.symm
    (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))
  have hGnat := Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp_hom_naturality X.toSchPseudofunctor
    u.unop sx' (c ≫ sx) hc_snd.symm (α T x).hom
  have hG : (X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map
        ((X.toSchPseudofunctor.map u.toLoc).toFunctor.map (α T x).hom) =
      ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm
        ((Vchart.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))).inv ≫
      (X.toSchPseudofunctor.map (c ≫ sx).op.toLoc).toFunctor.map (α T x).hom ≫
      ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm
        ((Z'.v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom := by
    apply (cancel_epi ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm
      ((Vchart.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))).hom).mp
    simp only [Iso.hom_inv_id_assoc, Category.assoc]
    exact hGnat.symm
  set discZ : ((ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T' x')) :
        ULift.{u+1} (Discrete (Z'.V.obj.obj T'))) ⟶
      (ULift.up (Discrete.mk (Z'.V.obj.map u ((ψ.hom ≫ θ).hom.app T x))))) :=
    ⟨NatTrans.naturality_apply (ψ.hom ≫ θ).hom u x⟩ with hdiscZ
  have hZnatur := Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso_naturality Z'.v sx' discZ
  have hZcomp' : ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) sx'
        (ULift.up (Discrete.mk (Z'.V.obj.map u ((ψ.hom ≫ θ).hom.app T x))))).hom ≫
      (X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) u.unop (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom =
    (Z'.v.app ⟨op Px'⟩).toFunctor.map
        (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor) u.unop sx' (c ≫ sx)
          hc_snd.symm (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv) ≫
      ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫
      ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm
        ((Z'.v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom := by
    have hZcomp'' : (X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map
          ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) u.unop (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫
        ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm
          ((Z'.v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).inv =
      ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) sx'
          (ULift.up (Discrete.mk (Z'.V.obj.map u ((ψ.hom ≫ θ).hom.app T x))))).inv ≫
        (Z'.v.app ⟨op Px'⟩).toFunctor.map
          (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor) u.unop sx' (c ≫ sx)
            hc_snd.symm (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv) ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom :=
      hZcomp
    have habs : ∀ {C : Type _} [Category C] {A B D E : C} (i : A ≅ B) (j : D ≅ E)
        (f : B ⟶ E) (g : A ⟶ D), f ≫ j.inv = i.inv ≫ g → i.hom ≫ f = g ≫ j.hom := by
      intro C _ A B D E i j f g h
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc] using
        congrArg (fun t => i.hom ≫ t ≫ j.hom) h
    have h2 := habs ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) sx'
        (ULift.up (Discrete.mk (Z'.V.obj.map u ((ψ.hom ≫ θ).hom.app T x)))))
      ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm
        ((Z'.v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))))
      ((X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) u.unop (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom)
      ((Z'.v.app ⟨op Px'⟩).toFunctor.map
        (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor) u.unop sx' (c ≫ sx)
          hc_snd.symm (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv) ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom)
      hZcomp''
    rwa [Category.assoc] at h2
  have hLHS : (X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map
        ((Vchart.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (α T x).hom) =
      ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫
        (Vchart.v.app ⟨op Px'⟩).toFunctor.map
          (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor) u.unop sx' (c ≫ sx)
            hc_snd.symm (ULift.up (Discrete.mk x))).inv ≫
           (dIso (hxYfun T x k c wx' hw)).hom) ≫
        (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫
        (EtaleSiteHom.α (g k) (op Px') wx').hom ≫
        (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫
        ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm
          ((Z'.v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom := by
    rw [Functor.map_comp, hVnat, hG, ← Category.assoc, hVcomp', hgfα]
    exact calc ((((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫ (Vchart.v.app ⟨op Px'⟩).toFunctor.map (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm (ULift.up (Discrete.mk x))).inv) ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (c ≫ sx) (ULift.up (Discrete.mk x))).hom) ≫ ((((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (c ≫ sx) (ULift.up (Discrete.mk x))).inv ≫ (Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hxYfun T x k c wx' hw)).hom ≫ (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ (EtaleSiteHom.α (g k) (op Px') wx').hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom) ≫ ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom))
        = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫ (((Vchart.v.app ⟨op Px'⟩).toFunctor.map (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm (ULift.up (Discrete.mk x))).inv) ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (c ≫ sx) (ULift.up (Discrete.mk x))).hom) ≫ ((((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (c ≫ sx) (ULift.up (Discrete.mk x))).inv ≫ (Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hxYfun T x k c wx' hw)).hom ≫ (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ (EtaleSiteHom.α (g k) (op Px') wx').hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom) ≫ ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom)) :=
          Category.assoc _ _ _
      _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫ ((Vchart.v.app ⟨op Px'⟩).toFunctor.map (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm (ULift.up (Discrete.mk x))).inv) ≫ (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (c ≫ sx) (ULift.up (Discrete.mk x))).hom ≫ ((((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (c ≫ sx) (ULift.up (Discrete.mk x))).inv ≫ (Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hxYfun T x k c wx' hw)).hom ≫ (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ (EtaleSiteHom.α (g k) (op Px') wx').hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom) ≫ ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom))) :=
          congrArg (fun t => (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv) ≫ t) (Category.assoc _ _ _)
      _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫ ((Vchart.v.app ⟨op Px'⟩).toFunctor.map (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm (ULift.up (Discrete.mk x))).inv) ≫ (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (c ≫ sx) (ULift.up (Discrete.mk x))).hom ≫ (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (c ≫ sx) (ULift.up (Discrete.mk x))).inv ≫ ((Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hxYfun T x k c wx' hw)).hom ≫ (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ (EtaleSiteHom.α (g k) (op Px') wx').hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom)))) := by
          erw [Category.assoc (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) (c ≫ sx) (ULift.up (Discrete.mk x))).inv) (((Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hxYfun T x k c wx' hw)).hom ≫ (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ (EtaleSiteHom.α (g k) (op Px') wx').hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom)) (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom), Category.assoc ((Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hxYfun T x k c wx' hw)).hom) (((EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ (EtaleSiteHom.α (g k) (op Px') wx').hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom)) (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom),
            Category.assoc ((EtaleSiteHom.α (leg k) (op Px') wx').inv) (((EtaleSiteHom.α (g k) (op Px') wx').hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom)) (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom), Category.assoc ((EtaleSiteHom.α (g k) (op Px') wx').hom) (((Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom)) (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom),
            Category.assoc ((Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom) (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom) (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom)]
          rfl
      _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫ ((Vchart.v.app ⟨op Px'⟩).toFunctor.map (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm (ULift.up (Discrete.mk x))).inv) ≫ ((Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hxYfun T x k c wx' hw)).hom ≫ (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ (EtaleSiteHom.α (g k) (op Px') wx').hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom)) :=
          congrArg (fun t => (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv) ≫ ((Vchart.v.app ⟨op Px'⟩).toFunctor.map (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm (ULift.up (Discrete.mk x))).inv)) ≫ t) (Iso.hom_inv_id_assoc _ _)
      _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫ ((Vchart.v.app ⟨op Px'⟩).toFunctor.map (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm (ULift.up (Discrete.mk x))).inv) ≫ ((Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hxYfun T x k c wx' hw)).hom ≫ ((EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ (EtaleSiteHom.α (g k) (op Px') wx').hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom))) := rfl
      _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫ ((Vchart.v.app ⟨op Px'⟩).toFunctor.map (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm (ULift.up (Discrete.mk x))).inv) ≫ ((Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hxYfun T x k c wx' hw)).hom ≫ ((EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ ((EtaleSiteHom.α (g k) (op Px') wx').hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom)))) := rfl
      _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫ ((Vchart.v.app ⟨op Px'⟩).toFunctor.map (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm (ULift.up (Discrete.mk x))).inv) ≫ ((Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hxYfun T x k c wx' hw)).hom ≫ ((EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ ((EtaleSiteHom.α (g k) (op Px') wx').hom ≫ ((Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom))))) := rfl
      _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫ ((Vchart.v.app ⟨op Px'⟩).toFunctor.map (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm (ULift.up (Discrete.mk x))).inv) ≫ ((Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hxYfun T x k c wx' hw)).hom ≫ ((EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ ((EtaleSiteHom.α (g k) (op Px') wx').hom ≫ ((Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫ (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom)))))) := rfl
      _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫ (((Vchart.v.app ⟨op Px'⟩).toFunctor.map (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm (ULift.up (Discrete.mk x))).inv) ≫ (Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hxYfun T x k c wx' hw)).hom) ≫ ((EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ (EtaleSiteHom.α (g k) (op Px') wx').hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom)) :=
          congrArg (fun t => (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv) ≫ t) (Category.assoc _ _ _).symm
      _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫ ((Vchart.v.app ⟨op Px'⟩).toFunctor.map ((((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm (ULift.up (Discrete.mk x))).inv) ≫ (dIso (hxYfun T x k c wx' hw)).hom) ≫ ((EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ (EtaleSiteHom.α (g k) (op Px') wx').hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom)) :=
          congrArg (fun t => (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv) ≫ (t ≫ ((EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ (EtaleSiteHom.α (g k) (op Px') wx').hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hzYfun T x k c wx' hw).symm).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom))) (Functor.map_comp _ _ _).symm
  have hRHS : (X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map
        ((α T' x').hom ≫
          (Z'.v.app ⟨T'⟩).toFunctor.map discZ ≫
          (Z'.v.naturality u.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))) =
      ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫
        (Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgood T' x' k)).hom ≫
        (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫
        (EtaleSiteHom.α (g k) (op Px') wx').hom ≫
        (Z'.v.app ⟨op Px'⟩).toFunctor.map
          ((dIso (hgpoint T' x' k).symm).hom ≫
            ((ofAlgSpace Z'.V).toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map discZ ≫
            (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor) u.unop sx' (c ≫ sx)
              hc_snd.symm (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv)) ≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫
        ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm
          ((Z'.v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom := by
    calc (X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map
            ((α T' x').hom ≫
              (Z'.v.app ⟨T'⟩).toFunctor.map discZ ≫
              (Z'.v.naturality u.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))
        = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫
            (Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgood T' x' k)).hom ≫
            (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫
            (EtaleSiteHom.α (g k) (op Px') wx').hom ≫
            (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgpoint T' x' k).symm).hom ≫
            ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) sx'
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T' x')))).hom ≫
            (X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map
              ((Z'.v.app ⟨T'⟩).toFunctor.map discZ) ≫
            (X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map
              ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) u.unop (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom := by
          erw [hZnat, Functor.map_comp, Functor.map_comp, hchar',
            Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom,
            Iso.symm_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_hom]
          simp only [Category.assoc]
      _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫
            (Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgood T' x' k)).hom ≫
            (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫
            (EtaleSiteHom.α (g k) (op Px') wx').hom ≫
            (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgpoint T' x' k).symm).hom ≫
            (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) sx'
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T' x')))).hom ≫
              (X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map
                ((Z'.v.app ⟨T'⟩).toFunctor.map discZ)) ≫
            (X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map
              ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) u.unop (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom := by
          exact congrArg (fun t => ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫ (Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgood T' x' k)).hom ≫ (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ (EtaleSiteHom.α (g k) (op Px') wx').hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgpoint T' x' k).symm).hom ≫ t) (Category.assoc (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) sx' (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T' x')))).hom) ((X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map ((Z'.v.app ⟨T'⟩).toFunctor.map discZ)) ((X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) u.unop (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom)).symm
      _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫
            (Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgood T' x' k)).hom ≫
            (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫
            (EtaleSiteHom.α (g k) (op Px') wx').hom ≫
            (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgpoint T' x' k).symm).hom ≫
            ((Z'.v.app ⟨op Px'⟩).toFunctor.map
              (((ofAlgSpace Z'.V).toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map discZ) ≫
              ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) sx'
                (ULift.up (Discrete.mk (Z'.V.obj.map u ((ψ.hom ≫ θ).hom.app T x))))).hom) ≫
            (X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map
              ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) u.unop (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom := by
          exact congrArg (fun t => ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫ (Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgood T' x' k)).hom ≫ (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ (EtaleSiteHom.α (g k) (op Px') wx').hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgpoint T' x' k).symm).hom ≫ t ≫ (X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) u.unop (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom) hZnatur.symm
      _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫
            (Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgood T' x' k)).hom ≫
            (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫
            (EtaleSiteHom.α (g k) (op Px') wx').hom ≫
            (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgpoint T' x' k).symm).hom ≫
            (Z'.v.app ⟨op Px'⟩).toFunctor.map
              (((ofAlgSpace Z'.V).toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map discZ) ≫
            (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) sx'
                (ULift.up (Discrete.mk (Z'.V.obj.map u ((ψ.hom ≫ θ).hom.app T x))))).hom ≫
              (X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map
                ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) u.unop (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom) := by
          exact congrArg (fun t => ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫ (Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgood T' x' k)).hom ≫ (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ (EtaleSiteHom.α (g k) (op Px') wx').hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgpoint T' x' k).symm).hom ≫ t) (Category.assoc ((Z'.v.app ⟨op Px'⟩).toFunctor.map (((ofAlgSpace Z'.V).toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map discZ)) (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) sx' (ULift.up (Discrete.mk (Z'.V.obj.map u ((ψ.hom ≫ θ).hom.app T x))))).hom) ((X.toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) u.unop (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom))
      _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫
            (Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgood T' x' k)).hom ≫
            (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫
            (EtaleSiteHom.α (g k) (op Px') wx').hom ≫
            (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgpoint T' x' k).symm).hom ≫
            (Z'.v.app ⟨op Px'⟩).toFunctor.map
              (((ofAlgSpace Z'.V).toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map discZ) ≫
            ((Z'.v.app ⟨op Px'⟩).toFunctor.map
              (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor) u.unop sx' (c ≫ sx)
                hc_snd.symm (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv) ≫
              ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫
              ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm
                ((Z'.v.app ⟨T⟩).toFunctor.obj
                  (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom) := by
          exact congrArg (fun t => ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫ (Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgood T' x' k)).hom ≫ (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫ (EtaleSiteHom.α (g k) (op Px') wx').hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgpoint T' x' k).symm).hom ≫ (Z'.v.app ⟨op Px'⟩).toFunctor.map (((ofAlgSpace Z'.V).toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map discZ) ≫ t) hZcomp'
      _ = ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) sx' (ULift.up (Discrete.mk x'))).inv ≫
            (Vchart.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgood T' x' k)).hom ≫
            (EtaleSiteHom.α (leg k) (op Px') wx').inv ≫
            (EtaleSiteHom.α (g k) (op Px') wx').hom ≫
            (Z'.v.app ⟨op Px'⟩).toFunctor.map
              ((dIso (hgpoint T' x' k).symm).hom ≫
                ((ofAlgSpace Z'.V).toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map discZ ≫
                (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor) u.unop sx' (c ≫ sx)
                  hc_snd.symm (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv)) ≫
            ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫
            ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm
              ((Z'.v.app ⟨T⟩).toFunctor.obj
                (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom := by
          erw [← Category.assoc ((Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgpoint T' x' k).symm).hom) ((Z'.v.app ⟨op Px'⟩).toFunctor.map (((ofAlgSpace Z'.V).toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map discZ)) (((Z'.v.app ⟨op Px'⟩).toFunctor.map (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv) ≫ ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom)), ← Category.assoc (((Z'.v.app ⟨op Px'⟩).toFunctor.map (dIso (hgpoint T' x' k).symm).hom) ≫ ((Z'.v.app ⟨op Px'⟩).toFunctor.map (((ofAlgSpace Z'.V).toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map discZ))) ((Z'.v.app ⟨op Px'⟩).toFunctor.map (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv)) ((((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) (c ≫ sx) (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).hom ≫ ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp X.toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm ((Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom)), ← Functor.map_comp, ← Functor.map_comp, Category.assoc ((dIso (hgpoint T' x' k).symm).hom) (((ofAlgSpace Z'.V).toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map discZ) ((((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor) u.unop sx' (c ≫ sx) hc_snd.symm (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv))]
          rfl
  rw [hLHS, hRHS]
  have hVdiscComp : ((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Vchart.V).toSchPseudofunctor) u.unop sx'
        (c ≫ sx) hc_snd.symm (ULift.up (Discrete.mk x))).inv ≫
      (dIso (hxYfun T x k c wx' hw)).hom =
    (dIso (hgood T' x' k)).hom := by
    exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton
      (((ULift.up (Discrete.mk (Vchart.V.obj.map sx'.op x'))) :
          ULift.{u} (Discrete (Vchart.V.obj.obj (op Px')))) ⟶
        ((ULift.up (Discrete.mk ((leg k).φ.hom.app (op Px') wx'))) :
          ULift.{u} (Discrete (Vchart.V.obj.obj (op Px'))))))) _ _
  have hZdiscComp : (dIso (hgpoint T' x' k).symm).hom ≫
        ((ofAlgSpace Z'.V).toSchPseudofunctor.map sx'.op.toLoc).toFunctor.map discZ ≫
        (((Stacks.CategoryTheory.Pseudofunctor.mapCompIsoApp (ofAlgSpace Z'.V).toSchPseudofunctor) u.unop sx' (c ≫ sx)
          hc_snd.symm (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))).inv) =
      (dIso (hzYfun T x k c wx' hw).symm).hom := by
    exact @Subsingleton.elim _ (inferInstanceAs (Subsingleton
      (((ULift.up (Discrete.mk ((g k).φ.hom.app (op Px') wx'))) :
          ULift.{u} (Discrete (Z'.V.obj.obj (op Px')))) ⟶
        ((ULift.up (Discrete.mk (Z'.V.obj.map (c ≫ sx).op ((ψ.hom ≫ θ).hom.app T x)))) :
          ULift.{u} (Discrete (Z'.V.obj.obj (op Px'))))))) _ _
  erw [hVdiscComp, hZdiscComp]
  rfl
private theorem chartAlphaNatLeg {X : StackInGroupoids.{u}}
    {U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} {n : ℕ} {W' : Fin n → Over U}
    {S : AlgSpace.{u}} {inj : ∀ k, (W' k).left.V ⟶ S}
    {Vchart : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} {leg : ∀ k, (W' k).left ⟶ Vchart}
    {ψ : Vchart.V ≅ S} {Z' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {g : ∀ k, (W' k).left ⟶ Z'} {θ : S ⟶ Z'.V}
    (hj : ∀ k, MorphismProperty.presheaf @Etale (inj k).hom)
    (hcover : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T),
      Sieve.ofArrows (fun k => (hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))
        (fun k => (hj k).rep.snd _) ∈ Scheme.fppfTopology T.unop)
    (hdisj : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) {Y : Scheme.{u}} {i1 i2 : Fin n}
      (f1 : Y ⟶ (hj i1).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))
      (f2 : Y ⟶ (hj i2).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))),
      i1 ≠ i2 → f1 ≫ (hj i1).rep.snd _ = f2 ≫ (hj i2).rep.snd _ → IsEmpty Y)
    (hsubempty : ∀ {Y : Scheme.{u}} [IsEmpty Y]
      {a b : X.toSchPseudofunctor.obj ⟨op Y⟩}, Subsingleton (a ⟶ b))
    (hinjwk0 : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n),
      (inj k).hom.app _
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)) =
        S.obj.map ((hj k).rep.snd _).op (ψ.hom.hom.app T x))
    (hinjwk : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n)
      {Y : Scheme.{u}} (f : Y ⟶ (hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))),
      (inj k).hom.app _ ((W' k).left.V.obj.map f.op (((hj k).rep.fst _).app _ (𝟙 _))) =
        S.obj.map (f ≫ (hj k).rep.snd _).op (ψ.hom.hom.app T x))
    (hsecEq : ∀ (k : Fin n) {Y : Scheme.{u}} {s1 s2 : (W' k).left.V.obj.obj (op Y)},
      (inj k).hom.app _ s1 = (inj k).hom.app _ s2 → s1 = s2)
    (hgood : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n),
      Vchart.V.obj.map ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))).op x =
        (leg k).φ.hom.app _ (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))
    (hgpoint : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n),
      Z'.V.obj.map ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))).op
          ((ψ.hom ≫ θ).hom.app T x) =
        (g k).φ.hom.app _ (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))
    (hxYfun : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n)
      {Y : Scheme.{u}} (f : Y ⟶ (hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))
      (wY : (W' k).left.V.obj.obj (op Y)),
      (inj k).hom.app _ wY =
        S.obj.map (f ≫ (hj k).rep.snd _).op (ψ.hom.hom.app T x) →
      Vchart.V.obj.map (f ≫ (hj k).rep.snd _).op x = (leg k).φ.hom.app _ wY)
    (hzYfun : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n)
      {Y : Scheme.{u}} (f : Y ⟶ (hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))
      (wY : (W' k).left.V.obj.obj (op Y)),
      (inj k).hom.app _ wY =
        S.obj.map (f ≫ (hj k).rep.snd _).op (ψ.hom.hom.app T x) →
      Z'.V.obj.map (f ≫ (hj k).rep.snd _).op ((ψ.hom ≫ θ).hom.app T x) =
        (g k).φ.hom.app _ wY)
    (dIso : ∀ {A : AlgSpace.{u}} {S' : Scheme.{u}ᵒᵖ} {a b : A.obj.obj S'} (h : a = b),
      (ULift.up (Discrete.mk a) : ULift.{u+1} (Discrete (A.obj.obj S'))) ≅
        (ULift.up (Discrete.mk b) : ULift.{u+1} (Discrete (A.obj.obj S'))))
    (α : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T),
      (Vchart.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))
    (hchar : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n),
      (X.toSchPseudofunctor.map
        ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))).op.toLoc).toFunctor.map (α T x).hom =
        (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
            (ULift.up (Discrete.mk x))).symm ≪≫
          (Vchart.v.app _).toFunctor.mapIso (dIso (hgood T x k)) ≪≫
          (EtaleSiteHom.α (leg k)
            (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app
              (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 _))).symm ≪≫
          (EtaleSiteHom.α (g k)
            (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app
              (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))) (𝟙 _))) ≪≫
          (Z'.v.app _).toFunctor.mapIso (dIso (hgpoint T x k).symm) ≪≫
          ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom)
    (hφ : ∀ k, EtaleSiteHom.φ (leg k) ≫ ψ.hom = inj k)
    (hφh : ∀ k, EtaleSiteHom.φ (leg k) ≫ (ψ.hom ≫ θ) = EtaleSiteHom.φ (g k)) :
    (∀ {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : Vchart.V.obj.obj T),
      (Vchart.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (α T x).hom =
        (α T' (Vchart.V.obj.map u x)).hom ≫
          (Z'.v.app ⟨T'⟩).toFunctor.map
            (⟨by exact NatTrans.naturality_apply (ψ.hom ≫ θ).hom u x⟩ :
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T' (Vchart.V.obj.map u x)))) ⟶
                (ULift.up (Discrete.mk (Z'.V.obj.map u ((ψ.hom ≫ θ).hom.app T x))))) ≫
          (Z'.v.naturality u.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))) ∧
    ∀ k (T : Scheme.{u}ᵒᵖ) (x : (W' k).left.V.obj.obj T),
      (EtaleSiteHom.α (leg k) T x).hom ≫
        (α T ((EtaleSiteHom.φ (leg k)).hom.app T x)).hom ≍
          (EtaleSiteHom.α (g k) T x).hom := by
  have hcharPull := chartCharPull hj hinjwk hgood hgpoint hsecEq hxYfun hzYfun dIso α hchar
  refine ⟨?_, ?_⟩
  · intro T T' u x
    have heq := Pseudofunctor.isEquivalence_toDescentData (F := X.toSchPseudofunctor)
      (f := fun k => (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T' (Vchart.V.obj.map u x))))
      (hcover T' (Vchart.V.obj.map u x))
    apply heq.faithful.map_injective
    apply Pseudofunctor.DescentData.hom_ext
    intro k
    set PBy : Scheme.{u} :=
      (hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T' (Vchart.V.obj.map u x))) with hPBy
    set sdy : PBy ⟶ T'.unop :=
      (hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T' (Vchart.V.obj.map u x))) with hsdy
    show (X.toSchPseudofunctor.map sdy.op.toLoc).toFunctor.map
        ((Vchart.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
          (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (α T x).hom) =
      (X.toSchPseudofunctor.map sdy.op.toLoc).toFunctor.map
        ((α T' (Vchart.V.obj.map u x)).hom ≫
          (Z'.v.app ⟨T'⟩).toFunctor.map
            (⟨by exact NatTrans.naturality_apply (ψ.hom ≫ θ).hom u x⟩ :
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T' (Vchart.V.obj.map u x)))) ⟶
                (ULift.up (Discrete.mk (Z'.V.obj.map u ((ψ.hom ≫ θ).hom.app T x))))) ≫
          (Z'.v.naturality u.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))
    exact chartAlphaNatAux hj hinjwk0 hinjwk hgood hgpoint hsecEq hxYfun hzYfun dIso α hchar u x k
  · intro k T x
    let y : Vchart.V.obj.obj T := (EtaleSiteHom.φ (leg k)).hom.app T x
    have hcod : (ψ.hom ≫ θ).hom.app T y = (g k).φ.hom.app T x := by
      have hcomp := congrArg
        (fun mm : (W' k).left.V ⟶ Z'.V => mm.hom.app T x) (hφh k)
      simpa [y, NatTrans.comp_app] using hcomp
    have disc_heq : ∀ {a b : Z'.V.obj.obj T}
        (e : (ULift.up (Discrete.mk a) : ULift.{u+1} (Discrete (Z'.V.obj.obj T))) ⟶
          ULift.up (Discrete.mk b))
        {O : X.toSchPseudofunctor.obj ⟨T⟩}
        (r : O ⟶ (Z'.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk a))),
        r ≫ (Z'.v.app ⟨T⟩).toFunctor.map e ≍ r := by
      intro a b e O r
      have hab : a = b := Discrete.eq_of_hom e
      subst hab
      have he : e = 𝟙 _ := Subsingleton.elim _ _
      rw [he]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
    have hd :
        (EtaleSiteHom.α (leg k) T x).hom ≫ (α T y).hom ≫
          (Z'.v.app ⟨T⟩).toFunctor.map (dIso hcod).hom ≍
        (EtaleSiteHom.α (leg k) T x).hom ≫ (α T y).hom :=
      (heq_of_eq (Category.assoc _ _ _).symm).trans
        (disc_heq (dIso hcod).hom
          ((EtaleSiteHom.α (leg k) T x).hom ≫ (α T y).hom))
    have heqLR :
        (EtaleSiteHom.α (leg k) T x).hom ≫ (α T y).hom ≫
          (Z'.v.app ⟨T⟩).toFunctor.map (dIso hcod).hom =
        (EtaleSiteHom.α (g k) T x).hom := by
      have heqF := Pseudofunctor.isEquivalence_toDescentData (F := X.toSchPseudofunctor)
        (f := fun i => (hj i).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T y)))
        (hcover T y)
      apply heqF.faithful.map_injective
      apply Pseudofunctor.DescentData.hom_ext
      intro i
      by_cases hik : i = k
      · subst hik
        set gmap : yoneda.obj T.unop ⟶ S.obj :=
          yonedaEquiv.symm (ψ.hom.hom.app T y)
        set P : Scheme.{u} := (hj i).rep.pullback gmap
        set s : P ⟶ T.unop := (hj i).rep.snd gmap
        set sec : (W' i).left.V.obj.obj (op P) :=
          ((hj i).rep.fst gmap).app (op P) (𝟙 P)
        have hpoint : (inj i).hom.app T x = ψ.hom.hom.app T y := by
          have h := congrArg
            (fun mm : (W' i).left.V ⟶ S => mm.hom.app T x) (hφ i)
          simpa [y, NatTrans.comp_app] using h.symm
        have hsec : (W' i).left.V.obj.map s.op x = sec := by
          apply hsecEq i
          calc (inj i).hom.app _ ((W' i).left.V.obj.map s.op x)
              = S.obj.map s.op ((inj i).hom.app T x) :=
                NatTrans.naturality_apply (inj i).hom s.op x
            _ = S.obj.map s.op (ψ.hom.hom.app T y) := by rw [hpoint]
            _ = (inj i).hom.app _ sec := (hinjwk0 T y i).symm
        have hlegNat := EtaleSiteHom.α_naturality
          (X := X.toSchPseudofunctor) (leg i) s.op x
        have hgnat := EtaleSiteHom.α_naturality
          (X := X.toSchPseudofunctor) (g i) s.op x
        have hch := hchar T y i
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc] at hch
        have hVarr :
            (⟨by exact NatTrans.naturality_apply (leg i).φ.hom s.op x⟩ :
                (ULift.up (Discrete.mk ((leg i).φ.hom.app (op P)
                  ((W' i).left.V.obj.map s.op x))) :
                    ULift.{u+1} (Discrete (Vchart.V.obj.obj (op P)))) ⟶
                  (ULift.up (Discrete.mk (Vchart.V.obj.map s.op
                    ((leg i).φ.hom.app T x))) :
                    ULift.{u+1} (Discrete (Vchart.V.obj.obj (op P))))) ≫
              (dIso (hgood T y i)).hom =
            (⟨by exact congrArg ((leg i).φ.hom.app (op P)) hsec⟩ :
                (ULift.up (Discrete.mk ((leg i).φ.hom.app (op P)
                  ((W' i).left.V.obj.map s.op x))) :
                    ULift.{u+1} (Discrete (Vchart.V.obj.obj (op P)))) ⟶
                  (ULift.up (Discrete.mk ((leg i).φ.hom.app (op P) sec)) :
                    ULift.{u+1} (Discrete (Vchart.V.obj.obj (op P))))) :=
          Subsingleton.elim _ _
        have hZarr :
            ((⟨by exact congrArg ((g i).φ.hom.app (op P)) hsec⟩ :
                (ULift.up (Discrete.mk ((g i).φ.hom.app (op P)
                  ((W' i).left.V.obj.map s.op x))) :
                    ULift.{u+1} (Discrete (Z'.V.obj.obj (op P)))) ⟶
                  (ULift.up (Discrete.mk ((g i).φ.hom.app (op P) sec)) :
                    ULift.{u+1} (Discrete (Z'.V.obj.obj (op P))))) ≫
              (dIso (hgpoint T y i).symm).hom) ≫
              ((ofAlgSpace Z'.V).toSchPseudofunctor.map s.op.toLoc).toFunctor.map
                (dIso hcod).hom =
            (⟨by exact NatTrans.naturality_apply (g i).φ.hom s.op x⟩ :
                (ULift.up (Discrete.mk ((g i).φ.hom.app (op P)
                  ((W' i).left.V.obj.map s.op x))) :
                    ULift.{u+1} (Discrete (Z'.V.obj.obj (op P)))) ⟶
                  (ULift.up (Discrete.mk (Z'.V.obj.map s.op
                    ((g i).φ.hom.app T x))) :
                    ULift.{u+1} (Discrete (Z'.V.obj.obj (op P))))) :=
          Subsingleton.elim _ _
        have hlegCong := EtaleSiteHom.α_hom_congr
          (X := X.toSchPseudofunctor) (leg i) (op P) hsec
        have hlegCong_assoc {E : X.toSchPseudofunctor.obj ⟨op P⟩}
            (w : (Vchart.v.app ⟨op P⟩).toFunctor.obj
                (ULift.up (Discrete.mk ((leg i).φ.hom.app (op P) sec))) ⟶ E) :
            ((W' i).left.v.app ⟨op P⟩).toFunctor.map
                (⟨hsec⟩ : (ULift.up (Discrete.mk
                  ((W' i).left.V.obj.map s.op x))) ⟶
                  (ULift.up (Discrete.mk sec))) ≫
              (EtaleSiteHom.α (leg i) (op P) sec).hom ≫ w =
            (EtaleSiteHom.α (leg i) (op P)
                ((W' i).left.V.obj.map s.op x)).hom ≫
              (Vchart.v.app ⟨op P⟩).toFunctor.map
                (⟨by exact congrArg ((leg i).φ.hom.app (op P)) hsec⟩ :
                  (ULift.up (Discrete.mk ((leg i).φ.hom.app (op P)
                    ((W' i).left.V.obj.map s.op x)))) ⟶
                    (ULift.up (Discrete.mk ((leg i).φ.hom.app (op P) sec)))) ≫ w := by
          rw [← Category.assoc, hlegCong, Category.assoc]
        have hgCong := EtaleSiteHom.α_hom_congr
          (X := X.toSchPseudofunctor) (g i) (op P) hsec
        have hgCong_assoc {E : X.toSchPseudofunctor.obj ⟨op P⟩}
            (w : (Z'.v.app ⟨op P⟩).toFunctor.obj
                (ULift.up (Discrete.mk ((g i).φ.hom.app (op P) sec))) ⟶ E) :
            ((W' i).left.v.app ⟨op P⟩).toFunctor.map
                (⟨hsec⟩ : (ULift.up (Discrete.mk
                  ((W' i).left.V.obj.map s.op x))) ⟶
                  (ULift.up (Discrete.mk sec))) ≫
              (EtaleSiteHom.α (g i) (op P) sec).hom ≫ w =
            (EtaleSiteHom.α (g i) (op P)
                ((W' i).left.V.obj.map s.op x)).hom ≫
              (Z'.v.app ⟨op P⟩).toFunctor.map
                (⟨by exact congrArg ((g i).φ.hom.app (op P)) hsec⟩ :
                  (ULift.up (Discrete.mk ((g i).φ.hom.app (op P)
                    ((W' i).left.V.obj.map s.op x)))) ⟶
                    (ULift.up (Discrete.mk ((g i).φ.hom.app (op P) sec)))) ≫ w := by
          rw [← Category.assoc, hgCong, Category.assoc]
        have hlegUse {E : X.toSchPseudofunctor.obj ⟨op P⟩}
            (w : (X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
              ((Vchart.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y))) ⟶ E) :
            ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso (W' i).left.v) s (ULift.up (Discrete.mk x))).hom ≫
              (X.toSchPseudofunctor.map s.op.toLoc).toFunctor.map
                (EtaleSiteHom.α (leg i) T x).hom ≫ w =
            (EtaleSiteHom.α (leg i) (op P) ((W' i).left.V.obj.map s.op x)).hom ≫
              (Vchart.v.app ⟨op P⟩).toFunctor.map
                (⟨by exact NatTrans.naturality_apply (leg i).φ.hom s.op x⟩ :
                  (ULift.up (Discrete.mk ((leg i).φ.hom.app (op P)
                    ((W' i).left.V.obj.map s.op x)))) ⟶
                    (ULift.up (Discrete.mk (Vchart.V.obj.map s.op
                      ((leg i).φ.hom.app T x))))) ≫
              ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) s (ULift.up (Discrete.mk y))).hom ≫ w := by
          have hWpull :
              ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso (W' i).left.v) s (ULift.up (Discrete.mk x))).hom =
                ((W' i).left.v.naturality s.op.toLoc).hom.toNatTrans.app
                  (ULift.up (Discrete.mk x)) := rfl
          have hVpull :
              ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) s (ULift.up (Discrete.mk y))).hom =
                (Vchart.v.naturality s.op.toLoc).hom.toNatTrans.app
                  (ULift.up (Discrete.mk y)) := rfl
          refine (congrArg (fun t => t ≫
              (X.toSchPseudofunctor.map s.op.toLoc).toFunctor.map
                (EtaleSiteHom.α (leg i) T x).hom ≫ w) hWpull).trans ?_
          refine (Category.assoc _ _ _).symm.trans ?_
          refine (congrArg (fun t => t ≫ w) hlegNat).trans ?_
          refine (Category.assoc _ _ _).trans ?_
          erw [Category.assoc]
          erw [← hVpull]
          rfl
        show (X.toSchPseudofunctor.map s.op.toLoc).toFunctor.map
            ((EtaleSiteHom.α (leg i) T x).hom ≫ (α T y).hom ≫
              (Z'.v.app ⟨T⟩).toFunctor.map (dIso hcod).hom) =
          (X.toSchPseudofunctor.map s.op.toLoc).toFunctor.map
            ((EtaleSiteHom.α (g i) T x).hom)
        refine (cancel_epi (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso (W' i).left.v) s
          (ULift.up (Discrete.mk x))).hom)).mp ?_
        simp only [Functor.map_comp]
        rw [hlegUse, hch]
        simp only [Iso.trans_hom, Category.assoc]
        erw [Iso.hom_inv_id_assoc
          ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) s (ULift.up (Discrete.mk y)))]
        erw [← Functor.map_comp_assoc]
        erw [hVarr]
        erw [← hlegCong_assoc]
        erw [Iso.hom_inv_id_assoc (EtaleSiteHom.α (leg i) (op P) sec)]
        erw [hgCong_assoc]
        erw [Iso.trans_hom, Functor.mapIso_hom]
        erw [Category.assoc]
        erw [← Functor.map_comp_assoc]
        erw [← Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso_naturality Z'.v s (dIso hcod).hom]
        erw [← Functor.map_comp_assoc]
        erw [hZarr]
        exact hgnat.symm
      · let gmap : yoneda.obj T.unop ⟶ S.obj :=
          yonedaEquiv.symm (ψ.hom.hom.app T y)
        let Pi : Scheme.{u} := (hj i).rep.pullback gmap
        let sndi : Pi ⟶ T.unop := (hj i).rep.snd gmap
        have hpoint : (inj k).hom.app T x = ψ.hom.hom.app T y := by
          have h := congrArg
            (fun mm : (W' k).left.V ⟶ S => mm.hom.app T x) (hφ k)
          simpa [y, NatTrans.comp_app] using h.symm
        have hfac : yonedaEquiv.symm x ≫ (inj k).hom = gmap := by
          rw [yonedaEquiv_symm_naturality_right]
          exact congrArg yonedaEquiv.symm hpoint
        let ι : yoneda.obj Pi ⟶ (W' k).left.V.obj :=
          yoneda.map sndi ≫ yonedaEquiv.symm x
        have hι : ι ≫ (inj k).hom = yoneda.map sndi ≫ gmap := by
          simp only [ι, Category.assoc, hfac]
        have hempty : IsEmpty Pi :=
          hdisj T y ((hj k).rep.lift ι sndi hι) (𝟙 Pi)
            (fun h => hik h.symm)
            (((hj k).rep.lift_snd ι sndi hι).trans (Category.id_comp _).symm)
        exact @Subsingleton.elim _ (@hsubempty Pi hempty _ _) _ _
    exact hd.symm.trans (heq_of_eq heqLR)

/-- Existence half of the coproduct chart from an algebraic-space coproduct: a chart over `U`
presented by an algebraic-space coproduct of the underlying algebraic spaces of the family,
whose legs over `U` are compatible with the coproduct inclusions, admits a chart map to any
chart `Z'` whose composites with the legs are prescribed chart maps out of the family. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono_exists.chart_colimit_exists"]
theorem affineSlice_chartCoproduct_exists_of_algSpaceCoproduct (X : StackInGroupoids.{u})
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (n : ℕ) (W' : Fin n → Over U)
    (S : AlgSpace.{u}) (inj : ∀ k, (W' k).left.V ⟶ S)
    (hcol : IsColimit (Cofan.mk S inj))
    (Vchart : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (leg : ∀ k, (W' k).left ⟶ Vchart) (hV : Vchart ⟶ U)
    (ψ : Vchart.V ≅ S)
    (hφ : ∀ k, EtaleSiteHom.φ (leg k) ≫ ψ.hom = inj k)
    (hleg : ∀ k, leg k ≫ hV = (W' k).hom)
    (Z' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (g : ∀ k, (W' k).left ⟶ Z') :
    ∃ h : Vchart ⟶ Z', ∀ k, leg k ≫ h = g k := by
  classical
  -- The underlying algebraic-space map out of the coproduct, transported along `ψ`.
  let θ : S ⟶ Z'.V := hcol.desc (Cofan.mk Z'.V (fun k => EtaleSiteHom.φ (g k)))
  have hθ : ∀ k, inj k ≫ θ = EtaleSiteHom.φ (g k) := fun k =>
    hcol.fac (Cofan.mk Z'.V (fun k => EtaleSiteHom.φ (g k))) ⟨k⟩
  have hφh : ∀ k, EtaleSiteHom.φ (leg k) ≫ (ψ.hom ≫ θ) = EtaleSiteHom.φ (g k) := by
    intro k
    calc EtaleSiteHom.φ (leg k) ≫ (ψ.hom ≫ θ)
        = (EtaleSiteHom.φ (leg k) ≫ ψ.hom) ≫ θ := (Category.assoc _ _ _).symm
      _ = inj k ≫ θ := by rw [hφ k]
      _ = EtaleSiteHom.φ (g k) := hθ k
  -- Pointwise isomorphisms for the chart map, with naturality and leg compatibility.
  have key : ∀ (α : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T),
        (Vchart.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
          (Z'.v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))),
      (∀ {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : Vchart.V.obj.obj T),
        (Vchart.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (X.toSchPseudofunctor.map u.toLoc).toFunctor.map (α T x).hom =
          (α T' (Vchart.V.obj.map u x)).hom ≫
            (Z'.v.app ⟨T'⟩).toFunctor.map
              (⟨by exact NatTrans.naturality_apply (ψ.hom ≫ θ).hom u x⟩ :
                (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T' (Vchart.V.obj.map u x)))) ⟶
                  (ULift.up (Discrete.mk (Z'.V.obj.map u ((ψ.hom ≫ θ).hom.app T x))))) ≫
            (Z'.v.naturality u.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x)))) →
      (∀ k (T : Scheme.{u}ᵒᵖ) (x : (W' k).left.V.obj.obj T),
        (EtaleSiteHom.α (leg k) T x).hom ≫
          (α T ((EtaleSiteHom.φ (leg k)).hom.app T x)).hom ≍
            (EtaleSiteHom.α (g k) T x).hom) →
      ∃ h : Vchart ⟶ Z', ∀ k, leg k ≫ h = g k := by
    intro α hαnat hαleg
    refine ⟨EtaleSiteHom.ofComponents (ψ.hom ≫ θ) α hαnat, fun k => ?_⟩
    apply EtaleSiteHom.ext_α
    · show EtaleSiteHom.φ (leg k) ≫ (ψ.hom ≫ θ) = EtaleSiteHom.φ (g k)
      exact hφh k
    · intro T x
      rw [EtaleSiteHom.comp_α_hom, etaleSiteHom_α_ofComponents]
      exact hαleg k T x
  classical
  have hj : ∀ k, MorphismProperty.presheaf @Etale (inj k).hom := fun k =>
    coproductIncl_presheaf_etale inj hcol k
  have hinjmono : ∀ k, Mono (inj k) := fun k =>
    affineSlice_algSpaceCoproduct_mono (fun k => (W' k).left.V) S inj hcol k
  -- Étale atlases of the summands, and their compositions with the inclusions.
  have hπ : ∀ k, Nonempty (EtalePresentation (W' k).left.V.obj) := by
    intro k
    obtain ⟨A, a, ha⟩ := (W' k).left.V.property.exists_etaleAtlas
    exact ⟨⟨A, a, ha⟩⟩
  let π : ∀ k, EtalePresentation (W' k).left.V.obj := fun k => Classical.choice (hπ k)
  haveI : MorphismProperty.IsStableUnderComposition
      (@Etale : MorphismProperty Scheme.{u}) :=
    AlgebraicGeometry.Etale.instIsMultiplicativeScheme.toIsStableUnderComposition
  haveI : (MorphismProperty.presheaf @Etale).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition
      (P := (@Etale : MorphismProperty Scheme.{u})) (F := CategoryTheory.yoneda)
  have hπa : ∀ k, MorphismProperty.presheaf @Etale ((π k).a ≫ (inj k).hom) := fun k =>
    MorphismProperty.comp_mem _ _ _ (π k).isEtaleAtlas.etale (hj k)
  have hcolU : IsColimit (Cofan.mk S (fun j : ULift.{u} (Fin n) => inj j.down)) := by
    refine Cofan.IsColimit.mk _ (fun s => ?_) (fun s => ?_) (fun s m hm => ?_)
    · exact hcol.desc (Cocone.mk s.pt
        (Discrete.natTrans fun k => s.ι.app ⟨ULift.up k.as⟩))
    · intro j
      exact hcol.fac (Cocone.mk s.pt
        (Discrete.natTrans fun k => s.ι.app ⟨ULift.up k.as⟩)) ⟨j.down⟩
    · apply hcol.uniq (Cocone.mk s.pt
        (Discrete.natTrans fun k => s.ι.app ⟨ULift.up k.as⟩)) m
      exact fun i => hm (ULift.up i.as)
  -- The characteristic map to the coproduct of terminal schemes, separating summands.
  let labelAlg : S ⟶ AlgSpace.ofScheme.obj (∐ fun _ : Fin n => ⊤_ Scheme.{u}) :=
    hcol.desc (Cofan.mk _ (fun k =>
      (AlgSpace.isTerminalOfScheme terminalIsTerminal).from _ ≫
      AlgSpace.ofScheme.map (Limits.Sigma.ι (fun _ : Fin n => ⊤_ Scheme.{u}) k)))
  have hlabel : ∀ k, inj k ≫ labelAlg =
      (AlgSpace.isTerminalOfScheme terminalIsTerminal).from _ ≫
      AlgSpace.ofScheme.map (Limits.Sigma.ι (fun _ : Fin n => ⊤_ Scheme.{u}) k) :=
    fun k => hcol.fac _ ⟨k⟩
  -- The section of the `k`-th summand over the representing pullback scheme.
  have hinjwk0 : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n),
      (inj k).hom.app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
        (((hj k).rep.fst _).app _ (𝟙 _)) =
      S.obj.map ((hj k).rep.snd _).op (ψ.hom.hom.app T x) := by
    intro T x k
    have hw := congrArg (fun φ : yoneda.obj ((hj k).rep.pullback
          (yonedaEquiv.symm (ψ.hom.hom.app T x))) ⟶ S.obj =>
        φ.app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
          (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))) ((hj k).rep.w _)
    refine hw.trans ?_
    simp only [NatTrans.comp_app, yoneda_map_app]
    rw [yonedaEquiv_symm_app]
    simp
  have hinjwk : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n)
      {Y : Scheme.{u}} (f : Y ⟶ (hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))),
      (inj k).hom.app _ ((W' k).left.V.obj.map f.op (((hj k).rep.fst _).app _ (𝟙 _))) =
      S.obj.map (f ≫ (hj k).rep.snd _).op (ψ.hom.hom.app T x) := by
    intro T x k Y f
    rw [NatTrans.naturality_apply (inj k).hom f.op _, hinjwk0 T x k]
    exact (ConcreteCategory.congr_hom (S.obj.map_comp _ _) _).symm
  -- The pulled-back point of `Vchart` is the image of the pullback section under the leg.
  have hgood : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n),
      Vchart.V.obj.map ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))).op x =
        (leg k).φ.hom.app _
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)) := by
    intro T x k
    have hψinj : Function.Injective
        (ψ.hom.hom.app (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))) := by
      apply Function.LeftInverse.injective (g := ψ.inv.hom.app _)
      intro z
      have h := congrArg (fun mm : Vchart.V ⟶ Vchart.V => mm.hom.app _ z) ψ.hom_inv_id
      exact h
    apply hψinj
    rw [NatTrans.naturality_apply ψ.hom.hom _ x, ← hinjwk0 T x k]
    exact (congrArg (fun mm : (W' k).left.V ⟶ S => mm.hom.app _ _) (hφ k)).symm
  have hgpoint : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n),
      Z'.V.obj.map ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))).op
          ((ψ.hom ≫ θ).hom.app T x) =
        (g k).φ.hom.app _
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)) := by
    intro T x k
    rw [← NatTrans.naturality_apply (ψ.hom ≫ θ).hom _ x, hgood T x k]
    exact congrArg (fun mm : (W' k).left.V ⟶ Z'.V => mm.hom.app _ _) (hφh k)
  -- The pullback schemes form an fppf cover.
  have hcover : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T),
      Sieve.ofArrows (fun k => (hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))
        (fun k => (hj k).rep.snd _) ∈ Scheme.fppfTopology T.unop := by
    intro T x
    apply Precoverage.generate_mem_toGrothendieck
    rw [show Scheme.fppfPrecoverage =
          Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) from rfl,
      Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun t => ?_, fun k => ⟨?_, ?_⟩⟩
    · obtain ⟨j, p, hp⟩ := coproductAtlas_jointlySurjective
        (fun j : ULift.{u} (Fin n) => inj j.down) hcolU (fun j => π j.down)
        (fun j => hπa j.down) (yonedaEquiv.symm (ψ.hom.hom.app T x)) t
      have hfst' : yoneda.map ((hπa j.down).rep.fst'
            (yonedaEquiv.symm (ψ.hom.hom.app T x))) =
          (hπa j.down).rep.fst _ := (hπa j.down).rep.map_fst' _
      have hi : (yoneda.map ((hπa j.down).rep.fst'
              (yonedaEquiv.symm (ψ.hom.hom.app T x))) ≫ (π j.down).a) ≫
            (inj j.down).hom =
          yoneda.map ((hπa j.down).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) ≫
            yonedaEquiv.symm (ψ.hom.hom.app T x) := by
        calc (yoneda.map ((hπa j.down).rep.fst'
                (yonedaEquiv.symm (ψ.hom.hom.app T x))) ≫ (π j.down).a) ≫
              (inj j.down).hom
            = yoneda.map ((hπa j.down).rep.fst'
                (yonedaEquiv.symm (ψ.hom.hom.app T x))) ≫
              ((π j.down).a ≫ (inj j.down).hom) := Category.assoc _ _ _
          _ = (hπa j.down).rep.fst _ ≫ ((π j.down).a ≫ (inj j.down).hom) := by
            rw [hfst']
          _ = yoneda.map ((hπa j.down).rep.snd _) ≫
              yonedaEquiv.symm (ψ.hom.hom.app T x) := (hπa j.down).rep.w _
      refine ⟨j.down, ((hj j.down).rep.lift
        (yoneda.map ((hπa j.down).rep.fst'
          (yonedaEquiv.symm (ψ.hom.hom.app T x))) ≫ (π j.down).a)
        ((hπa j.down).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) hi) p, ?_⟩
      have hl := (hj j.down).rep.lift_snd
        (yoneda.map ((hπa j.down).rep.fst'
          (yonedaEquiv.symm (ψ.hom.hom.app T x))) ≫ (π j.down).a)
        ((hπa j.down).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) hi
      rw [← Scheme.Hom.comp_apply, hl]
      exact hp
    · haveI : Etale ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) :=
        (hj k).property _ _ _ ((hj k).rep.isPullback _)
      infer_instance
    · haveI : Etale ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))) :=
        (hj k).property _ _ _ ((hj k).rep.isPullback _)
      infer_instance
  -- Distinct summands are disjoint over a test scheme.
  have hdisj : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) {Y : Scheme.{u}} {i1 i2 : Fin n}
      (f1 : Y ⟶ (hj i1).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))
      (f2 : Y ⟶ (hj i2).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))),
      i1 ≠ i2 → f1 ≫ (hj i1).rep.snd _ = f2 ≫ (hj i2).rep.snd _ → IsEmpty Y := by
    intro T x Y i1 i2 f1 f2 hne hf
    have heqS : (inj i1).hom.app _
          ((W' i1).left.V.obj.map f1.op (((hj i1).rep.fst _).app _ (𝟙 _))) =
        (inj i2).hom.app _
          ((W' i2).left.V.obj.map f2.op (((hj i2).rep.fst _).app _ (𝟙 _))) := by
      rw [hinjwk T x i1 f1, hinjwk T x i2 f2, hf]
    have hterm : ∀ {A : AlgSpace.{u}} (a : A.obj.obj (op Y)),
        ((AlgSpace.isTerminalOfScheme terminalIsTerminal).from A :
          A ⟶ AlgSpace.ofScheme.obj (⊤_ Scheme.{u})).hom.app _ a =
          terminal.from Y := fun a => terminalIsTerminal.hom_ext _ _
    have hlab : ∀ (i : Fin n)
        (a : (W' i).left.V.obj.obj (op Y)),
        labelAlg.hom.app _ ((inj i).hom.app _ a) =
          (terminal.from Y) ≫ Limits.Sigma.ι (fun _ : Fin n => ⊤_ Scheme.{u}) i := by
      intro i a
      have hh := congrArg (fun mm : (W' i).left.V ⟶
          AlgSpace.ofScheme.obj (∐ fun _ : Fin n => ⊤_ Scheme.{u}) =>
          mm.hom.app _ a) (hlabel i)
      change ((inj i ≫ labelAlg).hom).app _ a =
        (terminal.from Y) ≫ Limits.Sigma.ι (fun _ : Fin n => ⊤_ Scheme.{u}) i
      rw [hh]
      change (yoneda.map (Limits.Sigma.ι (fun _ : Fin n => ⊤_ Scheme.{u}) i)).app _
          (((AlgSpace.isTerminalOfScheme terminalIsTerminal).from _).hom.app _ a) =
        (terminal.from Y) ≫ Limits.Sigma.ι (fun _ : Fin n => ⊤_ Scheme.{u}) i
      rw [hterm a]
      rfl
    have hmap : (terminal.from Y : Y ⟶ ⊤_ Scheme.{u}) ≫
          Limits.Sigma.ι (fun _ : Fin n => ⊤_ Scheme.{u}) i1 =
        (terminal.from Y : Y ⟶ ⊤_ Scheme.{u}) ≫
          Limits.Sigma.ι (fun _ : Fin n => ⊤_ Scheme.{u}) i2 := by
      rw [← hlab i1 _, ← hlab i2 _, heqS]
    exact isEmpty_of_commSq_sigmaι_of_ne ⟨hmap⟩ hne
  -- A map into a pullback scheme is determined by its composite to `T`.
  have hmonoTk : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n)
      {Y : Scheme.{u}}
      (f1 f2 : Y ⟶ (hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))),
      f1 ≫ (hj k).rep.snd _ = f2 ≫ (hj k).rep.snd _ → f1 = f2 := by
    intro T x k Y f1 f2 hf
    have hsec : (W' k).left.V.obj.map f1.op
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)) =
        (W' k).left.V.obj.map f2.op
          (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)) := by
      have h12 : (ObjectProperty.homMk (yonedaEquiv.symm ((W' k).left.V.obj.map f1.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))) :
            AlgSpace.ofScheme.obj Y ⟶ (W' k).left.V) =
          ObjectProperty.homMk (yonedaEquiv.symm ((W' k).left.V.obj.map f2.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))) := by
        apply (hinjmono k).right_cancellation
        apply ObjectProperty.hom_ext
        ext Z' gz
        change (inj k).hom.app _
            ((W' k).left.V.obj.map gz.op ((W' k).left.V.obj.map f1.op
              (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)))) =
          (inj k).hom.app _
            ((W' k).left.V.obj.map gz.op ((W' k).left.V.obj.map f2.op
              (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))))
        rw [NatTrans.naturality_apply (inj k).hom gz.op _,
          NatTrans.naturality_apply (inj k).hom gz.op _]
        rw [hinjwk T x k f1, hinjwk T x k f2, hf]
      have hh := congrArg (fun φ : AlgSpace.ofScheme.obj Y ⟶ (W' k).left.V => φ.hom) h12
      have hh2 : yonedaEquiv.symm ((W' k).left.V.obj.map f1.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))) =
          yonedaEquiv.symm ((W' k).left.V.obj.map f2.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))) := hh
      exact yonedaEquiv.symm.injective hh2
    apply (hj k).rep.hom_ext
    · ext Z' gz
      have nat1 : ((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ f1 =
          (W' k).left.V.obj.map f1.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)) :=
        NatTrans.naturality_apply ((hj k).rep.fst
          (yonedaEquiv.symm (ψ.hom.hom.app T x))) f1.op
          (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
      have nat2 : ((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ f2 =
          (W' k).left.V.obj.map f2.op
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _)) :=
        NatTrans.naturality_apply ((hj k).rep.fst
          (yonedaEquiv.symm (ψ.hom.hom.app T x))) f2.op
          (𝟙 ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
      change (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _
          ((yoneda.obj ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))).map
            gz.op f1) =
        ((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _
          ((yoneda.obj ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))).map
            gz.op f2))
      rw [NatTrans.naturality_apply ((hj k).rep.fst
          (yonedaEquiv.symm (ψ.hom.hom.app T x))) gz.op f1,
        NatTrans.naturality_apply ((hj k).rep.fst
          (yonedaEquiv.symm (ψ.hom.hom.app T x))) gz.op f2, nat1, nat2]
      exact congrArg _ hsec
    · exact hf
  -- Over an empty scheme the fibre of `X` has unique morphisms.
  have hsubempty : ∀ {Y : Scheme.{u}} [IsEmpty Y]
      {a b : X.toSchPseudofunctor.obj ⟨op Y⟩}, Subsingleton (a ⟶ b) := by
    intro Y hY a b
    set E : Empty → Scheme.{u} := fun i => Empty.elim i with hE
    have hcov : Sieve.ofArrows E (fun i : Empty => Empty.elim i) ∈
        Scheme.fppfTopology Y := by
      show Sieve.generate (Presieve.ofArrows E (fun i : Empty => Empty.elim i)) ∈ _
      rw [Presieve.ofArrows_of_isEmpty, Sieve.generate_bot]
      exact Scheme.bot_mem_grothendieckTopology (P := @Flat ⊓ @LocallyOfFinitePresentation) Y
    have heq := Pseudofunctor.isEquivalence_toDescentData
      (F := X.toSchPseudofunctor) (f := fun i : Empty => Empty.elim i) hcov
    set T := X.toSchPseudofunctor.toDescentData (fun i : Empty => Empty.elim i) with hT
    have hsub : Subsingleton (T.obj a ⟶ T.obj b) :=
      ⟨fun φ ψ => Pseudofunctor.DescentData.hom_ext (fun i => Empty.elim i)⟩
    exact ⟨fun φ ψ => heq.faithful.map_injective (hsub.elim (T.map φ) (T.map ψ))⟩
  -- Discrete-object isomorphisms from equalities of points.
  let dIso : ∀ {A : AlgSpace.{u}} {S' : Scheme.{u}ᵒᵖ} {a b : A.obj.obj S'} (h : a = b),
      ULift.up (Discrete.mk a) ≅ ULift.up (Discrete.mk b) :=
    fun h => ⟨⟨h⟩, ⟨h.symm⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  -- The pointwise isomorphism, by descent along the pullback cover.
  have hαpoint : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T),
      ∃ αiso : (Vchart.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
          (Z'.v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))),
      ∀ k, (X.toSchPseudofunctor.map
            ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x))).op.toLoc).toFunctor.map
          αiso.hom =
        (((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
            (ULift.up (Discrete.mk x))).symm ≪≫
          (Vchart.v.app _).toFunctor.mapIso (dIso (hgood T x k)) ≪≫
          (EtaleSiteHom.α (leg k)
            (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))).symm ≪≫
          (EtaleSiteHom.α (g k)
            (op ((hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x))))
            (((hj k).rep.fst (yonedaEquiv.symm (ψ.hom.hom.app T x))).app _ (𝟙 _))) ≪≫
          (Z'.v.app _).toFunctor.mapIso (dIso (hgpoint T x k).symm) ≪≫
          ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) ((hj k).rep.snd (yonedaEquiv.symm (ψ.hom.hom.app T x)))
            (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))).hom := by
    intro T x
    set gmap : yoneda.obj T.unop ⟶ S.obj :=
      yonedaEquiv.symm (ψ.hom.hom.app T x) with hgmap
    have hcov : Sieve.ofArrows (fun k => (hj k).rep.pullback gmap)
        (fun k => (hj k).rep.snd gmap) ∈ Scheme.fppfTopology T.unop :=
      hcover T x
    have heq := Pseudofunctor.isEquivalence_toDescentData
      (F := X.toSchPseudofunctor) (f := fun k => (hj k).rep.snd gmap) hcov
    haveI := heq
    set a1 : X.toSchPseudofunctor.obj ⟨T⟩ :=
      (Vchart.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) with ha1
    set a2 : X.toSchPseudofunctor.obj ⟨T⟩ :=
      (Z'.v.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))) with ha2
    let e : ∀ k, ((X.toSchPseudofunctor.toDescentData
          (fun k => (hj k).rep.snd gmap)).obj a1).obj k ≅
        ((X.toSchPseudofunctor.toDescentData
          (fun k => (hj k).rep.snd gmap)).obj a2).obj k := fun k =>
      ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Vchart.v) ((hj k).rep.snd gmap) (ULift.up (Discrete.mk x))).symm ≪≫
        (Vchart.v.app _).toFunctor.mapIso (dIso (hgood T x k)) ≪≫
        (EtaleSiteHom.α (leg k)
          (op ((hj k).rep.pullback gmap))
          (((hj k).rep.fst gmap).app _ (𝟙 _))).symm ≪≫
        (EtaleSiteHom.α (g k)
          (op ((hj k).rep.pullback gmap))
          (((hj k).rep.fst gmap).app _ (𝟙 _))) ≪≫
        (Z'.v.app _).toFunctor.mapIso (dIso (hgpoint T x k).symm) ≪≫
        ((Stacks.CategoryTheory.Pseudofunctor.StrongTrans.pullIso Z'.v) ((hj k).rep.snd gmap)
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))))
    have hcomm : ∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ T.unop) ⦃i1 i2 : Fin n⦄
        (f1 : Y ⟶ (hj i1).rep.pullback gmap) (f2 : Y ⟶ (hj i2).rep.pullback gmap)
        (hf1 : f1 ≫ (hj i1).rep.snd gmap = q) (hf2 : f2 ≫ (hj i2).rep.snd gmap = q),
        (X.toSchPseudofunctor.map f1.op.toLoc).toFunctor.map (e i1).hom ≫
            ((X.toSchPseudofunctor.toDescentData
              (fun k => (hj k).rep.snd gmap)).obj a2).hom q f1 f2 hf1 hf2 =
          ((X.toSchPseudofunctor.toDescentData
            (fun k => (hj k).rep.snd gmap)).obj a1).hom q f1 f2 hf1 hf2 ≫
            (X.toSchPseudofunctor.map f2.op.toLoc).toFunctor.map (e i2).hom := by
      intro Y q i1 i2 f1 f2 hf1 hf2
      by_cases hi : i1 = i2
      · subst hi
        have hff : f1 = f2 := hmonoTk T x i1 f1 f2 (hf1.trans hf2.symm)
        subst hff
        rw [((X.toSchPseudofunctor.toDescentData
            (fun k => (hj k).rep.snd gmap)).obj a1).hom_self q f1 hf1,
          ((X.toSchPseudofunctor.toDescentData
            (fun k => (hj k).rep.snd gmap)).obj a2).hom_self q f1 hf1]
        simp
      · have hY : IsEmpty Y := hdisj T x f1 f2 hi (hf1.trans hf2.symm)
        exact @Subsingleton.elim _ (@hsubempty Y hY _ _) _ _
    refine ⟨(X.toSchPseudofunctor.toDescentData
      (fun k => (hj k).rep.snd gmap)).preimageIso
        (Pseudofunctor.DescentData.isoMk e hcomm), fun k => ?_⟩
    have hm : (X.toSchPseudofunctor.toDescentData
          (fun k => (hj k).rep.snd gmap)).map
        ((X.toSchPseudofunctor.toDescentData
          (fun k => (hj k).rep.snd gmap)).preimageIso
          (Pseudofunctor.DescentData.isoMk e hcomm)).hom =
        (Pseudofunctor.DescentData.isoMk e hcomm).hom := by
      rw [Functor.preimageIso_hom]
      exact Functor.map_preimage _ _
    rw [Pseudofunctor.DescentData.toDescentData_map_hom_of_eq _ hm k]
    change ((Pseudofunctor.DescentData.isoMk e hcomm).hom).hom k = (e k).hom
    rw [← Pseudofunctor.DescentData.isoApp_hom]
    exact congrArg Iso.hom (Pseudofunctor.DescentData.isoApp_isoMk e hcomm k)
  let α : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T),
      (Vchart.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (Z'.v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk ((ψ.hom ≫ θ).hom.app T x))) :=
    fun T x => Classical.choose (hαpoint T x)
  have hchar := fun T x k => Classical.choose_spec (hαpoint T x) k
  -- Sections of a summand over a scheme are determined by their images in `S`.
  have hsecEq : ∀ (k : Fin n) {Y : Scheme.{u}}
      {s1 s2 : (W' k).left.V.obj.obj (op Y)},
      (inj k).hom.app _ s1 = (inj k).hom.app _ s2 → s1 = s2 := by
    intro k Y s1 s2 h
    have h12 : (ObjectProperty.homMk (yonedaEquiv.symm s1) :
          AlgSpace.ofScheme.obj Y ⟶ (W' k).left.V) =
        ObjectProperty.homMk (yonedaEquiv.symm s2) := by
      apply (hinjmono k).right_cancellation
      apply ObjectProperty.hom_ext
      ext Z' gz
      change (inj k).hom.app _ ((W' k).left.V.obj.map gz.op s1) =
        (inj k).hom.app _ ((W' k).left.V.obj.map gz.op s2)
      rw [NatTrans.naturality_apply (inj k).hom gz.op _,
        NatTrans.naturality_apply (inj k).hom gz.op _, h]
    have hh := congrArg (fun φ : AlgSpace.ofScheme.obj Y ⟶ (W' k).left.V => φ.hom) h12
    have hh2 : yonedaEquiv.symm s1 = yonedaEquiv.symm s2 := hh
    exact yonedaEquiv.symm.injective hh2
  have hψinj : ∀ (Y' : Scheme.{u}ᵒᵖ), Function.Injective (ψ.hom.hom.app Y') := by
    intro Y'
    apply Function.LeftInverse.injective (g := ψ.inv.hom.app Y')
    intro z
    have h := congrArg (fun mm : Vchart.V ⟶ Vchart.V => mm.hom.app Y' z) ψ.hom_inv_id
    exact h
  have hxYfun : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n)
      {Y : Scheme.{u}}
      (f : Y ⟶ (hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))
      (wY : (W' k).left.V.obj.obj (op Y)),
      (inj k).hom.app _ wY =
        S.obj.map (f ≫ (hj k).rep.snd _).op (ψ.hom.hom.app T x) →
      Vchart.V.obj.map (f ≫ (hj k).rep.snd _).op x =
        (leg k).φ.hom.app _ wY := by
    intro T x k Y f wY hw
    apply hψinj
    rw [NatTrans.naturality_apply ψ.hom.hom _ x, ← hw]
    exact (congrArg (fun mm : (W' k).left.V ⟶ S => mm.hom.app _ _) (hφ k)).symm
  have hzYfun : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T) (k : Fin n)
      {Y : Scheme.{u}}
      (f : Y ⟶ (hj k).rep.pullback (yonedaEquiv.symm (ψ.hom.hom.app T x)))
      (wY : (W' k).left.V.obj.obj (op Y)),
      (inj k).hom.app _ wY =
        S.obj.map (f ≫ (hj k).rep.snd _).op (ψ.hom.hom.app T x) →
      Z'.V.obj.map (f ≫ (hj k).rep.snd _).op ((ψ.hom ≫ θ).hom.app T x) =
        (g k).φ.hom.app _ wY := by
    intro T x k Y f wY hw
    rw [← NatTrans.naturality_apply (ψ.hom ≫ θ).hom _ x, hxYfun T x k f wY hw]
    exact congrArg (fun mm : (W' k).left.V ⟶ Z'.V => mm.hom.app _ _) (hφh k)
  -- Pullback characterization of `α` along any map into a pullback scheme.
  obtain ⟨hαnat, hαleg⟩ := chartAlphaNatLeg hj hcover hdisj hsubempty hinjwk0 hinjwk hsecEq hgood hgpoint
    hxYfun hzYfun dIso α hchar hφ hφh
  exact key α hαnat hαleg

end HodgeAtoms.Stack
