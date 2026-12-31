module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_aut_finite_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_fibre_aut_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_point_aut_card_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_map_etale_surj_of_etale_local
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `Wloc` be an algebraic stack with a stabilizer-preserving morphism `gW : Wloc ⟶ X`,
and let `Y` be an integral closed substack of `X`. Suppose `a : U ⟶ Wloc` and
`r : Spec F ⟶ Wloc` are morphisms from schemes (with `r ≫ gW` isomorphic to a generic field point
`rY : Spec F ⟶ Y`), `s : U ⟶ Sbase` and `φ : Spec F ⟶ Sbase` form a finite scheme fibre
`S = U ×_{Sbase} Spec F`, and `T` represents `U ×_{Wloc} Spec F` with finite composite to `Spec F`
via `k : T ⟶ S`. If étale-locally on `S` the two maps to `Wloc` become isomorphic, then `k` is
finite étale surjective of constant rank `e(Y)`, and hence the fibre rank of `T` over `Spec F`
equals `e(Y)` times the fibre rank of `S` over `Spec F`. -/
theorem fiber_stabilizer_rank_mul {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (Y : IntegralClosedSubstack X)
    (Wloc : StackInGroupoids.{u}) (hWloc : IsAlgebraicStack Wloc)
    (gW : StackInGroupoids.Hom Wloc X.X) (hStab : IsStabilizerPreserving gW)
    (U Sbase : Scheme.{u}) (s : U ⟶ Sbase)
    (F : Type u) [Field F] (φ : Spec (CommRingCat.of F) ⟶ Sbase)
    (a : StackInGroupoids.Hom (schemeStack U) Wloc)
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Wloc)
    (rY : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.W.toStack)
    (hrY : Nonempty (Pseudofunctor.StrongTrans.Modification
      (rY.vcomp (Y.W.inclusionOver X).left) (r.vcomp gW)))
    (hgen : closure {StackPoints.ofScheme rY (IsLocalRing.closedPoint F)} = Set.univ)
    (R : SpaceRep a r) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space)
    (k : T ⟶ Limits.pullback s φ)
    (hkfst : yoneda.preimage (e.hom ≫ R.toSource) = k ≫ Limits.pullback.fst s φ)
    (hksnd : yoneda.preimage (e.hom ≫ R.toBase) = k ≫ Limits.pullback.snd s φ)
    [IsFinite (Limits.pullback.snd s φ)]
    [IsFinite (k ≫ Limits.pullback.snd s φ)]
    (hLocIso : ∀ x : (Limits.pullback s φ : Scheme.{u}),
      ∃ (V : Scheme.{u}) (v : V ⟶ (Limits.pullback s φ : Scheme.{u})),
        IsAffine V ∧ Etale v ∧ x ∈ Set.range v ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.fst s φ)).vcomp a)
          ((HodgeAtoms.schemeStackMap (v ≫ Limits.pullback.snd s φ)).vcomp r))) :
    (k ≫ Limits.pullback.snd s φ).finrank (IsLocalRing.closedPoint F) =
      genericStabilizerOrder X Y *
        (Limits.pullback.snd s φ).finrank (IsLocalRing.closedPoint F) := by
  classical
  -- Step 1: Transfer the finite étale automorphism scheme of `rY` on `Y` to `r` on `Wloc`.
  obtain ⟨RrY, AutF, eAutY, hFinA, hEtA⟩ := genericChart_aut_finiteEtale Y F rY
  obtain ⟨Rr, -⟩ := (hWloc.diagonal (Spec (CommRingCat.of F)) r).2.2
    (Spec (CommRingCat.of F)) r
  obtain ⟨isoRr, hRr1, hRr2⟩ := StacksBridge.isomSpace_iso_isomPointwise Rr
  obtain ⟨isoRrY, hRrY1, hRrY2⟩ := StacksBridge.isomSpace_iso_isomPointwise RrY
  obtain ⟨μr⟩ := hrY
  let ιY : StackInGroupoids.Hom Y.W.toStack X.X := (Y.W.inclusionOver X).left
  -- Natural transformation `isomPointwise r r ⟶ isomPointwise rY rY` preserving the base morphism.
  let hModIso : ∀ (Z : Scheme.{u}ᵒᵖ) (p : Z.unop ⟶ Spec (CommRingCat.of F)),
      (ιY.app ⟨Z⟩).toFunctor.obj ((rY.app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj p)) ≅
        (gW.app ⟨Z⟩).toFunctor.obj ((r.app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj p)) := fun Z p =>
    @asIso _ _ _ _ ((μr.app ⟨Z⟩).toNatTrans.app (StacksBridge.mapObj p))
      (X.X.isGroupoid Z.unop |>.all_isIso _)
  let mapIsoPt : ∀ (Z : Scheme.{u}ᵒᵖ) (p : Z.unop ⟶ Spec (CommRingCat.of F)),
      ((r.app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj p) ≅
        (r.app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj p)) →
      ((rY.app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj p) ≅
        (rY.app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj p)) := fun Z p i =>
    ((Y.W.objects.prop ⟨Z⟩).fullyFaithfulι).preimageIso
      (hModIso Z p ≪≫ (gW.app ⟨Z⟩).toFunctor.mapIso i ≪≫ (hModIso Z p).symm)
  have hmapIsoPt_hom : ∀ (Z : Scheme.{u}ᵒᵖ) (p : Z.unop ⟶ Spec (CommRingCat.of F))
      (i : (r.app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj p) ≅
        (r.app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj p)),
      (ιY.app ⟨Z⟩).toFunctor.map (mapIsoPt Z p i).hom =
        (hModIso Z p).hom ≫ (gW.app ⟨Z⟩).toFunctor.map i.hom ≫ (hModIso Z p).inv := fun Z p i =>
    ((Y.W.objects.prop ⟨Z⟩).fullyFaithfulι).map_preimage _
  let fwd : StacksBridge.isomPointwise r r ⟶ StacksBridge.isomPointwise rY rY :=
    { app := fun Z => TypeCat.ofHom fun t => ⟨t.1, mapIsoPt Z t.1 t.2⟩
      naturality := fun {Z Z'} f => by
        cases Z with | op S₁ =>
        cases Z' with | op S₂ =>
        obtain ⟨g, rfl⟩ : ∃ g : S₂ ⟶ S₁, f = g.op := ⟨f.unop, (Quiver.Hom.op_unop f).symm⟩
        refine ConcreteCategory.ext_apply fun ⟨p, i⟩ => ?_
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Iso.ext
        apply ((Y.W.objects.prop ⟨op S₂⟩).fullyFaithfulι).map_injective
        change (ιY.app ⟨op S₂⟩).toFunctor.map
            (mapIsoPt (op S₂) (g ≫ p) (StacksBridge.transpIso g i)).hom =
          (ιY.app ⟨op S₂⟩).toFunctor.map
            (StacksBridge.transpIso g (mapIsoPt (op S₁) p i)).hom
        rw [hmapIsoPt_hom]
        -- Express `appCompIso` for `vcomp` via `appCompIso` of the first factor and naturality of the second.
        have hcomp_app : ∀ {G₁ G₂ : StackInGroupoids.{u}}
            (a₁ : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) G₁)
            (b₁ : StackInGroupoids.Hom G₁ G₂),
            (StacksBridge.appCompIso (a₁.vcomp b₁) g p).hom =
              (b₁.app ⟨op S₂⟩).toFunctor.map (StacksBridge.appCompIso a₁ g p).hom ≫
                (b₁.naturality g.op.toLoc).hom.toNatTrans.app
                  ((a₁.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) ∧
            (StacksBridge.appCompIso (a₁.vcomp b₁) g p).inv =
              (b₁.naturality g.op.toLoc).inv.toNatTrans.app
                  ((a₁.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) ≫
                (b₁.app ⟨op S₂⟩).toFunctor.map (StacksBridge.appCompIso a₁ g p).inv := by
          intro G₁ G₂ a₁ b₁
          constructor
          · rw [StacksBridge.appCompIso_hom, StacksBridge.appCompIso_hom, Functor.map_comp,
              eqToHom_map]
            have hnat : ((a₁.vcomp b₁).naturality g.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj p) =
                (b₁.app ⟨op S₂⟩).toFunctor.map
                  ((a₁.naturality g.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj p)) ≫
                (b₁.naturality g.op.toLoc).hom.toNatTrans.app
                  ((a₁.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) := by
              have h0 := congrArg (fun η => η.toNatTrans.app (StacksBridge.mapObj p))
                (Oplax.StrongTrans.vcomp_naturality_hom a₁.toOplax b₁.toOplax g.op.toLoc)
              change ((a₁.toOplax.vcomp b₁.toOplax).naturality g.op.toLoc).hom.toNatTrans.app _ = _
              rw [h0]
              change 𝟙 _ ≫ ((b₁.app ⟨op S₂⟩).toFunctor.map
                ((a₁.naturality g.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj p)) ≫
                (𝟙 _ ≫ ((b₁.naturality g.op.toLoc).hom.toNatTrans.app
                  ((a₁.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) ≫ 𝟙 _))) = _
              simp only [Category.id_comp, Category.comp_id]
            rw [hnat, Category.assoc]
            rfl
          · rw [StacksBridge.appCompIso_inv, StacksBridge.appCompIso_inv, Functor.map_comp,
              eqToHom_map]
            have hnat : ((a₁.vcomp b₁).naturality g.op.toLoc).inv.toNatTrans.app (StacksBridge.mapObj p) =
                (b₁.naturality g.op.toLoc).inv.toNatTrans.app
                  ((a₁.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) ≫
                (b₁.app ⟨op S₂⟩).toFunctor.map
                  ((a₁.naturality g.op.toLoc).inv.toNatTrans.app (StacksBridge.mapObj p)) := by
              have h0 := congrArg (fun η => η.toNatTrans.app (StacksBridge.mapObj p))
                (Oplax.StrongTrans.vcomp_naturality_inv a₁.toOplax b₁.toOplax g.op.toLoc)
              change ((a₁.toOplax.vcomp b₁.toOplax).naturality g.op.toLoc).inv.toNatTrans.app _ = _
              rw [h0]
              change 𝟙 _ ≫ ((b₁.naturality g.op.toLoc).inv.toNatTrans.app
                ((a₁.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) ≫
                (𝟙 _ ≫ ((b₁.app ⟨op S₂⟩).toFunctor.map
                  ((a₁.naturality g.op.toLoc).inv.toNatTrans.app (StacksBridge.mapObj p)) ≫ 𝟙 _))) = _
              simp only [Category.id_comp, Category.comp_id]
            rw [hnat]
            exact Category.assoc _ _ _
        have hι_nat : (ιY.app ⟨op S₂⟩).toFunctor.map
              (StacksBridge.transpIso g (mapIsoPt (op S₁) p i)).hom =
            (StacksBridge.appCompIso (rY.vcomp ιY) g p).hom ≫
              (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
                ((ιY.app ⟨op S₁⟩).toFunctor.map (mapIsoPt (op S₁) p i).hom) ≫
              (StacksBridge.appCompIso (rY.vcomp ιY) g p).inv := by
          have h1 := StacksBridge.transpIso_hom (α := rY) (β := rY) g (mapIsoPt (op S₁) p i)
          rw [h1, Functor.map_comp, Functor.map_comp, (hcomp_app rY ιY).1, (hcomp_app rY ιY).2]
          have hιn : (ιY.app ⟨op S₂⟩).toFunctor.map
                ((Y.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (mapIsoPt (op S₁) p i).hom) ≫
              (ιY.naturality g.op.toLoc).hom.toNatTrans.app
                ((rY.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) =
              (ιY.naturality g.op.toLoc).hom.toNatTrans.app
                ((rY.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) ≫
              (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
                ((ιY.app ⟨op S₁⟩).toFunctor.map (mapIsoPt (op S₁) p i).hom) :=
            ((Cat.Hom.toNatIso (ιY.naturality g.op.toLoc)).hom).naturality (mapIsoPt (op S₁) p i).hom
          have hhi : (ιY.naturality g.op.toLoc).hom.toNatTrans.app
                ((rY.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) ≫
              (ιY.naturality g.op.toLoc).inv.toNatTrans.app
                ((rY.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) =
              𝟙 ((ιY.app ⟨op S₂⟩).toFunctor.obj
                ((Y.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
                  ((rY.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)))) :=
            (Cat.Hom.toNatIso (ιY.naturality g.op.toLoc)).hom_inv_id_app
              ((rY.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p))
          have hmid : (ιY.app ⟨op S₂⟩).toFunctor.map
                ((Y.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (mapIsoPt (op S₁) p i).hom) =
              (ιY.naturality g.op.toLoc).hom.toNatTrans.app
                  ((rY.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) ≫
                (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
                  ((ιY.app ⟨op S₁⟩).toFunctor.map (mapIsoPt (op S₁) p i).hom) ≫
                (ιY.naturality g.op.toLoc).inv.toNatTrans.app
                  ((rY.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) := by
            calc (ιY.app ⟨op S₂⟩).toFunctor.map
                  ((Y.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (mapIsoPt (op S₁) p i).hom)
                = (ιY.app ⟨op S₂⟩).toFunctor.map
                    ((Y.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (mapIsoPt (op S₁) p i).hom) ≫
                    ((ιY.naturality g.op.toLoc).hom.toNatTrans.app _ ≫
                      (ιY.naturality g.op.toLoc).inv.toNatTrans.app _) := by
                  rw [hhi, Category.comp_id]
              _ = ((ιY.app ⟨op S₂⟩).toFunctor.map
                    ((Y.W.toStack.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (mapIsoPt (op S₁) p i).hom) ≫
                    (ιY.naturality g.op.toLoc).hom.toNatTrans.app _) ≫
                    (ιY.naturality g.op.toLoc).inv.toNatTrans.app _ := by rw [Category.assoc]
              _ = _ := by rw [hιn, Category.assoc]
          rw [hmid]; simp only [Category.assoc]; exact (Category.assoc _ _ _).symm
        have hgW_nat : (gW.app ⟨op S₂⟩).toFunctor.map (StacksBridge.transpIso g i).hom =
            (StacksBridge.appCompIso (r.vcomp gW) g p).hom ≫
              (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
                ((gW.app ⟨op S₁⟩).toFunctor.map i.hom) ≫
              (StacksBridge.appCompIso (r.vcomp gW) g p).inv := by
          have h1 := StacksBridge.transpIso_hom (α := r) (β := r) g i
          rw [h1, Functor.map_comp, Functor.map_comp, (hcomp_app r gW).1, (hcomp_app r gW).2]
          have hgn : (gW.app ⟨op S₂⟩).toFunctor.map
                ((Wloc.toSchPseudofunctor.map g.op.toLoc).toFunctor.map i.hom) ≫
              (gW.naturality g.op.toLoc).hom.toNatTrans.app
                ((r.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) =
              (gW.naturality g.op.toLoc).hom.toNatTrans.app
                ((r.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) ≫
              (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
                ((gW.app ⟨op S₁⟩).toFunctor.map i.hom) :=
            ((Cat.Hom.toNatIso (gW.naturality g.op.toLoc)).hom).naturality i.hom
          have hhi : (gW.naturality g.op.toLoc).hom.toNatTrans.app
                ((r.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) ≫
              (gW.naturality g.op.toLoc).inv.toNatTrans.app
                ((r.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) =
              𝟙 ((gW.app ⟨op S₂⟩).toFunctor.obj
                ((Wloc.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
                  ((r.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)))) :=
            (Cat.Hom.toNatIso (gW.naturality g.op.toLoc)).hom_inv_id_app
              ((r.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p))
          have hmid : (gW.app ⟨op S₂⟩).toFunctor.map
                ((Wloc.toSchPseudofunctor.map g.op.toLoc).toFunctor.map i.hom) =
              (gW.naturality g.op.toLoc).hom.toNatTrans.app
                  ((r.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) ≫
                (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
                  ((gW.app ⟨op S₁⟩).toFunctor.map i.hom) ≫
                (gW.naturality g.op.toLoc).inv.toNatTrans.app
                  ((r.app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p)) := by
            calc (gW.app ⟨op S₂⟩).toFunctor.map
                  ((Wloc.toSchPseudofunctor.map g.op.toLoc).toFunctor.map i.hom)
                = (gW.app ⟨op S₂⟩).toFunctor.map
                    ((Wloc.toSchPseudofunctor.map g.op.toLoc).toFunctor.map i.hom) ≫
                    ((gW.naturality g.op.toLoc).hom.toNatTrans.app _ ≫
                      (gW.naturality g.op.toLoc).inv.toNatTrans.app _) := by
                  rw [hhi, Category.comp_id]
              _ = ((gW.app ⟨op S₂⟩).toFunctor.map
                    ((Wloc.toSchPseudofunctor.map g.op.toLoc).toFunctor.map i.hom) ≫
                    (gW.naturality g.op.toLoc).hom.toNatTrans.app _) ≫
                    (gW.naturality g.op.toLoc).inv.toNatTrans.app _ := by rw [Category.assoc]
              _ = _ := by rw [hgn, Category.assoc]
          rw [hmid]; simp only [Category.assoc]; exact (Category.assoc _ _ _).symm
        let μIso (Z : Scheme.{u}ᵒᵖ) (q : Z.unop ⟶ Spec (CommRingCat.of F)) :
            ((rY.vcomp ιY).app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj q) ≅
              ((r.vcomp gW).app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj q) :=
          @asIso _ _ _ _ ((μr.app ⟨Z⟩).toNatTrans.app (StacksBridge.mapObj q))
            (X.X.isGroupoid Z.unop |>.all_isIso _)
        have hμ_nat : (StacksBridge.appCompIso (rY.vcomp ιY) g p).hom ≫
              (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (μIso (op S₁) p).hom =
            (μIso (op S₂) (g ≫ p)).hom ≫
              (StacksBridge.appCompIso (r.vcomp gW) g p).hom := by
          rw [StacksBridge.appCompIso_hom, StacksBridge.appCompIso_hom]
          have h : ((rY.vcomp ιY).naturality g.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj p) ≫
                (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (μIso (op S₁) p).hom =
              (μr.app ⟨op S₂⟩).toNatTrans.app
                  (((schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
                    (StacksBridge.mapObj p)) ≫
                ((r.vcomp gW).naturality g.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj p) :=
            (congrArg (fun η => η.toNatTrans.app (StacksBridge.mapObj p))
              (μr.naturality g.op.toLoc)).symm
          have hnatEq : (μIso (op S₂) (g ≫ p)).hom ≫
                eqToHom (congrArg ((r.vcomp gW).app ⟨op S₂⟩).toFunctor.obj
                  (StacksBridge.schemeStack_map_toLoc_mapObj g.op p)).symm =
              eqToHom (congrArg ((rY.vcomp ιY).app ⟨op S₂⟩).toFunctor.obj
                  (StacksBridge.schemeStack_map_toLoc_mapObj g.op p)).symm ≫
                (μr.app ⟨op S₂⟩).toNatTrans.app
                  (((schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
                    (StacksBridge.mapObj p)) := by
            have h0 := ((μr.app ⟨op S₂⟩).toNatTrans).naturality
              (eqToHom (StacksBridge.schemeStack_map_toLoc_mapObj g.op p).symm)
            rw [eqToHom_map, eqToHom_map] at h0
            exact h0.symm
          calc (eqToHom (congrArg ((rY.vcomp ιY).app ⟨op S₂⟩).toFunctor.obj
                  (StacksBridge.schemeStack_map_toLoc_mapObj g.op p)).symm ≫
                ((rY.vcomp ιY).naturality g.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj p)) ≫
                (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (μIso (op S₁) p).hom
              = eqToHom (congrArg ((rY.vcomp ιY).app ⟨op S₂⟩).toFunctor.obj
                  (StacksBridge.schemeStack_map_toLoc_mapObj g.op p)).symm ≫
                (((rY.vcomp ιY).naturality g.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj p) ≫
                  (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (μIso (op S₁) p).hom) := by
                rw [Category.assoc]
            _ = eqToHom (congrArg ((rY.vcomp ιY).app ⟨op S₂⟩).toFunctor.obj
                  (StacksBridge.schemeStack_map_toLoc_mapObj g.op p)).symm ≫
                ((μr.app ⟨op S₂⟩).toNatTrans.app
                  (((schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
                    (StacksBridge.mapObj p)) ≫
                  ((r.vcomp gW).naturality g.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj p)) := by
                rw [h]; exact rfl
            _ = (eqToHom (congrArg ((rY.vcomp ιY).app ⟨op S₂⟩).toFunctor.obj
                  (StacksBridge.schemeStack_map_toLoc_mapObj g.op p)).symm ≫
                (μr.app ⟨op S₂⟩).toNatTrans.app
                  (((schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
                    (StacksBridge.mapObj p))) ≫
                  ((r.vcomp gW).naturality g.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj p) :=
                (Category.assoc _ _ _).symm
            _ = ((μIso (op S₂) (g ≫ p)).hom ≫
                eqToHom (congrArg ((r.vcomp gW).app ⟨op S₂⟩).toFunctor.obj
                  (StacksBridge.schemeStack_map_toLoc_mapObj g.op p)).symm) ≫
                  ((r.vcomp gW).naturality g.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj p) :=
                congrArg (· ≫ ((r.vcomp gW).naturality g.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj p))
                  hnatEq.symm
            _ = (μIso (op S₂) (g ≫ p)).hom ≫
                (eqToHom (congrArg ((r.vcomp gW).app ⟨op S₂⟩).toFunctor.obj
                  (StacksBridge.schemeStack_map_toLoc_mapObj g.op p)).symm ≫
                  ((r.vcomp gW).naturality g.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj p)) :=
                Category.assoc _ _ _
        have hμ_inv : (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (μIso (op S₁) p).inv ≫
              (StacksBridge.appCompIso (rY.vcomp ιY) g p).inv =
            (StacksBridge.appCompIso (r.vcomp gW) g p).inv ≫
              (μIso (op S₂) (g ≫ p)).inv := by
          have h1 : (μIso (op S₂) (g ≫ p)).hom ≫
              ((StacksBridge.appCompIso (r.vcomp gW) g p).hom ≫
                (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (μIso (op S₁) p).inv ≫
                (StacksBridge.appCompIso (rY.vcomp ιY) g p).inv) = 𝟙 _ := by
            rw [← Category.assoc, ← hμ_nat, Category.assoc,
              ← Category.assoc ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (μIso (op S₁) p).hom),
              ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Iso.hom_inv_id]
          calc (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (μIso (op S₁) p).inv ≫
                (StacksBridge.appCompIso (rY.vcomp ιY) g p).inv
              = ((StacksBridge.appCompIso (r.vcomp gW) g p).inv ≫
                  (StacksBridge.appCompIso (r.vcomp gW) g p).hom) ≫
                  ((X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (μIso (op S₁) p).inv ≫
                    (StacksBridge.appCompIso (rY.vcomp ιY) g p).inv) := by
                rw [Iso.inv_hom_id, Category.id_comp]
            _ = (StacksBridge.appCompIso (r.vcomp gW) g p).inv ≫
                  ((StacksBridge.appCompIso (r.vcomp gW) g p).hom ≫
                    (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (μIso (op S₁) p).inv ≫
                    (StacksBridge.appCompIso (rY.vcomp ιY) g p).inv) := Category.assoc _ _ _
            _ = (StacksBridge.appCompIso (r.vcomp gW) g p).inv ≫
                  (((μIso (op S₂) (g ≫ p)).inv ≫ (μIso (op S₂) (g ≫ p)).hom) ≫
                  ((StacksBridge.appCompIso (r.vcomp gW) g p).hom ≫
                    (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (μIso (op S₁) p).inv ≫
                    (StacksBridge.appCompIso (rY.vcomp ιY) g p).inv)) := by
                rw [Iso.inv_hom_id, Category.id_comp]
            _ = (StacksBridge.appCompIso (r.vcomp gW) g p).inv ≫
                  (μIso (op S₂) (g ≫ p)).inv := by
                rw [Category.assoc (μIso (op S₂) (g ≫ p)).inv, h1, Category.comp_id]
        let Gf := (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor
        let h1 := (μIso (op S₂) (g ≫ p)).hom
        let h1i := (μIso (op S₂) (g ≫ p)).inv
        let aR := (StacksBridge.appCompIso (r.vcomp gW) g p).hom
        let aRi := (StacksBridge.appCompIso (r.vcomp gW) g p).inv
        let aY := (StacksBridge.appCompIso (rY.vcomp ιY) g p).hom
        let aYi := (StacksBridge.appCompIso (rY.vcomp ιY) g p).inv
        let g1 : ((r.vcomp gW).app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p) ⟶
            ((r.vcomp gW).app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p) :=
          (gW.app ⟨op S₁⟩).toFunctor.map i.hom
        let g2 : ((r.vcomp gW).app ⟨op S₂⟩).toFunctor.obj (StacksBridge.mapObj (g ≫ p)) ⟶
            ((r.vcomp gW).app ⟨op S₂⟩).toFunctor.obj (StacksBridge.mapObj (g ≫ p)) :=
          (gW.app ⟨op S₂⟩).toFunctor.map (StacksBridge.transpIso g i).hom
        let f1 : ((rY.vcomp ιY).app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p) ⟶
            ((rY.vcomp ιY).app ⟨op S₁⟩).toFunctor.obj (StacksBridge.mapObj p) :=
          (ιY.app ⟨op S₁⟩).toFunctor.map (mapIsoPt (op S₁) p i).hom
        let f2 : ((rY.vcomp ιY).app ⟨op S₂⟩).toFunctor.obj (StacksBridge.mapObj (g ≫ p)) ⟶
            ((rY.vcomp ιY).app ⟨op S₂⟩).toFunctor.obj (StacksBridge.mapObj (g ≫ p)) :=
          (ιY.app ⟨op S₂⟩).toFunctor.map (StacksBridge.transpIso g (mapIsoPt (op S₁) p i)).hom
        have hgW' : g2 = aR ≫ Gf.map g1 ≫ aRi := hgW_nat
        have hι' : f2 = aY ≫ Gf.map f1 ≫ aYi := hι_nat
        have hmap' : f1 = (μIso (op S₁) p).hom ≫ g1 ≫ (μIso (op S₁) p).inv :=
          hmapIsoPt_hom (op S₁) p i
        have hμ' : aY ≫ Gf.map (μIso (op S₁) p).hom = h1 ≫ aR := hμ_nat
        have hμi' : Gf.map (μIso (op S₁) p).inv ≫ aYi = aRi ≫ h1i := hμ_inv
        change h1 ≫ g2 ≫ h1i = f2
        rw [hgW', hι', hmap', CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        simp only [Category.assoc]
        rw [← Category.assoc h1 aR, ← hμ', ← hμi', Category.assoc] }
  have hfwd_iso : IsIso fwd := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro Z
    rw [CategoryTheory.isIso_iff_bijective]
    constructor
    · rintro ⟨p₁, i₁⟩ ⟨p₂, i₂⟩ heq
      have hp : p₁ = p₂ := congrArg Sigma.fst heq
      subst hp
      refine Sigma.ext rfl (heq_of_eq ?_)
      have hi : mapIsoPt Z p₁ i₁ = mapIsoPt Z p₁ i₂ := eq_of_heq (Sigma.mk.inj heq).2
      have hmap : (gW.app ⟨Z⟩).toFunctor.map i₁.hom = (gW.app ⟨Z⟩).toFunctor.map i₂.hom := by
        have h1 := congrArg (fun j => (ιY.app ⟨Z⟩).toFunctor.map j.hom) hi
        rw [hmapIsoPt_hom, hmapIsoPt_hom] at h1
        have h2 := (Iso.cancel_iso_hom_left (hModIso Z p₁) _ _).mp h1
        exact (Iso.cancel_iso_inv_right _ _ (hModIso Z p₁)).mp h2
      have hbij := (isStabilizerPreserving_iff gW).mp hStab Z.unop
        ((r.app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj p₁))
      exact Iso.ext (hbij.1 hmap)
    · rintro ⟨p, j⟩
      have hbij := (isStabilizerPreserving_iff gW).mp hStab Z.unop
        ((r.app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj p))
      let θ : ((r.vcomp gW).app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj p) ⟶
          ((r.vcomp gW).app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj p) :=
        (hModIso Z p).inv ≫ (ιY.app ⟨Z⟩).toFunctor.map j.hom ≫ (hModIso Z p).hom
      obtain ⟨α, hα⟩ := hbij.2 θ
      let i : (r.app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj p) ≅
          (r.app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj p) :=
        @asIso _ _ _ _ α (Wloc.isGroupoid Z.unop |>.all_isIso _)
      refine ⟨⟨p, i⟩, Sigma.ext rfl (heq_of_eq (Iso.ext ?_))⟩
      apply ((Y.W.objects.prop ⟨Z⟩).fullyFaithfulι).map_injective
      change (ιY.app ⟨Z⟩).toFunctor.map (mapIsoPt Z p i).hom = (ιY.app ⟨Z⟩).toFunctor.map j.hom
      rw [hmapIsoPt_hom]
      have hα' : (gW.app ⟨Z⟩).toFunctor.map α = θ := hα
      change (hModIso Z p).hom ≫ (gW.app ⟨Z⟩).toFunctor.map α ≫ (hModIso Z p).inv = _
      rw [hα']
      change (hModIso Z p).hom ≫ ((hModIso Z p).inv ≫ (ιY.app ⟨Z⟩).toFunctor.map j.hom ≫
        (hModIso Z p).hom) ≫ (hModIso Z p).inv = _
      rw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
  have _ : IsIso fwd := hfwd_iso
  let eIsom : RrY.isomSpace ≅ Rr.isomSpace :=
    isoRrY ≪≫ (asIso fwd).symm ≪≫ isoRr.symm
  have heIsom_base : eIsom.hom ≫ Rr.isomToBase = RrY.isomToBase := by
    ext Z s
    change Rr.isomToBase.app Z (isoRr.inv.app Z ((asIso fwd).inv.app Z (isoRrY.hom.app Z s))) =
      RrY.isomToBase.app Z s
    obtain ⟨j, hj⟩ := hRrY1 Z s
    rw [hj]
    set t := (asIso fwd).inv.app Z (⟨RrY.isomToBase.app Z s, j⟩ :
      (StacksBridge.isomPointwise rY rY).obj Z) with ht
    have hf : fwd.app Z t = ⟨RrY.isomToBase.app Z s, j⟩ := by
      have h := congrArg (fun k : StacksBridge.isomPointwise rY rY ⟶ StacksBridge.isomPointwise rY rY =>
        k.app Z ⟨RrY.isomToBase.app Z s, j⟩) (asIso fwd).inv_hom_id
      exact h
    have ht1 : t.1 = RrY.isomToBase.app Z s := congrArg Sigma.fst hf
    have h2 := hRr2 Z t.1 t.2
    exact h2.trans ht1
  let eAut : yoneda.obj AutF ≅ Rr.isomSpace := eAutY ≪≫ eIsom
  have hfAut_eq : yoneda.preimage (eAut.hom ≫ Rr.isomToBase) =
      yoneda.preimage (eAutY.hom ≫ RrY.isomToBase) := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, yoneda.map_preimage]
    simp only [eAut, Iso.trans_hom, Category.assoc, heIsom_base]
  -- Step 2: Étale-local torsor descent gives `Etale k` and `Surjective k`.
  let ρ : R.space ⟶ yoneda.obj (Limits.pullback s φ) := e.inv ≫ yoneda.map k
  have hρfst : ρ ≫ yoneda.map (Limits.pullback.fst s φ) = R.toSource := by
    dsimp [ρ]
    rw [Category.assoc, ← yoneda.map_comp, ← hkfst, yoneda.map_preimage, Iso.inv_hom_id_assoc]
  have hρsnd : ρ ≫ yoneda.map (Limits.pullback.snd s φ) = R.toBase := by
    dsimp [ρ]
    rw [Category.assoc, ← yoneda.map_comp, ← hksnd, yoneda.map_preimage, Iso.inv_hom_id_assoc]
  have hLocEt : ∀ x : (Limits.pullback s φ : Scheme.{u}),
      ∃ (V : Scheme.{u}) (v : V ⟶ (Limits.pullback s φ : Scheme.{u})),
        IsAffine V ∧ Etale v ∧ x ∈ Set.range v ∧
        ∃ (Z : Scheme.{u}) (f : Z ⟶ V)
          (iso : yoneda.obj Z ≅ Limits.pullback ρ (yoneda.map v)),
          Etale f ∧ Surjective f ∧
            iso.hom ≫ Limits.pullback.snd ρ (yoneda.map v) = yoneda.map f := by
    intro x
    obtain ⟨V, v, hV, hvEt, hx, ⟨μ⟩⟩ := hLocIso x
    obtain ⟨hSurjA, iso, hiso⟩ :=
      genericChartFibre_autPullbackIso Wloc U Sbase (Spec (CommRingCat.of F)) s φ a r
        R ρ hρfst hρsnd V v μ Rr AutF eAut
    let fAut : AutF ⟶ Spec (CommRingCat.of F) := yoneda.preimage (eAut.hom ≫ Rr.isomToBase)
    have hEtA' : Etale fAut := by rw [show fAut = _ from hfAut_eq]; exact hEtA
    let ψ : V ⟶ Spec (CommRingCat.of F) := v ≫ Limits.pullback.snd s φ
    set_option backward.isDefEq.respectTransparency.types false in
    have hEtS : Etale (Limits.pullback.snd fAut ψ) :=
      MorphismProperty.pullback_snd fAut ψ hEtA'
    have hSurjS : Surjective (Limits.pullback.snd fAut ψ) := by
      constructor
      intro y
      obtain ⟨x0, hx0⟩ := hSurjA.surj (ψ y)
      obtain ⟨z, -, hz⟩ :=
        Scheme.Pullback.exists_preimage_pullback (f := fAut) (g := ψ) x0 y hx0
      exact ⟨z, hz⟩
    let iP := Limits.PreservesPullback.iso yoneda fAut ψ
    let eLoc : yoneda.obj (Limits.pullback fAut ψ) ≅ Limits.pullback ρ (yoneda.map v) :=
      iP ≪≫ iso.symm
    refine ⟨V, v, hV, hvEt, hx, Limits.pullback fAut ψ, Limits.pullback.snd fAut ψ, eLoc,
      hEtS, hSurjS, ?_⟩
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hiso, Iso.inv_hom_id_assoc]
    exact Limits.PreservesPullback.iso_hom_snd yoneda fAut ψ
  have hkmap : e.hom ≫ ρ = yoneda.map k := by
    dsimp [ρ]; rw [Iso.hom_inv_id_assoc]
  obtain ⟨hkEt, hkSurj⟩ :=
    FiniteInertiaOfSeparated.finiteSchemeMap_etaleSurj_of_etaleLocal
      R.isAlgebraicSpace ρ T e k hkmap hLocEt
  have _ : Etale k := hkEt
  have _ : Surjective k := hkSurj
  have _ : IsFinite k := IsFinite.of_comp k (Limits.pullback.snd s φ)
  -- Step 3: At every point `y : Limits.pullback s φ`, `k.finrank y = genericStabilizerOrder X Y`.
  have hrank : ∀ y : (Limits.pullback s φ : Scheme.{u}),
      k.finrank y = genericStabilizerOrder X Y := by
    intro y
    set Ω := AlgebraicClosure ↥((Limits.pullback s φ).residueField y)
    let _ : Field Ω := inferInstance
    let _ : IsAlgClosed Ω := inferInstance
    let πΩ : Spec (CommRingCat.of Ω) ⟶ Limits.pullback s φ :=
      Spec.map (CommRingCat.ofHom (algebraMap ↥((Limits.pullback s φ).residueField y) Ω)) ≫
        (Limits.pullback s φ).fromSpecResidueField y
    have hπΩ : πΩ (IsLocalRing.closedPoint Ω) = y :=
      Scheme.fromSpecResidueField_apply y _
    set uΩ : Spec (CommRingCat.of Ω) ⟶ U := πΩ ≫ Limits.pullback.fst s φ
    set ψΩ : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of F) :=
      πΩ ≫ Limits.pullback.snd s φ
    set aobj := (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
        (op (Spec (CommRingCat.of Ω)))).symm uΩ)
    set robj := (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
        (op (Spec (CommRingCat.of Ω)))).symm ψΩ)
    have hfinrank : (Limits.pullback.snd k πΩ).finrank (IsLocalRing.closedPoint Ω) =
        k.finrank y :=
      (Scheme.Hom.finrank_pullback_snd k πΩ (IsLocalRing.closedPoint Ω)).trans
        (congrArg k.finrank hπΩ)
    have hcard : Nat.card (CategoryTheory.MonoidalCategoryStruct.tensorUnit
          (Over (Spec (CommRingCat.of Ω))) ⟶
        Over.mk (Limits.pullback.snd k πΩ)) = k.finrank y :=
      (Scheme.Hom.natCard_eq_finrank_of_etale (Limits.pullback.snd k πΩ)
        (IsLocalRing.closedPoint Ω)).trans hfinrank
    have hpos : 0 < k.finrank y := by
      obtain ⟨t, ht⟩ := (AlgebraicGeometry.surjective_iff k).mp hkSurj y
      have h1 := Scheme.Hom.one_le_finrank_map k t
      rw [ht] at h1; exact h1
    -- Bijection between sections over `Spec Ω` and `aobj ≅ robj` in `Wloc(Spec Ω)`.
    have e1 : (CategoryTheory.MonoidalCategoryStruct.tensorUnit
          (Over (Spec (CommRingCat.of Ω))) ⟶ Over.mk (Limits.pullback.snd k πΩ)) ≃
        {τ : Spec (CommRingCat.of Ω) ⟶ T // τ ≫ k = πΩ} := by
      refine ⟨fun h => ⟨h.left ≫ Limits.pullback.fst k πΩ, ?_⟩,
        fun τ => Over.homMk (Limits.pullback.lift τ.1 (𝟙 (Spec (CommRingCat.of Ω)))
          (τ.2.trans (Category.id_comp πΩ).symm))
          (Limits.pullback.lift_snd τ.1 (𝟙 (Spec (CommRingCat.of Ω))) _), ?_, ?_⟩
      · have hw : h.left ≫ Limits.pullback.snd k πΩ = 𝟙 (Spec (CommRingCat.of Ω)) := h.w
        calc (h.left ≫ Limits.pullback.fst k πΩ) ≫ k
            = h.left ≫ (Limits.pullback.fst k πΩ ≫ k) := Category.assoc _ _ _
          _ = h.left ≫ (Limits.pullback.snd k πΩ ≫ πΩ) := congrArg _ Limits.pullback.condition
          _ = πΩ := by rw [← Category.assoc, hw]; exact Category.id_comp πΩ
      · intro h
        have hw : h.left ≫ Limits.pullback.snd k πΩ = 𝟙 (Spec (CommRingCat.of Ω)) := h.w
        ext; show Limits.pullback.lift (h.left ≫ Limits.pullback.fst k πΩ) _ _ = h.left
        apply Limits.pullback.hom_ext <;> simp [hw]
      · intro τ; apply Subtype.ext; simp
    have hK1 : ∀ τ : {τ : Spec (CommRingCat.of Ω) ⟶ T // τ ≫ k = πΩ},
        (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).fst =
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
            (op (Spec (CommRingCat.of Ω)))).symm uΩ ∧
        (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).snd =
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
            (op (Spec (CommRingCat.of Ω)))).symm ψΩ := by
      intro τ
      constructor
      · apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
          (op (Spec (CommRingCat.of Ω)))).injective
        rw [Equiv.apply_symm_apply, SpaceRep.objOf_eq, ← SpaceRep.toSource_app]
        have h1 : (e.hom ≫ R.toSource).app (op (Spec (CommRingCat.of Ω))) τ.1 =
            τ.1 ≫ (k ≫ Limits.pullback.fst s φ) := by
          rw [← yoneda.map_preimage (e.hom ≫ R.toSource), hkfst]; rfl
        exact h1.trans (by rw [← Category.assoc, τ.2])
      · apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
          (op (Spec (CommRingCat.of Ω)))).injective
        rw [Equiv.apply_symm_apply, ← SpaceRep.toBase_app]
        have h1 : (e.hom ≫ R.toBase).app (op (Spec (CommRingCat.of Ω))) τ.1 =
            τ.1 ≫ (k ≫ Limits.pullback.snd s φ) := by
          rw [← yoneda.map_preimage (e.hom ≫ R.toBase), hksnd]; rfl
        exact h1.trans (by rw [← Category.assoc, τ.2])
    have hK2 : ∀ θ : aobj ≅ robj,
        R.toSource.app (op (Spec (CommRingCat.of Ω)))
            (R.pointOf ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
              (op (Spec (CommRingCat.of Ω)))).symm uΩ,
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
              (op (Spec (CommRingCat.of Ω)))).symm ψΩ, θ⟩) = uΩ ∧
        R.toBase.app (op (Spec (CommRingCat.of Ω)))
            (R.pointOf ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
              (op (Spec (CommRingCat.of Ω)))).symm uΩ,
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
              (op (Spec (CommRingCat.of Ω)))).symm ψΩ, θ⟩) = ψΩ := by
      intro θ
      obtain ⟨ε⟩ := (R.pointOf_eq_iff).mp (SpaceRep.pointOf_objOf R
        (R.pointOf ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
          (op (Spec (CommRingCat.of Ω)))).symm uΩ,
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
            (op (Spec (CommRingCat.of Ω)))).symm ψΩ, θ⟩))
      exact ⟨by rw [SpaceRep.toSource_app]; exact (hom_eq (yoneda.obj U) ε.hom.fst).trans (Equiv.apply_symm_apply _ _),
        by rw [SpaceRep.toBase_app]; exact (hom_eq (yoneda.obj (Spec (CommRingCat.of F))) ε.hom.snd).trans (Equiv.apply_symm_apply _ _)⟩
    have hK3 : ∀ x : R.space.obj (op (Spec (CommRingCat.of Ω))),
        e.hom.app (op (Spec (CommRingCat.of Ω)))
          (yoneda.preimage (yonedaEquiv.symm x ≫ e.inv)) = x := by
      intro x
      apply Equiv.injective yonedaEquiv.symm
      calc yonedaEquiv.symm (e.hom.app (op (Spec (CommRingCat.of Ω)))
            (yoneda.preimage (yonedaEquiv.symm x ≫ e.inv)))
          = yoneda.map (yoneda.preimage (yonedaEquiv.symm x ≫ e.inv)) ≫ e.hom := by
            apply yonedaEquiv.injective; rw [yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
        _ = (yonedaEquiv.symm x ≫ e.inv) ≫ e.hom := by rw [yoneda.map_preimage]
        _ = yonedaEquiv.symm x := by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hK4 : ∀ τ : Spec (CommRingCat.of Ω) ⟶ T,
        yoneda.preimage (yonedaEquiv.symm (e.hom.app (op (Spec (CommRingCat.of Ω))) τ) ≫
          e.inv) = τ := by
      intro τ
      apply yoneda.map_injective; rw [yoneda.map_preimage]
      apply yonedaEquiv.injective; rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      show (e.hom ≫ e.inv).app (op (Spec (CommRingCat.of Ω))) τ = τ
      simp [Iso.hom_inv_id]
    set τOfθ : (aobj ≅ robj) → {τ : Spec (CommRingCat.of Ω) ⟶ T // τ ≫ k = πΩ} :=
      fun θ => ⟨yoneda.preimage (yonedaEquiv.symm (R.pointOf
        ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
          (op (Spec (CommRingCat.of Ω)))).symm uΩ,
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
          (op (Spec (CommRingCat.of Ω)))).symm ψΩ, θ⟩) ≫ e.inv), by
        apply Limits.pullback.hom_ext
        · apply yoneda.map_injective
          calc yoneda.map (yoneda.preimage (yonedaEquiv.symm (R.pointOf _) ≫ e.inv) ≫ k ≫
                Limits.pullback.fst s φ)
              = yonedaEquiv.symm (R.pointOf _) ≫ R.toSource := by
                rw [yoneda.map_comp, yoneda.map_preimage, ← hkfst, yoneda.map_preimage,
                  Category.assoc, Iso.inv_hom_id_assoc]
            _ = yoneda.map uΩ := by
                apply yonedaEquiv.injective; rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
                exact (hK2 θ).1
        · apply yoneda.map_injective
          calc yoneda.map (yoneda.preimage (yonedaEquiv.symm (R.pointOf _) ≫ e.inv) ≫ k ≫
                Limits.pullback.snd s φ)
              = yonedaEquiv.symm (R.pointOf _) ≫ R.toBase := by
                rw [yoneda.map_comp, yoneda.map_preimage, ← hksnd, yoneda.map_preimage,
                  Category.assoc, Iso.inv_hom_id_assoc]
            _ = yoneda.map ψΩ := by
                apply yonedaEquiv.injective; rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
                exact (hK2 θ).2⟩
    have e2 : {τ : Spec (CommRingCat.of Ω) ⟶ T // τ ≫ k = πΩ} ≃ (aobj ≅ robj) := by
      refine ⟨fun τ => ((a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
          (eqToIso (hK1 τ).1)).symm ≪≫
          (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso ≪≫
          ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso (eqToIso (hK1 τ).2)),
        τOfθ, ?_, ?_⟩
      · intro τ
        apply Subtype.ext
        have hpt : R.pointOf ⟨_, _, ((a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
              (eqToIso (hK1 τ).1)).symm ≪≫
              (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1)).iso ≪≫
              ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                (eqToIso (hK1 τ).2))⟩ =
            e.hom.app (op (Spec (CommRingCat.of Ω))) τ.1 := by
          refine ((R.pointOf_eq_iff).mpr ⟨CategoryTheory.Limits.CategoricalPullback.mkIso
            (eqToIso (hK1 τ).1.symm) (eqToIso (hK1 τ).2.symm) ?_⟩).trans
            (SpaceRep.pointOf_objOf R _)
          simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
          have h2 : ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                (eqToIso (hK1 τ).2)).hom ≫
              (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map (eqToIso (hK1 τ).2.symm).hom = 𝟙 _ :=
            ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map_comp
              (eqToHom (hK1 τ).2) (eqToHom (hK1 τ).2.symm)).symm.trans
              ((congrArg (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                (eqToHom_trans (hK1 τ).2 (hK1 τ).2.symm)).trans
                ((congrArg (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                  (eqToHom_refl _ _)).trans
                  (CategoryTheory.Functor.map_id _ _)))
          rw [h2, Category.comp_id]
          rfl
        show yoneda.preimage (yonedaEquiv.symm _ ≫ e.inv) = τ.1
        rw [hpt]
        exact hK4 τ.1
      · intro θ
        set xθ := R.pointOf ⟨(Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
          (op (Spec (CommRingCat.of Ω)))).symm uΩ,
          (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
            (op (Spec (CommRingCat.of Ω)))).symm ψΩ, θ⟩
        have hx : e.hom.app (op (Spec (CommRingCat.of Ω))) (τOfθ θ).1 = xθ := hK3 xθ
        obtain ⟨ε⟩ := (R.pointOf_eq_iff).mp (SpaceRep.pointOf_objOf R xθ)
        have hf' : (R.objOf xθ).fst =
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
              (op (Spec (CommRingCat.of Ω)))).symm uΩ := by rw [← hx]; exact (hK1 (τOfθ θ)).1
        have hs' : (R.objOf xθ).snd =
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
              (op (Spec (CommRingCat.of Ω)))).symm ψΩ := by rw [← hx]; exact (hK1 (τOfθ θ)).2
        have _ : Subsingleton ((R.objOf xθ).fst ⟶
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
              (op (Spec (CommRingCat.of Ω)))).symm uΩ) :=
          inferInstanceAs (Subsingleton
            ((show ULift.{u + 1} (Discrete (Spec (CommRingCat.of Ω) ⟶ U)) from
                (R.objOf xθ).fst).down ⟶
              (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of Ω) ⟶ U)) from
                (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
                  (op (Spec (CommRingCat.of Ω)))).symm uΩ).down))
        have _ : Subsingleton ((R.objOf xθ).snd ⟶
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
              (op (Spec (CommRingCat.of Ω)))).symm ψΩ) :=
          inferInstanceAs (Subsingleton
            ((show ULift.{u + 1} (Discrete (Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of F))) from
                (R.objOf xθ).snd).down ⟶
              (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of F))) from
                (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
                  (op (Spec (CommRingCat.of Ω)))).symm ψΩ).down))
        have hfstε : ε.hom.fst = eqToHom hf' := Subsingleton.elim _ _
        have hsndε : ε.hom.snd = eqToHom hs' := Subsingleton.elim _ _
        have hw := ε.hom.w
        rw [hfstε, hsndε] at hw
        have hε : eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj hf') ≫
              θ.hom =
            (R.objOf xθ).iso.hom ≫
              eqToHom (congrArg (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj hs') :=
          (congrArg (· ≫ θ.hom) (eqToHom_map _ hf')).symm.trans
            (hw.trans (congrArg ((R.objOf xθ).iso.hom ≫ ·) (eqToHom_map _ hs')))
        have hε2 : eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
              (hK1 (τOfθ θ)).1) ≫ θ.hom =
            (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) (τOfθ θ).1)).iso.hom ≫
              eqToHom (congrArg (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                (hK1 (τOfθ θ)).2) :=
          Eq.mp (congrArg (fun z => ∀ (hf : (R.objOf z).fst = _) (hs : (R.objOf z).snd = _),
            eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj hf) ≫ θ.hom =
              (R.objOf z).iso.hom ≫
                eqToHom (congrArg (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj hs))
            hx.symm) (fun _ _ => hε) (hK1 (τOfθ θ)).1 (hK1 (τOfθ θ)).2
        apply Iso.ext
        calc (((a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                (eqToIso (hK1 (τOfθ θ)).1)).symm ≪≫
              (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) (τOfθ θ).1)).iso ≪≫
              ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                (eqToIso (hK1 (τOfθ θ)).2))).hom
            = ((a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                (eqToIso (hK1 (τOfθ θ)).1)).inv ≫
                (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) (τOfθ θ).1)).iso.hom ≫
                ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                  (eqToIso (hK1 (τOfθ θ)).2)).hom := by
              simp only [Iso.trans_hom, Iso.symm_hom]
          _ = eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                (hK1 (τOfθ θ)).1.symm) ≫
                (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) (τOfθ θ).1)).iso.hom ≫
                eqToHom (congrArg (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                  (hK1 (τOfθ θ)).2) :=
              (congrArg (· ≫ (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) (τOfθ θ).1)).iso.hom ≫
                  ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.mapIso
                    (eqToIso (hK1 (τOfθ θ)).2)).hom)
                ((congrArg Iso.inv (eqToIso_map _ _)).trans (eqToIso.inv _))).trans
                (congrArg (eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                    (hK1 (τOfθ θ)).1.symm) ≫
                    (R.objOf (e.hom.app (op (Spec (CommRingCat.of Ω))) (τOfθ θ).1)).iso.hom ≫ ·)
                  ((congrArg Iso.hom (eqToIso_map _ _)).trans (eqToIso.hom _)))
          _ = eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                (hK1 (τOfθ θ)).1.symm) ≫
                (eqToHom (congrArg (a.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                  (hK1 (τOfθ θ)).1) ≫ θ.hom) := by rw [← hε2]
          _ = θ.hom := by
              rw [← Category.assoc, eqToHom_trans]
              exact (congrArg (· ≫ θ.hom) (eqToHom_refl _ _)).trans (Category.id_comp _)
    have hne : Nonempty (aobj ≅ robj) := by
      obtain ⟨h⟩ := (Nat.card_pos_iff.mp (hcard.symm ▸ hpos)).1
      exact ⟨e2 (e1 h)⟩
    obtain ⟨θ0⟩ := hne
    have e3 : (aobj ≅ robj) ≃ Aut robj :=
      { toFun := fun θ => .of (θ0.symm ≪≫ θ)
        invFun := fun α => θ0 ≪≫ α.asIso
        left_inv := fun θ => by ext; simp
        right_inv := fun α => by ext; simp }
    have hcard_robj : k.finrank y = Nat.card (Aut robj) := by
      rw [← hcard, Nat.card_congr (e1.trans e2), Nat.card_congr e3]
    -- Compare `Aut robj` in `Wloc(Spec Ω)` with `Aut rYobj` in `Y(Spec Ω)`.
    set rYobj := (rY.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
        (op (Spec (CommRingCat.of Ω)))).symm ψΩ)
    have hrobj_eq : robj = (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
        (StacksBridge.mapObj ψΩ) :=
      congrArg (r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
        (StacksBridge.mapObj_eq ψΩ).symm
    have hrYobj_eq : rYobj = (rY.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
        (StacksBridge.mapObj ψΩ) :=
      congrArg (rY.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
        (StacksBridge.mapObj_eq ψΩ).symm
    have e4 : Aut robj ≃ Aut rYobj :=
      { toFun := fun α => Aut.of (eqToIso hrYobj_eq ≪≫
          mapIsoPt (op (Spec (CommRingCat.of Ω))) ψΩ
            ((eqToIso hrobj_eq).symm ≪≫ α.asIso ≪≫ eqToIso hrobj_eq) ≪≫
          (eqToIso hrYobj_eq).symm)
        invFun := fun β =>
          let hbij := (isStabilizerPreserving_iff gW).mp hStab (Spec (CommRingCat.of Ω))
            ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj (StacksBridge.mapObj ψΩ))
          let θ : (gW.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj (StacksBridge.mapObj ψΩ)) ⟶
              (gW.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj (StacksBridge.mapObj ψΩ)) :=
            (hModIso (op (Spec (CommRingCat.of Ω))) ψΩ).inv ≫
            (ιY.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
              ((eqToIso hrYobj_eq).symm ≪≫ β.asIso ≪≫ eqToIso hrYobj_eq).hom ≫
            (hModIso (op (Spec (CommRingCat.of Ω))) ψΩ).hom
          Aut.of (eqToIso hrobj_eq ≪≫
            (@asIso _ _ _ _ (Classical.choose (hbij.2 θ))
              (Wloc.isGroupoid (Spec (CommRingCat.of Ω)) |>.all_isIso _)) ≪≫
            (eqToIso hrobj_eq).symm)
        left_inv := fun α => by
          apply Aut.ext
          apply Iso.ext
          have hbij := (isStabilizerPreserving_iff gW).mp hStab (Spec (CommRingCat.of Ω))
            ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj (StacksBridge.mapObj ψΩ))
          let β0 := Aut.of (eqToIso hrYobj_eq ≪≫
            mapIsoPt (op (Spec (CommRingCat.of Ω))) ψΩ
              ((eqToIso hrobj_eq).symm ≪≫ α.asIso ≪≫ eqToIso hrobj_eq) ≪≫
            (eqToIso hrYobj_eq).symm)
          let θ0' : (gW.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj (StacksBridge.mapObj ψΩ)) ⟶
              (gW.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj (StacksBridge.mapObj ψΩ)) :=
            (hModIso (op (Spec (CommRingCat.of Ω))) ψΩ).inv ≫
            (ιY.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
              ((eqToIso hrYobj_eq).symm ≪≫ β0.asIso ≪≫ eqToIso hrYobj_eq).hom ≫
            (hModIso (op (Spec (CommRingCat.of Ω))) ψΩ).hom
          change (eqToIso hrobj_eq).hom ≫ Classical.choose (hbij.2 θ0') ≫ (eqToIso hrobj_eq).inv =
            α.asIso.hom
          have hmid : Classical.choose (hbij.2 θ0') =
              ((eqToIso hrobj_eq).symm ≪≫ α.asIso ≪≫ eqToIso hrobj_eq).hom := by
            apply hbij.1
            change (gW.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                (Classical.choose (hbij.2 θ0')) = _
            have hspec : (gW.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                (Classical.choose (hbij.2 θ0')) = θ0' := Classical.choose_spec (hbij.2 θ0')
            rw [hspec]
            have hconj : ((eqToIso hrYobj_eq).symm ≪≫ β0.asIso ≪≫ eqToIso hrYobj_eq).hom =
                (mapIsoPt (op (Spec (CommRingCat.of Ω))) ψΩ
                  ((eqToIso hrobj_eq).symm ≪≫ α.asIso ≪≫ eqToIso hrobj_eq)).hom := by
              simp [β0]
            change (hModIso (op (Spec (CommRingCat.of Ω))) ψΩ).inv ≫
              (ιY.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                ((eqToIso hrYobj_eq).symm ≪≫ β0.asIso ≪≫ eqToIso hrYobj_eq).hom ≫
              (hModIso (op (Spec (CommRingCat.of Ω))) ψΩ).hom = _
            rw [hconj, hmapIsoPt_hom]
            simp [Category.assoc]
          rw [hmid]
          simp [Category.assoc]
        right_inv := fun β => by
          apply Aut.ext
          apply Iso.ext
          have hbij := (isStabilizerPreserving_iff gW).mp hStab (Spec (CommRingCat.of Ω))
            ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj (StacksBridge.mapObj ψΩ))
          let θ0' : (gW.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj (StacksBridge.mapObj ψΩ)) ⟶
              (gW.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
                ((r.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj (StacksBridge.mapObj ψΩ)) :=
            (hModIso (op (Spec (CommRingCat.of Ω))) ψΩ).inv ≫
            (ιY.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
              ((eqToIso hrYobj_eq).symm ≪≫ β.asIso ≪≫ eqToIso hrYobj_eq).hom ≫
            (hModIso (op (Spec (CommRingCat.of Ω))) ψΩ).hom
          let α0 := Aut.of (eqToIso hrobj_eq ≪≫
            (@asIso _ _ _ _ (Classical.choose (hbij.2 θ0'))
              (Wloc.isGroupoid (Spec (CommRingCat.of Ω)) |>.all_isIso _)) ≪≫
            (eqToIso hrobj_eq).symm)
          change (eqToIso hrYobj_eq).hom ≫
              (mapIsoPt (op (Spec (CommRingCat.of Ω))) ψΩ
                ((eqToIso hrobj_eq).symm ≪≫ α0.asIso ≪≫ eqToIso hrobj_eq)).hom ≫
              (eqToIso hrYobj_eq).inv = β.asIso.hom
          have hmid : (mapIsoPt (op (Spec (CommRingCat.of Ω))) ψΩ
                ((eqToIso hrobj_eq).symm ≪≫ α0.asIso ≪≫ eqToIso hrobj_eq)).hom =
              ((eqToIso hrYobj_eq).symm ≪≫ β.asIso ≪≫ eqToIso hrYobj_eq).hom := by
            apply ((Y.W.objects.prop ⟨op (Spec (CommRingCat.of Ω))⟩).fullyFaithfulι).map_injective
            change (ιY.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map _ =
              (ιY.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map _
            rw [hmapIsoPt_hom]
            have hconj : ((eqToIso hrobj_eq).symm ≪≫ α0.asIso ≪≫ eqToIso hrobj_eq).hom =
                Classical.choose (hbij.2 θ0') := by
              simp [α0]
            rw [hconj]
            change (hModIso (op (Spec (CommRingCat.of Ω))) ψΩ).hom ≫
              (gW.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map (Classical.choose (hbij.2 θ0')) ≫
              (hModIso (op (Spec (CommRingCat.of Ω))) ψΩ).inv = _
            have hspec : (gW.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                (Classical.choose (hbij.2 θ0')) = θ0' := Classical.choose_spec (hbij.2 θ0')
            rw [hspec]
            change (hModIso (op (Spec (CommRingCat.of Ω))) ψΩ).hom ≫
              ((hModIso (op (Spec (CommRingCat.of Ω))) ψΩ).inv ≫
                (ιY.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.map
                  ((eqToIso hrYobj_eq).symm ≪≫ β.asIso ≪≫ eqToIso hrYobj_eq).hom ≫
                (hModIso (op (Spec (CommRingCat.of Ω))) ψΩ).hom) ≫
              (hModIso (op (Spec (CommRingCat.of Ω))) ψΩ).inv = _
            rw [← Category.assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp,
              Category.assoc, Iso.hom_inv_id, Category.comp_id]
          rw [hmid]
          simp [Category.assoc] }
    -- Show `rYobj` represents the generic point of `Y`, so `Nat.card (Aut rYobj) = e(Y)`.
    set x0 := (rY.app ⟨op (Spec (CommRingCat.of F))⟩).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of F)))).symm
        (𝟙 (Spec (CommRingCat.of F))))
    set w := ((Y.W.toStack.toSchPseudofunctor.map ψΩ.op.toLoc).toFunctor.obj x0)
    have hiso : rYobj ≅ w := by
      have hP : ((schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor.map
          ψΩ.op.toLoc).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of F)))).symm
            (𝟙 (Spec (CommRingCat.of F)))) =
          (Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of Ω)))).symm (𝟙 _ ≫ ψΩ) :=
        rfl
      have hnat := (Cat.Hom.toNatIso (rY.naturality ψΩ.op.toLoc)).app
        ((Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of F)))).symm
          (𝟙 (Spec (CommRingCat.of F))))
      have hnat' : ((rY.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
          (((schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor.map
            ψΩ.op.toLoc).toFunctor.obj
            ((Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of F)))).symm
              (𝟙 (Spec (CommRingCat.of F)))))) ≅
          ((Y.W.toStack.toSchPseudofunctor.map ψΩ.op.toLoc).toFunctor.obj
            ((rY.app ⟨op (Spec (CommRingCat.of F))⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv (op (Spec (CommRingCat.of F)))).symm
                (𝟙 (Spec (CommRingCat.of F)))))) := hnat
      rw [hP] at hnat'
      simpa [rYobj, w, x0] using hnat'
    have hgenw : closure {StackPoints.ofObj w (IsLocalRing.closedPoint Ω)} = Set.univ := by
      have h1 : StackPoints.ofObj w (IsLocalRing.closedPoint Ω) =
          StackPoints.ofObj rYobj (IsLocalRing.closedPoint Ω) :=
        coarseGenericPoint_eq_of_iso _ _ hiso.symm _
      have h2 : rYobj =
          (((schemeStackMap ψΩ).vcomp rY).app
            ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of Ω)))
              from ⟨⟨𝟙 _⟩⟩) := by
        have h3 : ((schemeStackMap ψΩ).app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of Ω)))
                (op (Spec (CommRingCat.of Ω)))).symm (𝟙 (Spec (CommRingCat.of Ω)))) =
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
              (op (Spec (CommRingCat.of Ω)))).symm ψΩ :=
          (schemeStackMap_app_obj_point ψΩ (ψ := 𝟙 (Spec (CommRingCat.of Ω)))).trans
            (congrArg ((Pseudofunctor.ofPresheaf.objEquiv
              (P := yoneda.obj (Spec (CommRingCat.of F)))
              (op (Spec (CommRingCat.of Ω)))).symm) (Category.id_comp ψΩ))
        show (rY.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj _ =
          (rY.app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj
            (((schemeStackMap ψΩ).app ⟨op (Spec (CommRingCat.of Ω))⟩).toFunctor.obj _)
        rw [show (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of Ω)))
              from ⟨⟨𝟙 _⟩⟩) =
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of Ω)))
              (op (Spec (CommRingCat.of Ω)))).symm (𝟙 _) from rfl, h3]
      have hψpt : ψΩ (IsLocalRing.closedPoint Ω) = IsLocalRing.closedPoint F :=
        Subsingleton.elim _ _
      have h4 := (StackPoints.ofScheme_eq_ofObj ((schemeStackMap ψΩ).vcomp rY)
        (IsLocalRing.closedPoint Ω)).symm
      have h5 : StackPoints.ofScheme ((schemeStackMap ψΩ).vcomp rY) (IsLocalRing.closedPoint Ω) =
          StackPoints.ofScheme rY (ψΩ (IsLocalRing.closedPoint Ω)) := by
        rw [HodgeAtoms.schemeStackMap_def]
        exact StackPoints.ofScheme_precomp rY ψΩ _
      rw [h1, h2, h4, h5, hψpt]
      exact hgen
    obtain ⟨-, hA⟩ := genericPoint_aut_card_eq Y Ω w hgenw
    rw [hcard_robj, Nat.card_congr e4, Iso.natCard_aut_eq hiso, hA]
  exact k.finrank_comp (Limits.pullback.snd s φ) hrank (IsLocalRing.closedPoint F)

end HodgeAtoms.Stack
