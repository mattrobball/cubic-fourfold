module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.reindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vcomp_naturality_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.naturality_eqToHom_conj
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_slice_pushforward_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_comparison_component.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.restriction_pullback_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.cat_deconv
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_monoidal_contracted_product

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w u' v'

/-- The restriction comparison of forward slice transport along `g : W₀ ⟶ V` over `U`, read
off the naturality isomorphism of the quotient stack slice restriction through
`abelianQuotientStackSliceRestriction_app_toFunctor`. -/
private noncomputable def sliceNat {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) {V W₀ : Over U} (g : W₀ ⟶ V) :
    QuotientObject.pullbackFunctor J A B d g.left ⋙ fwdFunctor J A B d U W₀ ≅
      fwdFunctor J A B d U V ⋙ QuotientObject.pullbackFunctor (J.over U) (A.over U) (B.over U)
        ((J.overPullback AddCommGrpCat U).map d) g :=
  catDeconj _ _
    (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U V))
    (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U W₀))
    ((abelianQuotientStackSliceRestriction J A B d U).naturality g.op.toLoc)

/-- The comparison `sliceNat` is the identity on underlying torsor sections, read through
forward transport. -/
private theorem sliceNat_hom_apply {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B) {V W₀ : Over U} (g : W₀ ⟶ V)
    (x : sliceQuotientObjects J A B d V.left) (T : Over W₀)
    (q : ((fwdFunctor J A B d U W₀).obj
      ((QuotientObject.pullbackFunctor J A B d g.left).obj x)).torsor.sheaf.obj.obj (op T)) :
    fwdSection J A B d U V x ((Over.map g).obj T)
        (((sliceNat J U A B d g).hom.app x).toIso.hom.hom.hom.app (op T) q) =
      fwdSection J A B d U W₀ ((QuotientObject.pullbackFunctor J A B d g.left).obj x) T q := by
  refine Eq.trans ?_ (abelianQuotientStackSliceRestriction_naturality_hom_apply J A B d U g x T q)
  refine congrArg (fwdSection J A B d U V x ((Over.map g).obj T)) ?_
  rw [show sliceNat J U A B d g = catDeconj _ _
      (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U V))
      (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J A B d U W₀))
      ((abelianQuotientStackSliceRestriction J A B d U).naturality g.op.toLoc) from rfl]
  erw [catDeconj_hom_app, ContractedProduct.comp_eval, ContractedProduct.comp_eval,
    quotient_eqToHom_apply, quotient_eqToHom_apply]
  rfl

/-- The pointwise pasted square on the fibres: for one restriction arrow `g : W₀ ⟶ V` over `U`
and one object `x` over `V.left`, the comparison `θ_{W₀}` followed by the forward transport of
the restriction comparison of push-forwards on `C` and the slice comparison for `e` equals the
push-forward on `C/U` of the slice comparison for `d`, followed by the restriction comparison of
push-forwards on `C/U` and the restriction of `θ_V`. -/
private theorem generator_square {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e)
    (θ : ∀ V : Over U, (fwdFunctor J d.left d.right d.hom U V) ⋙
          (QuotientObject.slicePushforward
            ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
            ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
            (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V) ≅
        (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left) ⋙
          (fwdFunctor J e.left e.right e.hom U V))
    (hθ : ∀ (V : Over U) (x : sliceQuotientObjects J d.left d.right d.hom V.left)
        (W : Over V)
        (q : ((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.sheaf.obj.obj (op W)),
        ((θ V).hom.app x).toIso.hom.hom.hom.app (op W)
            ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                (((J.over U).overPullback AddCommGrpCat.{w} V).map
                  ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) q) =
          fwdOfSection J e.left e.right e.hom U V
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) W
            ((x.torsor.toMap
              ((abelianSheafToGrpSheaf (J.over V.left)).map
                ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
              (op (V.iteratedSliceForward.obj W))
              (fwdSection J d.left d.right d.hom U V x W q)))
    {V W₀ : Over U} (g : W₀ ⟶ V) (x : sliceQuotientObjects J d.left d.right d.hom V.left) :
    (θ W₀).hom.app ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) ≫
        (fwdFunctor J e.left e.right e.hom U W₀).map
          ((QuotientObject.restrictionPullbackComparison sq.left sq.right sq.w.symm
            g.left).hom.app x) ≫
        (sliceNat J U e.left e.right e.hom g).hom.app
          ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) =
      (QuotientObject.slicePushforward
            ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
            ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
            (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) W₀).map
          ((sliceNat J U d.left d.right d.hom g).hom.app x) ≫
        (QuotientObject.restrictionPullbackComparison
            ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
            ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
            (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w)
            g).hom.app
          ((fwdFunctor J d.left d.right d.hom U V).obj x) ≫
        (QuotientObject.pullbackFunctor (J.over U) (e.left.over U) (e.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map e.hom) g).map ((θ V).hom.app x) := by
  apply QuotientIso.ext
  apply Iso.ext
  refine Sheaf.Torsor.map_hom_ext (φ := (abelianSheafToGrpSheaf ((J.over U).over W₀)).map
      (((J.over U).overPullback AddCommGrpCat.{w} W₀).map
        ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))
    (P := ((fwdFunctor J d.left d.right d.hom U W₀).obj
      ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).torsor) ?_
  ext ⟨T⟩ q
  -- The route through `θ_{W₀}`, read through forward transport over `V`.
  have hL : fwdSection J e.left e.right e.hom U V ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) ((Over.map g).obj T)
      (((θ W₀).hom.app ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) ≫
          (fwdFunctor J e.left e.right e.hom U W₀).map
            ((QuotientObject.restrictionPullbackComparison sq.left sq.right sq.w.symm
              g.left).hom.app x) ≫
          (sliceNat J U e.left e.right e.hom g).hom.app ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x)).toIso.hom.hom.hom.app (op T)
        ((((fwdFunctor J d.left d.right d.hom U W₀).obj ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over W₀)).map (((J.over U).overPullback AddCommGrpCat.{w} W₀).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app
          (op T) q)) =
      (QuotientObject.restrictionComparisonComponent sq.left sq.right sq.w.symm g.left
          x).hom.toIso.hom.hom.hom.app (op (W₀.iteratedSliceForward.obj T))
        (fwdSection J e.left e.right e.hom U W₀ ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm W₀.left).obj ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)) T
          (((θ W₀).hom.app ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).toIso.hom.hom.hom.app (op T)
            ((((fwdFunctor J d.left d.right d.hom U W₀).obj ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over W₀)).map (((J.over U).overPullback AddCommGrpCat.{w} W₀).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app
              (op T) q))) := by
    erw [ContractedProduct.comp_eval, ContractedProduct.comp_eval]
    have s2 := fwdFunctor_map_app J e.left e.right e.hom U W₀
      ((QuotientObject.restrictionPullbackComparison sq.left sq.right sq.w.symm g.left).hom.app x) T
      (fwdSection J e.left e.right e.hom U W₀ ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm W₀.left).obj ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)) T
        (((θ W₀).hom.app ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).toIso.hom.hom.hom.app (op T)
          ((((fwdFunctor J d.left d.right d.hom U W₀).obj ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over W₀)).map (((J.over U).overPullback AddCommGrpCat.{w} W₀).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app
            (op T) q)))
    refine (sliceNat_hom_apply J U e.left e.right e.hom g
      ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) T _).trans ?_
    refine (congrArg (fwdSection J e.left e.right e.hom U W₀ _ T)
      ((congrArg (fun s => ((fwdFunctor J e.left e.right e.hom U W₀).map
          ((QuotientObject.restrictionPullbackComparison sq.left sq.right sq.w.symm g.left).hom.app x)).toIso.hom.hom.hom.app (op T) s)
        (fwdOfSection_fwdSection J e.left e.right e.hom U W₀ ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm W₀.left).obj ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)) T
          (((θ W₀).hom.app ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).toIso.hom.hom.hom.app (op T)
          ((((fwdFunctor J d.left d.right d.hom U W₀).obj ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over W₀)).map (((J.over U).overPullback AddCommGrpCat.{w} W₀).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app
            (op T) q))).symm).trans s2)).trans ?_
    exact fwdSection_fwdOfSection J e.left e.right e.hom U W₀ _ T _
  -- The comparison for `d` sends `q` to the transported section over `V`.
  have hb : ((sliceNat J U d.left d.right d.hom g).hom.app x).toIso.hom.hom.hom.app (op T) q =
      fwdOfSection J d.left d.right d.hom U V x ((Over.map g).obj T)
        (fwdSection J d.left d.right d.hom U W₀ ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) T q) := by
    rw [← sliceNat_hom_apply J U d.left d.right d.hom g x T q]
    exact (fwdOfSection_fwdSection J d.left d.right d.hom U V x ((Over.map g).obj T) _).symm
  -- Push-forward on `C/U` sends generators to generators.
  have ha : ((QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) W₀).map
        ((sliceNat J U d.left d.right d.hom g).hom.app x)).toIso.hom.hom.hom.app (op T)
        ((((fwdFunctor J d.left d.right d.hom U W₀).obj ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over W₀)).map (((J.over U).overPullback AddCommGrpCat.{w} W₀).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app
          (op T) q) =
      ((((QuotientObject.pullbackFunctor (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) g).obj
          ((fwdFunctor J d.left d.right d.hom U V).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over W₀)).map (((J.over U).overPullback AddCommGrpCat.{w} W₀).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op T)
        (((sliceNat J U d.left d.right d.hom g).hom.app x).toIso.hom.hom.hom.app (op T) q)) :=
    congrFun (congrArg (fun k => k.hom.app (op T))
      (QuotientIso.pushforwardCarrierMap_toMap
        (((J.over U).overPullback AddCommGrpCat.{w} W₀).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left))
        ((sliceNat J U d.left d.right d.hom g).hom.app x))) q
  -- The restriction comparison on `C/U` sends generators to restricted generators.
  have hc : ((QuotientObject.restrictionPullbackComparison ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) g).hom.app
        ((fwdFunctor J d.left d.right d.hom U V).obj x)).toIso.hom.hom.hom.app (op T)
        ((((QuotientObject.pullbackFunctor (J.over U) (d.left.over U) (d.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map d.hom) g).obj
          ((fwdFunctor J d.left d.right d.hom U V).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over W₀)).map (((J.over U).overPullback AddCommGrpCat.{w} W₀).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op T)
          (fwdOfSection J d.left d.right d.hom U V x ((Over.map g).obj T)
            (fwdSection J d.left d.right d.hom U W₀ ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) T q))) =
      (((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over V)).map (((J.over U).overPullback AddCommGrpCat.{w} V).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op ((Over.map g).obj T))
        (fwdOfSection J d.left d.right d.hom U V x ((Over.map g).obj T)
          (fwdSection J d.left d.right d.hom U W₀ ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) T q)) :=
    (congrFun (congrArg (fun k => k.hom.app (op T))
      (QuotientObject.restrictionComparisonComponent_toMap ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) g
        ((fwdFunctor J d.left d.right d.hom U V).obj x)))
      (fwdOfSection J d.left d.right d.hom U V x ((Over.map g).obj T)
        (fwdSection J d.left d.right d.hom U W₀ ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) T q))).trans (by rfl)
  -- The route through `θ_V`, read through forward transport over `V`.
  have hR : fwdSection J e.left e.right e.hom U V ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) ((Over.map g).obj T)
      (((QuotientObject.slicePushforward ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) W₀).map
          ((sliceNat J U d.left d.right d.hom g).hom.app x) ≫
        (QuotientObject.restrictionPullbackComparison ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) g).hom.app
          ((fwdFunctor J d.left d.right d.hom U V).obj x) ≫
        (QuotientObject.pullbackFunctor (J.over U) (e.left.over U) (e.right.over U)
          ((J.overPullback AddCommGrpCat.{w} U).map e.hom) g).map
            ((θ V).hom.app x)).toIso.hom.hom.hom.app (op T)
        ((((fwdFunctor J d.left d.right d.hom U W₀).obj ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over W₀)).map (((J.over U).overPullback AddCommGrpCat.{w} W₀).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app
          (op T) q)) =
      fwdSection J e.left e.right e.hom U V ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) ((Over.map g).obj T)
        (((θ V).hom.app x).toIso.hom.hom.hom.app (op ((Over.map g).obj T))
          ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over V)).map (((J.over U).overPullback AddCommGrpCat.{w} V).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app
            (op ((Over.map g).obj T))
            (fwdOfSection J d.left d.right d.hom U V x ((Over.map g).obj T)
              (fwdSection J d.left d.right d.hom U W₀ ((QuotientObject.pullbackFunctor J d.left d.right d.hom g.left).obj x) T q)))) := by
    erw [ContractedProduct.comp_eval, ContractedProduct.comp_eval]
    refine congrArg (fwdSection J e.left e.right e.hom U V ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) ((Over.map g).obj T)) ?_
    have hab := ha.trans (congrArg (fun s => ((((QuotientObject.pullbackFunctor (J.over U)
        (d.left.over U) (d.right.over U) ((J.overPullback AddCommGrpCat.{w} U).map d.hom) g).obj
        ((fwdFunctor J d.left d.right d.hom U V).obj x)).torsor.toMap ((abelianSheafToGrpSheaf ((J.over U).over W₀)).map (((J.over U).overPullback AddCommGrpCat.{w} W₀).map ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op T) s)) hb)
    exact congrArg (fun s => ((θ V).hom.app x).toIso.hom.hom.hom.app (op ((Over.map g).obj T)) s)
      ((congrArg (fun s => ((QuotientObject.restrictionPullbackComparison ((J.overPullback AddCommGrpCat.{w} U).map sq.left) ((J.overPullback AddCommGrpCat.{w} U).map sq.right) (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) g).hom.app
        ((fwdFunctor J d.left d.right d.hom U V).obj x)).toIso.hom.hom.hom.app (op T) s) hab).trans hc)
  have key := congrArg (fwdOfSection J e.left e.right e.hom U V ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) ((Over.map g).obj T))
    (hL.trans ((quotientPicard_slicePushforward_restriction_generator J U sq θ hθ V W₀ g x T
      q).trans hR.symm))
  exact (fwdOfSection_fwdSection J e.left e.right e.hom U V ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) ((Over.map g).obj T) _).symm.trans
    (key.trans (fwdOfSection_fwdSection J e.left e.right e.hom U V ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) ((Over.map g).obj T) _))

/-- Modification naturality for the slice push-forward comparison: for one restriction arrow
`g : W₀ ⟶ V` over `U`, the components `eqToHom ≫ θ⁻¹ ≫ eqToHom` at `V` and `W₀` of a
modification from `p` reindexed followed by `η_e` to `η_d` followed by `p_U` satisfy the
naturality equation of a modification. -/
@[blueprint "quotient_picard_slice_pushforward_naturality"]
theorem quotientPicard_slicePushforward_modificationNaturality
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C)
    [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
    [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
    [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
    [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
    {η : ∀ d : Arrow (Sheaf J AddCommGrpCat.{w}),
        ((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).Hom
          (PicardStackDiagram.ofArrow (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))
          (PicardStackDiagram.reindexTransition (Over.forget U).op (quotientPicardRestriction J d))
          (quotientPicardRestriction (J.over U)
            ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))}
    (hη : ∀ d, (η d).toStrongTrans =
      abelianQuotientStackSliceRestriction J d.left d.right d.hom U)
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e)
    {p : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
      (quotientPicardRestriction J d) (quotientPicardRestriction J e)}
    {pU : (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).Hom
      (PicardStackDiagram.ofArrow (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e))
      (quotientPicardRestriction (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d))
      (quotientPicardRestriction (J.over U)
        ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e))}
    (hp : IsAdditiveQuotientPushforward J sq p)
    (hpU : IsAdditiveQuotientPushforward (J.over U)
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.map sq) pU)
    (θ : ∀ V : Over U, (fwdFunctor J d.left d.right d.hom U V) ⋙
          (QuotientObject.slicePushforward
            ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
            ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
            (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V) ≅
        (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left) ⋙
          (fwdFunctor J e.left e.right e.hom U V))
    (hθ : ∀ (V : Over U) (x : sliceQuotientObjects J d.left d.right d.hom V.left)
        (W : Over V)
        (q : ((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.sheaf.obj.obj (op W)),
        ((θ V).hom.app x).toIso.hom.hom.hom.app (op W)
            ((((fwdFunctor J d.left d.right d.hom U V).obj x).torsor.toMap
              ((abelianSheafToGrpSheaf ((J.over U).over V)).map
                (((J.over U).overPullback AddCommGrpCat.{w} V).map
                  ((J.overPullback AddCommGrpCat.{w} U).map sq.left)))).hom.app (op W) q) =
          fwdOfSection J e.left e.right e.hom U V
            ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).obj x) W
            ((x.torsor.toMap
              ((abelianSheafToGrpSheaf (J.over V.left)).map
                ((J.overPullback AddCommGrpCat.{w} V.left).map sq.left))).hom.app
              (op (V.iteratedSliceForward.obj W))
              (fwdSection J d.left d.right d.hom U V x W q)))
    (hF : ∀ V : Over U, ((p.reindex (Over.forget U).op).comp (η e)).toStrongTrans.app ⟨op V⟩ =
      ((QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left) ⋙
        (fwdFunctor J e.left e.right e.hom U V)).toCatHom)
    (hG : ∀ V : Over U, ((η d).comp pU).toStrongTrans.app ⟨op V⟩ =
      ((fwdFunctor J d.left d.right d.hom U V) ⋙
        (QuotientObject.slicePushforward
          ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
          ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
          (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V)).toCatHom)
    {V W₀ : Over U} (g : W₀ ⟶ V) :
    Bicategory.whiskerLeft
        (((PicardStackDiagram.ofArrow J d).reindex (Over.forget U).op).diagram.map g.op.toLoc)
        (eqToHom (hF W₀) ≫ (Cat.Hom.isoMk (θ W₀).symm).hom ≫ eqToHom (hG W₀).symm) ≫
      (((η d).comp pU).toStrongTrans.naturality g.op.toLoc).hom =
    (((p.reindex (Over.forget U).op).comp (η e)).toStrongTrans.naturality g.op.toLoc).hom ≫
      Bicategory.whiskerRight
        (eqToHom (hF V) ≫ (Cat.Hom.isoMk (θ V).symm).hom ≫ eqToHom (hG V).symm)
        ((PicardStackDiagram.ofArrow (J.over U)
          ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj e)).diagram.map g.op.toLoc) := by
  -- The component functors of the four strong transformations.
  have hT : ∀ V : Over U, (p.reindex (Over.forget U).op).toStrongTrans.app ⟨op V⟩ =
      (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V.left).toCatHom := fun V =>
    (congrArg (fun τ => τ.app ⟨op V.left⟩) hp.1).trans
      (QuotientObject.MonoidalStackMorphism.trans_app _ _ _ _ _)
  have hS : ∀ (a : Arrow (Sheaf J AddCommGrpCat.{w})) (V : Over U),
      (η a).toStrongTrans.app ⟨op V⟩ = (fwdFunctor J a.left a.right a.hom U V).toCatHom :=
    fun a V => (congrArg (fun τ => τ.app ⟨op V⟩) (hη a)).trans
      (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J a.left a.right a.hom U V))
  have hTU : ∀ V : Over U, pU.toStrongTrans.app ⟨op V⟩ =
      (QuotientObject.slicePushforward
        ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
        ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
        (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) V).toCatHom :=
    fun V => (congrArg (fun τ => τ.app ⟨op V⟩) hpU.1).trans
      (QuotientObject.MonoidalStackMorphism.trans_app _ _ _ _ _)
  -- The naturality isomorphisms of the four strong transformations at `g`.
  have hα := naturality_conj_of_eq hp.1 g.left.op.toLoc (hT V) (hT W₀)
    (QuotientObject.MonoidalStackMorphism.trans_app _ _ _ _ _)
    (QuotientObject.MonoidalStackMorphism.trans_app _ _ _ _ _)
    (QuotientObject.restrictionPullbackComparison sq.left sq.right sq.w.symm g.left)
    (QuotientObject.MonoidalStackMorphism.trans_naturality _ _ _ _ g.left)
  have hβ := naturality_conj_of_eq (hη e) g.op.toLoc (hS e V) (hS e W₀)
    (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J e.left e.right e.hom U V))
    (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J e.left e.right e.hom U W₀))
    (sliceNat J U e.left e.right e.hom g) (catDeconj_spec _ _ _ _ _)
  have hα' := naturality_conj_of_eq (hη d) g.op.toLoc (hS d V) (hS d W₀)
    (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U V))
    (Cat.Hom.ext (abelianQuotientStackSliceRestriction_app_toFunctor J d.left d.right d.hom U W₀))
    (sliceNat J U d.left d.right d.hom g) (catDeconj_spec _ _ _ _ _)
  have hβ' := naturality_conj_of_eq hpU.1 g.op.toLoc (hTU V) (hTU W₀)
    (QuotientObject.MonoidalStackMorphism.trans_app _ _ _ _ _)
    (QuotientObject.MonoidalStackMorphism.trans_app _ _ _ _ _)
    (QuotientObject.restrictionPullbackComparison
      ((J.overPullback AddCommGrpCat.{w} U).map sq.left)
      ((J.overPullback AddCommGrpCat.{w} U).map sq.right)
      (((J.overPullback AddCommGrpCat.{w} U).map_commSq (CommSq.mk sq.w.symm)).w) g)
    (QuotientObject.MonoidalStackMorphism.trans_naturality _ _ _ _ g)
  exact pasted_modification_square_two (p.reindex (Over.forget U).op).toStrongTrans
    (η e).toStrongTrans (η d).toStrongTrans pU.toStrongTrans g.op.toLoc
    (hT V) (hT W₀) (hS e V) (hS e W₀) (hS d V) (hS d W₀) (hTU V) (hTU W₀) _ _ _ _
    hα hβ hα' hβ' (θ V) (θ W₀) (generator_square J U sq θ hθ g)

end HodgeAtoms.Stack
