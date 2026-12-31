module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated.representable.canonical_diagonal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.AtlasRelation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.Diagonal
import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_relative_diagonal_iso_equiv
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated.representable.space_representation_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import StacksFrontier.AlgebraicGeometry.Artin.ContractionLimitSpaceDescent
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.finite_equalizer_range_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.graph_closed_factor_iff
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsionSheavesCurves.ConstantComponents
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Cancellation

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- Chart-level graph step for Tag 0DUQ: after pullback along the finite flat chart cover
`L`, the graph of an étale presentation is a closed immersion (Tags 0DUQ, 0DUN). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_induced_etale_pullback_scheme_etale_space_scheme_separated_graph_closed"]
theorem wellNighAffine_coarseInduced_etale_pullbackScheme_etaleSpace_separated_graphClosed
    (W' W : StackInGroupoids.{u})
    (V' V : Scheme.{u}) (hV' : IsAffine V') (hV : IsAffine V)
    (v' : StackInGroupoids.Hom (schemeStack V') W')
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv' : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W'),
      ∃ (R : SpaceRep v' t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (hv : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W),
      ∃ (R : SpaceRep v t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (g : StackInGroupoids.Hom W' W)
    (hg_et : IsRepresentableWith (HoldsViaSome @Etale) g)
    (R : SpaceRep g v) (hR : HoldsViaSome @Etale R.toBase) :
    ∃ (π : EtalePresentation R.space),
      Etale (yoneda.preimage (π.a ≫ R.toBase)) ∧
      ∃ (RU : Scheme.{u}) (tU sU : RU ⟶ π.U)
        (hfg : tU ≫ yoneda.preimage (π.a ≫ R.toBase) =
          sU ≫ yoneda.preimage (π.a ≫ R.toBase)),
        IsPullback (yoneda.map tU) (yoneda.map sU) π.a π.a ∧
        Spaces.EtaleEquivRel sU tU ∧
        ∃ (Zchart : Scheme.{u}) (pZ : Zchart ⟶ π.U)
          (R1 : SpaceRep v' ((ofPresheafHom π.a).vcomp
            (R.bicategoricalEquivalence.hom.vcomp
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v))))
          (e1 : yoneda.obj Zchart ≅ R1.space),
          e1.hom ≫ R1.toBase = yoneda.map pZ ∧
          IsFinite pZ ∧ Flat pZ ∧ LocallyOfFinitePresentation pZ ∧ Surjective pZ ∧
          ∃ (ZV : Scheme.{u})
            (isoZV : ZV ≅ Limits.pullback
              (pZ ≫ yoneda.preimage (π.a ≫ R.toBase))
              (pZ ≫ yoneda.preimage (π.a ≫ R.toBase)))
            (L : ZV ⟶ Limits.pullback (yoneda.preimage (π.a ≫ R.toBase))
              (yoneda.preimage (π.a ≫ R.toBase))),
            L ≫ Limits.pullback.fst _ _ =
              isoZV.hom ≫ Limits.pullback.fst _ _ ≫ pZ ∧
            L ≫ Limits.pullback.snd _ _ =
              isoZV.hom ≫ Limits.pullback.snd _ _ ≫ pZ ∧
            IsFinite L ∧ Flat L ∧ LocallyOfFinitePresentation L ∧ Surjective L ∧
          ∃ (WZ : Scheme.{u}) (fstW : WZ ⟶ RU) (jZ : WZ ⟶ ZV),
            IsPullback jZ fstW L (Limits.pullback.lift tU sU hfg) ∧
            IsClosedImmersion jZ := by
  classical
  have hRcopy := hR
  obtain ⟨π, hπet⟩ : ∃ π : EtalePresentation R.space,
      Etale (yoneda.preimage (π.a ≫ R.toBase)) := hRcopy
  set gU : π.U ⟶ V := yoneda.preimage (π.a ≫ R.toBase) with hgUdef
  have hgUmap : yoneda.map gU = π.a ≫ R.toBase := yoneda.map_preimage _
  have hgUet : Etale gU := hπet
  set hr := π.isEtaleAtlas.relativelyRepresentable with hrdef
  set RU : Scheme.{u} := hr.pullback π.a with hRUdef
  set tU : RU ⟶ π.U := hr.fst' π.a with htUdef
  set sU : RU ⟶ π.U := hr.snd π.a with hsUdef
  have hpbRU : IsPullback (yoneda.map tU) (yoneda.map sU) π.a π.a := hr.isPullback' π.a
  have htg : tU ≫ gU = sU ≫ gU := by
    apply yoneda.map_injective
    calc yoneda.map (tU ≫ gU) = (yoneda.map tU ≫ π.a) ≫ R.toBase := by
          rw [Functor.map_comp, hgUmap, Category.assoc]
      _ = (yoneda.map sU ≫ π.a) ≫ R.toBase := by rw [hpbRU.w]
      _ = yoneda.map (sU ≫ gU) := by
          rw [Functor.map_comp, hgUmap, Category.assoc]
  set j : RU ⟶ Limits.pullback gU gU := Limits.pullback.lift tU sU htg with hjdef
  -- Groupoid-valuedness and the first projection `π'`.
  have hg_et_copy := hg_et
  obtain ⟨hgW', hgW, -⟩ := hg_et_copy
  set Fstack : StackInGroupoids.{u} := TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf
    ⟨R.space, R.isAlgebraicSpace.isSheaf⟩ with hFstackdef
  set π' : StackInGroupoids.Hom Fstack W' :=
    R.bicategoricalEquivalence.hom.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g v) with hπ'def
  have ha_v_fin : IsRepresentableWith
      (fun {F : SchemePresheaf.{u}} {T : Scheme.{u}} (q : F ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q) v := by
    refine ⟨fun T => (schemeStack V).isGroupoid T, hgW, fun T t => ?_⟩
    obtain ⟨R1, Z1, e1, p1, hp1eq, hp1fin, -, -, -⟩ := hv T t
    exact ⟨R1, Z1, T, p1, hp1fin, ⟨Arrow.isoMk e1 (Iso.refl _) (by
      simp only [Iso.refl_hom, Category.comp_id]
      exact hp1eq)⟩⟩
  have hπ'fin : IsRepresentableWith
      (fun {F : SchemePresheaf.{u}} {T : Scheme.{u}} (q : F ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q) π' :=
    SpaceRep.firstProjection_isRepresentableWith R hgW' ha_v_fin
  -- The chart pullback `Z` over the atlas scheme `U`.
  set tUstack : StackInGroupoids.Hom (schemeStack π.U) W' :=
    (ofPresheafHom π.a).vcomp π' with htUstackdef
  obtain ⟨R1, Z, e1, pZ, hpZeq, hpZfin, hpZflat, hpZlfp, hpZsurj⟩ := hv' π.U tUstack
  haveI : IsFinite pZ := hpZfin
  haveI : Flat pZ := hpZflat
  haveI : LocallyOfFinitePresentation pZ := hpZlfp
  haveI : Surjective pZ := hpZsurj
  set ζ : Z ⟶ V' := yoneda.preimage (e1.hom ≫ R1.toSource) with hζdef
  have hζmap : yoneda.map ζ = e1.hom ≫ R1.toSource := yoneda.map_preimage _
  set zF : yoneda.obj Z ⟶ R.space := yoneda.map pZ ≫ π.a with hzFdef
  -- The self-chart pullback `X'` and the finite map `κ : X' ⟶ V' × V'`.
  obtain ⟨R'0, X', e0, t'X, ht'Xeq, ht'Xfin, -, -, -⟩ := hv' V' v'
  haveI : IsFinite t'X := ht'Xfin
  set s'X : X' ⟶ V' := yoneda.preimage (e0.hom ≫ R'0.toSource) with hs'Xdef
  have hs'Xmap : yoneda.map s'X = e0.hom ≫ R'0.toSource := yoneda.map_preimage _
  have hs'Xfin : IsFinite (yoneda.preimage (e0.hom ≫ R'0.toSource)) := by
    have hsub : ∀ {b : Scheme.{u}ᵒᵖ} {x y : (schemeStack V').toSchPseudofunctor.obj ⟨b⟩}
        (f g : x ⟶ y), f = g := by
      intro b x y f g
      exact Discrete.hom_eq
    have hswap : ∃ R' : SpaceRep v' v', ∃ hspace : R'.space = R'0.space,
        R'.toBase = eqToHom hspace ≫ R'0.toSource := by
      let swapF : ∀ b : Scheme.{u}ᵒᵖ,
          CategoricalPullback (v'.app ⟨b⟩).toFunctor (v'.app ⟨b⟩).toFunctor ⥤
            CategoricalPullback (v'.app ⟨b⟩).toFunctor (v'.app ⟨b⟩).toFunctor := fun b =>
        { obj := fun k => ⟨k.snd, k.fst, k.iso.symm⟩
          map := fun {k₁ k₂} h =>
            ⟨h.snd, h.fst, by
              have hw := h.w
              calc (v'.app ⟨b⟩).toFunctor.map h.snd ≫ k₂.iso.inv
                  = k₁.iso.inv ≫ (k₁.iso.hom ≫ (v'.app ⟨b⟩).toFunctor.map h.snd) ≫ k₂.iso.inv := by
                    simp [Category.assoc]
                _ = k₁.iso.inv ≫ ((v'.app ⟨b⟩).toFunctor.map h.fst ≫ k₂.iso.hom) ≫ k₂.iso.inv := by
                    rw [← hw]
                _ = k₁.iso.inv ≫ (v'.app ⟨b⟩).toFunctor.map h.fst := by
                    simp [Category.assoc]⟩
          map_id := fun _ => rfl
          map_comp := fun _ _ => rfl }
      have hswap_equiv : ∀ b : Scheme.{u}ᵒᵖ, (swapF b).IsEquivalence := fun b =>
        Equivalence.isEquivalence_functor
          { functor := swapF b
            inverse := swapF b
            unitIso := NatIso.ofComponents (fun k => Iso.refl k) (fun _ => by
              refine CategoricalPullback.Hom.ext ?_ ?_ <;> apply hsub)
            counitIso := NatIso.ofComponents (fun k => Iso.refl k) (fun _ => by
              refine CategoricalPullback.Hom.ext ?_ ?_ <;> apply hsub) }
      refine ⟨{ space := R'0.space
                isAlgebraicSpace := R'0.isAlgebraicSpace
                equiv := fun b => R'0.equiv b ⋙ swapF b
                isEquivalence := ?_
                naturality := ?_ }, rfl, ?_⟩
      · intro b
        have := R'0.isEquivalence b
        have := hswap_equiv b
        infer_instance
      · intro b b' u
        let hcomm : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v' v' u ⋙ swapF b') ≅
            (swapF b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v' v' u) :=
          NatIso.ofComponents
            (fun k => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
              dsimp only [Functor.comp_obj, TauCeti.Stack.twoFiberProduct.map, swapF,
                Iso.refl_hom]
              rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id]
              simp [TauCeti.Stack.twoFiberProduct.mapIso]))
            (fun {k₁ k₂} h => by
              refine CategoricalPullback.Hom.ext ?_ ?_ <;> apply hsub)
        exact (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R'0.naturality u) (swapF b') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R'0.equiv b) hcomm ≪≫
          (Functor.associator _ _ _).symm
      · ext b x
        simp only [eqToHom_refl, Category.id_comp]
        change (SpaceRep.toBase _).app b x = R'0.toSource.app b x
        rw [SpaceRep.toBase_app, SpaceRep.toSource_app, SpaceRep.objOf_eq]
        rfl
    obtain ⟨Rswap, hspace, hswapBase⟩ := hswap
    obtain ⟨R2, X2, e2, p2, hp2eq, hp2fin, -, -, -⟩ := hv' V' v'
    haveI : IsFinite p2 := hp2fin
    obtain ⟨φ, hφ⟩ := spaceRep_space_iso Rswap R2
    set i : yoneda.obj X' ≅ yoneda.obj X2 :=
      e0 ≪≫ eqToIso hspace.symm ≪≫ φ ≪≫ e2.symm with hidef
    have hs'eq : yoneda.preimage (e0.hom ≫ R'0.toSource) =
        (yoneda.preimage i.hom) ≫ p2 := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage]
      have e2inv : e2.inv ≫ yoneda.map p2 = R2.toBase := by
        rw [← hp2eq]; simp [Category.assoc]
      simp only [hidef, Iso.trans_hom, Iso.symm_hom, Category.assoc]
      rw [e2inv, hφ, hswapBase]
      simp [Category.assoc]
    haveI : IsIso (yoneda.preimage i.hom) := ⟨⟨yoneda.preimage i.inv, by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage,
        yoneda.map_preimage, i.hom_inv_id, yoneda.map_id], by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage,
        yoneda.map_preimage, i.inv_hom_id, yoneda.map_id]⟩⟩
    rw [hs'eq]
    infer_instance
  haveI : IsFinite s'X := hs'Xfin
  haveI : IsAffine V' := hV'
  set κ : X' ⟶ Limits.prod V' V' := Limits.prod.lift s'X t'X with hκdef
  have hκfin : IsFinite κ := by
    haveI : IsAffine (Limits.prod V' V') := by
      let X : Over (⊤_ Scheme.{u}) := Over.mk (Limits.terminal.from V')
      haveI : IsAffine X.left := inferInstanceAs (IsAffine V')
      haveI : IsAffine (X ⨯ X).left := Stacks.AlgebraicGeometry.isAffine_prod_left X X
      exact IsAffine.of_isIso
        ((Over.prodLeftIsoPullback X X) ≪≫ (prodIsoPullback V' V').symm).inv
    haveI : IsAffine X' := isAffine_of_isAffineHom t'X
    haveI : IsSeparated ((Limits.prod.snd : Limits.prod V' V' ⟶ V') ≫
        Limits.terminal.from V') := by
      have hterm : (Limits.prod.snd : Limits.prod V' V' ⟶ V') ≫ Limits.terminal.from V' =
          Limits.terminal.from (Limits.prod V' V') :=
        Subsingleton.elim _ _
      rw [hterm]; infer_instance
    haveI : IsSeparated (Limits.prod.snd : Limits.prod V' V' ⟶ V') :=
      IsSeparated.of_comp (Limits.prod.snd : Limits.prod V' V' ⟶ V')
        (Limits.terminal.from V')
    have hprop : IsProper (Limits.prod.lift s'X t'X) := by
      haveI : IsProper (Limits.prod.lift s'X t'X ≫ (Limits.prod.snd : Limits.prod V' V' ⟶ V')) := by
        rw [Limits.prod.lift_snd]; infer_instance
      exact IsProper.of_comp (Limits.prod.lift s'X t'X)
        (Limits.prod.snd : Limits.prod V' V' ⟶ V')
    haveI : IsAffineHom (Limits.prod.lift s'X t'X ≫ (Limits.prod.snd : Limits.prod V' V' ⟶ V')) := by
      rw [Limits.prod.lift_snd]; infer_instance
    have haff : IsAffineHom (Limits.prod.lift s'X t'X) :=
      IsAffineHom.of_comp (Limits.prod.lift s'X t'X) (Limits.prod.snd : Limits.prod V' V' ⟶ V')
    exact IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hprop, haff⟩
  haveI : IsFinite κ := hκfin
  -- The finite cover `L : Z ×_V Z ⟶ U ×_V U` and the chart self-pullback `PV`.
  set ZV : Scheme.{u} := Limits.pullback (pZ ≫ gU) (pZ ≫ gU) with hZVdef
  set L : ZV ⟶ Limits.pullback gU gU :=
    Limits.pullback.lift (Limits.pullback.fst _ _ ≫ pZ) (Limits.pullback.snd _ _ ≫ pZ)
      (by rw [Category.assoc, Category.assoc, Limits.pullback.condition]) with hLdef
  set PV : Scheme.{u} := Limits.pullback
    (Limits.prod.lift (Limits.pullback.fst (pZ ≫ gU) (pZ ≫ gU) ≫ ζ)
      (Limits.pullback.snd (pZ ≫ gU) (pZ ≫ gU) ≫ ζ)) κ with hPVdef
  have hPVfin : IsFinite (Limits.pullback.fst
      (Limits.prod.lift (Limits.pullback.fst (pZ ≫ gU) (pZ ≫ gU) ≫ ζ)
        (Limits.pullback.snd (pZ ≫ gU) (pZ ≫ gU) ≫ ζ)) κ) := by infer_instance
  -- Chart components of points of `PV`.
  set z1map : PV ⟶ Z := Limits.pullback.fst _ κ ≫
    Limits.pullback.fst (pZ ≫ gU) (pZ ≫ gU) with hz1mapdef
  set z2map : PV ⟶ Z := Limits.pullback.fst _ κ ≫
    Limits.pullback.snd (pZ ≫ gU) (pZ ≫ gU) with hz2mapdef
  set ζ1 : PV ⟶ V' := z1map ≫ ζ with hζ1def
  set ζ2 : PV ⟶ V' := z2map ≫ ζ with hζ2def
  have hcondPV : Limits.pullback.fst
      (Limits.prod.lift (Limits.pullback.fst (pZ ≫ gU) (pZ ≫ gU) ≫ ζ)
        (Limits.pullback.snd (pZ ≫ gU) (pZ ≫ gU) ≫ ζ)) κ ≫
      (Limits.prod.lift (Limits.pullback.fst (pZ ≫ gU) (pZ ≫ gU) ≫ ζ)
        (Limits.pullback.snd (pZ ≫ gU) (pZ ≫ gU) ≫ ζ)) =
      Limits.pullback.snd _ κ ≫ κ := Limits.pullback.condition
  have hζ1eq : ζ1 = Limits.pullback.snd _ κ ≫ s'X := by
    have h := congrArg (· ≫ Limits.prod.fst) hcondPV
    simpa only [hζ1def, hz1mapdef, hκdef, Category.assoc, Limits.prod.lift_fst] using h
  have hζ2eq : ζ2 = Limits.pullback.snd _ κ ≫ t'X := by
    have h := congrArg (· ≫ Limits.prod.snd) hcondPV
    simpa only [hζ2def, hz2mapdef, hκdef, Category.assoc, Limits.prod.lift_snd] using h
  -- Closedness of the base-changed graph. The graph `j` is etale and mono,
  -- hence an open immersion; so is its base change along `L`. By
  -- `graphClosed_factor_iff`, a map to `ZV` factors through the base-changed
  -- graph iff it lifts to `PV` equalizing the two sections of a finite cover,
  -- so the ranges of the base-changed graph and of the equalizer composite
  -- agree; the latter range is closed by `finiteEqualizer_range_isClosed`.
  set pV : PV ⟶ ZV := Limits.pullback.fst _ κ with hpVdef
  obtain ⟨U0, φ, hφfin, g₁, g₂, hg₁, hg₂, hiff⟩ :=
    graphClosed_factor_iff W' W V' V v' v g R π' hπ'fin π tUstack htUstackdef RU tU sU
      hpbRU gU hgUmap Z pZ R1 e1 hpZeq X' R'0 e0 t'X ht'Xeq ZV
      (Limits.pullback.fst (pZ ≫ gU) (pZ ≫ gU)) (Limits.pullback.snd (pZ ≫ gU) (pZ ≫ gU))
      (IsPullback.of_isLimit' ⟨Limits.pullback.condition⟩ (Limits.pullbackIsPullback _ _))
      L (by rw [hLdef]; exact Limits.pullback.lift_fst _ _ _)
      (by rw [hLdef]; exact Limits.pullback.lift_snd _ _ _)
      j (by rw [hjdef]; exact Limits.pullback.lift_fst _ _ _)
      (by rw [hjdef]; exact Limits.pullback.lift_snd _ _ _)
      PV pV z1map z2map (Limits.pullback.snd _ κ)
      (by rw [hz1mapdef]) (by rw [hz2mapdef]) hζ1eq hζ2eq
      (IsPullback.of_isLimit' ⟨Limits.pullback.condition⟩ (Limits.pullbackIsPullback _ _))
  have hfinrange : IsClosed
      (Set.range ⇑(Limits.equalizer.ι g₁ g₂ ≫ pV)) :=
    finiteEqualizer_range_isClosed pV (by rw [hpVdef]; exact hPVfin) φ hφfin g₁ g₂ hg₁ hg₂
  have hrange_eq : Set.range ⇑(Limits.pullback.fst L j) =
      Set.range ⇑(Limits.equalizer.ι g₁ g₂ ≫ pV) := by
    apply Set.Subset.antisymm
    · rintro y ⟨x, hx⟩
      obtain ⟨s, hs, heq⟩ := (hiff (Limits.pullback L j) (Limits.pullback.fst L j)).mp
        ⟨𝟙 _, Category.id_comp _⟩
      have htι : Limits.equalizer.lift s heq ≫ Limits.equalizer.ι g₁ g₂ = s :=
        Limits.equalizer.lift_ι s heq
      refine ⟨Limits.equalizer.lift s heq x, ?_⟩
      rw [Scheme.Hom.comp_apply,
        ← Scheme.Hom.comp_apply (Limits.equalizer.lift s heq) (Limits.equalizer.ι g₁ g₂),
        htι, ← Scheme.Hom.comp_apply s pV, hs]
      exact hx
    · rintro y ⟨x, hx⟩
      obtain ⟨a, ha⟩ := (hiff (Limits.equalizer g₁ g₂)
        (Limits.equalizer.ι g₁ g₂ ≫ pV)).mpr
        ⟨Limits.equalizer.ι g₁ g₂, rfl, Limits.equalizer.condition g₁ g₂⟩
      refine ⟨a x, ?_⟩
      rw [← Scheme.Hom.comp_apply a (Limits.pullback.fst L j), ha]
      exact hx
  haveI : Etale gU := hgUet
  have hsUet : Etale sU := π.isEtaleAtlas.etale_snd π.a
  haveI : Etale (Limits.pullback.snd gU gU) := by infer_instance
  haveI : Etale (j ≫ Limits.pullback.snd gU gU) := by
    rw [hjdef, Limits.pullback.lift_snd]
    exact hsUet
  haveI : Etale j :=
    Stacks.AlgebraicGeometry.Etale.of_comp_right j (Limits.pullback.snd gU gU)
  haveI : Mono j := by
    refine ⟨fun {S} x y hxy => ?_⟩
    have h1 : x ≫ tU = y ≫ tU := by
      calc x ≫ tU = (x ≫ j) ≫ Limits.pullback.fst gU gU := by
            rw [hjdef]; simp [Category.assoc]
        _ = (y ≫ j) ≫ Limits.pullback.fst gU gU := by rw [hxy]
        _ = y ≫ tU := by rw [hjdef]; simp [Category.assoc]
    have h2 : x ≫ sU = y ≫ sU := by
      calc x ≫ sU = (x ≫ j) ≫ Limits.pullback.snd gU gU := by
            rw [hjdef]; simp [Category.assoc]
        _ = (y ≫ j) ≫ Limits.pullback.snd gU gU := by rw [hxy]
        _ = y ≫ sU := by rw [hjdef]; simp [Category.assoc]
    apply yoneda.map_injective
    refine hpbRU.hom_ext ?_ ?_
    · rw [← Functor.map_comp, ← Functor.map_comp, h1]
    · rw [← Functor.map_comp, ← Functor.map_comp, h2]
  haveI : IsOpenImmersion j := IsOpenImmersion.of_flat_of_mono j
  have hsqZj : IsPullback (Limits.pullback.fst L j) (Limits.pullback.snd L j) L j :=
    IsPullback.of_isLimit' ⟨Limits.pullback.condition⟩ (Limits.pullbackIsPullback L j)
  haveI : IsOpenImmersion (Limits.pullback.fst L j) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hsqZj.flip inferInstance
  have hjZclosed : IsClosedImmersion (Limits.pullback.fst L j) :=
    Stacks.EtaleCohomology.isClosedImmersion_of_isOpenImmersion_of_isClosed _
      (by rw [hrange_eq]; exact hfinrange)
  have hrel' : Spaces.EtaleEquivRel sU tU :=
    Spaces.EtaleEquivRel.of_etaleAtlas π.isEtaleAtlas
  -- Factor `L` through two pullback squares over `pZ` (base changes of `pZ`).
  set P1' : Scheme.{u} := Limits.pullback gU (pZ ≫ gU) with hP1'def
  set m1' : ZV ⟶ P1' := Limits.pullback.lift
    (Limits.pullback.fst (pZ ≫ gU) (pZ ≫ gU) ≫ pZ)
    (Limits.pullback.snd (pZ ≫ gU) (pZ ≫ gU)) (by
      rw [Category.assoc]; exact Limits.pullback.condition) with hm1'def
  have hsq1 : IsPullback (Limits.pullback.fst (pZ ≫ gU) (pZ ≫ gU)) m1' pZ
      (Limits.pullback.fst gU (pZ ≫ gU)) := by
    refine ⟨by simp [hm1'def], ?_⟩
    refine ⟨PullbackCone.IsLimit.mk ?_ (fun s => ?_) (fun s => ?_)
      (fun s => ?_) (fun s j hj1 hj2 => ?_)⟩
    · show Limits.pullback.fst (pZ ≫ gU) (pZ ≫ gU) ≫ pZ =
        m1' ≫ Limits.pullback.fst gU (pZ ≫ gU)
      rw [hm1'def, Limits.pullback.lift_fst]
    · exact Limits.pullback.lift s.fst (s.snd ≫ Limits.pullback.snd gU (pZ ≫ gU)) (by
        have hw := congrArg (· ≫ gU) s.condition
        simp only [Category.assoc] at hw ⊢
        rw [hw, Limits.pullback.condition])
    · simp
    · apply Limits.pullback.hom_ext <;> simp [hm1'def, Category.assoc, s.condition]
    · apply Limits.pullback.hom_ext
      · simpa using hj1
      · have h2 : j ≫ Limits.pullback.snd (pZ ≫ gU) (pZ ≫ gU) =
            s.snd ≫ Limits.pullback.snd gU (pZ ≫ gU) := by
          rw [← hj2]; simp [hm1'def, Category.assoc]
        simpa using h2
  set P1'' : Scheme.{u} := Limits.pullback (pZ ≫ gU) gU with hP1''def
  set m2'' : P1'' ⟶ Limits.pullback gU gU := Limits.pullback.lift
    (Limits.pullback.fst (pZ ≫ gU) gU ≫ pZ) (Limits.pullback.snd (pZ ≫ gU) gU) (by
      rw [Category.assoc]; exact Limits.pullback.condition) with hm2''def
  have hsq2 : IsPullback (Limits.pullback.fst (pZ ≫ gU) gU) m2'' pZ
      (Limits.pullback.fst gU gU) := by
    refine ⟨by simp [hm2''def], ?_⟩
    refine ⟨PullbackCone.IsLimit.mk ?_ (fun s => ?_) (fun s => ?_)
      (fun s => ?_) (fun s j hj1 hj2 => ?_)⟩
    · show Limits.pullback.fst (pZ ≫ gU) gU ≫ pZ =
        m2'' ≫ Limits.pullback.fst gU gU
      rw [hm2''def, Limits.pullback.lift_fst]
    · exact Limits.pullback.lift s.fst (s.snd ≫ Limits.pullback.snd gU gU) (by
        have hw := congrArg (· ≫ gU) s.condition
        simp only [Category.assoc] at hw ⊢
        rw [hw, Limits.pullback.condition])
    · simp
    · apply Limits.pullback.hom_ext <;> simp [hm2''def, Category.assoc, s.condition]
    · apply Limits.pullback.hom_ext
      · simpa using hj1
      · have h2 : j ≫ Limits.pullback.snd (pZ ≫ gU) gU =
            s.snd ≫ Limits.pullback.snd gU gU := by
          rw [← hj2]; simp [hm2''def, Category.assoc]
        simpa using h2
  haveI : IsFinite m1' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq1 (by infer_instance)
  haveI : IsFinite m2'' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq2 (by infer_instance)
  haveI : Flat m1' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq1 (by infer_instance)
  haveI : Flat m2'' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq2 (by infer_instance)
  haveI : LocallyOfFinitePresentation m1' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq1 (by infer_instance)
  haveI : LocallyOfFinitePresentation m2'' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq2 (by infer_instance)
  have hLeqL : L = m1' ≫ (Limits.pullbackSymmetry gU (pZ ≫ gU)).hom ≫ m2'' ≫
      (Limits.pullbackSymmetry gU gU).hom := by
    apply Limits.pullback.hom_ext <;>
      simp [hLdef, hm1'def, hm2''def, Limits.pullbackSymmetry, Category.assoc]
  have hLfin : IsFinite L := by rw [hLeqL]; infer_instance
  have hLflat : Flat L := by rw [hLeqL]; infer_instance
  have hLlfp : LocallyOfFinitePresentation L := by rw [hLeqL]; infer_instance
  haveI : Surjective m1' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq1 (by infer_instance)
  haveI : Surjective m2'' :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq2 (by infer_instance)
  have hLsurj : Surjective L := by rw [hLeqL]; infer_instance
  exact ⟨π, hπet, RU, tU, sU, htg, hpbRU, hrel', Z, pZ, R1, e1, hpZeq, hpZfin, hpZflat,
    hpZlfp, hpZsurj, ZV, Iso.refl ZV, L,
    by
      simp only [hLdef, Iso.refl_hom, Category.id_comp]
      exact Limits.pullback.lift_fst _ _ _,
    by
      simp only [hLdef, Iso.refl_hom, Category.id_comp]
      exact Limits.pullback.lift_snd _ _ _,
    hLfin, hLflat, hLlfp, hLsurj,
    Limits.pullback L j, Limits.pullback.snd L j, Limits.pullback.fst L j,
    IsPullback.of_isLimit' ⟨Limits.pullback.condition⟩ (Limits.pullbackIsPullback L j),
    hjZclosed⟩

end HodgeAtoms.Stack
