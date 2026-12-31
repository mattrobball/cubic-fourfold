module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.restriction_two_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.uniform_moduli_restriction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_open_immersion_flat
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Endomorphism form of the uniqueness of factorization through the second projection
after an open base change of a coarse moduli space: if a morphism `f : A ⟶ A` of
algebraic spaces satisfies that `snd ≫ f` is isomorphic to `snd` by an invertible
modification, then `f` is the identity of `A`. This is the scheme-theoretic dominance
property of the second projection `X ×_M A ⟶ A` obtained from the coarse moduli map
`π : X ⟶ M` and the open immersion `k : A ⟶ M`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_surjective.representative_descent.atlas_descent.invariant_descent.coarse_restrict.comparison_iso.sigma_comp_tau.snd_epi_self"]
theorem coarseRestrict_comparisonIso_sigmaCompTau_sndEpiSelf
{ B : Scheme.{u} }
    { X : StackOver B }
    (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    { M A : AlgSpace.{u} } (π : StackInGroupoids.Hom X.X (ofAlgSpace M))
    (hπ : coarseModuliSpaceDMStack X hDM hSep hFT M π)
    (k : A ⟶ M) (hk : (@IsOpenImmersion).presheaf k.hom)
    (f : A ⟶ A)
    (hf : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
            HodgeAtoms.Stack.ofPresheafHom k.hom))).vcomp
        (HodgeAtoms.Stack.ofPresheafHom f.hom))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
            HodgeAtoms.Stack.ofPresheafHom k.hom)))) :
    f = 𝟙 A := by
  classical
  obtain ⟨m⟩ := hf
  have pt_ofPresheafHom : ∀ {F G : SchemePresheaf.{u}} (α : F ⟶ G) (W : Scheme.{u})
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨op W⟩),
      pt G (((HodgeAtoms.Stack.ofPresheafHom α).app ⟨op W⟩).toFunctor.obj x) =
        α.app (op W) (pt F x) := fun _ _ _ => rfl
  -- Over-`B` setup: structure map `q : M ⟶ B` from initiality of `π`.
  obtain ⟨q, hqmod, -⟩ := hπ.1 (AlgSpace.ofScheme.obj B) X.toBase
  let πOver : StackOver.Hom X (StackOver.ofAlgSpace (Over.mk q)) :=
    StackOver.Hom.mk' π (by
      intro T x
      obtain ⟨m₀⟩ := hqmod
      have h := hom_eq (yoneda.obj B) ((m₀.app ⟨op T⟩).toNatTrans.app x)
      exact (pt_ofPresheafHom q.hom T _).trans h)
  let kOver : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (k ≫ q)))
      (StackOver.ofAlgSpace (Over.mk q)) :=
    StackOver.Hom.mk' (HodgeAtoms.Stack.ofPresheafHom k.hom) (by
      intro T x
      exact (pt_ofPresheafHom q.hom T
        (((HodgeAtoms.Stack.ofPresheafHom k.hom).app ⟨op T⟩).toFunctor.obj x)).trans
        ((congrArg (q.hom.app (op T)) (pt_ofPresheafHom k.hom T x)).trans
          (pt_ofPresheafHom (k ≫ q).hom T x).symm))
  have hπOverLeft : πOver.left = π := rfl
  have hkOverLeft : kOver.left = HodgeAtoms.Stack.ofPresheafHom k.hom := rfl
  -- The product presheaf `A × B` (absolute), as a pullback over the terminal scheme.
  let toZ : ∀ {F : SchemePresheaf.{u}}, F ⟶ yoneda.obj (⊤_ Scheme.{u}) :=
    fun {F} => Limits.terminal.from F ≫ (Limits.PreservesTerminal.iso yoneda).inv
  have htoZ : ∀ {F G H : SchemePresheaf.{u}} (g : F ⟶ G) (h : F ⟶ H),
      g ≫ toZ = h ≫ toZ := by
    intro F G H g h
    ext X x
    exact Limits.terminal.hom_ext _ _
  let Fprod : SchemePresheaf.{u} :=
    Limits.pullback (toZ (F := A.obj)) (toZ (F := yoneda.obj B))
  have hFprod : IsAlgebraicSpace Fprod :=
    isAlgebraicSpace_pullback _ _ A.property
      (IsAlgebraicSpace.yoneda_obj B) (IsAlgebraicSpace.yoneda_obj _)
  obtain ⟨Uprod, aprod, hprodAtlas⟩ := hFprod.exists_etaleAtlas
  let πprod : EtalePresentation Fprod := ⟨Uprod, aprod, hprodAtlas⟩
  let qprod : Fprod ⟶ yoneda.obj B := Limits.pullback.snd _ _
  let pair_f : A.obj ⟶ Fprod :=
    Limits.pullback.lift f.hom (k ≫ q).hom (htoZ f.hom (k ≫ q).hom)
  let pair_id : A.obj ⟶ Fprod :=
    Limits.pullback.lift (𝟙 A.obj) (k ≫ q).hom (htoZ (𝟙 A.obj) (k ≫ q).hom)
  have hpair_f_over : pair_f ≫ qprod = (k ≫ q).hom := Limits.pullback.lift_snd _ _ _
  have hpair_id_over : pair_id ≫ qprod = (k ≫ q).hom := Limits.pullback.lift_snd _ _ _
  -- Algebraic data and presentations.
  have hXalg : IsAlgebraicStack X.X := hDM.isAlgebraicStack
  have hMalg : IsAlgebraicStack (ofAlgSpace M) :=
    (algebraicSpace_isDeligneMumford M).isAlgebraicStack
  have hAalg : IsAlgebraicStack (ofAlgSpace A) :=
    (algebraicSpace_isDeligneMumford A).isAlgebraicStack
  obtain ⟨Ax⟩ := hXalg.nonempty_smoothAtlas
  obtain ⟨Rx, -⟩ := Ax.isSmooth.2.2 Ax.U Ax.map
  obtain ⟨URx, aRx, haRx⟩ := Rx.isAlgebraicSpace.exists_etaleAtlas
  let πRx : EtalePresentation Rx.space := ⟨URx, aRx, haRx⟩
  obtain ⟨UM, aM, haM⟩ := M.property.exists_etaleAtlas
  let πM : EtalePresentation M.obj := ⟨UM, aM, haM⟩
  obtain ⟨UA, aA, haA⟩ := A.property.exists_etaleAtlas
  let πA : EtalePresentation A.obj := ⟨UA, aA, haA⟩
  -- One big site containing every scheme above (and the product chart).
  obtain ⟨Site, hSite⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing
    ({B, Ax.U, URx, UM, UA, Uprod} : Set Scheme.{u})
  have hB0 : Site.Contains B := hSite B (by simp)
  have hAxU : Site.Contains Ax.U := hSite Ax.U (by simp)
  have hπRxU : Site.Contains πRx.U := hSite URx (by simp)
  have hπMU : Site.Contains πM.U := hSite UM (by simp)
  have hπAU : Site.Contains πA.U := hSite UA (by simp)
  have hπprodU : Site.Contains πprod.U := hSite Uprod (by simp)
  have hAX : ∃ (A₀ : SmoothAtlas X.X.toSchPseudofunctor) (R : SpaceRep A₀.map A₀.map)
      (π₀ : EtalePresentation R.space), Site.Contains A₀.U ∧ Site.Contains π₀.U :=
    ⟨Ax, Rx, πRx, hAxU, hπRxU⟩
  -- The restricted 2-pullback square and uniformity of the restricted coarse map.
  have hkS : k.hom ≫ q.hom = (k ≫ q).hom := rfl
  obtain ⟨fcat, eAmap, isoQ, hfcat, hfst, ⟨hP⟩⟩ :=
    StacksBridge.exists_isTwoFibreProduct_restriction Site hB0 X (Over.mk q)
      (Over.mk (k ≫ q)) πOver k hkS kOver hkOverLeft
  have hp : coarseModuliSpaceDMStack X hDM hSep hFT (Over.mk q).left πOver.left := by
    rw [hπOverLeft]
    exact hπ
  obtain ⟨f_lib, -, hunif⟩ :=
    StacksBridge.isUniformModuliSpace_of_coarseModuliSpaceDMStack.{u, u} Site hB0 X
      ⟨hDM, hSep, hFT⟩ hXalg hAX (Over.mk q) πM hπMU πOver hp fcat hfcat
  let PA : Stacks.AlgebraicGeometry.AlgebraicSpaces Site B hB0 :=
    ⟨(StacksBridge.spaceRestriction Site B hB0 A.obj (k ≫ q).hom).toFunctor,
      StacksBridge.isAlgebraicSpace_spaceRestriction Site B hB0 A.obj A.property
        (k ≫ q).hom πA hπAU⟩
  let aSpace : PA ⟶ ⟨(StacksBridge.spaceRestriction Site B hB0 M.obj q.hom).toFunctor,
      StacksBridge.isAlgebraicSpace_spaceRestriction Site B hB0 M.obj M.property
        q.hom πM hπMU⟩ :=
    ObjectProperty.homMk (StacksBridge.spaceRestrictionMap k.hom hkS)
  have hflat : Stacks.AlgebraicGeometry.Space.IsFlat Site B hB0 aSpace.hom := by
    show Stacks.AlgebraicGeometry.Space.IsFlat Site B hB0
      (StacksBridge.spaceRestrictionMap k.hom hkS)
    exact StacksBridge.isFlat_spaceRestrictionMap_of_presheaf_isOpenImmersion k.hom hkS hk
  let P : Stacks.CategoryTheory.Bicategory.TwoCommSq
      (Stacks.AlgebraicGeometry.Stack.associatedMap Site B hB0 aSpace.hom).val fcat :=
    ⟨StacksBridge.toCatFiberedInGroupoids Site B hB0
        (StackOver.twoFibreProduct πOver kOver),
      StacksBridge.toCatFiberedInGroupoidsMap Site B hB0
          (StackOver.twoFibreProductSnd πOver kOver) ≫ eAmap,
      StacksBridge.toCatFiberedInGroupoidsMap Site B hB0
        (StackOver.twoFibreProductFst πOver kOver), isoQ⟩
  have hcatP : Stacks.AlgebraicGeometry.Stack.IsCategoricalModuliSpace Site B hB0 PA P.fst :=
    hunif PA aSpace hflat P hP
  -- The pair maps to `A × B`, over `B`, and their restrictions.
  let Wspace : Stacks.AlgebraicGeometry.AlgebraicSpaces Site B hB0 :=
    ⟨(StacksBridge.spaceRestriction Site B hB0 Fprod qprod).toFunctor,
      StacksBridge.isAlgebraicSpace_spaceRestriction Site B hB0 Fprod hFprod
        qprod πprod hπprodU⟩
  let pairFhat : PA ⟶ Wspace :=
    ObjectProperty.homMk (StacksBridge.spaceRestrictionMap pair_f hpair_f_over)
  let pairIhat : PA ⟶ Wspace :=
    ObjectProperty.homMk (StacksBridge.spaceRestrictionMap pair_id hpair_id_over)
  have hiso : Nonempty (P.fst ≫ (Stacks.AlgebraicGeometry.Stack.associatedMap Site B hB0
        pairFhat.hom).val ≅ P.fst ≫ (Stacks.AlgebraicGeometry.Stack.associatedMap Site B hB0
        pairIhat.hom).val) := by
    refine ⟨eqToIso ?_⟩
    apply Stacks.AlgebraicGeometry.Stack.hom_ext_of_obj Site B hB0
    intro x
    let p := (StacksBridge.toCatFiberedInGroupoidsToObj Site B hB0
      (StackOver.twoFibreProduct πOver kOver)).obj x
    have hx : StacksBridge.toCatFiberedInGroupoidsObj Site B hB0 p = x :=
      StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj Site B hB0 x
    rw [← hx]
    obtain ⟨xA, hxA1, hfstx⟩ := hfst p
    have hfsta : P.fst.hom.obj (StacksBridge.toCatFiberedInGroupoidsObj Site B hB0 p) =
        ⟨p.base, Discrete.mk xA⟩ := hfstx
    have hobjF : ((P.fst ≫ (Stacks.AlgebraicGeometry.Stack.associatedMap Site B hB0
          pairFhat.hom).val).hom).obj
        (StacksBridge.toCatFiberedInGroupoidsObj Site B hB0 p) =
        ⟨p.base, Discrete.mk (pairFhat.hom.app (op p.base) xA)⟩ := by
      change (Stacks.AlgebraicGeometry.Stack.associatedMap Site B hB0
        pairFhat.hom).val.hom.obj
        (P.fst.hom.obj (StacksBridge.toCatFiberedInGroupoidsObj Site B hB0 p)) = _
      rw [hfsta]
      exact Stacks.AlgebraicGeometry.Stack.associatedMap_obj Site B hB0 pairFhat.hom
        ⟨p.base, Discrete.mk xA⟩
    have hobjI : ((P.fst ≫ (Stacks.AlgebraicGeometry.Stack.associatedMap Site B hB0
          pairIhat.hom).val).hom).obj
        (StacksBridge.toCatFiberedInGroupoidsObj Site B hB0 p) =
        ⟨p.base, Discrete.mk (pairIhat.hom.app (op p.base) xA)⟩ := by
      change (Stacks.AlgebraicGeometry.Stack.associatedMap Site B hB0
        pairIhat.hom).val.hom.obj
        (P.fst.hom.obj (StacksBridge.toCatFiberedInGroupoidsObj Site B hB0 p)) = _
      rw [hfsta]
      exact Stacks.AlgebraicGeometry.Stack.associatedMap_obj Site B hB0 pairIhat.hom
        ⟨p.base, Discrete.mk xA⟩
    rw [hobjF, hobjI]
    -- The modification `m` gives `f` fixing the underlying point.
    have hmodfix : f.hom.app (op p.base.left.obj) xA.1 = xA.1 := by
      have hdisc : pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
            (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
              HodgeAtoms.Stack.ofPresheafHom k.hom)).vcomp
            (HodgeAtoms.Stack.ofPresheafHom f.hom)).app
              ⟨op p.base.left.obj⟩).toFunctor.obj p.fiber) =
          pt A.obj (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
            (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
              HodgeAtoms.Stack.ofPresheafHom k.hom)).app
              ⟨op p.base.left.obj⟩).toFunctor.obj p.fiber) :=
        Discrete.eq_of_hom ((m.app ⟨op p.base.left.obj⟩).toNatTrans.app p.fiber)
      calc f.hom.app (op p.base.left.obj) xA.1 =
            f.hom.app (op p.base.left.obj)
              (pt A.obj (((StackOver.twoFibreProductSnd πOver kOver).left.app
                ⟨op p.base.left.obj⟩).toFunctor.obj p.fiber)) :=
            congrArg (f.hom.app (op p.base.left.obj)) hxA1
        _ = pt A.obj ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
              (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
                HodgeAtoms.Stack.ofPresheafHom k.hom)).vcomp
              (HodgeAtoms.Stack.ofPresheafHom f.hom)).app
                ⟨op p.base.left.obj⟩).toFunctor.obj p.fiber) :=
            (pt_ofPresheafHom f.hom p.base.left.obj _).symm
        _ = pt A.obj (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
              (show StackInGroupoids.Hom (ofAlgSpace A) (ofAlgSpace M) from
                HodgeAtoms.Stack.ofPresheafHom k.hom)).app
                ⟨op p.base.left.obj⟩).toFunctor.obj p.fiber) :=
            hdisc
        _ = xA.1 := hxA1.symm
    have hA : pairFhat.hom.app (op p.base) xA = pairIhat.hom.app (op p.base) xA := by
      apply Subtype.ext
      have eF : (pairFhat.hom.app (op p.base) xA).1 =
          pair_f.app (op p.base.left.obj) xA.1 :=
        StacksBridge.spaceRestrictionMap_app _ _ _ _
      have eI : (pairIhat.hom.app (op p.base) xA).1 =
          pair_id.app (op p.base.left.obj) xA.1 :=
        StacksBridge.spaceRestrictionMap_app _ _ _ _
      rw [eF, eI]
      have e1 : (Limits.pullback.fst (toZ (F := A.obj))
            (toZ (F := yoneda.obj B))).app (op p.base.left.obj)
            (pair_f.app (op p.base.left.obj) xA.1) =
          (Limits.pullback.fst (toZ (F := A.obj))
            (toZ (F := yoneda.obj B))).app (op p.base.left.obj)
            (pair_id.app (op p.base.left.obj) xA.1) := by
        have h1 : (Limits.pullback.fst (toZ (F := A.obj))
              (toZ (F := yoneda.obj B))).app (op p.base.left.obj)
              (pair_f.app (op p.base.left.obj) xA.1) =
            f.hom.app (op p.base.left.obj) xA.1 := by
          have h := congrArg (fun φ : A.obj ⟶ A.obj =>
            φ.app (op p.base.left.obj) xA.1) (Limits.pullback.lift_fst f.hom (k ≫ q).hom
            (htoZ f.hom (k ≫ q).hom))
          exact h
        have h2 : (Limits.pullback.fst (toZ (F := A.obj))
              (toZ (F := yoneda.obj B))).app (op p.base.left.obj)
              (pair_id.app (op p.base.left.obj) xA.1) = xA.1 := by
          have h := congrArg (fun φ : A.obj ⟶ A.obj =>
            φ.app (op p.base.left.obj) xA.1) (Limits.pullback.lift_fst (𝟙 A.obj)
            (k ≫ q).hom (htoZ (𝟙 A.obj) (k ≫ q).hom))
          exact h
        exact h1.trans (hmodfix.trans h2.symm)
      have e2 : (Limits.pullback.snd (toZ (F := A.obj))
            (toZ (F := yoneda.obj B))).app (op p.base.left.obj)
            (pair_f.app (op p.base.left.obj) xA.1) =
          (Limits.pullback.snd (toZ (F := A.obj))
            (toZ (F := yoneda.obj B))).app (op p.base.left.obj)
            (pair_id.app (op p.base.left.obj) xA.1) := by
        have h1 : (Limits.pullback.snd (toZ (F := A.obj))
              (toZ (F := yoneda.obj B))).app (op p.base.left.obj)
              (pair_f.app (op p.base.left.obj) xA.1) =
            (k ≫ q).hom.app (op p.base.left.obj) xA.1 := by
          have h := congrArg (fun φ : A.obj ⟶ yoneda.obj B =>
            φ.app (op p.base.left.obj) xA.1) (Limits.pullback.lift_snd f.hom (k ≫ q).hom
            (htoZ f.hom (k ≫ q).hom))
          exact h
        have h2 : (Limits.pullback.snd (toZ (F := A.obj))
              (toZ (F := yoneda.obj B))).app (op p.base.left.obj)
              (pair_id.app (op p.base.left.obj) xA.1) =
            (k ≫ q).hom.app (op p.base.left.obj) xA.1 := by
          have h := congrArg (fun φ : A.obj ⟶ yoneda.obj B =>
            φ.app (op p.base.left.obj) xA.1) (Limits.pullback.lift_snd (𝟙 A.obj)
            (k ≫ q).hom (htoZ (𝟙 A.obj) (k ≫ q).hom))
          exact h
        exact h1.trans h2.symm
      apply (yonedaEquiv (F := Fprod) (X := p.base.left.obj)).symm.injective
      apply Limits.pullback.hom_ext
      · apply yonedaEquiv.injective
        simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact e1
      · apply yonedaEquiv.injective
        simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact e2
    rw [hA]
  obtain ⟨hmed, ⟨hmediso⟩, hmeduniq⟩ := hcatP Wspace
    (P.fst ≫ (Stacks.AlgebraicGeometry.Stack.associatedMap Site B hB0 pairIhat.hom).val)
  have hpairEq : pairFhat = pairIhat :=
    (hmeduniq pairFhat hiso).trans (hmeduniq pairIhat ⟨Iso.refl _⟩).symm
  have hnat : StacksBridge.spaceRestrictionMap pair_f hpair_f_over =
      StacksBridge.spaceRestrictionMap pair_id hpair_id_over :=
    congrArg (fun h => h.hom) hpairEq
  -- Full faithfulness of restriction for maps over `B` into `A × B`.
  obtain ⟨u, hu, huniq⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction Site B hB0
    A.property.isSheaf hFprod.isSheaf (k ≫ q).hom qprod πA hπAU
    (StacksBridge.spaceRestrictionMap pair_f hpair_f_over)
  have hf_wit : pair_f ≫ qprod = (k ≫ q).hom ∧
      ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver Site B hB0)ᵒᵖ)
        (x : (StacksBridge.spaceRestriction Site B hB0 A.obj (k ≫ q).hom).toFunctor.obj X),
        ((StacksBridge.spaceRestrictionMap pair_f hpair_f_over).app X x).1 =
          pair_f.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme Site B hB0).obj X.unop)) x.1 :=
    ⟨hpair_f_over, fun X x => StacksBridge.spaceRestrictionMap_app _ _ X x⟩
  have hi_wit : pair_id ≫ qprod = (k ≫ q).hom ∧
      ∀ (X : (Stacks.AlgebraicGeometry.BigFppfOver Site B hB0)ᵒᵖ)
        (x : (StacksBridge.spaceRestriction Site B hB0 A.obj (k ≫ q).hom).toFunctor.obj X),
        ((StacksBridge.spaceRestrictionMap pair_f hpair_f_over).app X x).1 =
          pair_id.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme Site B hB0).obj X.unop)) x.1 := by
    refine ⟨hpair_id_over, fun X x => ?_⟩
    calc ((StacksBridge.spaceRestrictionMap pair_f hpair_f_over).app X x).1 =
          ((StacksBridge.spaceRestrictionMap pair_id hpair_id_over).app X x).1 := by
          rw [hnat]
      _ = pair_id.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme Site B hB0).obj X.unop)) x.1 :=
          StacksBridge.spaceRestrictionMap_app _ _ X x
  have hfid : pair_f = pair_id :=
    (huniq pair_f hf_wit).trans (huniq pair_id hi_wit).symm
  have hfstcomp : pair_f ≫ Limits.pullback.fst _ _ =
      pair_id ≫ Limits.pullback.fst _ _ :=
    congrArg (· ≫ Limits.pullback.fst _ _) hfid
  rw [show pair_f ≫ Limits.pullback.fst _ _ = f.hom from Limits.pullback.lift_fst _ _ _,
    show pair_id ≫ Limits.pullback.fst _ _ = 𝟙 A.obj from
      Limits.pullback.lift_fst _ _ _] at hfstcomp
  exact ObjectProperty.hom_ext _ hfstcomp

end HodgeAtoms.Stack
