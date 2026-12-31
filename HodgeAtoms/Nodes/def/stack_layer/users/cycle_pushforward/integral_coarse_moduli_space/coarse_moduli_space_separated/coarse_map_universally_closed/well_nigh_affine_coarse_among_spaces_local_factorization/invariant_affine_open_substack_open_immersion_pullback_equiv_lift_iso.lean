module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- An isomorphism in `W'` between the images of two objects of the open substack `W0` over
`S` lifts uniquely to `W0`, provided every `P`-lift of every pullback of the first image
factors through the saturated open `V0`: over a representing finite flat cover the
2-cartesian square identifies both objects with one point of the scheme `V0`, and the
resulting isomorphism descends by the stack condition. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_open_substack_open_immersion_pullback_equiv_lift_iso"]
theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openSubstack_openImmersion_pullbackEquiv_liftIso
    (W' : StackInGroupoids.{u})
    (P : Scheme.{u}) (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (hpW' : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := W'.toSchPseudofunctor) pW')
    (V0 : Scheme.{u}) (o : V0 ⟶ P) (ho : AlgebraicGeometry.IsOpenImmersion o)
    (W0 : StackInGroupoids.{u}) (ι : StackInGroupoids.Hom W0 W')
    (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (hcart : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P) π0
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)) ι pW')
    (S : Scheme.{u}) (z₁ z₂ : W0.toSchPseudofunctor.obj ⟨op S⟩)
    (α : (ι.app ⟨op S⟩).toFunctor.obj z₁ ≅ (ι.app ⟨op S⟩).toFunctor.obj z₂)
    (hfact : ∀ (S' : Scheme.{u}) (g : S' ⟶ S) (u : S' ⟶ P),
      Nonempty (((W'.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((ι.app ⟨op S⟩).toFunctor.obj z₁)) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp pW').app
          ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S')))) →
      ∃ w : S' ⟶ V0, w ≫ o = u) :
    ∃! β : z₁ ≅ z₂, ((ι.app ⟨op S⟩).toFunctor.map β.hom) = α.hom := by
  classical
  obtain ⟨cell, hlift⟩ := hcart.exists_lift_isEquivalence
  -- Key step: given a `P`-lift through `w : T ⟶ V0`, the isomorphism lifts uniquely.
  have key : ∀ (T : Scheme.{u}) (x₁ x₂ : W0.toSchPseudofunctor.obj ⟨op T⟩)
      (αT : (ι.app ⟨op T⟩).toFunctor.obj x₁ ≅ (ι.app ⟨op T⟩).toFunctor.obj x₂)
      (a : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩)
      (θ : (ι.app ⟨op T⟩).toFunctor.obj x₁ ≅ (pW'.app ⟨op T⟩).toFunctor.obj a)
      (w : T ⟶ V0) (hw : w ≫ o = a.down.as),
      ∃! β : x₁ ≅ x₂, (ι.app ⟨op T⟩).toFunctor.map β.hom = αT.hom := by
    intro T x₁ x₂ αT a θ w hw
    set E := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ι pW' π0
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)) cell).app ⟨op T⟩).toFunctor with hEdef
    haveI : E.IsEquivalence := hlift (op T)
    set wP : (schemeStack V0).toSchPseudofunctor.obj ⟨op T⟩ :=
      ULift.up (Discrete.mk w) with hwPdef
    set A1 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} ι pW').obj ⟨op T⟩ :=
      { fst := x₁, snd := a, iso := θ } with hA1def
    set A2 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} ι pW').obj ⟨op T⟩ :=
      { fst := x₂, snd := a, iso := αT.symm ≪≫ θ } with hA2def
    have hA1fst : A1.fst = x₁ := rfl
    have hA2fst : A2.fst = x₂ := rfl
    have hA1snd : A1.snd = a := rfl
    have hA2snd : A2.snd = a := rfl
    have hA1iso : A1.iso = θ := rfl
    have hA2isohom : A2.iso.hom = αT.inv ≫ θ.hom := rfl
    set v₁ := E.objPreimage A1 with hv₁def
    set iso1 : E.obj v₁ ≅ A1 := E.objObjPreimageIso A1 with hiso1def
    set v₂ := E.objPreimage A2 with hv₂def
    set iso2 : E.obj v₂ ≅ A2 := E.objObjPreimageIso A2 with hiso2def
    -- Both preimage points map to `a` in `P`, hence to `w` in `V0` since `o` is a mono.
    have hsnd1 : (E.obj v₁).snd.down.as = a.down.as := Discrete.eq_of_hom iso1.hom.snd
    have hsnd2 : (E.obj v₂).snd.down.as = a.down.as := Discrete.eq_of_hom iso2.hom.snd
    set w₁ : T ⟶ V0 := v₁.down.as with hw₁def
    set w₂ : T ⟶ V0 := v₂.down.as with hw₂def
    have hcomp1 : w₁ ≫ o = w ≫ o := by
      have h1 : (E.obj v₁).snd.down.as = v₁.down.as ≫ o := rfl
      rw [h1] at hsnd1
      exact hsnd1.trans hw.symm
    have hcomp2 : w₂ ≫ o = w ≫ o := by
      have h2 : (E.obj v₂).snd.down.as = v₂.down.as ≫ o := rfl
      rw [h2] at hsnd2
      exact hsnd2.trans hw.symm
    have hw1 : w₁ = w := by
      have range₁ : Set.range ⇑(w₁ ≫ o) ⊆ Set.range ⇑o := by
        rintro x ⟨y, hy⟩
        exact ⟨w₁ y, by rw [← hy]; rfl⟩
      haveI := ho
      have h1 : w₁ =
          AlgebraicGeometry.IsOpenImmersion.lift o (w₁ ≫ o) range₁ :=
        AlgebraicGeometry.IsOpenImmersion.lift_uniq _ _ range₁ _ rfl
      exact h1.trans
        (AlgebraicGeometry.IsOpenImmersion.lift_uniq _ _ range₁ w hcomp1.symm).symm
    have hw2 : w₂ = w := by
      have range₂ : Set.range ⇑(w₂ ≫ o) ⊆ Set.range ⇑o := by
        rintro x ⟨y, hy⟩
        exact ⟨w₂ y, by rw [← hy]; rfl⟩
      haveI := ho
      have h2 : w₂ =
          AlgebraicGeometry.IsOpenImmersion.lift o (w₂ ≫ o) range₂ :=
        AlgebraicGeometry.IsOpenImmersion.lift_uniq _ _ range₂ _ rfl
      exact h2.trans
        (AlgebraicGeometry.IsOpenImmersion.lift_uniq _ _ range₂ w hcomp2.symm).symm
    have hv1 : v₁ = wP := by
      apply ULift.ext
      apply Discrete.ext
      show v₁.down.as = w
      exact hw1
    have hv2 : v₂ = wP := by
      apply ULift.ext
      apply Discrete.ext
      show v₂.down.as = w
      exact hw2
    rw [hv1] at iso1
    rw [hv2] at iso2
    -- The induced isomorphism `A1 ≅ A2` in the pullback category.
    set isoA : A1 ≅ A2 := iso1.symm ≪≫ iso2 with hisoAdef
    haveI : IsIso isoA.hom.fst := by
      haveI := W0.isGroupoid T
      exact CategoryTheory.IsGroupoid.all_isIso _
    set β : x₁ ≅ x₂ := CategoryTheory.asIso isoA.hom.fst with hβdef
    have hβhom : β.hom = isoA.hom.fst := CategoryTheory.asIso_hom _
    have hβ : (ι.app ⟨op T⟩).toFunctor.map β.hom = αT.hom := by
      rw [hβhom]
      have hw' := isoA.hom.w
      rw [hA1iso, hA2isohom] at hw'
      have hsnd : isoA.hom.snd = 𝟙 a := Discrete.hom_eq
      rw [hsnd, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id] at hw'
      -- `hw' : ι.map (isoA.hom.fst) ≫ αT.inv ≫ θ.hom = θ.hom`
      rw [← CategoryTheory.Category.assoc] at hw'
      have h1 : (ι.app ⟨op T⟩).toFunctor.map isoA.hom.fst ≫ αT.inv = 𝟙 _ := by
        apply (cancel_mono θ.hom).mp
        rw [CategoryTheory.Category.id_comp]
        exact hw'
      apply (cancel_mono αT.inv).mp
      rw [h1, Iso.hom_inv_id]
    refine ⟨β, hβ, ?_⟩
    intro β' hβ'
    -- The morphism `A1 ⟶ A2` in the pullback category attached to `β'`.
    set k : A1 ⟶ A2 :=
      { fst := β'.hom, snd := 𝟙 a, w := by
          rw [hβ', hA1iso, hA2isohom, CategoryTheory.Functor.map_id,
            CategoryTheory.Category.comp_id, ← CategoryTheory.Category.assoc,
            Iso.hom_inv_id, CategoryTheory.Category.id_comp] } with hkdef
    have hkfst : k.fst = β'.hom := rfl
    set m : E.obj wP ⟶ E.obj wP := iso1.hom ≫ k ≫ iso2.inv with hmdef
    have hg : E.preimage m = 𝟙 wP := Discrete.hom_eq
    have hm : iso1.hom ≫ k ≫ iso2.inv = 𝟙 (E.obj wP) := by
      have h := E.map_preimage m
      rw [hg] at h
      rw [CategoryTheory.Functor.map_id] at h
      exact h.symm
    have hk : k = iso1.inv ≫ iso2.hom := by
      have hm' : iso1.hom ≫ (k ≫ iso2.inv) = 𝟙 (E.obj wP) := hm
      have h2 : k ≫ iso2.inv = iso1.inv := by
        calc k ≫ iso2.inv = iso1.inv ≫ (iso1.hom ≫ (k ≫ iso2.inv)) := by
              rw [← CategoryTheory.Category.assoc, Iso.inv_hom_id,
                CategoryTheory.Category.id_comp]
             _ = iso1.inv := by rw [hm', CategoryTheory.Category.comp_id]
      calc k = (k ≫ iso2.inv) ≫ iso2.hom := by
            rw [CategoryTheory.Category.assoc, Iso.inv_hom_id,
              CategoryTheory.Category.comp_id]
           _ = iso1.inv ≫ iso2.hom := by rw [h2]
    apply Iso.ext
    rw [hβhom]
    have hkfst2 := congrArg CategoryTheory.Limits.CategoricalPullback.Hom.fst hk
    rw [hkfst] at hkfst2
    rw [hkfst2]
    show (iso1.inv ≫ iso2.hom).fst = isoA.hom.fst
    rw [hisoAdef, Iso.trans_hom, Iso.symm_hom]
  -- The finite flat cover of `S` over which the image of `z₁` lifts to `P`
  -- (essential surjectivity at scheme points of the representing fibre product).
  obtain ⟨Z, p, aZ, hpfin, hpflat, hplfp, hpsurj, ⟨e1⟩⟩ :
      ∃ (Z : Scheme.{u}) (p : Z ⟶ S) (aZ : (schemeStack P).toSchPseudofunctor.obj ⟨op Z⟩),
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
        Nonempty ((pW'.app ⟨op Z⟩).toFunctor.obj aZ ≅
          (W'.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
            ((ι.app ⟨op S⟩).toFunctor.obj z₁)) := by
    obtain ⟨R, hR⟩ := hpW'.2.2 S
      (pointTrans W'.toSchPseudofunctor S ((ι.app ⟨op S⟩).toFunctor.obj z₁))
    obtain ⟨Z, e, p, heq, hpfin, hpflat, hplfp, hpsurj⟩ := hR
    let y : R.space.obj (op Z) := e.hom.app (op Z) (𝟙 Z)
    let c := R.objOf y
    have hbase : R.toBase.app (op Z) y = p := by
      have h : (e.hom ≫ R.toBase).app (op Z) (𝟙 Z) =
          (yoneda.map p).app (op Z) (𝟙 Z) := by
        rw [heq]
      simpa [y] using h
    have hsnd : c.snd = ULift.up (Discrete.mk p) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op Z)).injective
      show Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op Z) c.snd = _
      rw [← R.toBase_app]
      exact hbase
    have hobj : (((pointTrans W'.toSchPseudofunctor S
        ((ι.app ⟨op S⟩).toFunctor.obj z₁)).app ⟨op Z⟩).toFunctor.obj c.snd) =
        (W'.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
          ((ι.app ⟨op S⟩).toFunctor.obj z₁) := by
      rw [hsnd]
      rfl
    exact ⟨Z, p, c.fst, hpfin, hpflat, hplfp, hpsurj, ⟨c.iso ≪≫ eqToIso hobj⟩⟩
  haveI : IsFinite p := hpfin
  haveI : Flat p := hpflat
  haveI : LocallyOfFinitePresentation p := hplfp
  haveI : Surjective p := hpsurj
  -- The lift of `z₁` over `Z` factors through `V0`, by `hfact`.
  obtain ⟨wZ, hwZ⟩ := hfact Z p aZ.down.as ⟨e1.symm⟩
  -- The comparison of the pullback of `z₁` along `p` with the `P`-point `aZ`.
  set θZ : (ι.app ⟨op Z⟩).toFunctor.obj
        ((W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z₁) ≅
      (pW'.app ⟨op Z⟩).toFunctor.obj aZ :=
    ι.naturalityObjIso p.op.toLoc z₁ ≪≫ e1.symm with hθZ
  -- The covering sieve generated by `p`, and its membership in the fppf topology.
  set R : CategoryTheory.Sieve S := CategoryTheory.Sieve.generate
    (CategoryTheory.Presieve.singleton p) with hRdef
  have hRcov : R ∈ Scheme.fppfTopology S := by
    have hR_mem : CategoryTheory.Presieve.singleton p ∈ Scheme.fppfPrecoverage S := by
      refine ⟨?_, ?_⟩
      · rw [CategoryTheory.Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
        intro t
        obtain ⟨z, hz⟩ := p.surjective t
        exact ⟨Z, p, CategoryTheory.Presieve.singleton_self p, z, hz⟩
      · intro Z' g hg
        cases hg
        exact ⟨inferInstance, inferInstance⟩
    exact CategoryTheory.Precoverage.generate_mem_toGrothendieck hR_mem
  haveI : W0.toSchPseudofunctor.IsPrestack Scheme.fppfTopology :=
    W0.isStack.toIsPrestack
  haveI : W'.toSchPseudofunctor.IsPrestack Scheme.fppfTopology :=
    W'.isStack.toIsPrestack
  -- Over every member of the sieve, the pullback isomorphism lifts uniquely.
  have hs : ∀ ⦃T : Scheme.{u}⦄ (r : T ⟶ S), R.arrows r →
      ∃ β : (W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z₁ ≅
          (W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z₂,
        (ι.app ⟨op T⟩).toFunctor.map β.hom =
          (ι.naturalityObjIso r.op.toLoc z₁ ≪≫
            (W'.toSchPseudofunctor.map r.op.toLoc).toFunctor.mapIso α ≪≫
            (ι.naturalityObjIso r.op.toLoc z₂).symm).hom ∧
        ∀ β' : (W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z₁ ≅
            (W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z₂,
          (ι.app ⟨op T⟩).toFunctor.map β'.hom =
            (ι.naturalityObjIso r.op.toLoc z₁ ≪≫
              (W'.toSchPseudofunctor.map r.op.toLoc).toFunctor.mapIso α ≪≫
              (ι.naturalityObjIso r.op.toLoc z₂).symm).hom → β' = β := by
    intro T r hr
    rw [hRdef] at hr
    obtain ⟨h, hh⟩ : ∃ h : T ⟶ Z, h ≫ p = r := by
      obtain ⟨T', h, g₀, hg₀, hcomp⟩ := hr
      cases hg₀
      exact ⟨h, hcomp⟩
    set ar : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩ :=
      ULift.up (Discrete.mk (h ≫ aZ.down.as)) with hardef
    have haeq : ar =
        ((schemeStack P).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj aZ := by
      apply ULift.ext
      apply Discrete.ext
      show h ≫ aZ.down.as =
        (((schemeStack P).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj aZ).down.as
      rfl
    have e1 : ((W0.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          ((W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z₁)) ≅
        ((W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z₁) :=
      ((Cat.Hom.toNatIso
        (W0.toSchPseudofunctor.mapComp p.op.toLoc h.op.toLoc)).app z₁).symm ≪≫
        eqToIso (congrArg
          (fun s : T ⟶ S => (W0.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj z₁) hh)
    have eb : (ι.app ⟨op T⟩).toFunctor.obj
          ((W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z₁) ≅
        (W'.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          ((ι.app ⟨op Z⟩).toFunctor.obj
            ((W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z₁)) :=
      (ι.app ⟨op T⟩).toFunctor.mapIso e1.symm ≪≫
        ι.naturalityObjIso h.op.toLoc
          ((W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z₁)
    have ea : (pW'.app ⟨op T⟩).toFunctor.obj ar ≅
        (W'.toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
          ((pW'.app ⟨op Z⟩).toFunctor.obj aZ) :=
      (pW'.app ⟨op T⟩).toFunctor.mapIso (eqToIso haeq) ≪≫
        pW'.naturalityObjIso h.op.toLoc aZ
    set θr : (ι.app ⟨op T⟩).toFunctor.obj
          ((W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z₁) ≅
        (pW'.app ⟨op T⟩).toFunctor.obj ar :=
      eb ≪≫ (W'.toSchPseudofunctor.map h.op.toLoc).toFunctor.mapIso θZ ≪≫ ea.symm with hθrdef
    have hwr : (h ≫ wZ) ≫ o = ar.down.as := by
      show (h ≫ wZ) ≫ o = h ≫ aZ.down.as
      rw [CategoryTheory.Category.assoc, hwZ]
    obtain ⟨β, hβ, huniq⟩ := key T
      ((W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z₁)
      ((W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z₂)
      (ι.naturalityObjIso r.op.toLoc z₁ ≪≫
        (W'.toSchPseudofunctor.map r.op.toLoc).toFunctor.mapIso α ≪≫
        (ι.naturalityObjIso r.op.toLoc z₂).symm)
      ar θr (h ≫ wZ) hwr
    exact ⟨β, hβ, huniq⟩
  -- The descended morphism.
  set βr : ∀ ⦃T : Scheme.{u}⦄ (r : T ⟶ S), R.arrows r →
      ((W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z₁ ≅
        (W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z₂) :=
    fun {T} r hr => Classical.choose (hs r hr) with hβrdef
  have hβr : ∀ ⦃T : Scheme.{u}⦄ (r : T ⟶ S) (hr : R.arrows r),
      (ι.app ⟨op T⟩).toFunctor.map (βr r hr).hom =
        (ι.naturalityObjIso r.op.toLoc z₁ ≪≫
          (W'.toSchPseudofunctor.map r.op.toLoc).toFunctor.mapIso α ≪≫
          (ι.naturalityObjIso r.op.toLoc z₂).symm).hom ∧
      ∀ β' : (W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z₁ ≅
          (W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z₂,
        (ι.app ⟨op T⟩).toFunctor.map β'.hom =
          (ι.naturalityObjIso r.op.toLoc z₁ ≪≫
            (W'.toSchPseudofunctor.map r.op.toLoc).toFunctor.mapIso α ≪≫
            (ι.naturalityObjIso r.op.toLoc z₂).symm).hom → β' = βr r hr :=
    fun {T} r hr => Classical.choose_spec (hs r hr)
  -- Characterization of the pullback isomorphism via `tauCetiMapPullHom`.
  have hiff : ∀ ⦃T : Scheme.{u}⦄ (r : T ⟶ S)
      (ψ : (W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z₁ ⟶
        (W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj z₂),
      (ι.app ⟨op T⟩).toFunctor.map ψ =
          (ι.naturalityObjIso r.op.toLoc z₁ ≪≫
            (W'.toSchPseudofunctor.map r.op.toLoc).toFunctor.mapIso α ≪≫
            (ι.naturalityObjIso r.op.toLoc z₂).symm).hom ↔
        (Pseudofunctor.StrongTrans.mapPullHom ι) ψ =
          (W'.toSchPseudofunctor.map r.op.toLoc).toFunctor.map α.hom := by
    intro T r ψ
    have e1 : (ι.naturalityObjIso r.op.toLoc z₁ ≪≫
          (W'.toSchPseudofunctor.map r.op.toLoc).toFunctor.mapIso α ≪≫
          (ι.naturalityObjIso r.op.toLoc z₂).symm).hom =
        (ι.naturality r.op.toLoc).hom.toNatTrans.app z₁ ≫
          (W'.toSchPseudofunctor.map r.op.toLoc).toFunctor.map α.hom ≫
          (ι.naturality r.op.toLoc).inv.toNatTrans.app z₂ := by
      simp [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
        Pseudofunctor.StrongTrans.naturalityObjIso_inv]
    rw [e1, Pseudofunctor.StrongTrans.mapPullHom_def]
    constructor
    · intro h
      rw [h]
      simp
    · intro h
      have h2 := congrArg (fun t =>
        (ι.naturality r.op.toLoc).hom.toNatTrans.app z₁ ≫ t ≫
          (ι.naturality r.op.toLoc).inv.toNatTrans.app z₂) h
      simpa [CategoryTheory.Category.assoc] using h2
  obtain ⟨φ, hφ⟩ := Pseudofunctor.IsPrestack.exists_map_eq hRcov
    (s := fun {T} (r : T ⟶ S) (hr : R.arrows r) => (βr r hr).hom) (by
    intro T r hr T' h g' hg' e
    have hψmap : (ι.app ⟨op T'⟩).toFunctor.map
        (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (βr r hr).hom h g' g' e e) =
        (ι.naturalityObjIso g'.op.toLoc z₁ ≪≫
          (W'.toSchPseudofunctor.map g'.op.toLoc).toFunctor.mapIso α ≪≫
          (ι.naturalityObjIso g'.op.toLoc z₂).symm).hom := by
      rw [hiff]
      rw [Pseudofunctor.StrongTrans.mapPullHom_pullHom,
        (hiff r (βr r hr).hom).mp (hβr r hr).1]
      exact Pseudofunctor.pullHom_map α.hom r h g' e
    have hiso : IsIso (Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (βr r hr).hom h g' g' e e) := by
      unfold Pseudofunctor.LocallyDiscreteOpToCat.pullHom
      infer_instance
    have huniq := (hβr g' hg').2
      (@CategoryTheory.asIso _ _ _ _ _ hiso) (by
        rw [CategoryTheory.asIso_hom]
        exact hψmap)
    have := congrArg Iso.hom huniq
    rw [CategoryTheory.asIso_hom] at this
    exact this)
  have hφiso : IsIso φ :=
    Pseudofunctor.IsPrestack.isIso_of_isIso_map hRcov φ (fun {T} r hr => by
      rw [hφ r hr]
      infer_instance)
  haveI := hφiso
  set β : z₁ ≅ z₂ := CategoryTheory.asIso φ with hβdef
  refine ⟨β, ?_, ?_⟩
  · have hβhom : β.hom = φ := CategoryTheory.asIso_hom φ
    show (ι.app ⟨op S⟩).toFunctor.map β.hom = α.hom
    rw [hβhom]
    apply Pseudofunctor.IsPrestack.hom_ext hRcov
    intro T r hr
    have h1 : (W'.toSchPseudofunctor.map r.op.toLoc).toFunctor.map
          ((ι.app ⟨op S⟩).toFunctor.map φ) =
        (Pseudofunctor.StrongTrans.mapPullHom ι) ((W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.map φ) :=
      (Pseudofunctor.StrongTrans.mapPullHom_map (η := ι) φ r).symm
    rw [h1, hφ r hr]
    exact (hiff r (βr r hr).hom).mp (hβr r hr).1
  · intro β' hβ'
    apply Iso.ext
    have hβhom : β.hom = φ := CategoryTheory.asIso_hom φ
    rw [hβhom]
    apply Pseudofunctor.IsPrestack.hom_ext hRcov
    intro T r hr
    rw [hφ r hr]
    have hmap : (ι.app ⟨op T⟩).toFunctor.map
        ((W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.map β'.hom) =
        (ι.naturalityObjIso r.op.toLoc z₁ ≪≫
          (W'.toSchPseudofunctor.map r.op.toLoc).toFunctor.mapIso α ≪≫
          (ι.naturalityObjIso r.op.toLoc z₂).symm).hom := by
      rw [hiff, Pseudofunctor.StrongTrans.mapPullHom_map, hβ']
    have huniq := (hβr r hr).2
      ((W0.toSchPseudofunctor.map r.op.toLoc).toFunctor.mapIso β') hmap
    exact congrArg Iso.hom huniq

end HodgeAtoms.Stack
