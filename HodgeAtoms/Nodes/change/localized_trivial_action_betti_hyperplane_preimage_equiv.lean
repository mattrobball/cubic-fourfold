module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
public import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.closed_substack_of_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A closed immersion of schemes `ι : C ⟶ Z` over `S` induces a fibrewise equivalence over `S`
from the scheme stack of `C` to the closed substack of `schemeStack Z` cut out by `ι`,
strictly compatible with the inclusion into `schemeStack Z`. -/
theorem closedImmersion_closedSubstack_equiv
    {S C Z : Scheme.{u}} (hC : C ⟶ S) (hZ : Z ⟶ S) (ι : C ⟶ Z)
    [AlgebraicGeometry.IsClosedImmersion ι] (hι : ι ≫ hZ = hC)
    (W : ClosedSubstack (schemeStack Z))
    (hW : ∀ (T : Scheme.{u}) (f : T ⟶ Z),
      W.objects.prop ⟨op T⟩ ⟨⟨f⟩⟩ ↔ ∃ g : T ⟶ C, g ≫ ι = f) :
    let CStack : StackOver S := ⟨schemeStack C, schemeStackMap hC⟩
    let ZStack : StackOver S := ⟨schemeStack Z, schemeStackMap hZ⟩
    ∃ φ : StackOver.Hom CStack (W.toStackOver ZStack),
      φ.left.IsFiberwiseEquiv ∧
      φ.left.vcomp (W.inclusionOver ZStack).left = schemeStackMap ι := by
  intro CStack ZStack
  let _ : W.objects.IsClosedUnderMapObj := W.isClosedUnderMapObj
  let _ : W.objects.IsClosedUnderIsomorphisms := W.isClosedUnderIsomorphisms
  let φApp (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      CStack.X.toSchPseudofunctor.obj T ⥤ (W.toStackOver ZStack).X.toSchPseudofunctor.obj T :=
    { obj := fun x =>
        ⟨⟨⟨x.down.as ≫ ι⟩⟩, (hW T.as.unop (x.down.as ≫ ι)).mpr ⟨x.down.as, rfl⟩⟩
      map := fun {x₁ x₂} k =>
        ObjectProperty.homMk (Discrete.eqToHom (congrArg (· ≫ ι) (Discrete.eq_of_hom k)))
      map_id := fun _ => ObjectProperty.hom_ext _ Discrete.hom_eq
      map_comp := fun _ _ => ObjectProperty.hom_ext _ Discrete.hom_eq }
  let φLeft : CStack.X.toSchPseudofunctor ⟶ (W.toStackOver ZStack).X.toSchPseudofunctor :=
    { app := fun T => (φApp T).toCatHom
      naturality := fun {T₁ T₂} u =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun x =>
            { hom := ObjectProperty.homMk
                (Discrete.eqToHom (Category.assoc u.as.unop x.down.as ι))
              inv := ObjectProperty.homMk
                (Discrete.eqToHom (Category.assoc u.as.unop x.down.as ι).symm)
              hom_inv_id := ObjectProperty.hom_ext _ Discrete.hom_eq
              inv_hom_id := ObjectProperty.hom_ext _ Discrete.hom_eq })
          (fun _ => ObjectProperty.hom_ext _ Discrete.hom_eq))
      naturality_naturality := fun {a b f g} η => by
        obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        apply Cat.Hom₂.ext
        ext x
        exact ObjectProperty.hom_ext _ Discrete.hom_eq
      naturality_id := fun a => by
        apply Cat.Hom₂.ext
        ext x
        exact ObjectProperty.hom_ext _ Discrete.hom_eq
      naturality_comp := fun _ _ => by
        apply Cat.Hom₂.ext
        ext x
        exact ObjectProperty.hom_ext _ Discrete.hom_eq }
  have hφ_incl : φLeft.vcomp (W.inclusionOver ZStack).left = schemeStackMap ι := by
    apply strongTrans_eq_of_pt
    intro T x
    rfl
  have hφ_base : φLeft.vcomp (W.toStackOver ZStack).toBase = CStack.toBase := by
    apply strongTrans_eq_of_pt
    intro T x
    change (x.down.as ≫ ι) ≫ hZ = x.down.as ≫ hC
    rw [Category.assoc, hι]
  let φ : StackOver.Hom CStack (W.toStackOver ZStack) := Over.homMk φLeft hφ_base
  refine ⟨φ, ?_, hφ_incl⟩
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  let ψFun : (W.toStackOver ZStack).X.toSchPseudofunctor.obj ⟨op T⟩ ⥤
      CStack.X.toSchPseudofunctor.obj ⟨op T⟩ :=
    { obj := fun z => ⟨⟨((hW T z.obj.down.as).mp z.property).choose⟩⟩
      map := fun {z₁ z₂} k =>
        Discrete.eqToHom ((cancel_mono ι).mp
          (((hW T z₁.obj.down.as).mp z₁.property).choose_spec.trans
            ((Discrete.eq_of_hom k.hom).trans
              ((hW T z₂.obj.down.as).mp z₂.property).choose_spec.symm)))
      map_id := fun _ => Discrete.hom_eq
      map_comp := fun _ _ => Discrete.hom_eq }
  refine Functor.IsEquivalence.mk' ψFun
    (NatIso.ofComponents (fun x =>
      { hom := Discrete.eqToHom ((cancel_mono ι).mp
          (((hW T (x.down.as ≫ ι)).mp
            ((hW T (x.down.as ≫ ι)).mpr ⟨x.down.as, rfl⟩)).choose_spec).symm)
        inv := Discrete.eqToHom ((cancel_mono ι).mp
          (((hW T (x.down.as ≫ ι)).mp
            ((hW T (x.down.as ≫ ι)).mpr ⟨x.down.as, rfl⟩)).choose_spec))
        hom_inv_id := Discrete.hom_eq
        inv_hom_id := Discrete.hom_eq })
      (fun _ => Discrete.hom_eq))
    (NatIso.ofComponents (fun z =>
      { hom := ObjectProperty.homMk
          (Discrete.eqToHom (((hW T z.obj.down.as).mp z.property).choose_spec))
        inv := ObjectProperty.homMk
          (Discrete.eqToHom (((hW T z.obj.down.as).mp z.property).choose_spec).symm)
        hom_inv_id := ObjectProperty.hom_ext _ Discrete.hom_eq
        inv_hom_id := ObjectProperty.hom_ext _ Discrete.hom_eq })
      (fun _ => ObjectProperty.hom_ext _ Discrete.hom_eq))

/-- For a closed immersion of schemes `ι : C ⟶ Z` over `S` cutting out a closed substack `W` of
`schemeStack Z` and any stack `Y` over `S`, the scheme-theoretic inverse image of `W` in
`Z ×_S Y` is fibrewise equivalent over `Y` to `C ×_S Y`, compatibly with both projections. -/
theorem closedImmersion_twoFibreProduct_inverseImage_equiv
    {S C Z : Scheme.{u}} (hC : C ⟶ S) (hZ : Z ⟶ S) (ι : C ⟶ Z)
    [AlgebraicGeometry.IsClosedImmersion ι] (hι : ι ≫ hZ = hC)
    (W : ClosedSubstack (schemeStack Z))
    (hW : ∀ (T : Scheme.{u}) (f : T ⟶ Z),
      W.objects.prop ⟨op T⟩ ⟨⟨f⟩⟩ ↔ ∃ g : T ⟶ C, g ≫ ι = f)
    (Y : StackOver S) :
    let CStack : StackOver S := ⟨schemeStack C, schemeStackMap hC⟩
    let ZStack : StackOver S := ⟨schemeStack Z, schemeStackMap hZ⟩
    let X := StackOver.twoFibreProduct (toBaseHomL ZStack) (toBaseHomL Y)
    let fst := StackOver.twoFibreProductFst (toBaseHomL ZStack) (toBaseHomL Y)
    let snd := StackOver.twoFibreProductSnd (toBaseHomL ZStack) (toBaseHomL Y)
    let XW : ClosedSubstack X.X := W.inverseImage fst.left
    let i := ClosedSubstack.inclusionOver X XW
    let X' := StackOver.twoFibreProduct (toBaseHomL CStack) (toBaseHomL Y)
    let fst' := StackOver.twoFibreProductFst (toBaseHomL CStack) (toBaseHomL Y)
    let snd' := StackOver.twoFibreProductSnd (toBaseHomL CStack) (toBaseHomL Y)
    ∃ e : StackOver.Hom X' (XW.toStackOver X),
      e.left.IsFiberwiseEquiv ∧
      Nonempty
        ((show X'.X.toSchPseudofunctor ⟶ (XW.toStackOver X).X.toSchPseudofunctor from e.left) ≫
          (show (XW.toStackOver X).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from i.left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from snd.left) ≅
          (show X'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from snd'.left)) ∧
      e.left.vcomp (i.left.vcomp fst.left) = fst'.left.vcomp (schemeStackMap ι) := by
  intro CStack ZStack X fst snd XW i X' fst' snd'
  let _ : XW.objects.IsClosedUnderMapObj := XW.isClosedUnderMapObj
  let _ : XW.objects.IsClosedUnderIsomorphisms := XW.isClosedUnderIsomorphisms
  let aL : X'.X.toSchPseudofunctor ⟶ ZStack.X.toSchPseudofunctor :=
    fst'.left.vcomp (schemeStackMap ι)
  let bL : X'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := snd'.left
  have hcell_eq : (show X'.X.toSchPseudofunctor ⟶ ZStack.X.toSchPseudofunctor from aL) ≫
      (show ZStack.X.toSchPseudofunctor ⟶ (baseStackL S).X.toSchPseudofunctor from
        (toBaseHomL ZStack).left) =
      (show X'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from bL) ≫
      (show Y.X.toSchPseudofunctor ⟶ (baseStackL S).X.toSchPseudofunctor from
        (toBaseHomL Y).left) := by
    apply strongTrans_eq_of_pt
    intro T x
    have hx_iso := hom_eq (yoneda.obj S) x.iso.hom
    have hL : pt (yoneda.obj S)
        (((toBaseHomL CStack).left.app ⟨op T⟩).toFunctor.obj x.fst) =
        x.fst.down.as ≫ hC := by
      have h := congrArg (fun τ => pt (yoneda.obj S) ((τ.app ⟨op T⟩).toFunctor.obj x.fst))
        (toBaseHomL_left CStack)
      exact h
    have hR : pt (yoneda.obj S)
        (((toBaseHomL Y).left.app ⟨op T⟩).toFunctor.obj x.snd) = Y.str x.snd := by
      have h := congrArg (fun τ => pt (yoneda.obj S) ((τ.app ⟨op T⟩).toFunctor.obj x.snd))
        (toBaseHomL_left Y)
      exact h
    have hZ_pt : pt (yoneda.obj S)
        (((toBaseHomL ZStack).left.app ⟨op T⟩).toFunctor.obj
          ((aL.app ⟨op T⟩).toFunctor.obj x)) = (x.fst.down.as ≫ ι) ≫ hZ := by
      have h := congrArg (fun τ => pt (yoneda.obj S)
          ((τ.app ⟨op T⟩).toFunctor.obj ((aL.app ⟨op T⟩).toFunctor.obj x)))
        (toBaseHomL_left ZStack)
      exact h
    have hY_pt : pt (yoneda.obj S)
        (((toBaseHomL Y).left.app ⟨op T⟩).toFunctor.obj ((bL.app ⟨op T⟩).toFunctor.obj x)) =
        Y.str x.snd := hR
    change pt (yoneda.obj S)
        (((toBaseHomL ZStack).left.app ⟨op T⟩).toFunctor.obj
          ((aL.app ⟨op T⟩).toFunctor.obj x)) =
      pt (yoneda.obj S)
        (((toBaseHomL Y).left.app ⟨op T⟩).toFunctor.obj
          ((bL.app ⟨op T⟩).toFunctor.obj x))
    rw [hZ_pt, hY_pt, Category.assoc, hι]
    exact hL.symm.trans (hx_iso.trans hR)
  let eAmb : X'.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      (toBaseHomL ZStack).left (toBaseHomL Y).left aL bL (eqToIso hcell_eq)
  have heAmb_mem : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : X'.X.toSchPseudofunctor.obj T),
      XW.objects.prop T ((eAmb.app T).toFunctor.obj x) := by
    intro T x
    exact (ClosedSubstack.mem_inverseImage_iff W fst.left T ((eAmb.app T).toFunctor.obj x)).mpr
      ((hW T.as.unop (x.fst.down.as ≫ ι)).mpr ⟨x.fst.down.as, rfl⟩)
  -- Factor `eAmb` through the full sub-pseudofunctor `XW.toStack`.
  let eLeftApp (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      X'.X.toSchPseudofunctor.obj T ⥤ (XW.toStackOver X).X.toSchPseudofunctor.obj T :=
    { obj := fun x => ⟨(eAmb.app T).toFunctor.obj x, heAmb_mem T x⟩
      map := fun f => ObjectProperty.homMk ((eAmb.app T).toFunctor.map f)
      map_id := fun x => ObjectProperty.hom_ext _ ((eAmb.app T).toFunctor.map_id x)
      map_comp := fun f g => ObjectProperty.hom_ext _ ((eAmb.app T).toFunctor.map_comp f g) }
  let eLeft : X'.X.toSchPseudofunctor ⟶ (XW.toStackOver X).X.toSchPseudofunctor :=
    { app := fun T => (eLeftApp T).toCatHom
      naturality := fun {T₁ T₂} u =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun x =>
            { hom := ObjectProperty.homMk ((eAmb.naturality u).hom.toNatTrans.app x)
              inv := ObjectProperty.homMk ((eAmb.naturality u).inv.toNatTrans.app x)
              hom_inv_id := ObjectProperty.hom_ext _
                (congrArg (fun τ => τ.toNatTrans.app x) (eAmb.naturality u).hom_inv_id)
              inv_hom_id := ObjectProperty.hom_ext _
                (congrArg (fun τ => τ.toNatTrans.app x) (eAmb.naturality u).inv_hom_id) })
          (fun f => ObjectProperty.hom_ext _
            ((eAmb.naturality u).hom.toNatTrans.naturality f)))
      naturality_naturality := fun {a b f g} η => by
        obtain rfl : f = g := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        apply Cat.Hom₂.ext
        ext x
        exact ObjectProperty.hom_ext _
          (congrArg (fun τ => τ.toNatTrans.app x) (eAmb.naturality_naturality (𝟙 f)))
      naturality_id := fun a => by
        apply Cat.Hom₂.ext
        ext x
        exact ObjectProperty.hom_ext _
          (congrArg (fun τ => τ.toNatTrans.app x) (eAmb.naturality_id a))
      naturality_comp := fun {a b c} f g => by
        apply Cat.Hom₂.ext
        ext x
        exact ObjectProperty.hom_ext _
          (congrArg (fun τ => τ.toNatTrans.app x) (eAmb.naturality_comp f g)) }
  have heLeft_incl :
      (show X'.X.toSchPseudofunctor ⟶ (XW.toStackOver X).X.toSchPseudofunctor from eLeft) ≫
        (show (XW.toStackOver X).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from i.left) ≅
        eAmb :=
    Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (fun f => by
      ext x
      change 𝟙 _ ≫ (eAmb.naturality f).hom.toNatTrans.app x =
        (𝟙 _ ≫ (eAmb.naturality f).hom.toNatTrans.app x ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
          (X.X.toSchPseudofunctor.map f).toFunctor.map (𝟙 _)
      simp)
  have heLeft_base : eLeft.vcomp (XW.toStackOver X).toBase = X'.toBase := by
    apply strongTrans_eq_of_pt
    intro T x
    change (x.fst.down.as ≫ ι) ≫ hZ = x.fst.down.as ≫ hC
    rw [Category.assoc, hι]
  have heLeft_fst : eLeft.vcomp (i.left.vcomp fst.left) = fst'.left.vcomp (schemeStackMap ι) := by
    apply strongTrans_eq_of_pt
    intro T x
    rfl
  let e : StackOver.Hom X' (XW.toStackOver X) := Over.homMk eLeft heLeft_base
  have heLeft_snd :
      (show X'.X.toSchPseudofunctor ⟶ (XW.toStackOver X).X.toSchPseudofunctor from eLeft) ≫
        (show (XW.toStackOver X).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from i.left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from snd.left) ≅
        (show X'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from snd'.left) :=
    (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso heLeft_incl
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from snd.left) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u}
        (toBaseHomL ZStack).left (toBaseHomL Y).left aL bL (eqToIso hcell_eq)
  refine ⟨e, ?_, ⟨heLeft_snd⟩, heLeft_fst⟩
  -- Prove fibrewise equivalence at each test scheme `T`.
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  have hmem_T : ∀ z : (XW.toStackOver X).X.toSchPseudofunctor.obj ⟨op T⟩,
      ∃ g : T ⟶ C, g ≫ ι = z.obj.fst.down.as := fun z =>
    (hW T z.obj.fst.down.as).mp
      ((ClosedSubstack.mem_inverseImage_iff W fst.left ⟨op T⟩ z.obj).mp z.property)
  have hstr_z : ∀ z : (XW.toStackOver X).X.toSchPseudofunctor.obj ⟨op T⟩,
      ((toBaseHomL CStack).left.app ⟨op T⟩).toFunctor.obj ⟨⟨(hmem_T z).choose⟩⟩ =
        ((toBaseHomL Y).left.app ⟨op T⟩).toFunctor.obj z.obj.snd := by
    intro z
    have hZ_iso := hom_eq (yoneda.obj S) z.obj.iso.hom
    have hL : pt (yoneda.obj S)
        (((toBaseHomL ZStack).left.app ⟨op T⟩).toFunctor.obj z.obj.fst) =
        z.obj.fst.down.as ≫ hZ :=
      congrArg (fun τ => pt (yoneda.obj S) ((τ.app ⟨op T⟩).toFunctor.obj z.obj.fst))
        (toBaseHomL_left ZStack)
    have hR : pt (yoneda.obj S)
        (((toBaseHomL Y).left.app ⟨op T⟩).toFunctor.obj z.obj.snd) = Y.str z.obj.snd :=
      congrArg (fun τ => pt (yoneda.obj S) ((τ.app ⟨op T⟩).toFunctor.obj z.obj.snd))
        (toBaseHomL_left Y)
    have hg : (hmem_T z).choose ≫ hC = Y.str z.obj.snd := by
      rw [← hι, ← Category.assoc, (hmem_T z).choose_spec]
      exact hL.symm.trans (hZ_iso.trans hR)
    have h1 : ((toBaseHomL CStack).left.app ⟨op T⟩).toFunctor.obj ⟨⟨(hmem_T z).choose⟩⟩ =
        (CStack.toBase.app ⟨op T⟩).toFunctor.obj ⟨⟨(hmem_T z).choose⟩⟩ :=
      congrArg (fun τ => (τ.app ⟨op T⟩).toFunctor.obj ⟨⟨(hmem_T z).choose⟩⟩)
        (toBaseHomL_left CStack)
    have h2 : ((toBaseHomL Y).left.app ⟨op T⟩).toFunctor.obj z.obj.snd =
        (Y.toBase.app ⟨op T⟩).toFunctor.obj z.obj.snd :=
      congrArg (fun τ => (τ.app ⟨op T⟩).toFunctor.obj z.obj.snd)
        (toBaseHomL_left Y)
    exact h1.trans ((ULift.ext (Discrete.ext hg)).trans h2.symm)
  let invFun : (XW.toStackOver X).X.toSchPseudofunctor.obj ⟨op T⟩ ⥤
      X'.X.toSchPseudofunctor.obj ⟨op T⟩ :=
    { obj := fun z =>
        { fst := ⟨⟨(hmem_T z).choose⟩⟩
          snd := z.obj.snd
          iso := eqToIso (hstr_z z) }
      map := fun {z₁ z₂} k =>
        { fst := Discrete.eqToHom ((cancel_mono ι).mp
            ((hmem_T z₁).choose_spec.trans
              ((Discrete.eq_of_hom k.hom.fst).trans (hmem_T z₂).choose_spec.symm)))
          snd := k.hom.snd
          w := Discrete.hom_eq }
      map_id := fun _ => CategoricalPullback.hom_ext Discrete.hom_eq rfl
      map_comp := fun _ _ => CategoricalPullback.hom_ext Discrete.hom_eq rfl }
  refine Functor.IsEquivalence.mk' invFun
    (NatIso.ofComponents (fun x =>
      { hom :=
          { fst := Discrete.eqToHom ((cancel_mono ι).mp
              ((hmem_T ((eLeftApp ⟨op T⟩).obj x)).choose_spec).symm)
            snd := 𝟙 x.snd
            w := Discrete.hom_eq }
        inv :=
          { fst := Discrete.eqToHom ((cancel_mono ι).mp
              ((hmem_T ((eLeftApp ⟨op T⟩).obj x)).choose_spec))
            snd := 𝟙 x.snd
            w := Discrete.hom_eq }
        hom_inv_id := CategoricalPullback.hom_ext Discrete.hom_eq (Category.comp_id _)
        inv_hom_id := CategoricalPullback.hom_ext Discrete.hom_eq (Category.comp_id _) })
      (fun f => CategoricalPullback.hom_ext Discrete.hom_eq (by
        change f.snd ≫ 𝟙 _ = 𝟙 _ ≫ f.snd
        simp)))
    (NatIso.ofComponents (fun z =>
      { hom := ObjectProperty.homMk
          { fst := Discrete.eqToHom (hmem_T z).choose_spec
            snd := 𝟙 z.obj.snd
            w := Discrete.hom_eq }
        inv := ObjectProperty.homMk
          { fst := Discrete.eqToHom (hmem_T z).choose_spec.symm
            snd := 𝟙 z.obj.snd
            w := Discrete.hom_eq }
        hom_inv_id := ObjectProperty.hom_ext _
          (CategoricalPullback.hom_ext Discrete.hom_eq (Category.comp_id _))
        inv_hom_id := ObjectProperty.hom_ext _
          (CategoricalPullback.hom_ext Discrete.hom_eq (Category.comp_id _)) })
      (fun k => ObjectProperty.hom_ext _
        (CategoricalPullback.hom_ext Discrete.hom_eq (by
          change k.hom.snd ≫ 𝟙 _ = 𝟙 _ ≫ k.hom.snd
          simp))))

/-- The closed substack `H` of `projStack K (n + 1)` cut out by Oka's hyperplane
`{Xₙ₊₁ = 0}` is fibrewise equivalent over `Spec K` to `projStack K n`. -/
theorem projStack_hyperplane_equiv (K : Type u) [CommRing K] (n : ℕ) :
    let Pn := projStack K (n + 1)
    let Pm := projStack K n
    let H : ClosedSubstack Pn.X :=
      Classical.choose (closedSubstack_of_isClosedImmersion
        (AlgebraicGeometry.ProjectiveSpace.hyperplane n K))
    ∃ φ : StackOver.Hom Pm (H.toStackOver Pn),
      φ.left.IsFiberwiseEquiv ∧
      φ.left.vcomp (H.inclusionOver Pn).left =
        schemeStackMap (AlgebraicGeometry.ProjectiveSpace.hyperplane n K) := by
  intro Pn Pm H
  exact closedImmersion_closedSubstack_equiv
    (AlgebraicGeometry.ProjectiveSpace.toSpec n K)
    (AlgebraicGeometry.ProjectiveSpace.toSpec (n + 1) K)
    (AlgebraicGeometry.ProjectiveSpace.hyperplane n K)
    (AlgebraicGeometry.ProjectiveSpace.hyperplane_toSpec)
    H
    (Classical.choose_spec (closedSubstack_of_isClosedImmersion
      (AlgebraicGeometry.ProjectiveSpace.hyperplane n K)))

/-- The inverse image in `ℙ^{n+1}_K ×_{Spec K} Y` of Oka's hyperplane `{Xₙ₊₁ = 0}` is fibrewise
equivalent over `Y` to `ℙ^n_K ×_{Spec K} Y`, compatibly with both projections. -/
theorem projProduct_hyperplane_inverseImage_equiv (K : Type u) [CommRing K] (n : ℕ)
    (Y : StackOver (Spec (CommRingCat.of K))) :
    let Pn := projStack K (n + 1)
    let Pm := projStack K n
    let X := StackOver.twoFibreProduct (toBaseHomL Pn) (toBaseHomL Y)
    let fst := StackOver.twoFibreProductFst (toBaseHomL Pn) (toBaseHomL Y)
    let snd := StackOver.twoFibreProductSnd (toBaseHomL Pn) (toBaseHomL Y)
    let H : ClosedSubstack Pn.X :=
      Classical.choose (closedSubstack_of_isClosedImmersion
        (AlgebraicGeometry.ProjectiveSpace.hyperplane n K))
    let XH : ClosedSubstack X.X := H.inverseImage fst.left
    let i := ClosedSubstack.inclusionOver X XH
    let X' := StackOver.twoFibreProduct (toBaseHomL Pm) (toBaseHomL Y)
    let fst' := StackOver.twoFibreProductFst (toBaseHomL Pm) (toBaseHomL Y)
    let snd' := StackOver.twoFibreProductSnd (toBaseHomL Pm) (toBaseHomL Y)
    ∃ e : StackOver.Hom X' (XH.toStackOver X),
      e.left.IsFiberwiseEquiv ∧
      Nonempty
        ((show X'.X.toSchPseudofunctor ⟶ (XH.toStackOver X).X.toSchPseudofunctor from e.left) ≫
          (show (XH.toStackOver X).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from i.left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from snd.left) ≅
          (show X'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from snd'.left)) ∧
      e.left.vcomp (i.left.vcomp fst.left) =
        fst'.left.vcomp (schemeStackMap (AlgebraicGeometry.ProjectiveSpace.hyperplane n K)) := by
  intro Pn Pm X fst snd H XH i X' fst' snd'
  exact closedImmersion_twoFibreProduct_inverseImage_equiv
    (AlgebraicGeometry.ProjectiveSpace.toSpec n K)
    (AlgebraicGeometry.ProjectiveSpace.toSpec (n + 1) K)
    (AlgebraicGeometry.ProjectiveSpace.hyperplane n K)
    (AlgebraicGeometry.ProjectiveSpace.hyperplane_toSpec)
    H
    (Classical.choose_spec (closedSubstack_of_isClosedImmersion
      (AlgebraicGeometry.ProjectiveSpace.hyperplane n K)))
    Y

end HodgeAtoms.Stack
