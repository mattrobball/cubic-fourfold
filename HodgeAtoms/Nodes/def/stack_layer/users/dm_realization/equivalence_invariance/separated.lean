module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# An equivalence over a base carries the property: separated over B
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For stacks `𝒳`, `𝒴` over a scheme `B` and a morphism `e : 𝒳 ⟶ 𝒴` over `B` whose component
over every scheme is an equivalence of fibre groupoids: if `𝒳` is
separated over `B`, so is `𝒴`. -/
@[blueprint "def.stack_layer.users.dm_realization.equivalence_invariance.separated"]
theorem equivalence_invariance_separated {B : Scheme.{u}} {𝒳 𝒴 : StackOver B}
    (e : StackOver.Hom 𝒳 𝒴) (he : e.left.IsFiberwiseEquiv)
    (h : dmFiniteTypeProperStacks.IsSeparatedStack 𝒳) :
    dmFiniteTypeProperStacks.IsSeparatedStack 𝒴 := by
  open scoped Bicategory Pseudofunctor.StrongTrans in
  obtain ⟨hAlgX, hSepX⟩ := h
  let FX : SchPseudofunctor.{u} := 𝒳.X.toSchPseudofunctor
  let FY : SchPseudofunctor.{u} := 𝒴.X.toSchPseudofunctor
  let eL : FX ⟶ FY := e.left
  let E : ∀ b : Scheme.{u}ᵒᵖ, CategoryTheory.Equivalence (FX.obj ⟨b⟩) (FY.obj ⟨b⟩) := fun b =>
    letI : (eL.app ⟨b⟩).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff e.left).mp he b.unop
    (eL.app ⟨b⟩).toFunctor.asEquivalence
  let hff : ∀ b : Scheme.{u}ᵒᵖ, (eL.app ⟨b⟩).toFunctor.FullyFaithful := fun b =>
    (E b).fullyFaithfulFunctor
  have subScheme : ∀ {V : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {M N : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩} (p q : M ⟶ N), p = q := by
    intro V b M N p q
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    rfl
  have discEq : ∀ {V : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩} (_k : x ⟶ y), x = y := by
    intro V b x y k
    have h := hom_eq (yoneda.obj V) k
    cases x with
    | up x =>
      cases y with
      | up y =>
        cases x; cases y
        exact congrArg (fun z => ULift.up (Discrete.mk z)) h
  have hmap2_eq : ∀ {F : SchPseudofunctor.{u}} {c d : LocallyDiscrete Scheme.{u}ᵒᵖ}
      (w : F.obj c) {f₁ f₂ : c ⟶ d} (η : f₁ ⟶ f₂),
      (F.map₂ η).toNatTrans.app w = eqToHom (congrArg (fun k => (F.map k).toFunctor.obj w)
        (by cases f₁; cases f₂; exact congrArg _ (Discrete.eq_of_hom η))) := by
    intro F c d w f₁ f₂ η
    have heq : f₁ = f₂ := by cases f₁; cases f₂; exact congrArg _ (Discrete.eq_of_hom η)
    subst heq
    have hη : η = 𝟙 f₁ := Subsingleton.elim _ _
    rw [hη, F.map₂_id]
    rfl
  -- Step 1: Any morphism `a : h_T ⟶ 𝒴.X` lifts along `e.left` up to natural isomorphism.
  have hLift : ∀ (T : Scheme.{u}) (a : (schemeStack T).toSchPseudofunctor ⟶ FY),
      ∃ (a' : (schemeStack T).toSchPseudofunctor ⟶ FX)
        (α : ∀ b : Scheme.{u}ᵒᵖ, (a'.app ⟨b⟩).toFunctor ⋙ (eL.app ⟨b⟩).toFunctor ≅ (a.app ⟨b⟩).toFunctor),
        ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩),
          ((a' ≫ eL).naturality u.toLoc).hom.toNatTrans.app x ≫
            (FY.map u.toLoc).toFunctor.map ((α b).hom.app x) =
          (α b').hom.app (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x) ≫
            (a.naturality u.toLoc).hom.toNatTrans.app x := by
    intro T a
    let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨𝟙 T⟩⟩
    let y₀ : FY.obj ⟨op T⟩ := (a.app ⟨op T⟩).toFunctor.obj idT
    let w : FX.obj ⟨op T⟩ := (E (op T)).inverse.obj y₀
    let ε₀ : (eL.app ⟨op T⟩).toFunctor.obj w ≅ y₀ := (E (op T)).counitIso.app y₀
    let a' : (schemeStack T).toSchPseudofunctor ⟶ FX :=
      { app := fun b =>
          Cat.Hom.ofFunctor
            { obj := fun x => (FX.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.obj w
              map := fun {x y} k => eqToHom (by
                have hxy : x = y := discEq k
                subst hxy; rfl)
              map_id := fun _ => by simp
              map_comp := fun {x y z} f g => by simp }
        naturality := fun {b b'} v =>
          Cat.Hom.isoMk
            (NatIso.ofComponents
              (fun x =>
                (Cat.Hom.toNatIso (FX.mapComp (pt (yoneda.obj T) x).op.toLoc v)).app w)
              (fun {x y} k => by
                have hxy : x = y := discEq k
                subst hxy
                have hk : k = 𝟙 x := subScheme k (𝟙 x)
                subst hk
                simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]))
        naturality_naturality := fun {b b'} {v₁ v₂} η => by
          have hv : v₁ = v₂ := by
            cases v₁; cases v₂; exact congrArg _ (Discrete.eq_of_hom η)
          subst hv
          have hη : η = 𝟙 v₁ := Subsingleton.elim _ _
          rw [hη]
          simp
        naturality_id := fun b => by
          ext x
          change (FX.mapComp (pt (yoneda.obj T) x).op.toLoc (𝟙 b)).hom.toNatTrans.app w ≫
              (FX.mapId b).hom.toNatTrans.app ((FX.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.obj w) = _
          have h := FX.mapComp_id_right_hom_app (pt (yoneda.obj T) x).op.toLoc w
          rw [h, Category.assoc]
          have hcancel : (FX.mapId b).inv.toNatTrans.app
                ((FX.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.obj w) ≫
              (FX.mapId b).hom.toNatTrans.app
                ((FX.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.obj w) = 𝟙 _ := by
            simp
          rw [hcancel]
          trans (FX.map₂ (Bicategory.rightUnitor (pt (yoneda.obj T) x).op.toLoc).hom).toNatTrans.app w
          · exact Category.comp_id _
          · rw [hmap2_eq]
            simp
            rfl
        naturality_comp := fun {b₀ b₁ b₂} v₁ v₂ => by
          ext x
          have h := FX.mapComp_assoc_right_hom_app (pt (yoneda.obj T) x).op.toLoc v₁ v₂ w
          rw [hmap2_eq] at h
          simp
          exact h }
    have hpt_id : ∀ (b : Scheme.{u}ᵒᵖ) (x : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩),
        ((schemeStack T).toSchPseudofunctor.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.obj idT = x := by
      intro b x
      apply pt_injective
      change (pt (yoneda.obj T) x) ≫ 𝟙 T = pt (yoneda.obj T) x
      exact Category.comp_id _
    let α : ∀ b : Scheme.{u}ᵒᵖ, (a'.app ⟨b⟩).toFunctor ⋙ (eL.app ⟨b⟩).toFunctor ≅ (a.app ⟨b⟩).toFunctor := fun b =>
      NatIso.ofComponents
        (fun x =>
          (Cat.Hom.toNatIso (eL.naturality (pt (yoneda.obj T) x).op.toLoc)).app w ≪≫
            (FY.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.mapIso ε₀ ≪≫
            ((Cat.Hom.toNatIso (a.naturality (pt (yoneda.obj T) x).op.toLoc)).app idT).symm ≪≫
            (a.app ⟨b⟩).toFunctor.mapIso (eqToIso (hpt_id b x)))
        (fun {x y} k => by
          have hxy : x = y := discEq k
          subst hxy
          have hk : k = 𝟙 x := subScheme k (𝟙 x)
          subst hk
          simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id])
    refine ⟨a', α, ?_⟩
    intro b b' u x
    let f : b.unop ⟶ T := pt (yoneda.obj T) x
    let f₁ : (⟨op T⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ ⟨b⟩ := f.op.toLoc
    let g₁ : (⟨b⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ ⟨b'⟩ := u.toLoc
    let x' : (schemeStack T).toSchPseudofunctor.obj ⟨b'⟩ :=
      ((schemeStack T).toSchPseudofunctor.map g₁).toFunctor.obj x
    have hcomp_app : ((a' ≫ eL).naturality g₁).hom.toNatTrans.app x =
        (eL.app ⟨b'⟩).toFunctor.map ((FX.mapComp f₁ g₁).hom.toNatTrans.app w) ≫
          (eL.naturality g₁).hom.toNatTrans.app ((FX.map f₁).toFunctor.obj w) :=
      Pseudofunctor.StrongTrans.comp_naturality_hom_app a' eL g₁ x
    have he_comp :
        (eL.app ⟨b'⟩).toFunctor.map ((FX.mapComp f₁ g₁).hom.toNatTrans.app w) ≫
          (eL.naturality g₁).hom.toNatTrans.app ((FX.map f₁).toFunctor.obj w) ≫
          (FY.map g₁).toFunctor.map ((eL.naturality f₁).hom.toNatTrans.app w) =
        (eL.naturality (f₁ ≫ g₁)).hom.toNatTrans.app w ≫
          (FY.mapComp f₁ g₁).hom.toNatTrans.app ((eL.app ⟨op T⟩).toFunctor.obj w) := by
      have h1 := Pseudofunctor.StrongTrans.naturality_comp_hom_app eL f₁ g₁ w
      have hinv : (FY.mapComp f₁ g₁).inv.toNatTrans.app ((eL.app ⟨op T⟩).toFunctor.obj w) ≫
          (FY.mapComp f₁ g₁).hom.toNatTrans.app ((eL.app ⟨op T⟩).toFunctor.obj w) = 𝟙 _ := by
        simp
      calc (eL.app ⟨b'⟩).toFunctor.map ((FX.mapComp f₁ g₁).hom.toNatTrans.app w) ≫
            (eL.naturality g₁).hom.toNatTrans.app ((FX.map f₁).toFunctor.obj w) ≫
            (FY.map g₁).toFunctor.map ((eL.naturality f₁).hom.toNatTrans.app w)
          = (eL.app ⟨b'⟩).toFunctor.map ((FX.mapComp f₁ g₁).hom.toNatTrans.app w) ≫
              (eL.naturality g₁).hom.toNatTrans.app ((FX.map f₁).toFunctor.obj w) ≫
              (FY.map g₁).toFunctor.map ((eL.naturality f₁).hom.toNatTrans.app w) ≫
              ((FY.mapComp f₁ g₁).inv.toNatTrans.app ((eL.app ⟨op T⟩).toFunctor.obj w) ≫
                (FY.mapComp f₁ g₁).hom.toNatTrans.app ((eL.app ⟨op T⟩).toFunctor.obj w)) := by
            rw [hinv]; erw [Category.comp_id]
        _ = ((eL.app ⟨b'⟩).toFunctor.map ((FX.mapComp f₁ g₁).hom.toNatTrans.app w) ≫
              (eL.naturality g₁).hom.toNatTrans.app ((FX.map f₁).toFunctor.obj w) ≫
              (FY.map g₁).toFunctor.map ((eL.naturality f₁).hom.toNatTrans.app w) ≫
              (FY.mapComp f₁ g₁).inv.toNatTrans.app ((eL.app ⟨op T⟩).toFunctor.obj w)) ≫
              (FY.mapComp f₁ g₁).hom.toNatTrans.app ((eL.app ⟨op T⟩).toFunctor.obj w) := by
            simp only [Category.assoc]
        _ = (eL.naturality (f₁ ≫ g₁)).hom.toNatTrans.app w ≫
              (FY.mapComp f₁ g₁).hom.toNatTrans.app ((eL.app ⟨op T⟩).toFunctor.obj w) := by
            rw [← h1]
    have hmapComp_ε :
        (FY.mapComp f₁ g₁).hom.toNatTrans.app ((eL.app ⟨op T⟩).toFunctor.obj w) ≫
          (FY.map g₁).toFunctor.map ((FY.map f₁).toFunctor.map ε₀.hom) =
        (FY.map (f₁ ≫ g₁)).toFunctor.map ε₀.hom ≫
          (FY.mapComp f₁ g₁).hom.toNatTrans.app y₀ :=
      ((Cat.Hom.toNatIso (FY.mapComp f₁ g₁)).hom.naturality ε₀.hom).symm
    have ha_comp :
        (FY.mapComp f₁ g₁).hom.toNatTrans.app y₀ ≫
          (FY.map g₁).toFunctor.map ((a.naturality f₁).inv.toNatTrans.app idT) =
        (a.naturality (f₁ ≫ g₁)).inv.toNatTrans.app idT ≫
          (a.app ⟨b'⟩).toFunctor.map (((schemeStack T).toSchPseudofunctor.mapComp f₁ g₁).hom.toNatTrans.app idT) ≫
          (a.naturality g₁).hom.toNatTrans.app (((schemeStack T).toSchPseudofunctor.map f₁).toFunctor.obj idT) := by
      have h1 := Pseudofunctor.StrongTrans.naturality_comp_hom_app a f₁ g₁ idT
      have hl : (a.naturality (f₁ ≫ g₁)).inv.toNatTrans.app idT ≫
          (a.naturality (f₁ ≫ g₁)).hom.toNatTrans.app idT = 𝟙 _ :=
        ((Cat.Hom.toNatIso (a.naturality (f₁ ≫ g₁))).app idT).inv_hom_id
      have hm : (FY.mapComp f₁ g₁).inv.toNatTrans.app y₀ ≫
          (FY.mapComp f₁ g₁).hom.toNatTrans.app y₀ = 𝟙 _ :=
        ((Cat.Hom.toNatIso (FY.mapComp f₁ g₁)).app y₀).inv_hom_id
      have hr : (a.naturality f₁).hom.toNatTrans.app idT ≫
          (a.naturality f₁).inv.toNatTrans.app idT = 𝟙 _ :=
        ((Cat.Hom.toNatIso (a.naturality f₁)).app idT).hom_inv_id
      calc (FY.mapComp f₁ g₁).hom.toNatTrans.app y₀ ≫
            (FY.map g₁).toFunctor.map ((a.naturality f₁).inv.toNatTrans.app idT)
          = ((a.naturality (f₁ ≫ g₁)).inv.toNatTrans.app idT ≫
              (a.naturality (f₁ ≫ g₁)).hom.toNatTrans.app idT) ≫
              (FY.mapComp f₁ g₁).hom.toNatTrans.app y₀ ≫
              (FY.map g₁).toFunctor.map ((a.naturality f₁).inv.toNatTrans.app idT) := by
            rw [hl]; erw [Category.id_comp]
        _ = (a.naturality (f₁ ≫ g₁)).inv.toNatTrans.app idT ≫
              (a.app ⟨b'⟩).toFunctor.map (((schemeStack T).toSchPseudofunctor.mapComp f₁ g₁).hom.toNatTrans.app idT) ≫
              (a.naturality g₁).hom.toNatTrans.app (((schemeStack T).toSchPseudofunctor.map f₁).toFunctor.obj idT) ≫
              (FY.map g₁).toFunctor.map ((a.naturality f₁).hom.toNatTrans.app idT) ≫
              ((FY.mapComp f₁ g₁).inv.toNatTrans.app y₀ ≫ (FY.mapComp f₁ g₁).hom.toNatTrans.app y₀) ≫
              (FY.map g₁).toFunctor.map ((a.naturality f₁).inv.toNatTrans.app idT) := by
            erw [h1]; repeat erw [Category.assoc]
        _ = (a.naturality (f₁ ≫ g₁)).inv.toNatTrans.app idT ≫
              (a.app ⟨b'⟩).toFunctor.map (((schemeStack T).toSchPseudofunctor.mapComp f₁ g₁).hom.toNatTrans.app idT) ≫
              (a.naturality g₁).hom.toNatTrans.app (((schemeStack T).toSchPseudofunctor.map f₁).toFunctor.obj idT) ≫
              ((FY.map g₁).toFunctor.map ((a.naturality f₁).hom.toNatTrans.app idT) ≫
                (FY.map g₁).toFunctor.map ((a.naturality f₁).inv.toNatTrans.app idT)) := by
            rw [hm]; erw [Category.id_comp]
        _ = (a.naturality (f₁ ≫ g₁)).inv.toNatTrans.app idT ≫
              (a.app ⟨b'⟩).toFunctor.map (((schemeStack T).toSchPseudofunctor.mapComp f₁ g₁).hom.toNatTrans.app idT) ≫
              (a.naturality g₁).hom.toNatTrans.app (((schemeStack T).toSchPseudofunctor.map f₁).toFunctor.obj idT) := by
            rw [← (FY.map g₁).toFunctor.map_comp, hr]
            erw [(FY.map g₁).toFunctor.map_id, Category.comp_id]
    have ha_nat :
        (a.naturality g₁).hom.toNatTrans.app (((schemeStack T).toSchPseudofunctor.map f₁).toFunctor.obj idT) ≫
          (FY.map g₁).toFunctor.map ((a.app ⟨b⟩).toFunctor.map (eqToHom (hpt_id b x))) =
        (a.app ⟨b'⟩).toFunctor.map (((schemeStack T).toSchPseudofunctor.map g₁).toFunctor.map (eqToHom (hpt_id b x))) ≫
          (a.naturality g₁).hom.toNatTrans.app x :=
      ((Cat.Hom.toNatIso (a.naturality g₁)).hom.naturality (eqToHom (hpt_id b x))).symm
    have hdisc_arrow :
        ((schemeStack T).toSchPseudofunctor.mapComp f₁ g₁).hom.toNatTrans.app idT ≫
          ((schemeStack T).toSchPseudofunctor.map g₁).toFunctor.map (eqToHom (hpt_id b x)) =
        eqToHom (hpt_id b' x') :=
      subScheme _ _
    change ((a' ≫ eL).naturality g₁).hom.toNatTrans.app x ≫
        (FY.map g₁).toFunctor.map
          ((eL.naturality f₁).hom.toNatTrans.app w ≫
            (FY.map f₁).toFunctor.map ε₀.hom ≫
            (a.naturality f₁).inv.toNatTrans.app idT ≫
            (a.app ⟨b⟩).toFunctor.map (eqToHom (hpt_id b x))) =
      ((eL.naturality (f₁ ≫ g₁)).hom.toNatTrans.app w ≫
        (FY.map (f₁ ≫ g₁)).toFunctor.map ε₀.hom ≫
        (a.naturality (f₁ ≫ g₁)).inv.toNatTrans.app idT ≫
        (a.app ⟨b'⟩).toFunctor.map (eqToHom (hpt_id b' x'))) ≫
        (a.naturality g₁).hom.toNatTrans.app x
    rw [hcomp_app]
    erw [(FY.map g₁).toFunctor.map_comp, (FY.map g₁).toFunctor.map_comp,
      (FY.map g₁).toFunctor.map_comp]
    erw [Category.assoc]
    calc (eL.app ⟨b'⟩).toFunctor.map ((FX.mapComp f₁ g₁).hom.toNatTrans.app w) ≫
          (eL.naturality g₁).hom.toNatTrans.app ((FX.map f₁).toFunctor.obj w) ≫
          (FY.map g₁).toFunctor.map ((eL.naturality f₁).hom.toNatTrans.app w) ≫
          (FY.map g₁).toFunctor.map ((FY.map f₁).toFunctor.map ε₀.hom) ≫
          (FY.map g₁).toFunctor.map ((a.naturality f₁).inv.toNatTrans.app idT) ≫
          (FY.map g₁).toFunctor.map ((a.app ⟨b⟩).toFunctor.map (eqToHom (hpt_id b x)))
        = ((eL.app ⟨b'⟩).toFunctor.map ((FX.mapComp f₁ g₁).hom.toNatTrans.app w) ≫
            (eL.naturality g₁).hom.toNatTrans.app ((FX.map f₁).toFunctor.obj w) ≫
            (FY.map g₁).toFunctor.map ((eL.naturality f₁).hom.toNatTrans.app w)) ≫
          (FY.map g₁).toFunctor.map ((FY.map f₁).toFunctor.map ε₀.hom) ≫
          (FY.map g₁).toFunctor.map ((a.naturality f₁).inv.toNatTrans.app idT) ≫
          (FY.map g₁).toFunctor.map ((a.app ⟨b⟩).toFunctor.map (eqToHom (hpt_id b x))) := by
          repeat erw [Category.assoc]
      _ = (eL.naturality (f₁ ≫ g₁)).hom.toNatTrans.app w ≫
          ((FY.mapComp f₁ g₁).hom.toNatTrans.app ((eL.app ⟨op T⟩).toFunctor.obj w) ≫
            (FY.map g₁).toFunctor.map ((FY.map f₁).toFunctor.map ε₀.hom)) ≫
          (FY.map g₁).toFunctor.map ((a.naturality f₁).inv.toNatTrans.app idT) ≫
          (FY.map g₁).toFunctor.map ((a.app ⟨b⟩).toFunctor.map (eqToHom (hpt_id b x))) := by
          erw [he_comp]; repeat erw [Category.assoc]
      _ = (eL.naturality (f₁ ≫ g₁)).hom.toNatTrans.app w ≫
          (FY.map (f₁ ≫ g₁)).toFunctor.map ε₀.hom ≫
          ((FY.mapComp f₁ g₁).hom.toNatTrans.app y₀ ≫
            (FY.map g₁).toFunctor.map ((a.naturality f₁).inv.toNatTrans.app idT)) ≫
          (FY.map g₁).toFunctor.map ((a.app ⟨b⟩).toFunctor.map (eqToHom (hpt_id b x))) := by
          erw [hmapComp_ε]; repeat erw [Category.assoc]
      _ = (eL.naturality (f₁ ≫ g₁)).hom.toNatTrans.app w ≫
          (FY.map (f₁ ≫ g₁)).toFunctor.map ε₀.hom ≫
          (a.naturality (f₁ ≫ g₁)).inv.toNatTrans.app idT ≫
          (a.app ⟨b'⟩).toFunctor.map (((schemeStack T).toSchPseudofunctor.mapComp f₁ g₁).hom.toNatTrans.app idT) ≫
          ((a.naturality g₁).hom.toNatTrans.app (((schemeStack T).toSchPseudofunctor.map f₁).toFunctor.obj idT) ≫
            (FY.map g₁).toFunctor.map ((a.app ⟨b⟩).toFunctor.map (eqToHom (hpt_id b x)))) := by
          erw [ha_comp]; repeat erw [Category.assoc]
      _ = (eL.naturality (f₁ ≫ g₁)).hom.toNatTrans.app w ≫
          (FY.map (f₁ ≫ g₁)).toFunctor.map ε₀.hom ≫
          (a.naturality (f₁ ≫ g₁)).inv.toNatTrans.app idT ≫
          ((a.app ⟨b'⟩).toFunctor.map (((schemeStack T).toSchPseudofunctor.mapComp f₁ g₁).hom.toNatTrans.app idT) ≫
            (a.app ⟨b'⟩).toFunctor.map (((schemeStack T).toSchPseudofunctor.map g₁).toFunctor.map (eqToHom (hpt_id b x)))) ≫
          (a.naturality g₁).hom.toNatTrans.app x := by
          erw [ha_nat]; repeat erw [Category.assoc]
      _ = ((eL.naturality (f₁ ≫ g₁)).hom.toNatTrans.app w ≫
          (FY.map (f₁ ≫ g₁)).toFunctor.map ε₀.hom ≫
          (a.naturality (f₁ ≫ g₁)).inv.toNatTrans.app idT ≫
          (a.app ⟨b'⟩).toFunctor.map (eqToHom (hpt_id b' x'))) ≫
          (a.naturality g₁).hom.toNatTrans.app x := by
          erw [← (a.app ⟨b'⟩).toFunctor.map_comp, hdisc_arrow]; repeat erw [Category.assoc]
          rfl
  -- Step 2: Equivalence of categorical pullbacks along `eL` and natural isos `α, β`.
  have h2fp : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (g.app ⟨b⟩).toFunctor),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj c).iso.hom =
        (f.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
          (G.map u.toLoc).toFunctor.map c.iso.hom ≫
          (g.naturality u.toLoc).inv.toNatTrans.app c.snd := by
    intro F G H f g b b' u c
    rfl
  let mapPB {U T : Scheme.{u}}
      (a' : (schemeStack U).toSchPseudofunctor ⟶ FX)
      (a : (schemeStack U).toSchPseudofunctor ⟶ FY)
      (α : ∀ b : Scheme.{u}ᵒᵖ, (a'.app ⟨b⟩).toFunctor ⋙ (eL.app ⟨b⟩).toFunctor ≅ (a.app ⟨b⟩).toFunctor)
      (t' : (schemeStack T).toSchPseudofunctor ⟶ FX)
      (t : (schemeStack T).toSchPseudofunctor ⟶ FY)
      (β : ∀ b : Scheme.{u}ᵒᵖ, (t'.app ⟨b⟩).toFunctor ⋙ (eL.app ⟨b⟩).toFunctor ≅ (t.app ⟨b⟩).toFunctor)
      (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a'.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { obj := fun c =>
        ⟨c.fst, c.snd, ((α b).app c.fst).symm ≪≫ (eL.app ⟨b⟩).toFunctor.mapIso c.iso ≪≫ (β b).app c.snd⟩
      map := fun {c₁ c₂} k =>
        ⟨k.fst, k.snd, by
          change (a.app ⟨b⟩).toFunctor.map k.fst ≫
              ((α b).inv.app c₂.fst ≫ (eL.app ⟨b⟩).toFunctor.map c₂.iso.hom ≫ (β b).hom.app c₂.snd) =
            ((α b).inv.app c₁.fst ≫ (eL.app ⟨b⟩).toFunctor.map c₁.iso.hom ≫ (β b).hom.app c₁.snd) ≫
              (t.app ⟨b⟩).toFunctor.map k.snd
          have hαk : (a.app ⟨b⟩).toFunctor.map k.fst ≫ (α b).inv.app c₂.fst =
              (α b).inv.app c₁.fst ≫ (eL.app ⟨b⟩).toFunctor.map ((a'.app ⟨b⟩).toFunctor.map k.fst) :=
            (α b).inv.naturality k.fst
          have hβk : (eL.app ⟨b⟩).toFunctor.map ((t'.app ⟨b⟩).toFunctor.map k.snd) ≫ (β b).hom.app c₂.snd =
              (β b).hom.app c₁.snd ≫ (t.app ⟨b⟩).toFunctor.map k.snd :=
            (β b).hom.naturality k.snd
          calc (a.app ⟨b⟩).toFunctor.map k.fst ≫
                ((α b).inv.app c₂.fst ≫ (eL.app ⟨b⟩).toFunctor.map c₂.iso.hom ≫ (β b).hom.app c₂.snd)
              = ((a.app ⟨b⟩).toFunctor.map k.fst ≫ (α b).inv.app c₂.fst) ≫
                  (eL.app ⟨b⟩).toFunctor.map c₂.iso.hom ≫ (β b).hom.app c₂.snd := by
                simp only [Category.assoc]
            _ = (α b).inv.app c₁.fst ≫
                  ((eL.app ⟨b⟩).toFunctor.map ((a'.app ⟨b⟩).toFunctor.map k.fst) ≫
                    (eL.app ⟨b⟩).toFunctor.map c₂.iso.hom) ≫ (β b).hom.app c₂.snd := by
                rw [hαk]; simp only [Category.assoc]
            _ = (α b).inv.app c₁.fst ≫
                  ((eL.app ⟨b⟩).toFunctor.map c₁.iso.hom ≫
                    (eL.app ⟨b⟩).toFunctor.map ((t'.app ⟨b⟩).toFunctor.map k.snd)) ≫ (β b).hom.app c₂.snd := by
                rw [← (eL.app ⟨b⟩).toFunctor.map_comp, k.w, (eL.app ⟨b⟩).toFunctor.map_comp]
            _ = ((α b).inv.app c₁.fst ≫ (eL.app ⟨b⟩).toFunctor.map c₁.iso.hom ≫ (β b).hom.app c₁.snd) ≫
                  (t.app ⟨b⟩).toFunctor.map k.snd := by
                simp only [Category.assoc, hβk]⟩ }
  let invPB {U T : Scheme.{u}}
      (a' : (schemeStack U).toSchPseudofunctor ⟶ FX)
      (a : (schemeStack U).toSchPseudofunctor ⟶ FY)
      (α : ∀ b : Scheme.{u}ᵒᵖ, (a'.app ⟨b⟩).toFunctor ⋙ (eL.app ⟨b⟩).toFunctor ≅ (a.app ⟨b⟩).toFunctor)
      (t' : (schemeStack T).toSchPseudofunctor ⟶ FX)
      (t : (schemeStack T).toSchPseudofunctor ⟶ FY)
      (β : ∀ b : Scheme.{u}ᵒᵖ, (t'.app ⟨b⟩).toFunctor ⋙ (eL.app ⟨b⟩).toFunctor ≅ (t.app ⟨b⟩).toFunctor)
      (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (a'.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor :=
    { obj := fun c =>
        ⟨c.fst, c.snd, (hff b).preimageIso ((α b).app c.fst ≪≫ c.iso ≪≫ ((β b).app c.snd).symm)⟩
      map := fun {c₁ c₂} k =>
        ⟨k.fst, k.snd, (hff b).map_injective (by
          rw [(eL.app ⟨b⟩).toFunctor.map_comp, (eL.app ⟨b⟩).toFunctor.map_comp]
          change (eL.app ⟨b⟩).toFunctor.map ((a'.app ⟨b⟩).toFunctor.map k.fst) ≫
              (eL.app ⟨b⟩).toFunctor.map ((hff b).preimage ((α b).hom.app c₂.fst ≫ c₂.iso.hom ≫ (β b).inv.app c₂.snd)) =
            (eL.app ⟨b⟩).toFunctor.map ((hff b).preimage ((α b).hom.app c₁.fst ≫ c₁.iso.hom ≫ (β b).inv.app c₁.snd)) ≫
              (eL.app ⟨b⟩).toFunctor.map ((t'.app ⟨b⟩).toFunctor.map k.snd)
          rw [(hff b).map_preimage, (hff b).map_preimage]
          have h1 : (eL.app ⟨b⟩).toFunctor.map ((a'.app ⟨b⟩).toFunctor.map k.fst) ≫ (α b).hom.app c₂.fst =
              (α b).hom.app c₁.fst ≫ (a.app ⟨b⟩).toFunctor.map k.fst := (α b).hom.naturality k.fst
          have h2 : (t.app ⟨b⟩).toFunctor.map k.snd ≫ (β b).inv.app c₂.snd =
              (β b).inv.app c₁.snd ≫ (eL.app ⟨b⟩).toFunctor.map ((t'.app ⟨b⟩).toFunctor.map k.snd) :=
            (β b).inv.naturality k.snd
          calc (eL.app ⟨b⟩).toFunctor.map ((a'.app ⟨b⟩).toFunctor.map k.fst) ≫
                ((α b).hom.app c₂.fst ≫ c₂.iso.hom ≫ (β b).inv.app c₂.snd)
              = ((eL.app ⟨b⟩).toFunctor.map ((a'.app ⟨b⟩).toFunctor.map k.fst) ≫ (α b).hom.app c₂.fst) ≫
                  c₂.iso.hom ≫ (β b).inv.app c₂.snd := by
                simp only [Category.assoc]
            _ = (α b).hom.app c₁.fst ≫ ((a.app ⟨b⟩).toFunctor.map k.fst ≫ c₂.iso.hom) ≫ (β b).inv.app c₂.snd := by
                rw [h1]; simp only [Category.assoc]
            _ = (α b).hom.app c₁.fst ≫ c₁.iso.hom ≫ ((t.app ⟨b⟩).toFunctor.map k.snd ≫ (β b).inv.app c₂.snd) := by
                rw [k.w]; simp only [Category.assoc]
            _ = ((α b).hom.app c₁.fst ≫ c₁.iso.hom ≫ (β b).inv.app c₁.snd) ≫
                  (eL.app ⟨b⟩).toFunctor.map ((t'.app ⟨b⟩).toFunctor.map k.snd) := by
                rw [h2]; simp only [Category.assoc])⟩ }
  let pbEquiv {U T : Scheme.{u}}
      (a' : (schemeStack U).toSchPseudofunctor ⟶ FX)
      (a : (schemeStack U).toSchPseudofunctor ⟶ FY)
      (α : ∀ b : Scheme.{u}ᵒᵖ, (a'.app ⟨b⟩).toFunctor ⋙ (eL.app ⟨b⟩).toFunctor ≅ (a.app ⟨b⟩).toFunctor)
      (t' : (schemeStack T).toSchPseudofunctor ⟶ FX)
      (t : (schemeStack T).toSchPseudofunctor ⟶ FY)
      (β : ∀ b : Scheme.{u}ᵒᵖ, (t'.app ⟨b⟩).toFunctor ⋙ (eL.app ⟨b⟩).toFunctor ≅ (t.app ⟨b⟩).toFunctor)
      (b : Scheme.{u}ᵒᵖ) :
      CategoricalPullback (a'.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor ≌
        CategoricalPullback (a.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    { functor := mapPB a' a α t' t β b
      inverse := invPB a' a α t' t β b
      unitIso := NatIso.ofComponents (fun c => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change (a'.app ⟨b⟩).toFunctor.map (𝟙 _) ≫
            (hff b).preimage ((α b).hom.app c.fst ≫
              ((α b).inv.app c.fst ≫ (eL.app ⟨b⟩).toFunctor.map c.iso.hom ≫ (β b).hom.app c.snd) ≫
              (β b).inv.app c.snd) =
          c.iso.hom ≫ (t'.app ⟨b⟩).toFunctor.map (𝟙 _)
        rw [(a'.app ⟨b⟩).toFunctor.map_id, (t'.app ⟨b⟩).toFunctor.map_id,
          Category.id_comp, Category.comp_id]
        apply (hff b).map_injective
        rw [(hff b).map_preimage]
        have hαc : (α b).hom.app c.fst ≫ (α b).inv.app c.fst = 𝟙 _ := ((α b).app c.fst).hom_inv_id
        have hβc : (β b).hom.app c.snd ≫ (β b).inv.app c.snd = 𝟙 _ := ((β b).app c.snd).hom_inv_id
        rw [← Category.assoc, ← Category.assoc, hαc]
        erw [Category.id_comp, Category.assoc, hβc, Category.comp_id])) (by
        intro c₁ c₂ k
        apply CategoricalPullback.hom_ext <;> exact subScheme _ _)
      counitIso := NatIso.ofComponents (fun c => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) (by
        change (a.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ c.iso.hom =
          ((α b).inv.app c.fst ≫
            (eL.app ⟨b⟩).toFunctor.map
              ((hff b).preimage ((α b).hom.app c.fst ≫ c.iso.hom ≫ (β b).inv.app c.snd)) ≫
            (β b).hom.app c.snd) ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 _)
        rw [(a.app ⟨b⟩).toFunctor.map_id, (t.app ⟨b⟩).toFunctor.map_id,
          Category.id_comp, Category.comp_id, (hff b).map_preimage]
        have hαc : (α b).inv.app c.fst ≫ (α b).hom.app c.fst = 𝟙 _ := ((α b).app c.fst).inv_hom_id
        have hβc : (β b).inv.app c.snd ≫ (β b).hom.app c.snd = 𝟙 _ := ((β b).app c.snd).inv_hom_id
        rw [← Category.assoc, ← Category.assoc, hαc, Category.id_comp, Category.assoc, hβc,
          Category.comp_id])) (by
        intro c₁ c₂ k
        apply CategoricalPullback.hom_ext <;> exact subScheme _ _) }
  have hMapNat {U T : Scheme.{u}}
      (a' : (schemeStack U).toSchPseudofunctor ⟶ FX)
      (a : (schemeStack U).toSchPseudofunctor ⟶ FY)
      (α : ∀ b : Scheme.{u}ᵒᵖ, (a'.app ⟨b⟩).toFunctor ⋙ (eL.app ⟨b⟩).toFunctor ≅ (a.app ⟨b⟩).toFunctor)
      (hα : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩),
        ((a' ≫ eL).naturality u.toLoc).hom.toNatTrans.app x ≫
          (FY.map u.toLoc).toFunctor.map ((α b).hom.app x) =
        (α b').hom.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x) ≫
          (a.naturality u.toLoc).hom.toNatTrans.app x)
      (t' : (schemeStack T).toSchPseudofunctor ⟶ FX)
      (t : (schemeStack T).toSchPseudofunctor ⟶ FY)
      (β : ∀ b : Scheme.{u}ᵒᵖ, (t'.app ⟨b⟩).toFunctor ⋙ (eL.app ⟨b⟩).toFunctor ≅ (t.app ⟨b⟩).toFunctor)
      (hβ : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩),
        ((t' ≫ eL).naturality u.toLoc).hom.toNatTrans.app x ≫
          (FY.map u.toLoc).toFunctor.map ((β b).hom.app x) =
        (β b').hom.app (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x) ≫
          (t.naturality u.toLoc).hom.toNatTrans.app x)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' t' u ⋙ mapPB a' a α t' t β b' ≅
        mapPB a' a α t' t β b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u := by
    refine NatIso.ofComponents (fun c => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
    · change (a.app ⟨b'⟩).toFunctor.map (𝟙 _) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u).obj ((mapPB a' a α t' t β b).obj c)).iso.hom =
        ((mapPB a' a α t' t β b').obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' t' u).obj c)).iso.hom ≫
          (t.app ⟨b'⟩).toFunctor.map (𝟙 _)
      rw [(a.app ⟨b'⟩).toFunctor.map_id, (t.app ⟨b'⟩).toFunctor.map_id,
        Category.id_comp, Category.comp_id]
      rw [h2fp a t u ((mapPB a' a α t' t β b).obj c)]
      change (a.naturality u.toLoc).hom.toNatTrans.app c.fst ≫
          (FY.map u.toLoc).toFunctor.map
            ((α b).inv.app c.fst ≫ (eL.app ⟨b⟩).toFunctor.map c.iso.hom ≫ (β b).hom.app c.snd) ≫
          (t.naturality u.toLoc).inv.toNatTrans.app c.snd =
        (α b').inv.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj c.fst) ≫
          (eL.app ⟨b'⟩).toFunctor.map (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' t' u).obj c).iso.hom) ≫
          (β b').hom.app (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj c.snd)
      rw [h2fp a' t' u c]
      erw [(FY.map u.toLoc).toFunctor.map_comp, (FY.map u.toLoc).toFunctor.map_comp,
        (eL.app ⟨b'⟩).toFunctor.map_comp, (eL.app ⟨b'⟩).toFunctor.map_comp]
      let x₀ : FY.obj ⟨b'⟩ := (a.app ⟨b'⟩).toFunctor.obj (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj c.fst)
      let x₁ : FY.obj ⟨b'⟩ := (FY.map u.toLoc).toFunctor.obj ((a.app ⟨b⟩).toFunctor.obj c.fst)
      let x₂ : FY.obj ⟨b'⟩ := (FY.map u.toLoc).toFunctor.obj ((eL.app ⟨b⟩).toFunctor.obj ((a'.app ⟨b⟩).toFunctor.obj c.fst))
      let x₃ : FY.obj ⟨b'⟩ := (FY.map u.toLoc).toFunctor.obj ((eL.app ⟨b⟩).toFunctor.obj ((t'.app ⟨b⟩).toFunctor.obj c.snd))
      let x₄ : FY.obj ⟨b'⟩ := (FY.map u.toLoc).toFunctor.obj ((t.app ⟨b⟩).toFunctor.obj c.snd)
      let x₅ : FY.obj ⟨b'⟩ := (t.app ⟨b'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj c.snd)
      let y₀ : FY.obj ⟨b'⟩ := (eL.app ⟨b'⟩).toFunctor.obj ((a'.app ⟨b'⟩).toFunctor.obj (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj c.fst))
      let y₁ : FY.obj ⟨b'⟩ := (eL.app ⟨b'⟩).toFunctor.obj ((FX.map u.toLoc).toFunctor.obj ((a'.app ⟨b⟩).toFunctor.obj c.fst))
      let y₂ : FY.obj ⟨b'⟩ := (eL.app ⟨b'⟩).toFunctor.obj ((FX.map u.toLoc).toFunctor.obj ((t'.app ⟨b⟩).toFunctor.obj c.snd))
      let y₃ : FY.obj ⟨b'⟩ := (eL.app ⟨b'⟩).toFunctor.obj ((t'.app ⟨b'⟩).toFunctor.obj (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj c.snd))
      let Ma : x₀ ⟶ x₁ := (a.naturality u.toLoc).hom.toNatTrans.app c.fst
      let A : y₀ ⟶ x₀ := (α b').hom.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj c.fst)
      let Ainv : x₀ ⟶ y₀ := (α b').inv.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj c.fst)
      let B : x₂ ⟶ x₁ := (FY.map u.toLoc).toFunctor.map ((α b).hom.app c.fst)
      let Binv : x₁ ⟶ x₂ := (FY.map u.toLoc).toFunctor.map ((α b).inv.app c.fst)
      let Na : y₀ ⟶ x₂ := ((a' ≫ eL).naturality u.toLoc).hom.toNatTrans.app c.fst
      let Pa : y₀ ⟶ y₁ := (eL.app ⟨b'⟩).toFunctor.map ((a'.naturality u.toLoc).hom.toNatTrans.app c.fst)
      let Qa : y₁ ⟶ x₂ := (eL.naturality u.toLoc).hom.toNatTrans.app ((a'.app ⟨b⟩).toFunctor.obj c.fst)
      let Eiso : x₂ ⟶ x₃ := (FY.map u.toLoc).toFunctor.map ((eL.app ⟨b⟩).toFunctor.map c.iso.hom)
      let Fiso : y₁ ⟶ y₂ := (eL.app ⟨b'⟩).toFunctor.map ((FX.map u.toLoc).toFunctor.map c.iso.hom)
      let Mt : x₅ ⟶ x₄ := (t.naturality u.toLoc).hom.toNatTrans.app c.snd
      let Mtinv : x₄ ⟶ x₅ := (t.naturality u.toLoc).inv.toNatTrans.app c.snd
      let C : y₃ ⟶ x₅ := (β b').hom.app (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj c.snd)
      let D : x₃ ⟶ x₄ := (FY.map u.toLoc).toFunctor.map ((β b).hom.app c.snd)
      let Nt : y₃ ⟶ x₃ := ((t' ≫ eL).naturality u.toLoc).hom.toNatTrans.app c.snd
      let Ntinv : x₃ ⟶ y₃ := ((t' ≫ eL).naturality u.toLoc).inv.toNatTrans.app c.snd
      let Pt : y₃ ⟶ y₂ := (eL.app ⟨b'⟩).toFunctor.map ((t'.naturality u.toLoc).hom.toNatTrans.app c.snd)
      let Ptinv : y₂ ⟶ y₃ := (eL.app ⟨b'⟩).toFunctor.map ((t'.naturality u.toLoc).inv.toNatTrans.app c.snd)
      let Qt : y₂ ⟶ x₃ := (eL.naturality u.toLoc).hom.toNatTrans.app ((t'.app ⟨b⟩).toFunctor.obj c.snd)
      let Qtinv : x₃ ⟶ y₂ := (eL.naturality u.toLoc).inv.toNatTrans.app ((t'.app ⟨b⟩).toFunctor.obj c.snd)
      have hα_eq : Na ≫ B = A ≫ Ma := hα u c.fst
      have hA : Ainv ≫ A = 𝟙 x₀ := ((α b').app _).inv_hom_id
      have hB : B ≫ Binv = 𝟙 x₂ := by
        show (FY.map u.toLoc).toFunctor.map ((α b).hom.app c.fst) ≫
            (FY.map u.toLoc).toFunctor.map ((α b).inv.app c.fst) = 𝟙 _
        rw [← (FY.map u.toLoc).toFunctor.map_comp]
        have h := ((α b).app c.fst).hom_inv_id
        erw [h, (FY.map u.toLoc).toFunctor.map_id]
      have hα_inv : Ma ≫ Binv = Ainv ≫ Na := calc
        Ma ≫ Binv = (Ainv ≫ A) ≫ Ma ≫ Binv := by rw [hA, Category.id_comp]
        _ = Ainv ≫ (A ≫ Ma) ≫ Binv := by simp only [Category.assoc]
        _ = Ainv ≫ Na ≫ (B ≫ Binv) := by rw [← hα_eq, Category.assoc]
        _ = Ainv ≫ Na := by rw [hB, Category.comp_id]
      have hβ_eq : Nt ≫ D = C ≫ Mt := hβ u c.snd
      have hNt : Ntinv ≫ Nt = 𝟙 x₃ :=
        ((Cat.Hom.toNatIso ((t' ≫ eL).naturality u.toLoc)).app c.snd).inv_hom_id
      have hMt : Mt ≫ Mtinv = 𝟙 x₅ :=
        ((Cat.Hom.toNatIso (t.naturality u.toLoc)).app c.snd).hom_inv_id
      have hβ_inv : D ≫ Mtinv = Ntinv ≫ C := calc
        D ≫ Mtinv = (Ntinv ≫ Nt) ≫ D ≫ Mtinv := by rw [hNt, Category.id_comp]
        _ = Ntinv ≫ (Nt ≫ D) ≫ Mtinv := by simp only [Category.assoc]
        _ = Ntinv ≫ C ≫ (Mt ≫ Mtinv) := by rw [hβ_eq, Category.assoc]
        _ = Ntinv ≫ C := by rw [hMt, Category.comp_id]
      have hcomp_a : Na = Pa ≫ Qa :=
        Pseudofunctor.StrongTrans.comp_naturality_hom_app a' eL u.toLoc c.fst
      have hcomp_t : Nt = Pt ≫ Qt :=
        Pseudofunctor.StrongTrans.comp_naturality_hom_app t' eL u.toLoc c.snd
      have hQt : Qt ≫ Qtinv = 𝟙 y₂ :=
        ((Cat.Hom.toNatIso (eL.naturality u.toLoc)).app ((t'.app ⟨b⟩).toFunctor.obj c.snd)).hom_inv_id
      have hPt : Pt ≫ Ptinv = 𝟙 y₃ := by
        show (eL.app ⟨b'⟩).toFunctor.map ((t'.naturality u.toLoc).hom.toNatTrans.app c.snd) ≫
            (eL.app ⟨b'⟩).toFunctor.map ((t'.naturality u.toLoc).inv.toNatTrans.app c.snd) = 𝟙 _
        rw [← (eL.app ⟨b'⟩).toFunctor.map_comp]
        have h := ((Cat.Hom.toNatIso (t'.naturality u.toLoc)).app c.snd).hom_inv_id
        erw [h, (eL.app ⟨b'⟩).toFunctor.map_id]
      have hcomp_t_inv : Ntinv = Qtinv ≫ Ptinv := calc
        Ntinv = Ntinv ≫ (Pt ≫ (Qt ≫ Qtinv) ≫ Ptinv) := by
          rw [hQt, Category.id_comp, hPt, Category.comp_id]
        _ = (Ntinv ≫ (Pt ≫ Qt)) ≫ (Qtinv ≫ Ptinv) := by simp only [Category.assoc]
        _ = (Ntinv ≫ Nt) ≫ (Qtinv ≫ Ptinv) := by rw [hcomp_t]
        _ = Qtinv ≫ Ptinv := by rw [hNt, Category.id_comp]
      have he_nat : Qa ≫ Eiso = Fiso ≫ Qt :=
        ((Cat.Hom.toNatIso (eL.naturality u.toLoc)).hom.naturality c.iso.hom).symm
      change Ma ≫ (Binv ≫ Eiso ≫ D) ≫ Mtinv = Ainv ≫ (Pa ≫ Fiso ≫ Ptinv) ≫ C
      calc Ma ≫ (Binv ≫ Eiso ≫ D) ≫ Mtinv
          = (Ma ≫ Binv) ≫ Eiso ≫ (D ≫ Mtinv) := by simp only [Category.assoc]
        _ = (Ainv ≫ (Pa ≫ Qa)) ≫ Eiso ≫ ((Qtinv ≫ Ptinv) ≫ C) := by
          rw [hα_inv, hcomp_a, hβ_inv, hcomp_t_inv]
        _ = Ainv ≫ Pa ≫ (Qa ≫ Eiso) ≫ Qtinv ≫ Ptinv ≫ C := by simp only [Category.assoc]
        _ = Ainv ≫ Pa ≫ Fiso ≫ (Qt ≫ Qtinv) ≫ Ptinv ≫ C := by rw [he_nat]; simp only [Category.assoc]
        _ = Ainv ≫ (Pa ≫ Fiso ≫ Ptinv) ≫ C := by rw [hQt, Category.id_comp]; simp only [Category.assoc]
    · intro c₁ c₂ k
      apply CategoricalPullback.hom_ext <;> exact subScheme _ _
  have hInvNat {U T : Scheme.{u}}
      (a' : (schemeStack U).toSchPseudofunctor ⟶ FX)
      (a : (schemeStack U).toSchPseudofunctor ⟶ FY)
      (α : ∀ b : Scheme.{u}ᵒᵖ, (a'.app ⟨b⟩).toFunctor ⋙ (eL.app ⟨b⟩).toFunctor ≅ (a.app ⟨b⟩).toFunctor)
      (hα : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩),
        ((a' ≫ eL).naturality u.toLoc).hom.toNatTrans.app x ≫
          (FY.map u.toLoc).toFunctor.map ((α b).hom.app x) =
        (α b').hom.app (((schemeStack U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x) ≫
          (a.naturality u.toLoc).hom.toNatTrans.app x)
      (t' : (schemeStack T).toSchPseudofunctor ⟶ FX)
      (t : (schemeStack T).toSchPseudofunctor ⟶ FY)
      (β : ∀ b : Scheme.{u}ᵒᵖ, (t'.app ⟨b⟩).toFunctor ⋙ (eL.app ⟨b⟩).toFunctor ≅ (t.app ⟨b⟩).toFunctor)
      (hβ : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩),
        ((t' ≫ eL).naturality u.toLoc).hom.toNatTrans.app x ≫
          (FY.map u.toLoc).toFunctor.map ((β b).hom.app x) =
        (β b').hom.app (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj x) ≫
          (t.naturality u.toLoc).hom.toNatTrans.app x)
      {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a t u ⋙ invPB a' a α t' t β b' ≅
        invPB a' a α t' t β b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' t' u :=
    (CategoryTheory.Functor.leftUnitor _).symm ≪≫
      CategoryTheory.Functor.isoWhiskerRight (pbEquiv a' a α t' t β b).counitIso.symm _ ≪≫
      CategoryTheory.Functor.associator _ _ _ ≪≫
      CategoryTheory.Functor.isoWhiskerLeft (invPB a' a α t' t β b)
        ((CategoryTheory.Functor.associator _ _ _).symm ≪≫
          CategoryTheory.Functor.isoWhiskerRight (hMapNat a' a α hα t' t β hβ u).symm
            (invPB a' a α t' t β b') ≪≫
          CategoryTheory.Functor.associator _ _ _ ≪≫
          CategoryTheory.Functor.isoWhiskerLeft (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a' t' u)
            (pbEquiv a' a α t' t β b').unitIso.symm ≪≫
          CategoryTheory.Functor.rightUnitor _)
  -- Step 3: `𝒴.X` is an algebraic stack.
  have hAlgY : IsAlgebraicStack 𝒴.X := by
    refine ⟨?_, ?_⟩
    · intro U a
      obtain ⟨a', α, hα⟩ := hLift U a
      refine ⟨(schemeStack U).isGroupoid, 𝒴.X.isGroupoid, fun T t => ?_⟩
      obtain ⟨t', β, hβ⟩ := hLift T t
      obtain ⟨R', _⟩ := (hAlgX.diagonal U a').2.2 T t'
      refine ⟨{
        space := R'.space
        isAlgebraicSpace := R'.isAlgebraicSpace
        equiv := fun b => R'.equiv b ⋙ mapPB a' a α t' t β b
        isEquivalence := fun b =>
          haveI := R'.isEquivalence b
          ((R'.equiv b).asEquivalence.trans (pbEquiv a' a α t' t β b)).isEquivalence_functor
        naturality := fun u =>
          (CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (R'.naturality u) (mapPB a' a α t' t β _) ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (R'.equiv _) (hMapNat a' a α hα t' t β hβ u) ≪≫
            (CategoryTheory.Functor.associator _ _ _).symm }, trivial⟩
    · obtain ⟨A⟩ := hAlgX.nonempty_smoothAtlas
      let αA : ∀ b : Scheme.{u}ᵒᵖ,
          (A.map.app ⟨b⟩).toFunctor ⋙ (eL.app ⟨b⟩).toFunctor ≅ ((A.map ≫ eL).app ⟨b⟩).toFunctor :=
        fun _ => Iso.refl _
      have hαA : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (x : (schemeStack A.U).toSchPseudofunctor.obj ⟨b⟩),
          ((A.map ≫ eL).naturality u.toLoc).hom.toNatTrans.app x ≫
            (FY.map u.toLoc).toFunctor.map ((αA b).hom.app x) =
          (αA b').hom.app (((schemeStack A.U).toSchPseudofunctor.map u.toLoc).toFunctor.obj x) ≫
            ((A.map ≫ eL).naturality u.toLoc).hom.toNatTrans.app x := by
        intro b b' u x
        simp [αA]
      refine ⟨{
        U := A.U
        map := A.map ≫ eL
        isSmooth := ⟨(schemeStack A.U).isGroupoid, 𝒴.X.isGroupoid, fun T t => by
          obtain ⟨t', β, hβ⟩ := hLift T t
          obtain ⟨R', hR'⟩ := A.isSmooth.2.2 T t'
          let R : SpaceRep (A.map ≫ eL) t :=
            { space := R'.space
              isAlgebraicSpace := R'.isAlgebraicSpace
              equiv := fun b => R'.equiv b ⋙ mapPB A.map (A.map ≫ eL) αA t' t β b
              isEquivalence := fun b =>
                haveI := R'.isEquivalence b
                ((R'.equiv b).asEquivalence.trans (pbEquiv A.map (A.map ≫ eL) αA t' t β b)).isEquivalence_functor
              naturality := fun u =>
                (CategoryTheory.Functor.associator _ _ _).symm ≪≫
                  CategoryTheory.Functor.isoWhiskerRight (R'.naturality u) (mapPB A.map (A.map ≫ eL) αA t' t β _) ≪≫
                  CategoryTheory.Functor.associator _ _ _ ≪≫
                  CategoryTheory.Functor.isoWhiskerLeft (R'.equiv _) (hMapNat A.map (A.map ≫ eL) αA hαA t' t β hβ u) ≪≫
                  (CategoryTheory.Functor.associator _ _ _).symm }
          exact ⟨R, hR'⟩⟩
        isSurjective := ⟨(schemeStack A.U).isGroupoid, 𝒴.X.isGroupoid, fun T t => by
          obtain ⟨t', β, hβ⟩ := hLift T t
          obtain ⟨R', hR'⟩ := A.isSurjective.2.2 T t'
          let R : SpaceRep (A.map ≫ eL) t :=
            { space := R'.space
              isAlgebraicSpace := R'.isAlgebraicSpace
              equiv := fun b => R'.equiv b ⋙ mapPB A.map (A.map ≫ eL) αA t' t β b
              isEquivalence := fun b =>
                haveI := R'.isEquivalence b
                ((R'.equiv b).asEquivalence.trans (pbEquiv A.map (A.map ≫ eL) αA t' t β b)).isEquivalence_functor
              naturality := fun u =>
                (CategoryTheory.Functor.associator _ _ _).symm ≪≫
                  CategoryTheory.Functor.isoWhiskerRight (R'.naturality u) (mapPB A.map (A.map ≫ eL) αA t' t β _) ≪≫
                  CategoryTheory.Functor.associator _ _ _ ≪≫
                  CategoryTheory.Functor.isoWhiskerLeft (R'.equiv _) (hMapNat A.map (A.map ≫ eL) αA hαA t' t β hβ u) ≪≫
                  (CategoryTheory.Functor.associator _ _ _).symm }
          exact ⟨R, hR'⟩⟩ }⟩
  -- Step 4: Separatedness of `𝒴` from separatedness of `𝒳`.
  refine ⟨hAlgY, ?_⟩
  intro T a b hstr R
  obtain ⟨a', α, hα⟩ := hLift T a
  obtain ⟨b', β, hβ⟩ := hLift T b
  have hstr_eq : ∀ {x y : FY.obj ⟨op T⟩}, (x ⟶ y) → 𝒴.str x = 𝒴.str y := fun γ =>
    hom_eq (yoneda.obj B) ((𝒴.toBase.app (.mk (op T))).toFunctor.map γ)
  have hstr' :
      𝒳.str ((a'.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
        𝒳.str ((b'.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := by
    calc 𝒳.str ((a'.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
        = 𝒴.str (((a' ≫ eL).app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) :=
          (e.str_app T _).symm
      _ = 𝒴.str ((a.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) :=
          hstr_eq ((α (op T)).hom.app ⟨⟨𝟙 T⟩⟩)
      _ = 𝒴.str ((b.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) := hstr
      _ = 𝒴.str (((b' ≫ eL).app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) :=
          hstr_eq ((β (op T)).inv.app ⟨⟨𝟙 T⟩⟩)
      _ = 𝒳.str ((b'.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) :=
          e.str_app T _
  let R' : SpaceRep a' b' :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun c => R.equiv c ⋙ invPB a' a α b' b β c
      isEquivalence := fun c =>
        haveI := R.isEquivalence c
        ((R.equiv c).asEquivalence.trans (pbEquiv a' a α b' b β c).symm).isEquivalence_functor
      naturality := fun u =>
        (CategoryTheory.Functor.associator _ _ _).symm ≪≫
          CategoryTheory.Functor.isoWhiskerRight (R.naturality u) (invPB a' a α b' b β _) ≪≫
          CategoryTheory.Functor.associator _ _ _ ≪≫
          CategoryTheory.Functor.isoWhiskerLeft (R.equiv _) (hInvNat a' a α hα b' b β hβ u) ≪≫
          (CategoryTheory.Functor.associator _ _ _).symm }
  exact hSepX T a' b' hstr' R'

end HodgeAtoms.Stack
