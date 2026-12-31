module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

/-!
# Lifting geometric points along representable étale surjective stack morphisms

Every geometric point `Spec K ⟶ X` (with `K` algebraically closed) lifts up to isomorphism along
any representable étale surjective morphism `g : Y ⟶ X` of stacks in groupoids.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A representable étale surjective morphism `g : Y ⟶ X` of stacks in groupoids is essentially
surjective on geometric points over any algebraically closed field `K`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.chart_descent.etale_surjective_geom_point_lift"]
theorem etaleSurjective_geomPointLift {Y X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) g)
    (K : Type u) [Field K] [IsAlgClosed K]
    (x : StackInGroupoids.Hom (schemeStack (Spec (.of K))) X) :
    let PtsX := StackInGroupoids.Hom (schemeStack (Spec (.of K))) X
    letI : Category PtsX := Pseudofunctor.StrongTrans.homCategory
    ∃ y : StackInGroupoids.Hom (schemeStack (Spec (.of K))) Y,
      Nonempty ((y.vcomp g : PtsX) ≅ x) := by
  let PtsX := StackInGroupoids.Hom (schemeStack (Spec (.of K))) X
  let _ : Category PtsX := Pseudofunctor.StrongTrans.homCategory
  let T : Scheme.{u} := Spec (.of K)
  have hE : ∀ {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      (M : ((schemeStack S).toSchPseudofunctor.obj ⟨b⟩)),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b M = pt (yoneda.obj S) M := by
    intro S b M
    rfl
  obtain ⟨R₁, π₁, hEt_u⟩ := hEt.2.2 T x
  obtain ⟨R₂, π₂, hSurj_u₂⟩ := hSurj.2.2 T x
  let u : π₁.U ⟶ T := yoneda.preimage (π₁.a ≫ R₁.toBase)
  let u₂ : π₂.U ⟶ T := yoneda.preimage (π₂.a ≫ R₂.toBase)
  have hEt' : Etale u := hEt_u
  have hSurj_u : Surjective u := by
    let p₂ := (R₂.equiv (op π₂.U)).obj
      (show ULift.{u + 1} (Discrete (R₂.space.obj (op π₂.U))) from
        ⟨⟨π₂.a.app (op π₂.U) (𝟙 π₂.U)⟩⟩)
    have _ := R₁.isEquivalence (op π₂.U)
    let r₁Obj := (R₁.equiv (op π₂.U)).objPreimage p₂
    let r₁ : R₁.space.obj (op π₂.U) := pt R₁.space r₁Obj
    have hr₁_base : R₁.toBase.app (op π₂.U) r₁ = u₂ := by
      have hIso : (R₁.equiv (op π₂.U)).obj r₁Obj ≅ p₂ :=
        (R₁.equiv (op π₂.U)).objObjPreimageIso p₂
      have hSnd : pt (yoneda.obj T) ((R₁.equiv (op π₂.U)).obj r₁Obj).snd =
          pt (yoneda.obj T) p₂.snd :=
        hom_eq (yoneda.obj T) hIso.hom.snd
      have hEq1 : R₁.toBase.app (op π₂.U) r₁ =
          pt (yoneda.obj T) ((R₁.equiv (op π₂.U)).obj r₁Obj).snd := by
        rcases r₁Obj with ⟨⟨r₁'⟩⟩
        rfl
      have hEq2 : pt (yoneda.obj T) p₂.snd = u₂ := by
        have hpre : yoneda.map u₂ = π₂.a ≫ R₂.toBase := yoneda.map_preimage _
        have happ := congrArg (fun (φ : yoneda.obj π₂.U ⟶ yoneda.obj T) =>
          φ.app (op π₂.U) (𝟙 π₂.U)) hpre
        simpa [SpaceRep.toBase, hE, p₂] using happ.symm
      exact hEq1.trans (hSnd.trans hEq2)
    let r₁' : yoneda.obj π₂.U ⟶ R₁.space := yonedaEquiv.symm r₁
    have hr₁'_comp : r₁' ≫ R₁.toBase = yoneda.map u₂ := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hr₁_base]
      simp [yonedaEquiv]
    let hr := π₁.isEtaleAtlas.relativelyRepresentable
    have hs_surj : Surjective (hr.snd r₁') := π₁.isEtaleAtlas.surjective_snd r₁'
    let fstHom : hr.pullback r₁' ⟶ π₁.U := yoneda.preimage (hr.fst r₁')
    have hcomm : fstHom ≫ u = hr.snd r₁' ≫ u₂ := by
      apply yoneda.map_injective
      rw [Functor.map_comp, Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage,
        ← Category.assoc, hr.w r₁', Category.assoc, hr₁'_comp]
    constructor
    intro z
    obtain ⟨w₂, hw₂⟩ := hSurj_u₂.surj z
    obtain ⟨q, hq⟩ := hs_surj.surj w₂
    refine ⟨fstHom q, ?_⟩
    have hq' : u (fstHom q) = u₂ w₂ := by
      have := congrArg (fun (f : hr.pullback r₁' ⟶ T) => f q) hcomm
      simpa [Scheme.Hom.comp_apply, hq] using this
    exact hq'.trans hw₂
  -- Since `K` is algebraically closed and `u : π₁.U ⟶ Spec K` is étale and surjective, `u` has a section.
  have : LocallyOfFiniteType u := inferInstance
  have : JacobsonSpace π₁.U := LocallyOfFiniteType.jacobsonSpace u
  obtain ⟨v₀, -⟩ := hSurj_u.surj (IsLocalRing.closedPoint K)
  obtain ⟨v, -, hv⟩ := nonempty_inter_closedPoints (X := π₁.U) (Z := Set.univ)
    ⟨v₀, trivial⟩ isClosed_univ.isLocallyClosed
  let k : T ⟶ π₁.U := pointOfClosedPoint u v hv
  have hk : k ≫ u = 𝟙 T := pointOfClosedPoint_comp u v hv
  -- Pull back the universal object of `Y` over `π₁.U` along `k`.
  let p₁ := (R₁.equiv (op π₁.U)).obj
    (show ULift.{u + 1} (Discrete (R₁.space.obj (op π₁.U))) from
      ⟨⟨π₁.a.app (op π₁.U) (𝟙 π₁.U)⟩⟩)
  have hp₁_snd : pt (yoneda.obj T) p₁.snd = u := by
    have hpre : yoneda.map u = π₁.a ≫ R₁.toBase := yoneda.map_preimage _
    have happ := congrArg (fun (φ : yoneda.obj π₁.U ⟶ yoneda.obj T) =>
      φ.app (op π₁.U) (𝟙 π₁.U)) hpre
    simpa [SpaceRep.toBase, hE, p₁] using happ.symm
  let FY := Y.toSchPseudofunctor
  let FX := X.toSchPseudofunctor
  let y₀ : FY.obj ⟨op T⟩ := (FY.map k.op.toLoc).toFunctor.obj p₁.fst
  -- Build the 2-Yoneda transformation `y : schemeStack T ⟶ Y` associated to `y₀`.
  let yApp (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ((schemeStack T).toSchPseudofunctor.obj b) ⥤ (FY.obj b) :=
    { obj := fun f => (FY.map (pt (yoneda.obj T) f).op.toLoc).toFunctor.obj y₀
      map := fun {f₁ f₂} φ => eqToHom (by rw [hom_eq (yoneda.obj T) φ])
      map_id := fun _ => by simp
      map_comp := fun _ _ => by simp }
  let y : StackInGroupoids.Hom (schemeStack T) Y :=
    { app := fun b => (yApp b).toCatHom
      naturality := fun {a b} f =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun w => (Cat.Hom.toNatIso (FY.mapComp (pt (yoneda.obj T) w).op.toLoc f)).app y₀)
          (fun {w₁ w₂} φ => by
            have hEq : pt (yoneda.obj T) w₁ = pt (yoneda.obj T) w₂ := hom_eq (yoneda.obj T) φ
            have hw : w₁ = w₂ := pt_injective hEq
            subst hw
            have hφ : φ = 𝟙 w₁ := by rcases φ with ⟨⟨_⟩⟩; rfl
            rw [hφ]
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]))
      naturality_naturality := fun {a b f₁ f₂} α => by
        obtain rfl : f₁ = f₂ := LocallyDiscrete.eq_of_hom α
        obtain rfl : α = 𝟙 _ := Subsingleton.elim _ _
        apply Cat.Hom₂.ext
        ext w
        simp [yApp]
      naturality_id := fun a => by
        apply Cat.Hom₂.ext
        ext w
        have h := congrArg (fun m => m.toNatTrans.app y₀)
          (FY.map₂_right_unitor (pt (yoneda.obj T) w).op.toLoc)
        simp [yApp, Bicategory.Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom] at h ⊢
        exact h.symm
      naturality_comp := fun {a b d} f₁ f₂ => by
        apply Cat.Hom₂.ext
        ext w
        have h := congrArg (fun m => m.toNatTrans.app y₀)
          (FY.map₂_associator (pt (yoneda.obj T) w).op.toLoc f₁ f₂)
        simp [yApp, Bicategory.Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom] at h ⊢
        have hmul :
            (eqToHom (by rw [Category.assoc]) :
              (FY.map (((pt (yoneda.obj T) w).op.toLoc ≫ f₁) ≫ f₂)).toFunctor.obj y₀ ⟶
                (FY.map ((pt (yoneda.obj T) w).op.toLoc ≫ f₁ ≫ f₂)).toFunctor.obj y₀) ≫
              ((FY.mapComp (pt (yoneda.obj T) w).op.toLoc (f₁ ≫ f₂)).hom.toNatTrans.app y₀ ≫
                (FY.mapComp f₁ f₂).hom.toNatTrans.app
                  ((FY.map (pt (yoneda.obj T) w).op.toLoc).toFunctor.obj y₀)) =
            (FY.mapComp ((pt (yoneda.obj T) w).op.toLoc ≫ f₁) f₂).hom.toNatTrans.app y₀ ≫
              (FY.map f₂).toFunctor.map
                ((FY.mapComp (pt (yoneda.obj T) w).op.toLoc f₁).hom.toNatTrans.app y₀) := by
          rw [h]
          simp only [Category.assoc]
          have hinv1 : (FY.mapComp (pt (yoneda.obj T) w).op.toLoc (f₁ ≫ f₂)).inv.toNatTrans.app y₀ ≫
              (FY.mapComp (pt (yoneda.obj T) w).op.toLoc (f₁ ≫ f₂)).hom.toNatTrans.app y₀ = 𝟙 _ :=
            Cat.Hom.inv_hom_id_toNatTrans_app _ _
          have hinv2 : (FY.mapComp f₁ f₂).inv.toNatTrans.app
                ((FY.map (pt (yoneda.obj T) w).op.toLoc).toFunctor.obj y₀) ≫
              (FY.mapComp f₁ f₂).hom.toNatTrans.app
                ((FY.map (pt (yoneda.obj T) w).op.toLoc).toFunctor.obj y₀) = 𝟙 _ :=
            Cat.Hom.inv_hom_id_toNatTrans_app _ _
          rw [← Category.assoc ((FY.mapComp (pt (yoneda.obj T) w).op.toLoc (f₁ ≫ f₂)).inv.toNatTrans.app y₀),
            hinv1, Category.id_comp, hinv2]
          erw [Category.comp_id]
        change (FY.mapComp (pt (yoneda.obj T) w).op.toLoc (f₁ ≫ f₂)).hom.toNatTrans.app y₀ ≫
            (FY.mapComp f₁ f₂).hom.toNatTrans.app
              ((FY.map (pt (yoneda.obj T) w).op.toLoc).toFunctor.obj y₀) =
          (eqToHom (by rw [Category.assoc]) :
            (FY.map ((pt (yoneda.obj T) w).op.toLoc ≫ f₁ ≫ f₂)).toFunctor.obj y₀ ⟶
              (FY.map (((pt (yoneda.obj T) w).op.toLoc ≫ f₁) ≫ f₂)).toFunctor.obj y₀) ≫
            ((FY.mapComp ((pt (yoneda.obj T) w).op.toLoc ≫ f₁) f₂).hom.toNatTrans.app y₀ ≫
              (FY.map f₂).toFunctor.map
                ((FY.mapComp (pt (yoneda.obj T) w).op.toLoc f₁).hom.toNatTrans.app y₀))
        rw [← hmul, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
  -- Isomorphism `g(y₀) ≅ x(𝟙 T)` in `X(T)`.
  let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ULift.up (Discrete.mk (𝟙 T))
  have hku_obj : ((schemeStack T).toSchPseudofunctor.map k.op.toLoc).toFunctor.obj p₁.snd = idT := by
    have hpt : pt (yoneda.obj T) (((schemeStack T).toSchPseudofunctor.map k.op.toLoc).toFunctor.obj p₁.snd) =
        (yoneda.obj T).map k.op (pt (yoneda.obj T) p₁.snd) := pt_map (yoneda.obj T) k p₁.snd
    have h2 : pt (yoneda.obj T) (((schemeStack T).toSchPseudofunctor.map k.op.toLoc).toFunctor.obj p₁.snd) =
        pt (yoneda.obj T) idT := by
      rw [hpt, hp₁_snd]
      exact hk
    exact pt_injective h2
  let e₀ : (g.app ⟨op T⟩).toFunctor.obj y₀ ≅ (x.app ⟨op T⟩).toFunctor.obj idT :=
    (Cat.Hom.toNatIso (g.naturality k.op.toLoc)).app p₁.fst ≪≫
      (FX.map k.op.toLoc).toFunctor.mapIso p₁.iso ≪≫
      (Cat.Hom.toNatIso (x.naturality k.op.toLoc)).symm.app p₁.snd ≪≫
      eqToIso (congrArg (x.app ⟨op T⟩).toFunctor.obj hku_obj)
  -- Extend `e₀` to an invertible modification `y ≫ g ≅ x` via naturality along each `w : B ⟶ T`.
  have hcomp_id : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : (schemeStack T).toSchPseudofunctor.obj b),
      ((schemeStack T).toSchPseudofunctor.map (pt (yoneda.obj T) w).op.toLoc).toFunctor.obj idT = w := by
    intro b w
    have hpt : pt (yoneda.obj T) (((schemeStack T).toSchPseudofunctor.map (pt (yoneda.obj T) w).op.toLoc).toFunctor.obj idT) =
        (yoneda.obj T).map (pt (yoneda.obj T) w).op (pt (yoneda.obj T) idT) :=
      pt_map (yoneda.obj T) (pt (yoneda.obj T) w) idT
    have h2 : pt (yoneda.obj T) (((schemeStack T).toSchPseudofunctor.map (pt (yoneda.obj T) w).op.toLoc).toFunctor.obj idT) =
        pt (yoneda.obj T) w := by
      rw [hpt]
      exact Category.comp_id (pt (yoneda.obj T) w)
    exact pt_injective h2
  let compIso (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack T).toSchPseudofunctor.obj b) :
      ((y.vcomp g).app b).toFunctor.obj w ≅ (x.app b).toFunctor.obj w :=
    (Cat.Hom.toNatIso (g.naturality (pt (yoneda.obj T) w).op.toLoc)).app y₀ ≪≫
      (FX.map (pt (yoneda.obj T) w).op.toLoc).toFunctor.mapIso e₀ ≪≫
      (Cat.Hom.toNatIso (x.naturality (pt (yoneda.obj T) w).op.toLoc)).symm.app idT ≪≫
      eqToIso (congrArg (x.app b).toFunctor.obj (hcomp_id b w))
  let compNatIso (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ((y.vcomp g).app b).toFunctor ≅ (x.app b).toFunctor :=
    NatIso.ofComponents (compIso b) (fun {w₁ w₂} φ => by
      have hw : w₁ = w₂ := pt_injective (hom_eq (yoneda.obj T) φ)
      subst hw
      have hφ : φ = 𝟙 w₁ := by rcases φ with ⟨⟨_⟩⟩; rfl
      rw [hφ]
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id])
  refine ⟨y, ⟨Pseudofunctor.StrongTrans.isoMk (fun b => Cat.Hom.isoMk (compNatIso b)) ?_⟩⟩
  rintro ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ f
  apply Cat.Hom₂.ext
  ext w
  -- Let `v = pt w : a ⟶ T`, so `pt (map f w) = f.as.unop ≫ v` and `v.op.toLoc ≫ f = (f.as.unop ≫ v).op.toLoc`.
  let v : a ⟶ T := pt (yoneda.obj T) w
  let h : b ⟶ a := f.as.unop
  let w' : (schemeStack T).toSchPseudofunctor.obj ⟨op b⟩ :=
    ((schemeStack T).toSchPseudofunctor.map f).toFunctor.obj w
  have hw'_pt : pt (yoneda.obj T) w' = h ≫ v := pt_map (yoneda.obj T) h w
  have hvf : v.op.toLoc ≫ f = (pt (yoneda.obj T) w').op.toLoc := by
    rcases f with ⟨f⟩
    have h1 : v.op ≫ f = (pt (yoneda.obj T) w').op := by
      change v.op ≫ f = (pt (yoneda.obj T) w').op
      rw [hw'_pt, op_comp]
      rfl
    exact congrArg Quiver.Hom.toLoc h1
  -- Step 1: `g.naturality_comp v.op.toLoc f` at `y₀`.
  have hg_comp :
      (g.naturality (v.op.toLoc ≫ f)).hom.toNatTrans.app y₀ ≫
        (FX.mapComp v.op.toLoc f).hom.toNatTrans.app ((g.app ⟨op T⟩).toFunctor.obj y₀) =
      (g.app ⟨op b⟩).toFunctor.map ((FY.mapComp v.op.toLoc f).hom.toNatTrans.app y₀) ≫
        (g.naturality f).hom.toNatTrans.app ((FY.map v.op.toLoc).toFunctor.obj y₀) ≫
        (FX.map f).toFunctor.map ((g.naturality v.op.toLoc).hom.toNatTrans.app y₀) := by
    have h1 := congrArg (fun m => m.toNatTrans.app y₀) (g.naturality_comp v.op.toLoc f)
    change (g.naturality (v.op.toLoc ≫ f)).hom.toNatTrans.app y₀ ≫
        (FX.mapComp v.op.toLoc f).hom.toNatTrans.app ((g.app ⟨op T⟩).toFunctor.obj y₀) =
      (g.app ⟨op b⟩).toFunctor.map ((FY.mapComp v.op.toLoc f).hom.toNatTrans.app y₀) ≫
        𝟙 _ ≫
        (g.naturality f).hom.toNatTrans.app ((FY.map v.op.toLoc).toFunctor.obj y₀) ≫
        𝟙 _ ≫
        (FX.map f).toFunctor.map ((g.naturality v.op.toLoc).hom.toNatTrans.app y₀) ≫ 𝟙 _ at h1
    simpa only [Category.id_comp, Category.comp_id, Category.assoc] using h1
  -- Step 2: naturality of `FX.mapComp v.op.toLoc f` on `e₀.hom`.
  have he_nat :
      (FX.map (v.op.toLoc ≫ f)).toFunctor.map e₀.hom ≫
        (FX.mapComp v.op.toLoc f).hom.toNatTrans.app ((x.app ⟨op T⟩).toFunctor.obj idT) =
      (FX.mapComp v.op.toLoc f).hom.toNatTrans.app ((g.app ⟨op T⟩).toFunctor.obj y₀) ≫
        (FX.map f).toFunctor.map ((FX.map v.op.toLoc).toFunctor.map e₀.hom) := by
    exact (Cat.Hom.toNatIso (FX.mapComp v.op.toLoc f)).hom.naturality e₀.hom
  -- Step 3: `x.naturality_comp v.op.toLoc f` at `idT`.
  have hx_comp :
      (x.naturality (v.op.toLoc ≫ f)).hom.toNatTrans.app idT ≫
        (FX.mapComp v.op.toLoc f).hom.toNatTrans.app ((x.app ⟨op T⟩).toFunctor.obj idT) =
      (x.app ⟨op b⟩).toFunctor.map
          (((schemeStack T).toSchPseudofunctor.mapComp v.op.toLoc f).hom.toNatTrans.app idT) ≫
        (x.naturality f).hom.toNatTrans.app
          (((schemeStack T).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj idT) ≫
        (FX.map f).toFunctor.map ((x.naturality v.op.toLoc).hom.toNatTrans.app idT) := by
    have h1 := congrArg (fun m => m.toNatTrans.app idT) (x.naturality_comp v.op.toLoc f)
    change (x.naturality (v.op.toLoc ≫ f)).hom.toNatTrans.app idT ≫
        (FX.mapComp v.op.toLoc f).hom.toNatTrans.app ((x.app ⟨op T⟩).toFunctor.obj idT) =
      (x.app ⟨op b⟩).toFunctor.map
          (((schemeStack T).toSchPseudofunctor.mapComp v.op.toLoc f).hom.toNatTrans.app idT) ≫
        𝟙 _ ≫
        (x.naturality f).hom.toNatTrans.app
          (((schemeStack T).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj idT) ≫
        𝟙 _ ≫
        (FX.map f).toFunctor.map ((x.naturality v.op.toLoc).hom.toNatTrans.app idT) ≫ 𝟙 _ at h1
    simpa only [Category.id_comp, Category.comp_id, Category.assoc] using h1
  -- Rearrange Step 3 using invertibility of `x.naturality`.
  have hx_rearr :
      (FX.mapComp v.op.toLoc f).hom.toNatTrans.app ((x.app ⟨op T⟩).toFunctor.obj idT) ≫
        (FX.map f).toFunctor.map ((x.naturality v.op.toLoc).inv.toNatTrans.app idT) =
      (x.naturality (v.op.toLoc ≫ f)).inv.toNatTrans.app idT ≫
        (x.app ⟨op b⟩).toFunctor.map
          (((schemeStack T).toSchPseudofunctor.mapComp v.op.toLoc f).hom.toNatTrans.app idT) ≫
        (x.naturality f).hom.toNatTrans.app
          (((schemeStack T).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj idT) := by
    have hinv1 : (x.naturality (v.op.toLoc ≫ f)).inv.toNatTrans.app idT ≫
        (x.naturality (v.op.toLoc ≫ f)).hom.toNatTrans.app idT = 𝟙 _ :=
      Cat.Hom.inv_hom_id_toNatTrans_app _ _
    have hinv2 : (x.naturality v.op.toLoc).hom.toNatTrans.app idT ≫
        (x.naturality v.op.toLoc).inv.toNatTrans.app idT = 𝟙 _ :=
      Cat.Hom.hom_inv_id_toNatTrans_app _ _
    calc
      (FX.mapComp v.op.toLoc f).hom.toNatTrans.app ((x.app ⟨op T⟩).toFunctor.obj idT) ≫
          (FX.map f).toFunctor.map ((x.naturality v.op.toLoc).inv.toNatTrans.app idT)
        = (x.naturality (v.op.toLoc ≫ f)).inv.toNatTrans.app idT ≫
            ((x.naturality (v.op.toLoc ≫ f)).hom.toNatTrans.app idT ≫
              (FX.mapComp v.op.toLoc f).hom.toNatTrans.app ((x.app ⟨op T⟩).toFunctor.obj idT)) ≫
            (FX.map f).toFunctor.map ((x.naturality v.op.toLoc).inv.toNatTrans.app idT) := by
          rw [← Category.assoc, ← Category.assoc, hinv1, Category.id_comp]
      _ = (x.naturality (v.op.toLoc ≫ f)).inv.toNatTrans.app idT ≫
            ((x.app ⟨op b⟩).toFunctor.map
                (((schemeStack T).toSchPseudofunctor.mapComp v.op.toLoc f).hom.toNatTrans.app idT) ≫
              (x.naturality f).hom.toNatTrans.app
                (((schemeStack T).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj idT) ≫
              (FX.map f).toFunctor.map ((x.naturality v.op.toLoc).hom.toNatTrans.app idT)) ≫
            (FX.map f).toFunctor.map ((x.naturality v.op.toLoc).inv.toNatTrans.app idT) := by
          rw [hx_comp]
      _ = _ := by
          simp only [Category.assoc]
          rw [← CategoryTheory.Functor.map_comp, hinv2]
          have hmid : (FX.map f).toFunctor.map
              (𝟙 ((x.app ⟨op a⟩).toFunctor.obj
                (((schemeStack T).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj idT))) = 𝟙 _ :=
            (FX.map f).toFunctor.map_id _
          erw [hmid, Category.comp_id]
  -- Step 4: naturality of `x.naturality f` on `eqToHom (hcomp_id ⟨op a⟩ w)`.
  have hx_eq :
      (x.app ⟨op b⟩).toFunctor.map
          (((schemeStack T).toSchPseudofunctor.mapComp v.op.toLoc f).hom.toNatTrans.app idT) ≫
        (x.naturality f).hom.toNatTrans.app
          (((schemeStack T).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj idT) ≫
        (FX.map f).toFunctor.map (eqToHom (congrArg (x.app ⟨op a⟩).toFunctor.obj (hcomp_id ⟨op a⟩ w))) =
      eqToHom (congrArg (x.app ⟨op b⟩).toFunctor.obj
          (by rw [hvf]; exact hcomp_id ⟨op b⟩ w')) ≫
        (x.naturality f).hom.toNatTrans.app w := by
    have hnat_x := ((Cat.Hom.toNatIso (x.naturality f)).hom.naturality (eqToHom (hcomp_id ⟨op a⟩ w)))
    have hmap_eq : (FX.map f).toFunctor.map (eqToHom (congrArg (x.app ⟨op a⟩).toFunctor.obj (hcomp_id ⟨op a⟩ w))) =
        (FX.map f).toFunctor.map ((x.app ⟨op a⟩).toFunctor.map (eqToHom (hcomp_id ⟨op a⟩ w))) := by
      congr 1
      exact (eqToHom_map (x.app ⟨op a⟩).toFunctor (hcomp_id ⟨op a⟩ w)).symm
    rw [hmap_eq]
    have hnat_x' :
        (x.naturality f).hom.toNatTrans.app (((schemeStack T).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj idT) ≫
          (FX.map f).toFunctor.map ((x.app ⟨op a⟩).toFunctor.map (eqToHom (hcomp_id ⟨op a⟩ w))) =
        (x.app ⟨op b⟩).toFunctor.map (((schemeStack T).toSchPseudofunctor.map f).toFunctor.map (eqToHom (hcomp_id ⟨op a⟩ w))) ≫
          (x.naturality f).hom.toNatTrans.app w := hnat_x.symm
    rw [hnat_x', ← Category.assoc, ← CategoryTheory.Functor.map_comp]
    congr 1
    have hsub : (((schemeStack T).toSchPseudofunctor.mapComp v.op.toLoc f).hom.toNatTrans.app idT ≫
          ((schemeStack T).toSchPseudofunctor.map f).toFunctor.map (eqToHom (hcomp_id ⟨op a⟩ w))) =
        eqToHom (by rw [hvf]; exact hcomp_id ⟨op b⟩ w') := Discrete.hom_eq
    rw [hsub, eqToHom_map]
  -- Combine Steps 1-4 and rewrite `v.op.toLoc ≫ f = (pt w').op.toLoc`.
  have hmain :
      (g.naturality (v.op.toLoc ≫ f)).hom.toNatTrans.app y₀ ≫
        (FX.map (v.op.toLoc ≫ f)).toFunctor.map e₀.hom ≫
        (x.naturality (v.op.toLoc ≫ f)).inv.toNatTrans.app idT ≫
        eqToHom (congrArg (x.app ⟨op b⟩).toFunctor.obj (by rw [hvf]; exact hcomp_id ⟨op b⟩ w')) ≫
        (x.naturality f).hom.toNatTrans.app w =
      ((g.app ⟨op b⟩).toFunctor.map ((FY.mapComp v.op.toLoc f).hom.toNatTrans.app y₀) ≫
        (g.naturality f).hom.toNatTrans.app ((FY.map v.op.toLoc).toFunctor.obj y₀)) ≫
        (FX.map f).toFunctor.map
          ((g.naturality v.op.toLoc).hom.toNatTrans.app y₀ ≫
            (FX.map v.op.toLoc).toFunctor.map e₀.hom ≫
            (x.naturality v.op.toLoc).inv.toNatTrans.app idT ≫
            eqToHom (congrArg (x.app ⟨op a⟩).toFunctor.obj (hcomp_id ⟨op a⟩ w))) := by
    calc
      (g.naturality (v.op.toLoc ≫ f)).hom.toNatTrans.app y₀ ≫
          (FX.map (v.op.toLoc ≫ f)).toFunctor.map e₀.hom ≫
          (x.naturality (v.op.toLoc ≫ f)).inv.toNatTrans.app idT ≫
          eqToHom (congrArg (x.app ⟨op b⟩).toFunctor.obj (by rw [hvf]; exact hcomp_id ⟨op b⟩ w')) ≫
          (x.naturality f).hom.toNatTrans.app w
        = (g.naturality (v.op.toLoc ≫ f)).hom.toNatTrans.app y₀ ≫
            (FX.map (v.op.toLoc ≫ f)).toFunctor.map e₀.hom ≫
            ((x.naturality (v.op.toLoc ≫ f)).inv.toNatTrans.app idT ≫
              (x.app ⟨op b⟩).toFunctor.map
                (((schemeStack T).toSchPseudofunctor.mapComp v.op.toLoc f).hom.toNatTrans.app idT) ≫
              (x.naturality f).hom.toNatTrans.app
                (((schemeStack T).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj idT)) ≫
            (FX.map f).toFunctor.map (eqToHom (congrArg (x.app ⟨op a⟩).toFunctor.obj (hcomp_id ⟨op a⟩ w))) := by
          rw [← hx_eq]
          simp only [Category.assoc]
      _ = (g.naturality (v.op.toLoc ≫ f)).hom.toNatTrans.app y₀ ≫
            ((FX.map (v.op.toLoc ≫ f)).toFunctor.map e₀.hom ≫
              (FX.mapComp v.op.toLoc f).hom.toNatTrans.app ((x.app ⟨op T⟩).toFunctor.obj idT)) ≫
            (FX.map f).toFunctor.map ((x.naturality v.op.toLoc).inv.toNatTrans.app idT) ≫
            (FX.map f).toFunctor.map (eqToHom (congrArg (x.app ⟨op a⟩).toFunctor.obj (hcomp_id ⟨op a⟩ w))) := by
          rw [← hx_rearr]
          simp only [Category.assoc]
      _ = ((g.naturality (v.op.toLoc ≫ f)).hom.toNatTrans.app y₀ ≫
              (FX.mapComp v.op.toLoc f).hom.toNatTrans.app ((g.app ⟨op T⟩).toFunctor.obj y₀)) ≫
            (FX.map f).toFunctor.map ((FX.map v.op.toLoc).toFunctor.map e₀.hom) ≫
            (FX.map f).toFunctor.map ((x.naturality v.op.toLoc).inv.toNatTrans.app idT) ≫
            (FX.map f).toFunctor.map (eqToHom (congrArg (x.app ⟨op a⟩).toFunctor.obj (hcomp_id ⟨op a⟩ w))) := by
          rw [he_nat]
          simp only [Category.assoc]
      _ = _ := by
          rw [hg_comp]
          simp only [Category.assoc, CategoryTheory.Functor.map_comp]
  -- Now transport `v.op.toLoc ≫ f = (pt w').op.toLoc` into `hmain`.
  have hmain' :
      (compIso ⟨op b⟩ w').hom ≫ (x.naturality f).hom.toNatTrans.app w =
        (((y.vcomp g).naturality f).hom.toNatTrans.app w) ≫
          (FX.map f).toFunctor.map (compIso ⟨op a⟩ w).hom := by
    have htrans :
        (g.naturality (v.op.toLoc ≫ f)).hom.toNatTrans.app y₀ ≫
          (FX.map (v.op.toLoc ≫ f)).toFunctor.map e₀.hom ≫
          (x.naturality (v.op.toLoc ≫ f)).inv.toNatTrans.app idT ≫
          eqToHom (congrArg (x.app ⟨op b⟩).toFunctor.obj (by rw [hvf]; exact hcomp_id ⟨op b⟩ w')) =
        (compIso ⟨op b⟩ w').hom := by
      cases hvf
      simp only [compIso]
      rfl
    have hvcomp :
        ((y.vcomp g).naturality f).hom.toNatTrans.app w =
          (g.app ⟨op b⟩).toFunctor.map ((FY.mapComp v.op.toLoc f).hom.toNatTrans.app y₀) ≫
            (g.naturality f).hom.toNatTrans.app ((FY.map v.op.toLoc).toFunctor.obj y₀) := by
      change 𝟙 _ ≫ (g.app ⟨op b⟩).toFunctor.map ((FY.mapComp v.op.toLoc f).hom.toNatTrans.app y₀) ≫
          𝟙 _ ≫ (g.naturality f).hom.toNatTrans.app ((FY.map v.op.toLoc).toFunctor.obj y₀) ≫ 𝟙 _ = _
      simp only [Category.id_comp, Category.comp_id]
    have hcompa :
        (compIso ⟨op a⟩ w).hom =
          (g.naturality v.op.toLoc).hom.toNatTrans.app y₀ ≫
            (FX.map v.op.toLoc).toFunctor.map e₀.hom ≫
            (x.naturality v.op.toLoc).inv.toNatTrans.app idT ≫
            eqToHom (congrArg (x.app ⟨op a⟩).toFunctor.obj (hcomp_id ⟨op a⟩ w)) := by
      simp only [compIso, v]
      rfl
    rw [← htrans, hvcomp, hcompa]
    erw [Category.assoc, Category.assoc, Category.assoc]
    exact hmain
  exact hmain'

end HodgeAtoms.Stack
