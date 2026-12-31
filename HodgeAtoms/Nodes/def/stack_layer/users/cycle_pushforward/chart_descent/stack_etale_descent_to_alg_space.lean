module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

/-!
# Étale descent of morphisms from a stack to an algebraic space

Given a representable étale surjective morphism `g : Y ⟶ X` of stacks in groupoids and an algebraic
space `A`, every morphism `ψ : Y ⟶ A` whose composites with the two projections `Y ×_X Y ⇉ Y`
agree descends uniquely to a morphism `k : X ⟶ A` with `g ≫ k = ψ`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A morphism `ψ : Y ⟶ A` from a stack in groupoids `Y` into an algebraic space `A` whose
composites with the two projections `Y ×_X Y ⇉ Y` agree descends uniquely along a representable
étale surjective morphism `g : Y ⟶ X` to a morphism `k : X ⟶ A` with `g ≫ k = ψ`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.chart_descent.stack_etale_descent_to_alg_space"]
theorem stackEtaleDescent_toAlgSpace {Y X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) g)
    (A : AlgSpace.{u})
    (ψ : StackInGroupoids.Hom Y (ofAlgSpace A))
    (hOverlap :
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g g).vcomp ψ =
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g g).vcomp ψ) :
    ∃! k : StackInGroupoids.Hom X (ofAlgSpace A), g.vcomp k = ψ := by
  let FY := Y.toSchPseudofunctor
  let FX := X.toSchPseudofunctor
  have hA : Presieve.IsSheaf Scheme.fppfTopology A.obj :=
    (isSheaf_iff_isSheaf_of_type _ _).1 A.property.isSheaf
  have hE : ∀ {S : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      (M : ((schemeStack S).toSchPseudofunctor.obj ⟨b⟩)),
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) b M = pt (yoneda.obj S) M := by
    intro S b M
    rfl
  -- Key overlap consequence: objects of `Y(W)` with isomorphic images under `g` have the same image under `ψ`.
  have hψ_iso : ∀ {W : Scheme.{u}} (y₁ y₂ : FY.obj ⟨op W⟩),
      Nonempty ((g.app ⟨op W⟩).toFunctor.obj y₁ ≅ (g.app ⟨op W⟩).toFunctor.obj y₂) →
      pt A.obj ((ψ.app ⟨op W⟩).toFunctor.obj y₁) = pt A.obj ((ψ.app ⟨op W⟩).toFunctor.obj y₂) := by
    intro W y₁ y₂ ⟨e⟩
    let p : (TauCeti.Stack.twoFiberProduct.{u + 1, u} g g).obj ⟨op W⟩ := ⟨y₁, y₂, e⟩
    exact congrArg (fun φ => pt A.obj ((φ.app ⟨op W⟩).toFunctor.obj p)) hOverlap
  -- Naturality of `ψ` on points.
  have hψ_nat : ∀ {W₁ W₂ : Scheme.{u}} (f : W₁ ⟶ W₂) (y : FY.obj ⟨op W₂⟩),
      A.obj.map f.op (pt A.obj ((ψ.app ⟨op W₂⟩).toFunctor.obj y)) =
        pt A.obj ((ψ.app ⟨op W₁⟩).toFunctor.obj ((FY.map f.op.toLoc).toFunctor.obj y)) := by
    intro W₁ W₂ f y
    have hpt_map : pt A.obj (((ofAlgSpace A).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          ((ψ.app ⟨op W₂⟩).toFunctor.obj y)) =
        A.obj.map f.op (pt A.obj ((ψ.app ⟨op W₂⟩).toFunctor.obj y)) :=
      pt_map A.obj f _
    rw [← hpt_map]
    exact hom_eq A.obj ((ψ.naturality f.op.toLoc).inv.toNatTrans.app y)
  -- For any `T` and `x ∈ X(T)`, construct an étale surjective cover `u : U ⟶ T` with a lift `y ∈ Y(U)` of `u^* x`.
  have hCover : ∀ (T : Scheme.{u}) (x : FX.obj ⟨op T⟩),
      ∃ (U : Scheme.{u}) (u : U ⟶ T) (_ : Etale u) (_ : Surjective u) (y : FY.obj ⟨op U⟩),
        Nonempty ((g.app ⟨op U⟩).toFunctor.obj y ≅ (FX.map u.op.toLoc).toFunctor.obj x) := by
    intro T x
    let tApp (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
        ((schemeStack T).toSchPseudofunctor.obj b) ⥤ (FX.obj b) :=
      { obj := fun u => (FX.map (pt (yoneda.obj T) u).op.toLoc).toFunctor.obj x
        map := fun {u v} φ => eqToHom (by rw [hom_eq (yoneda.obj T) φ])
        map_id := fun _ => by simp
        map_comp := fun _ _ => by simp }
    let t : (schemeStack T).toSchPseudofunctor.StrongTrans FX :=
      { app := fun b => (tApp b).toCatHom
        naturality := fun {a b} f =>
          Cat.Hom.isoMk (NatIso.ofComponents
            (fun u =>
              (Cat.Hom.toNatIso (FX.mapComp (pt (yoneda.obj T) u).op.toLoc f)).app x)
            (fun {u v} φ => by
              have hw : u = v := pt_injective (hom_eq (yoneda.obj T) φ)
              subst hw
              have hφ : φ = 𝟙 u := by rcases φ with ⟨⟨_⟩⟩; rfl
              rw [hφ]
              erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id]))
        naturality_naturality := fun {a b f₁ f₂} α => by
          obtain rfl : f₁ = f₂ := LocallyDiscrete.eq_of_hom α
          obtain rfl : α = 𝟙 _ := Subsingleton.elim _ _
          apply Cat.Hom₂.ext
          ext u
          simp [tApp]
        naturality_id := fun a => by
          apply Cat.Hom₂.ext
          ext u
          have h := congrArg (fun m => m.toNatTrans.app x)
            (FX.map₂_right_unitor (pt (yoneda.obj T) u).op.toLoc)
          simp [tApp, Bicategory.Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom] at h ⊢
          exact h.symm
        naturality_comp := fun {a b d} f₁ f₂ => by
          apply Cat.Hom₂.ext
          ext u
          have h := congrArg (fun m => m.toNatTrans.app x)
            (FX.map₂_associator (pt (yoneda.obj T) u).op.toLoc f₁ f₂)
          simp [tApp, Bicategory.Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom] at h ⊢
          have hmul :
              (eqToHom (by rw [Category.assoc]) :
                (FX.map (((pt (yoneda.obj T) u).op.toLoc ≫ f₁) ≫ f₂)).toFunctor.obj x ⟶
                  (FX.map ((pt (yoneda.obj T) u).op.toLoc ≫ f₁ ≫ f₂)).toFunctor.obj x) ≫
                ((FX.mapComp (pt (yoneda.obj T) u).op.toLoc (f₁ ≫ f₂)).hom.toNatTrans.app x ≫
                  (FX.mapComp f₁ f₂).hom.toNatTrans.app
                    ((FX.map (pt (yoneda.obj T) u).op.toLoc).toFunctor.obj x)) =
              (FX.mapComp ((pt (yoneda.obj T) u).op.toLoc ≫ f₁) f₂).hom.toNatTrans.app x ≫
                (FX.map f₂).toFunctor.map
                  ((FX.mapComp (pt (yoneda.obj T) u).op.toLoc f₁).hom.toNatTrans.app x) := by
            rw [h]
            simp only [Category.assoc]
            have hinv1 : (FX.mapComp (pt (yoneda.obj T) u).op.toLoc (f₁ ≫ f₂)).inv.toNatTrans.app x ≫
                (FX.mapComp (pt (yoneda.obj T) u).op.toLoc (f₁ ≫ f₂)).hom.toNatTrans.app x = 𝟙 _ :=
              Cat.Hom.inv_hom_id_toNatTrans_app _ _
            have hinv2 : (FX.mapComp f₁ f₂).inv.toNatTrans.app
                  ((FX.map (pt (yoneda.obj T) u).op.toLoc).toFunctor.obj x) ≫
                (FX.mapComp f₁ f₂).hom.toNatTrans.app
                  ((FX.map (pt (yoneda.obj T) u).op.toLoc).toFunctor.obj x) = 𝟙 _ :=
              Cat.Hom.inv_hom_id_toNatTrans_app _ _
            rw [← Category.assoc ((FX.mapComp (pt (yoneda.obj T) u).op.toLoc (f₁ ≫ f₂)).inv.toNatTrans.app x),
              hinv1, Category.id_comp, hinv2]
            erw [Category.comp_id]
          change (FX.mapComp (pt (yoneda.obj T) u).op.toLoc (f₁ ≫ f₂)).hom.toNatTrans.app x ≫
              (FX.mapComp f₁ f₂).hom.toNatTrans.app
                ((FX.map (pt (yoneda.obj T) u).op.toLoc).toFunctor.obj x) =
            (eqToHom (by rw [Category.assoc]) :
              (FX.map ((pt (yoneda.obj T) u).op.toLoc ≫ f₁ ≫ f₂)).toFunctor.obj x ⟶
                (FX.map (((pt (yoneda.obj T) u).op.toLoc ≫ f₁) ≫ f₂)).toFunctor.obj x) ≫
              ((FX.mapComp ((pt (yoneda.obj T) u).op.toLoc ≫ f₁) f₂).hom.toNatTrans.app x ≫
                (FX.map f₂).toFunctor.map
                  ((FX.mapComp (pt (yoneda.obj T) u).op.toLoc f₁).hom.toNatTrans.app x))
          rw [← hmul, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
    obtain ⟨R₁, π₁, hEt_u⟩ := hEt.2.2 T t
    obtain ⟨R₂, π₂, hSurj_u₂⟩ := hSurj.2.2 T t
    let u : π₁.U ⟶ T := yoneda.preimage (π₁.a ≫ R₁.toBase)
    let u₂ : π₂.U ⟶ T := yoneda.preimage (π₂.a ≫ R₂.toBase)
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
    let p₁ := (R₁.equiv (op π₁.U)).obj
      (show ULift.{u + 1} (Discrete (R₁.space.obj (op π₁.U))) from
        ⟨⟨π₁.a.app (op π₁.U) (𝟙 π₁.U)⟩⟩)
    have hp₁_snd : pt (yoneda.obj T) p₁.snd = u := by
      have hpre : yoneda.map u = π₁.a ≫ R₁.toBase := yoneda.map_preimage _
      have happ := congrArg (fun (φ : yoneda.obj π₁.U ⟶ yoneda.obj T) =>
        φ.app (op π₁.U) (𝟙 π₁.U)) hpre
      simpa [SpaceRep.toBase, hE, p₁] using happ.symm
    have ht_val : (t.app ⟨op π₁.U⟩).toFunctor.obj p₁.snd = (FX.map u.op.toLoc).toFunctor.obj x := by
      show (FX.map (pt (yoneda.obj T) p₁.snd).op.toLoc).toFunctor.obj x = _
      rw [hp₁_snd]
    exact ⟨π₁.U, u, hEt_u, hSurj_u, p₁.fst, ⟨p₁.iso ≪≫ eqToIso ht_val⟩⟩
  -- For each `T` and `x ∈ X(T)`, there is a unique `s ∈ A(T)` matching `ψ` on every lift of `h^* x`.
  have hex : ∀ (T : Scheme.{u}) (x : FX.obj ⟨op T⟩),
      ∃! s : A.obj.obj (op T),
        ∀ (W : Scheme.{u}) (h : W ⟶ T) (y : FY.obj ⟨op W⟩),
          Nonempty ((g.app ⟨op W⟩).toFunctor.obj y ≅ (FX.map h.op.toLoc).toFunctor.obj x) →
          A.obj.map h.op s = pt A.obj ((ψ.app ⟨op W⟩).toFunctor.obj y) := by
    intro T x
    obtain ⟨U, u, hEt_u, hSurj_u, yU, ⟨eU⟩⟩ := hCover T x
    have hS : Sieve.generate (Presieve.singleton u) ∈ Scheme.fppfTopology T :=
      Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage u)
    have hl_iso : ∀ {W : Scheme.{u}} (l : W ⟶ U),
        Nonempty ((g.app ⟨op W⟩).toFunctor.obj ((FY.map l.op.toLoc).toFunctor.obj yU) ≅
          (FX.map (l ≫ u).op.toLoc).toFunctor.obj x) := by
      intro W l
      exact ⟨(Cat.Hom.toNatIso (g.naturality l.op.toLoc)).app yU ≪≫
        (FX.map l.op.toLoc).toFunctor.mapIso eU ≪≫
        ((Cat.Hom.toNatIso (FX.mapComp u.op.toLoc l.op.toLoc)).symm.app x) ≪≫
        eqToIso (by rfl)⟩
    let fam : Presieve.FamilyOfElements A.obj (Sieve.generate (Presieve.singleton u)).arrows :=
      fun W h hh =>
        let l : W ⟶ U := Classical.choose (show ∃ l : W ⟶ U, l ≫ u = h by
          rcases hh with ⟨Z, l, k, ⟨⟩, rfl⟩
          exact ⟨l, rfl⟩)
        A.obj.map l.op (pt A.obj ((ψ.app ⟨op U⟩).toFunctor.obj yU))
    have hfam_eq : ∀ {W : Scheme.{u}} {h : W ⟶ T} (hh : (Sieve.generate (Presieve.singleton u)).arrows h)
        (l : W ⟶ U), l ≫ u = h →
        fam h hh = A.obj.map l.op (pt A.obj ((ψ.app ⟨op U⟩).toFunctor.obj yU)) := by
      intro W h hh l hl
      dsimp only [fam]
      set l₀ := Classical.choose (show ∃ l : W ⟶ U, l ≫ u = h by
        rcases hh with ⟨Z, l, k, ⟨⟩, rfl⟩
        exact ⟨l, rfl⟩)
      have hl₀ : l₀ ≫ u = h := Classical.choose_spec (show ∃ l : W ⟶ U, l ≫ u = h by
        rcases hh with ⟨Z, l, k, ⟨⟩, rfl⟩
        exact ⟨l, rfl⟩)
      rw [hψ_nat, hψ_nat]
      obtain ⟨e₁⟩ := hl_iso l₀
      obtain ⟨e₂⟩ := hl_iso l
      have heq : (FX.map (l₀ ≫ u).op.toLoc).toFunctor.obj x = (FX.map (l ≫ u).op.toLoc).toFunctor.obj x := by
        rw [hl₀, hl]
      exact hψ_iso _ _ ⟨e₁ ≪≫ eqToIso heq ≪≫ e₂.symm⟩
    have hcompat : fam.Compatible := by
      intro W₁ W₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hg
      rcases hf₁ with ⟨_, l₁, _, ⟨⟩, rfl⟩
      rcases hf₂ with ⟨_, l₂, _, ⟨⟩, rfl⟩
      rw [hfam_eq ⟨_, l₁, u, Presieve.singleton_self u, rfl⟩ l₁ rfl,
        hfam_eq ⟨_, l₂, u, Presieve.singleton_self u, rfl⟩ l₂ rfl,
        ← Functor.map_comp_apply, ← Functor.map_comp_apply,
        ← op_comp, ← op_comp, hψ_nat, hψ_nat]
      obtain ⟨e₁⟩ := hl_iso (g₁ ≫ l₁)
      obtain ⟨e₂⟩ := hl_iso (g₂ ≫ l₂)
      have heq : (FX.map ((g₁ ≫ l₁) ≫ u).op.toLoc).toFunctor.obj x =
          (FX.map ((g₂ ≫ l₂) ≫ u).op.toLoc).toFunctor.obj x := by
        rw [Category.assoc, Category.assoc, hg]
      exact hψ_iso _ _ ⟨e₁ ≪≫ eqToIso heq ≪≫ e₂.symm⟩
    let s : A.obj.obj (op T) := (hA _ hS).amalgamate fam hcompat
    have hs_u : A.obj.map u.op s = pt A.obj ((ψ.app ⟨op U⟩).toFunctor.obj yU) := by
      have hu_mem : (Sieve.generate (Presieve.singleton u)).arrows u :=
        ⟨U, 𝟙 _, u, Presieve.singleton_self u, Category.id_comp u⟩
      have h1 := (hA _ hS).valid_glue hcompat u hu_mem
      rw [hfam_eq hu_mem (𝟙 _) (Category.id_comp u)] at h1
      simpa using h1
    refine ⟨s, ?_, ?_⟩
    · intro W h yW ⟨eW⟩
      let p₁ : pullback u h ⟶ U := pullback.fst u h
      let p₂ : pullback u h ⟶ W := pullback.snd u h
      have hEt_p₂ : Etale p₂ := inferInstance
      have hSurj_p₂ : Surjective p₂ := inferInstance
      have hSW : Sieve.generate (Presieve.singleton p₂) ∈ Scheme.fppfTopology W :=
        Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage p₂)
      apply (hA _ hSW).isSeparatedFor.ext
      rintro Z k ⟨_, l, _, ⟨⟩, rfl⟩
      rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      apply congrArg (A.obj.map l.op)
      rw [← Functor.map_comp_apply, ← op_comp, ← pullback.condition, op_comp,
        Functor.map_comp_apply, hs_u, hψ_nat, hψ_nat]
      obtain ⟨e₁⟩ := hl_iso p₁
      let e₂ : (g.app ⟨op (pullback u h)⟩).toFunctor.obj ((FY.map p₂.op.toLoc).toFunctor.obj yW) ≅
          (FX.map (p₂ ≫ h).op.toLoc).toFunctor.obj x :=
        (Cat.Hom.toNatIso (g.naturality p₂.op.toLoc)).app yW ≪≫
          (FX.map p₂.op.toLoc).toFunctor.mapIso eW ≪≫
          ((Cat.Hom.toNatIso (FX.mapComp h.op.toLoc p₂.op.toLoc)).symm.app x) ≪≫
          eqToIso (by rfl)
      have heq : (FX.map (p₁ ≫ u).op.toLoc).toFunctor.obj x =
          (FX.map (p₂ ≫ h).op.toLoc).toFunctor.obj x := by
        rw [pullback.condition]
      exact hψ_iso _ _ ⟨e₁ ≪≫ eqToIso heq ≪≫ e₂.symm⟩
    · intro s' hs'
      apply (hA _ hS).isSeparatedFor.ext
      rintro Z k ⟨_, l, _, ⟨⟩, rfl⟩
      rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
      apply congrArg (A.obj.map l.op)
      rw [hs_u]
      exact hs' U u yU ⟨eU⟩
  let kVal (T : Scheme.{u}) (x : FX.obj ⟨op T⟩) : A.obj.obj (op T) :=
    Classical.choose (hex T x)
  have hkVal_spec : ∀ (T : Scheme.{u}) (x : FX.obj ⟨op T⟩) (W : Scheme.{u}) (h : W ⟶ T)
      (y : FY.obj ⟨op W⟩),
      Nonempty ((g.app ⟨op W⟩).toFunctor.obj y ≅ (FX.map h.op.toLoc).toFunctor.obj x) →
      A.obj.map h.op (kVal T x) = pt A.obj ((ψ.app ⟨op W⟩).toFunctor.obj y) :=
    fun T x => (Classical.choose_spec (hex T x)).1
  have hkVal_uniq : ∀ (T : Scheme.{u}) (x : FX.obj ⟨op T⟩) (s : A.obj.obj (op T)),
      (∀ (W : Scheme.{u}) (h : W ⟶ T) (y : FY.obj ⟨op W⟩),
        Nonempty ((g.app ⟨op W⟩).toFunctor.obj y ≅ (FX.map h.op.toLoc).toFunctor.obj x) →
        A.obj.map h.op s = pt A.obj ((ψ.app ⟨op W⟩).toFunctor.obj y)) →
      s = kVal T x :=
    fun T x => (Classical.choose_spec (hex T x)).2
  have hkVal_iso : ∀ {T : Scheme.{u}} {x₁ x₂ : FX.obj ⟨op T⟩} (_ : x₁ ⟶ x₂),
      kVal T x₁ = kVal T x₂ := by
    intro T x₁ x₂ φ
    have : IsIso φ := (X.isGroupoid T).all_isIso φ
    apply hkVal_uniq T x₂ (kVal T x₁)
    intro W h y ⟨e⟩
    exact hkVal_spec T x₁ W h y ⟨e ≪≫ (FX.map h.op.toLoc).toFunctor.mapIso (asIso φ).symm⟩
  have hkVal_nat : ∀ {T₁ T₂ : Scheme.{u}} (f : T₁ ⟶ T₂) (x : FX.obj ⟨op T₂⟩),
      A.obj.map f.op (kVal T₂ x) = kVal T₁ ((FX.map f.op.toLoc).toFunctor.obj x) := by
    intro T₁ T₂ f x
    apply hkVal_uniq T₁ ((FX.map f.op.toLoc).toFunctor.obj x) (A.obj.map f.op (kVal T₂ x))
    intro W h y ⟨e⟩
    rw [← Functor.map_comp_apply, ← op_comp]
    exact hkVal_spec T₂ x W (h ≫ f) y
      ⟨e ≪≫ (Cat.Hom.toNatIso (FX.mapComp f.op.toLoc h.op.toLoc)).symm.app x ≪≫ eqToIso rfl⟩
  let k : StackInGroupoids.Hom X (ofAlgSpace A) :=
    { app := fun T => Functor.toCatHom
        { obj := fun x => (show ULift.{u + 1} (Discrete (A.obj.obj T.as)) from ⟨⟨kVal T.as.unop x⟩⟩)
          map := fun {x₁ x₂} φ => eqToHom (by rw [hkVal_iso φ])
          map_id := fun _ => Discrete.hom_eq
          map_comp := fun _ _ => Discrete.hom_eq }
      naturality := fun {T₁ T₂} f => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => eqToIso (by
          apply ULift.ext
          apply Discrete.ext
          exact (hkVal_nat f.as.unop x).symm))
        (fun _ => Discrete.hom_eq))
      naturality_naturality := fun _ => by ext x; exact Discrete.hom_eq
      naturality_id := fun _ => by ext x; exact Discrete.hom_eq
      naturality_comp := fun _ _ => by ext x; exact Discrete.hom_eq }
  refine ⟨k, ?_, ?_⟩
  · apply strongTrans_eq_of_pt
    intro T y
    have h1 := hkVal_spec T ((g.app ⟨op T⟩).toFunctor.obj y) T (𝟙 T) y
      ⟨(Cat.Hom.toNatIso (FX.mapId ⟨op T⟩)).symm.app ((g.app ⟨op T⟩).toFunctor.obj y)⟩
    have h2 : A.obj.map (𝟙 T).op (kVal T ((g.app ⟨op T⟩).toFunctor.obj y)) =
        kVal T ((g.app ⟨op T⟩).toFunctor.obj y) := by
      rw [op_id, CategoryTheory.Functor.map_id]
      rfl
    exact h2.symm.trans h1
  · intro k' hk'
    apply strongTrans_eq_of_pt
    intro T x
    apply hkVal_uniq T x (pt A.obj ((k'.app ⟨op T⟩).toFunctor.obj x))
    intro W h y ⟨e⟩
    have hnat : A.obj.map h.op (pt A.obj ((k'.app ⟨op T⟩).toFunctor.obj x)) =
        pt A.obj ((k'.app ⟨op W⟩).toFunctor.obj ((FX.map h.op.toLoc).toFunctor.obj x)) := by
      have hpt_map : pt A.obj (((ofAlgSpace A).toSchPseudofunctor.map h.op.toLoc).toFunctor.obj
            ((k'.app ⟨op T⟩).toFunctor.obj x)) =
          A.obj.map h.op (pt A.obj ((k'.app ⟨op T⟩).toFunctor.obj x)) :=
        pt_map A.obj h _
      rw [← hpt_map]
      exact hom_eq A.obj ((k'.naturality h.op.toLoc).inv.toNatTrans.app x)
    have hiso : pt A.obj ((k'.app ⟨op W⟩).toFunctor.obj ((FX.map h.op.toLoc).toFunctor.obj x)) =
        pt A.obj ((k'.app ⟨op W⟩).toFunctor.obj ((g.app ⟨op W⟩).toFunctor.obj y)) :=
      hom_eq A.obj ((k'.app ⟨op W⟩).toFunctor.map e.inv)
    have hcomp : pt A.obj ((k'.app ⟨op W⟩).toFunctor.obj ((g.app ⟨op W⟩).toFunctor.obj y)) =
        pt A.obj ((ψ.app ⟨op W⟩).toFunctor.obj y) :=
      congrArg (fun φ => pt A.obj ((φ.app ⟨op W⟩).toFunctor.obj y)) hk'
    exact hnat.trans (hiso.trans hcomp)

end HodgeAtoms.Stack
