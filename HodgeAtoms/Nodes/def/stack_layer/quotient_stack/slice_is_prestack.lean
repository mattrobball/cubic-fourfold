module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.coherence_associator
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.coherence_left_unitor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.coherence_right_unitor

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack

open QuotientStack

variable {S : Scheme.{u}}

/-- The slice quotient stack `[P/G]` on `Sch/S` is a prestack for the fpqc topology of `Sch/S`. -/
@[blueprint "def.stack_layer.quotient_stack.slice_is_prestack"]
theorem quotientSlice_isPrestack (G P : Over S) [GrpObj G] [ModObj G P] :
    (quotientSlice G P).IsPrestack (Scheme.fpqcTopology.over S) := by
  have hsub : (Scheme.fpqcTopology.over S).Subcanonical := by
    refine GrothendieckTopology.Subcanonical.of_isSheaf_yoneda_obj _ fun Y X R hR => ?_
    have hR' : Sieve.overEquiv X R ∈ Scheme.fpqcTopology X.left :=
      (GrothendieckTopology.mem_over_iff _ _).1 hR
    have hshY := (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (J := Scheme.fpqcTopology) (yoneda.obj Y.left)).isSheafFor (Sieve.overEquiv X R).arrows
      (by simpa using hR')
    have hshS := (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (J := Scheme.fpqcTopology) (yoneda.obj S)).isSheafFor (Sieve.overEquiv X R).arrows
      (by simpa using hR')
    intro s hs
    let s' : Presieve.FamilyOfElements (yoneda.obj Y.left) (Sieve.overEquiv X R).arrows :=
      fun Z f hf =>
        (s (Over.homMk f : Over.mk (f ≫ X.hom) ⟶ X) ((Sieve.overEquiv_iff R f).1 hf)).left
    have hs' : s'.Compatible := by
      intro Z₁ Z₂ W g₁ g₂ f₁ f₂ hf₁ hf₂ hfac
      change g₁ ≫ (s (Over.homMk f₁ : Over.mk (f₁ ≫ X.hom) ⟶ X)
          ((Sieve.overEquiv_iff R f₁).1 hf₁)).left =
        g₂ ≫ (s (Over.homMk f₂ : Over.mk (f₂ ≫ X.hom) ⟶ X)
          ((Sieve.overEquiv_iff R f₂).1 hf₂)).left
      have hW : g₁ ≫ (f₁ ≫ X.hom) = g₂ ≫ (f₂ ≫ X.hom) := by
        rw [← Category.assoc, ← Category.assoc, hfac]
      let W_over : Over S := Over.mk (g₁ ≫ (f₁ ≫ X.hom))
      let g₁' : W_over ⟶ Over.mk (f₁ ≫ X.hom) := Over.homMk g₁ rfl
      let g₂' : W_over ⟶ Over.mk (f₂ ≫ X.hom) := Over.homMk g₂ hW.symm
      have hcomp := hs g₁' g₂' ((Sieve.overEquiv_iff R f₁).1 hf₁)
        ((Sieve.overEquiv_iff R f₂).1 hf₂) (by ext; exact hfac)
      exact congrArg CommaMorphism.left hcomp
    let φ : X.left ⟶ Y.left := hshY.amalgamate s' hs'
    have hφ_amalg : s'.IsAmalgamation φ := hshY.isAmalgamation hs'
    have hφ_hom : φ ≫ Y.hom = X.hom := by
      apply hshS.isSeparatedFor.ext
      intro Z f hf
      change f ≫ φ ≫ Y.hom = f ≫ X.hom
      rw [← Category.assoc]
      have h1 : f ≫ φ = (s (Over.homMk f : Over.mk (f ≫ X.hom) ⟶ X)
          ((Sieve.overEquiv_iff R f).1 hf)).left := hφ_amalg f hf
      rw [h1]
      exact Over.w (s (Over.homMk f : Over.mk (f ≫ X.hom) ⟶ X) ((Sieve.overEquiv_iff R f).1 hf))
    refine ⟨Over.homMk φ hφ_hom, ?_, ?_⟩
    · intro Z f hf
      refine CommaMorphism.ext ?_ (Subsingleton.elim _ _)
      change f.left ≫ φ = (s f hf).left
      let eZ : Over.mk (f.left ≫ X.hom) ⟶ Z := Over.homMk (𝟙 Z.left) (by simp)
      have hiso : (Over.homMk f.left : Over.mk (f.left ≫ X.hom) ⟶ X) = eZ ≫ f := by
        ext; simp [eZ]
      have hf' : (Sieve.overEquiv X R) f.left := by
        rw [Sieve.overEquiv_iff, hiso]
        exact R.downward_closed hf _
      have h1 : f.left ≫ φ = (s (Over.homMk f.left : Over.mk (f.left ≫ X.hom) ⟶ X)
          ((Sieve.overEquiv_iff R f.left).1 hf')).left := hφ_amalg f.left hf'
      have h2 := congrArg CommaMorphism.left
        (hs (𝟙 (Over.mk (f.left ≫ X.hom))) eZ ((Sieve.overEquiv_iff R f.left).1 hf') hf
          (by ext; simp [eZ]))
      simpa [h1, eZ] using h2
    · intro g hg
      refine CommaMorphism.ext ?_ (Subsingleton.elim _ _)
      apply hshY.isSeparatedFor.ext
      intro Z f hf
      change f ≫ g.left = f ≫ φ
      rw [show f ≫ φ = s' f hf from hφ_amalg f hf]
      exact congrArg CommaMorphism.left
        (hg (Over.homMk f : Over.mk (f ≫ X.hom) ⟶ X) ((Sieve.overEquiv_iff R f).1 hf))
  refine ⟨fun {T} x y => ?_⟩
  rw [isSheaf_iff_isSheaf_of_type]
  intro U R hR
  have hmap_fst_mk : ∀ {a b : (quotientSlice G P).obj (.mk (op T))} {V₀ W₀ : Over S} (hv : V₀ ⟶ T)
      (fl : W₀ ⟶ V₀) (h : pullbackObj hv a ⟶ pullbackObj hv b),
      (((quotientSlice G P).presheafHom a b).map
        (Over.homMk fl rfl : Over.mk (fl ≫ hv) ⟶ Over.mk hv).op h).u ≫
        pullback.fst b.π (fl ≫ hv) =
      pullback.map a.π (fl ≫ hv) a.π hv (𝟙 a.E) fl (𝟙 T) (by simp) (by simp) ≫
        h.u ≫ pullback.fst b.π hv := by
    intro a b V₀ W₀ hv fl h
    change ((((quotientSlice G P).mapComp' hv.op.toLoc fl.op.toLoc
        (hv.op.toLoc ≫ fl.op.toLoc) rfl).hom.toNatTrans.app a ≫
        ((quotientSlice G P).map fl.op.toLoc).toFunctor.map h ≫
        ((quotientSlice G P).mapComp' hv.op.toLoc fl.op.toLoc
          (hv.op.toLoc ≫ fl.op.toLoc) rfl).inv.toNatTrans.app b).u) ≫
        pullback.fst b.π (fl ≫ hv) = _
    rw [Pseudofunctor.mapComp'_eq_mapComp]
    dsimp only [quotientSlice, LocallyDiscrete.mkPseudofunctor_mapComp,
      LocallyDiscrete.mkPseudofunctor_map, Quiver.Hom.toLoc_as, unop_op]
    change (((pullbackCompIso fl hv).hom.app a ≫ (pullbackFunctor fl).map h ≫
      (pullbackCompIso fl hv).inv.app b).u) ≫ pullback.fst b.π (fl ≫ hv) = _
    dsimp only [pullbackCompIso, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app,
      pullbackCompIsoApp, pullbackCompHom, pullbackCompInv, pullbackFunctor, pullbackHom]
    let hu : pullback a.π hv ⟶ pullback b.π hv := h.u
    have hover : hu ≫ pullback.snd b.π hv = pullback.snd a.π hv := h.overT
    change (((pullbackLeftPullbackSndIso a.π hv fl).inv ≫
        pullback.map (pullback.snd a.π hv) fl (pullback.snd b.π hv) fl hu (𝟙 W₀) (𝟙 V₀)
          (by simpa using hover.symm) (by simp) ≫
        (pullbackLeftPullbackSndIso b.π hv fl).hom) ≫ pullback.fst b.π (fl ≫ hv)) = _
    rw [Category.assoc (pullbackLeftPullbackSndIso a.π hv fl).inv,
      Category.assoc (pullback.map _ _ _ _ _ _ _ _ _),
      pullbackLeftPullbackSndIso_hom_fst, pullback.lift_fst_assoc,
      Category.assoc (pullback.fst _ _)]
    have hl : (pullbackLeftPullbackSndIso a.π hv fl).inv ≫
        pullback.fst (pullback.snd a.π hv) fl =
        pullback.map a.π (fl ≫ hv) a.π hv (𝟙 a.E) fl (𝟙 T) (by simp) (by simp) := by
      apply pullback.hom_ext
      · simp [pullbackLeftPullbackSndIso_inv_fst]
      · simp [pullbackLeftPullbackSndIso_inv_fst_snd]
    rw [← Category.assoc (pullbackLeftPullbackSndIso a.π hv fl).inv, hl]
    rfl
  have hmap_fst : ∀ {a b : (quotientSlice G P).obj (.mk (op T))} {V W : Over T} (f : W ⟶ V)
      (h : pullbackObj V.hom a ⟶ pullbackObj V.hom b),
      (((quotientSlice G P).presheafHom a b).map f.op h).u ≫ pullback.fst b.π W.hom =
        pullback.map a.π W.hom a.π V.hom (𝟙 a.E) f.left (𝟙 T) (by simp) (by simp) ≫
          h.u ≫ pullback.fst b.π V.hom := by
    intro a b V W f h
    obtain ⟨W₀, hw, rfl⟩ := W.mk_surjective
    obtain ⟨V₀, hv, rfl⟩ := V.mk_surjective
    obtain ⟨fl, hfl, rfl⟩ := Over.homMk_surjective f
    have hgen : ∀ (hw' : W₀ ⟶ T) (hfl' : fl ≫ hv = hw'),
        (((quotientSlice G P).presheafHom a b).map
          (Over.homMk fl hfl' : Over.mk hw' ⟶ Over.mk hv).op h).u ≫
          pullback.fst b.π hw' =
        pullback.map a.π hw' a.π hv (𝟙 a.E) fl (𝟙 T) (by simp) (by simp [hfl']) ≫
          h.u ≫ pullback.fst b.π hv := by
      rintro _ rfl
      exact hmap_fst_mk hv fl h
    exact hgen hw hfl
  have hRU : Sieve.overEquiv U R ∈ (Scheme.fpqcTopology.over S) U.left :=
    (GrothendieckTopology.mem_over_iff _ _).1 hR
  have hglue : ∀ {a b : QuotientStackObj G P T}
      (s : Presieve.FamilyOfElements ((quotientSlice G P).presheafHom a b) R.arrows)
      (hs : s.Compatible),
      ∃ u : pullback a.π U.hom ⟶ pullback b.π U.hom,
        u ≫ pullback.snd b.π U.hom = pullback.snd a.π U.hom ∧
        u ≫ pullback.fst b.π U.hom ≫ b.eps = pullback.fst a.π U.hom ≫ a.eps ∧
        (letI : ModObj G (pullback a.π U.hom) := pullbackModObj a.π U.hom a.isTorsor.actOver
         letI : ModObj G (pullback b.π U.hom) := pullbackModObj b.π U.hom b.isTorsor.actOver
         IsModHom G u) ∧
        ∀ {W : Over T} (f : W ⟶ U) (hf : R f),
          pullback.map a.π W.hom a.π U.hom (𝟙 a.E) f.left (𝟙 T) (by simp) (by simp) ≫
            u ≫ pullback.fst b.π U.hom =
          (s f hf).u ≫ pullback.fst b.π W.hom := by
    intro a b s hs
    let R_a : Sieve (pullback a.π U.hom) :=
      (Sieve.overEquiv U R).pullback (pullback.snd a.π U.hom)
    have hRa : R_a ∈ (Scheme.fpqcTopology.over S) (pullback a.π U.hom) :=
      (Scheme.fpqcTopology.over S).pullback_stable _ hRU
    have hsh_bE := (hsub.isSheaf_of_isRepresentable (yoneda.obj b.E)).isSheafFor R_a.arrows
      (by simpa using hRa)
    have hsh_T := (hsub.isSheaf_of_isRepresentable (yoneda.obj T)).isSheafFor R_a.arrows
      (by simpa using hRa)
    have hsh_P := (hsub.isSheaf_of_isRepresentable (yoneda.obj P)).isSheafFor R_a.arrows
      (by simpa using hRa)
    have hmem : ∀ {Z : Over S} {g : Z ⟶ pullback a.π U.hom} (_ : R_a g),
        R (Over.homMk (g ≫ pullback.snd a.π U.hom) rfl :
          Over.mk ((g ≫ pullback.snd a.π U.hom) ≫ U.hom) ⟶ U) := fun {Z} {g} hg =>
      (Sieve.overEquiv_iff R (g ≫ pullback.snd a.π U.hom)).1 hg
    let l : ∀ {Z : Over S} (g : Z ⟶ pullback a.π U.hom),
        Z ⟶ pullback a.π ((g ≫ pullback.snd a.π U.hom) ≫ U.hom) := fun g =>
      pullback.lift (g ≫ pullback.fst a.π U.hom) (𝟙 _) (by
        rw [Category.assoc, pullback.condition, Category.id_comp, Category.assoc])
    let fam : Presieve.FamilyOfElements (yoneda.obj b.E) R_a.arrows := fun Z g hg =>
      l g ≫ (s (Over.homMk (g ≫ pullback.snd a.π U.hom) rfl :
          Over.mk ((g ≫ pullback.snd a.π U.hom) ≫ U.hom) ⟶ U) (hmem hg)).u ≫
        pullback.fst b.π ((g ≫ pullback.snd a.π U.hom) ≫ U.hom)
    have hfam_compat : fam.Compatible := by
      intro Z₁ Z₂ W k₁ k₂ g₁ g₂ hg₁ hg₂ hfac
      let a₁ := g₁ ≫ pullback.snd a.π U.hom
      let a₂ := g₂ ≫ pullback.snd a.π U.hom
      let f₁ : Over.mk (a₁ ≫ U.hom) ⟶ U := Over.homMk a₁ rfl
      let f₂ : Over.mk (a₂ ≫ U.hom) ⟶ U := Over.homMk a₂ rfl
      have hf₁ : R f₁ := hmem hg₁
      have hf₂ : R f₂ := hmem hg₂
      have ha : k₁ ≫ a₁ = k₂ ≫ a₂ := by
        simp only [a₁, a₂, ← Category.assoc, hfac]
      let W_T : Over T := Over.mk ((k₁ ≫ a₁) ≫ U.hom)
      let k₁' : W_T ⟶ Over.mk (a₁ ≫ U.hom) := Over.homMk k₁ (by simp [W_T])
      let k₂' : W_T ⟶ Over.mk (a₂ ≫ U.hom) := Over.homMk k₂ (by simp [W_T, ha])
      have hcomp := hs k₁' k₂' hf₁ hf₂ (CommaMorphism.ext ha (Subsingleton.elim _ _))
      have hfst := congrArg (fun φ => φ.u ≫ pullback.fst b.π W_T.hom) hcomp
      have h1 := hmap_fst (a := a) (b := b) k₁' (s f₁ hf₁)
      have h2 := hmap_fst (a := a) (b := b) k₂' (s f₂ hf₂)
      change k₁ ≫ l g₁ ≫ (s f₁ hf₁).u ≫ pullback.fst b.π (a₁ ≫ U.hom) =
        k₂ ≫ l g₂ ≫ (s f₂ hf₂).u ≫ pullback.fst b.π (a₂ ≫ U.hom)
      let lw : W ⟶ pullback a.π W_T.hom :=
        pullback.lift (k₁ ≫ g₁ ≫ pullback.fst a.π U.hom) (𝟙 W) (by
          simp [W_T, a₁, pullback.condition])
      have hlw₁ : lw ≫ pullback.map a.π W_T.hom a.π (a₁ ≫ U.hom) (𝟙 a.E) k₁'.left (𝟙 T)
          (by simp) (by simp [k₁', W_T]) = k₁ ≫ l g₁ := by
        apply pullback.hom_ext
        · dsimp only [lw, l, k₁']
          rw [Category.assoc (pullback.lift _ _ _), pullback.lift_fst, Category.comp_id,
            pullback.lift_fst, Category.assoc k₁, pullback.lift_fst]
        · dsimp only [lw, l, k₁']
          rw [Category.assoc (pullback.lift _ _ _), pullback.lift_snd, pullback.lift_snd_assoc,
            Category.id_comp, Category.assoc k₁, pullback.lift_snd, Category.comp_id]
          rfl
      have hlw₂ : lw ≫ pullback.map a.π W_T.hom a.π (a₂ ≫ U.hom) (𝟙 a.E) k₂'.left (𝟙 T)
          (by simp) (by simp [k₂', W_T, ha]) = k₂ ≫ l g₂ := by
        apply pullback.hom_ext
        · dsimp only [lw, l, k₂']
          rw [Category.assoc (pullback.lift _ _ _), pullback.lift_fst, Category.comp_id,
            pullback.lift_fst, Category.assoc k₂, pullback.lift_fst, reassoc_of% hfac]
        · dsimp only [lw, l, k₂']
          rw [Category.assoc (pullback.lift _ _ _), pullback.lift_snd, pullback.lift_snd_assoc,
            Category.id_comp, Category.assoc k₂ (pullback.lift _ _ _), pullback.lift_snd,
            Category.comp_id]
          rfl
      dsimp only [Over.mk_hom] at h1 h2
      rw [← Category.assoc k₁, ← Category.assoc k₂, ← hlw₁, ← hlw₂,
        Category.assoc lw, Category.assoc lw]
      exact congrArg (lw ≫ ·) (h1.symm.trans (hfst.trans h2))
    let φ : pullback a.π U.hom ⟶ b.E := hsh_bE.amalgamate fam hfam_compat
    have hφ_amalg : fam.IsAmalgamation φ := hsh_bE.isAmalgamation hfam_compat
    have hφ_overT : φ ≫ b.π = pullback.snd a.π U.hom ≫ U.hom := by
      apply hsh_T.isSeparatedFor.ext
      intro Z g hg
      change g ≫ φ ≫ b.π = g ≫ pullback.snd a.π U.hom ≫ U.hom
      rw [← Category.assoc g φ b.π, show g ≫ φ = fam g hg from hφ_amalg g hg]
      dsimp only [fam]
      let fg : Over.mk ((g ≫ pullback.snd a.π U.hom) ≫ U.hom) ⟶ U :=
        Over.homMk (g ≫ pullback.snd a.π U.hom) rfl
      let su : pullback a.π ((g ≫ pullback.snd a.π U.hom) ≫ U.hom) ⟶
          pullback b.π ((g ≫ pullback.snd a.π U.hom) ≫ U.hom) := (s fg (hmem hg)).u
      have hcond := pullback.condition (f := b.π) (g := (g ≫ pullback.snd a.π U.hom) ≫ U.hom)
      have hov : su ≫ pullback.snd b.π ((g ≫ pullback.snd a.π U.hom) ≫ U.hom) =
          pullback.snd a.π ((g ≫ pullback.snd a.π U.hom) ≫ U.hom) := (s fg (hmem hg)).overT
      change (l g ≫ su ≫ pullback.fst b.π ((g ≫ pullback.snd a.π U.hom) ≫ U.hom)) ≫ b.π = _
      rw [Category.assoc (l g), Category.assoc su, hcond, ← Category.assoc su, hov]
      dsimp only [l]
      rw [pullback.lift_snd_assoc, Category.id_comp]
      exact Category.assoc g (pullback.snd a.π U.hom) U.hom
    let u : pullback a.π U.hom ⟶ pullback b.π U.hom :=
      pullback.lift φ (pullback.snd a.π U.hom) hφ_overT
    have hu_fst : u ≫ pullback.fst b.π U.hom = φ := pullback.lift_fst _ _ _
    have hu_snd : u ≫ pullback.snd b.π U.hom = pullback.snd a.π U.hom := pullback.lift_snd _ _ _
    have hu_eps : u ≫ pullback.fst b.π U.hom ≫ b.eps = pullback.fst a.π U.hom ≫ a.eps := by
      rw [← Category.assoc u, hu_fst]
      apply hsh_P.isSeparatedFor.ext
      intro Z g hg
      change g ≫ φ ≫ b.eps = g ≫ pullback.fst a.π U.hom ≫ a.eps
      rw [← Category.assoc g φ b.eps, show g ≫ φ = fam g hg from hφ_amalg g hg]
      dsimp only [fam]
      let fg : Over.mk ((g ≫ pullback.snd a.π U.hom) ≫ U.hom) ⟶ U :=
        Over.homMk (g ≫ pullback.snd a.π U.hom) rfl
      let su : pullback a.π ((g ≫ pullback.snd a.π U.hom) ≫ U.hom) ⟶
          pullback b.π ((g ≫ pullback.snd a.π U.hom) ≫ U.hom) := (s fg (hmem hg)).u
      have hcomm : su ≫ pullback.fst b.π ((g ≫ pullback.snd a.π U.hom) ≫ U.hom) ≫ b.eps =
          pullback.fst a.π ((g ≫ pullback.snd a.π U.hom) ≫ U.hom) ≫ a.eps :=
        (s fg (hmem hg)).commutes
      change (l g ≫ su ≫ pullback.fst b.π ((g ≫ pullback.snd a.π U.hom) ≫ U.hom)) ≫ b.eps = _
      rw [Category.assoc (l g), Category.assoc su, hcomm]
      dsimp only [l]
      rw [pullback.lift_fst_assoc]
      exact Category.assoc g (pullback.fst a.π U.hom) a.eps
    have hu_mod :
        letI : ModObj G (pullback a.π U.hom) := pullbackModObj a.π U.hom a.isTorsor.actOver
        letI : ModObj G (pullback b.π U.hom) := pullbackModObj b.π U.hom b.isTorsor.actOver
        IsModHom G u := by
      let : ModObj G (pullback a.π U.hom) := pullbackModObj a.π U.hom a.isTorsor.actOver
      let : ModObj G (pullback b.π U.hom) := pullbackModObj b.π U.hom b.isTorsor.actOver
      refine { smul_hom := ?_ }
      apply pullback.hom_ext
      · rw [Category.assoc, hu_fst, Category.assoc]
        change pullbackSMul a.π U.hom a.isTorsor.actOver ≫ φ =
          (G ◁ u) ≫ pullbackSMul b.π U.hom b.isTorsor.actOver ≫ pullback.fst b.π U.hom
        have hYfst : pullbackSMul b.π U.hom b.isTorsor.actOver ≫ pullback.fst b.π U.hom =
            (G ◁ pullback.fst b.π U.hom) ≫ γ[G, b.E] := pullback.lift_fst _ _ _
        rw [hYfst, ← whiskerLeft_comp_assoc, hu_fst]
        let R_Ga : Sieve (G ⊗ pullback a.π U.hom) :=
          (Sieve.overEquiv U R).pullback (snd G (pullback a.π U.hom) ≫ pullback.snd a.π U.hom)
        have hRGa : R_Ga ∈ (Scheme.fpqcTopology.over S) (G ⊗ pullback a.π U.hom) :=
          (Scheme.fpqcTopology.over S).pullback_stable _ hRU
        have hsh_Ga := (hsub.isSheaf_of_isRepresentable (yoneda.obj b.E)).isSheafFor R_Ga.arrows
          (by simpa using hRGa)
        apply hsh_Ga.isSeparatedFor.ext
        intro Z h hh
        change h ≫ pullbackSMul a.π U.hom a.isTorsor.actOver ≫ φ =
          h ≫ (G ◁ φ) ≫ γ[G, b.E]
        let h_G : Z ⟶ G := h ≫ fst G _
        let h_E : Z ⟶ pullback a.π U.hom := h ≫ snd G _
        have hhE : R_a h_E := by
          simpa [R_a, R_Ga, h_E, Category.assoc] using hh
        let a_h := h_E ≫ pullback.snd a.π U.hom
        let f_h : Over.mk (a_h ≫ U.hom) ⟶ U := Over.homMk a_h rfl
        have hfh : R f_h := hmem hhE
        let h_act : Z ⟶ pullback a.π U.hom := h ≫ pullbackSMul a.π U.hom a.isTorsor.actOver
        have h_act_snd : h_act ≫ pullback.snd a.π U.hom = a_h := by
          simp [h_act, a_h, h_E, pullbackSMul]
        have hhact : R_a h_act := by
          change (Sieve.overEquiv U R) (h_act ≫ pullback.snd a.π U.hom)
          rw [h_act_snd]
          exact hhE
        rw [← Category.assoc, show h_act ≫ φ = fam h_act hhact from hφ_amalg h_act hhact]
        let liftZ : Z ⟶ G ⊗ pullback a.π (a_h ≫ U.hom) := lift h_G (l h_E)
        let f_act : Over.mk ((h_act ≫ pullback.snd a.π U.hom) ≫ U.hom) ⟶ U :=
          Over.homMk (h_act ≫ pullback.snd a.π U.hom) rfl
        let k_act : Over.mk ((h_act ≫ pullback.snd a.π U.hom) ≫ U.hom) ⟶ Over.mk (a_h ≫ U.hom) :=
          Over.homMk (𝟙 Z) (by simp [h_act_snd])
        have hcomp_act := hs (𝟙 _) k_act (hmem hhact) hfh
          (CommaMorphism.ext (by simp [k_act, f_h, h_act_snd]) (Subsingleton.elim _ _))
        rw [op_id, CategoryTheory.Functor.map_id] at hcomp_act
        have hfst_act : (s f_act (hmem hhact)).u ≫
            pullback.fst b.π ((h_act ≫ pullback.snd a.π U.hom) ≫ U.hom) =
            pullback.map a.π ((h_act ≫ pullback.snd a.π U.hom) ≫ U.hom) a.π (a_h ≫ U.hom)
              (𝟙 a.E) k_act.left (𝟙 T) (by simp) (by simp [k_act, h_act_snd]) ≫
              (s f_h hfh).u ≫ pullback.fst b.π (a_h ≫ U.hom) := by
          have := congrArg (fun ψ => ψ.u ≫ pullback.fst b.π ((h_act ≫ pullback.snd a.π U.hom) ≫ U.hom))
            hcomp_act
          exact this.trans (hmap_fst (a := a) (b := b) k_act (s f_h hfh))
        have hact_eq : l h_act ≫ pullback.map a.π ((h_act ≫ pullback.snd a.π U.hom) ≫ U.hom)
            a.π (a_h ≫ U.hom) (𝟙 a.E) k_act.left (𝟙 T) (by simp) (by simp [k_act, h_act_snd]) =
            liftZ ≫ pullbackSMul a.π (a_h ≫ U.hom) a.isTorsor.actOver := by
          apply pullback.hom_ext
          · dsimp only [l, k_act]
            rw [Category.assoc (pullback.lift _ _ _), pullback.lift_fst, Category.comp_id,
              pullback.lift_fst]
            have hsmul_fst : pullbackSMul a.π (a_h ≫ U.hom) a.isTorsor.actOver ≫
                pullback.fst a.π (a_h ≫ U.hom) =
                (G ◁ pullback.fst a.π (a_h ≫ U.hom)) ≫ γ[G, a.E] := pullback.lift_fst _ _ _
            rw [Category.assoc liftZ, hsmul_fst]
            have h1 : liftZ ≫ (G ◁ pullback.fst a.π (a_h ≫ U.hom)) =
                h ≫ (G ◁ pullback.fst a.π U.hom) := by
              apply CartesianMonoidalCategory.hom_ext
              · simp only [Category.assoc, whiskerLeft_fst, lift_fst, liftZ, h_G]
              · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, liftZ, h_E, l]
                exact pullback.lift_fst _ _ _
            rw [← Category.assoc liftZ, h1]
            dsimp only [h_act, pullbackSMul]
            rw [Category.assoc h, pullback.lift_fst]
            exact (Category.assoc h _ _).symm
          · dsimp only [l, k_act]
            rw [Category.assoc (pullback.lift _ _ _), pullback.lift_snd, pullback.lift_snd_assoc,
              Category.id_comp, Category.assoc liftZ]
            have hsmul_snd : pullbackSMul a.π (a_h ≫ U.hom) a.isTorsor.actOver ≫
                pullback.snd a.π (a_h ≫ U.hom) =
                snd G _ ≫ pullback.snd a.π (a_h ≫ U.hom) := pullback.lift_snd _ _ _
            rw [hsmul_snd]
            dsimp only [liftZ]
            rw [lift_snd_assoc, pullback.lift_snd]
            rfl
        let sfh : pullback a.π (a_h ≫ U.hom) ⟶ pullback b.π (a_h ≫ U.hom) := (s f_h hfh).u
        have heq_s : pullbackSMul a.π (a_h ≫ U.hom) a.isTorsor.actOver ≫ sfh =
            (G ◁ sfh) ≫ pullbackSMul b.π (a_h ≫ U.hom) b.isTorsor.actOver :=
          (s f_h hfh).equivariant.smul_hom
        dsimp only [fam]
        let sact : pullback a.π ((h_act ≫ pullback.snd a.π U.hom) ≫ U.hom) ⟶
            pullback b.π ((h_act ≫ pullback.snd a.π U.hom) ≫ U.hom) := (s f_act (hmem hhact)).u
        have hfst_act' : sact ≫
            pullback.fst b.π ((h_act ≫ pullback.snd a.π U.hom) ≫ U.hom) =
            pullback.map a.π ((h_act ≫ pullback.snd a.π U.hom) ≫ U.hom) a.π (a_h ≫ U.hom)
              (𝟙 a.E) k_act.left (𝟙 T) (by simp) (by simp [k_act, h_act_snd]) ≫
              sfh ≫ pullback.fst b.π (a_h ≫ U.hom) := hfst_act
        change l h_act ≫ sact ≫
            pullback.fst b.π ((h_act ≫ pullback.snd a.π U.hom) ≫ U.hom) = _
        rw [hfst_act', ← Category.assoc (l h_act), hact_eq, Category.assoc liftZ,
          ← Category.assoc (pullbackSMul a.π _ _) sfh, heq_s,
          Category.assoc (G ◁ sfh)]
        have hYfst' : pullbackSMul b.π (a_h ≫ U.hom) b.isTorsor.actOver ≫
            pullback.fst b.π (a_h ≫ U.hom) =
            (G ◁ pullback.fst b.π (a_h ≫ U.hom)) ≫ γ[G, b.E] := pullback.lift_fst _ _ _
        rw [hYfst', ← Category.assoc (G ◁ sfh), ← whiskerLeft_comp]
        have h_right : liftZ ≫ (G ◁ (sfh ≫ pullback.fst b.π (a_h ≫ U.hom))) =
            h ≫ (G ◁ φ) := by
          apply CartesianMonoidalCategory.hom_ext
          · simp [liftZ, h_G]
          · simp only [Category.assoc, whiskerLeft_snd, liftZ, lift_snd_assoc]
            rw [← Category.assoc h]
            change l h_E ≫ sfh ≫ pullback.fst b.π (a_h ≫ U.hom) = h_E ≫ φ
            exact (hφ_amalg h_E hhE).symm
        rw [← Category.assoc liftZ, h_right, Category.assoc h]
      · rw [Category.assoc, hu_snd]
        change pullbackSMul a.π U.hom a.isTorsor.actOver ≫ pullback.snd a.π U.hom =
          (G ◁ u) ≫ pullbackSMul b.π U.hom b.isTorsor.actOver ≫ pullback.snd b.π U.hom
        simp [pullbackSMul, hu_snd]
    refine ⟨u, hu_snd, hu_eps, hu_mod, ?_⟩
    intro W f hf
    let m : pullback a.π W.hom ⟶ pullback a.π U.hom :=
      pullback.map a.π W.hom a.π U.hom (𝟙 a.E) f.left (𝟙 T) (by simp) (by simp)
    have hm : R_a m := by
      change (Sieve.overEquiv U R) (m ≫ pullback.snd a.π U.hom)
      have hms : m ≫ pullback.snd a.π U.hom = pullback.snd a.π W.hom ≫ f.left := by
        simp [m]
      rw [hms]
      have hf' : (Sieve.overEquiv U R) f.left := by
        rw [Sieve.overEquiv_iff]
        let eW : Over.mk (f.left ≫ U.hom) ⟶ W := Over.homMk (𝟙 W.left) (by simp)
        have hiso : (Over.homMk f.left : Over.mk (f.left ≫ U.hom) ⟶ U) = eW ≫ f := by
          ext; simp [eW]
        rw [hiso]
        exact R.downward_closed hf _
      exact (Sieve.overEquiv U R).downward_closed hf' _
    rw [hu_fst, show m ≫ φ = fam m hm from hφ_amalg m hm]
    dsimp [fam]
    let fm : Over.mk ((m ≫ pullback.snd a.π U.hom) ≫ U.hom) ⟶ U :=
      Over.homMk (m ≫ pullback.snd a.π U.hom) rfl
    have hfm : R fm := hmem hm
    let k : Over.mk ((m ≫ pullback.snd a.π U.hom) ≫ U.hom) ⟶ W :=
      Over.homMk (pullback.snd a.π W.hom) (by
        simp [m, Over.w f])
    have hkf : k ≫ f = fm := by
      ext; simp [k, fm, m]
    have hcomp := hs (𝟙 _) k hfm hf (by simp [hkf])
    rw [op_id, CategoryTheory.Functor.map_id] at hcomp
    let sfm : pullback a.π ((m ≫ pullback.snd a.π U.hom) ≫ U.hom) ⟶
        pullback b.π ((m ≫ pullback.snd a.π U.hom) ≫ U.hom) := (s fm hfm).u
    have hfst : sfm ≫ pullback.fst b.π ((m ≫ pullback.snd a.π U.hom) ≫ U.hom) =
        pullback.map a.π ((m ≫ pullback.snd a.π U.hom) ≫ U.hom) a.π W.hom
          (𝟙 a.E) k.left (𝟙 T) (by simp) (by simp [k, m, Over.w f]) ≫
          (s f hf).u ≫ pullback.fst b.π W.hom := by
      have := congrArg (fun ψ => ψ.u ≫ pullback.fst b.π ((m ≫ pullback.snd a.π U.hom) ≫ U.hom)) hcomp
      exact this.trans (hmap_fst (a := a) (b := b) k (s f hf))
    change l m ≫ sfm ≫ pullback.fst b.π ((m ≫ pullback.snd a.π U.hom) ≫ U.hom) = _
    rw [hfst, ← Category.assoc (l m)]
    have hl : l m ≫ pullback.map a.π ((m ≫ pullback.snd a.π U.hom) ≫ U.hom) a.π W.hom
        (𝟙 a.E) k.left (𝟙 T) (by simp) (by simp [k, m, Over.w f]) = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [l, m, k]
    rw [hl, Category.id_comp]
    rfl
  intro s hs
  obtain ⟨u, hu_snd, hu_eps, hu_mod, hu_res⟩ := hglue s hs
  let s_inv : Presieve.FamilyOfElements ((quotientSlice G P).presheafHom y x) R.arrows :=
    fun W f hf => @Groupoid.inv _ (quotientStackGroupoid G P W.left) _ _ (s f hf)
  have hs_inv : s_inv.Compatible := by
    intro W₁ W₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hfac
    have hcomp := hs g₁ g₂ hf₁ hf₂ hfac
    have hinv : ∀ {V W : Over T} (g : W ⟶ V)
        (h : ((quotientSlice G P).presheafHom x y).obj (op V)),
        ((quotientSlice G P).presheafHom y x).map g.op
            (@Groupoid.inv _ (quotientStackGroupoid G P V.left) _ _ h) =
          @Groupoid.inv _ (quotientStackGroupoid G P W.left) _ _
            (((quotientSlice G P).presheafHom x y).map g.op h) := by
      intro V W g h
      let hi : pullbackObj V.hom y ⟶ pullbackObj V.hom x :=
        @Groupoid.inv _ (quotientStackGroupoid G P V.left) _ _ h
      let mh : pullbackObj W.hom x ⟶ pullbackObj W.hom y :=
        ((quotientSlice G P).presheafHom x y).map g.op h
      let mhi : pullbackObj W.hom y ⟶ pullbackObj W.hom x :=
        ((quotientSlice G P).presheafHom y x).map g.op hi
      let mhi' : pullbackObj W.hom y ⟶ pullbackObj W.hom x :=
        @Groupoid.inv _ (quotientStackGroupoid G P W.left) _ _ mh
      let mhu : pullback x.π W.hom ⟶ pullback y.π W.hom := mh.u
      let mhiu : pullback y.π W.hom ⟶ pullback x.π W.hom := mhi.u
      let hu : pullback x.π V.hom ⟶ pullback y.π V.hom := h.u
      let hiu : pullback y.π V.hom ⟶ pullback x.π V.hom := hi.u
      have h1 : hiu ≫ hu = 𝟙 _ :=
        congrArg QuotientStackHom.u (@Groupoid.inv_comp _ (quotientStackGroupoid G P V.left) _ _ h)
      have h2 : mhiu ≫ mhu = 𝟙 _ := by
        apply pullback.hom_ext
        · rw [Category.assoc mhiu mhu, show mhu ≫ pullback.fst y.π W.hom =
              pullback.map x.π W.hom x.π V.hom (𝟙 x.E) g.left (𝟙 T) (by simp) (by simp) ≫
                hu ≫ pullback.fst y.π V.hom from hmap_fst g h]
          have hmu : mhiu ≫
              pullback.map x.π W.hom x.π V.hom (𝟙 x.E) g.left (𝟙 T) (by simp) (by simp) =
              pullback.map y.π W.hom y.π V.hom (𝟙 y.E) g.left (𝟙 T) (by simp) (by simp) ≫ hiu := by
            apply pullback.hom_ext
            · rw [Category.assoc mhiu, pullback.lift_fst, Category.comp_id (pullback.fst _ _),
                Category.assoc (pullback.map _ _ _ _ _ _ _ _ _)]
              exact hmap_fst g hi
            · rw [Category.assoc mhiu, pullback.lift_snd,
                Category.assoc (pullback.map _ _ _ _ _ _ _ _ _),
                show hiu ≫ pullback.snd x.π V.hom = pullback.snd y.π V.hom from hi.overT,
                pullback.lift_snd]
              have hmhi_ov : mhiu ≫ pullback.snd x.π W.hom = pullback.snd y.π W.hom := mhi.overT
              rw [← Category.assoc mhiu, hmhi_ov]
          rw [← Category.assoc mhiu (pullback.map _ _ _ _ _ _ _ _ _), hmu,
            Category.assoc (pullback.map _ _ _ _ _ _ _ _ _), ← Category.assoc hiu hu,
            h1, Category.id_comp (pullback.fst _ _), pullback.lift_fst,
            Category.comp_id (pullback.fst _ _), Category.id_comp (pullback.fst _ _)]
        · rw [Category.assoc mhiu mhu,
            show mhu ≫ pullback.snd y.π W.hom = pullback.snd x.π W.hom from mh.overT,
            show mhiu ≫ pullback.snd x.π W.hom = pullback.snd y.π W.hom from mhi.overT,
            Category.id_comp]
      let mhiu' : pullback y.π W.hom ⟶ pullback x.π W.hom := mhi'.u
      have h3 : mhu ≫ mhiu' = 𝟙 _ :=
        congrArg QuotientStackHom.u (@Groupoid.comp_inv _ (quotientStackGroupoid G P W.left) _ _ mh)
      apply QuotientStackHom.ext
      change mhiu = mhiu'
      calc mhiu = mhiu ≫ 𝟙 _ := (Category.comp_id _).symm
        _ = mhiu ≫ (mhu ≫ mhiu') := by rw [h3]
        _ = (mhiu ≫ mhu) ≫ mhiu' := (Category.assoc _ _ _).symm
        _ = mhiu' := by rw [h2, Category.id_comp]
    change ((quotientSlice G P).presheafHom y x).map g₁.op
        (@Groupoid.inv _ (quotientStackGroupoid G P W₁.left) _ _ (s f₁ hf₁)) =
      ((quotientSlice G P).presheafHom y x).map g₂.op
        (@Groupoid.inv _ (quotientStackGroupoid G P W₂.left) _ _ (s f₂ hf₂))
    rw [hinv g₁ (s f₁ hf₁), hinv g₂ (s f₂ hf₂), hcomp]
  obtain ⟨v, hv_snd, _, _, hv_res⟩ := hglue s_inv hs_inv
  have huv : u ≫ v = 𝟙 _ := by
    apply pullback.hom_ext
    · let R_x : Sieve (pullback x.π U.hom) :=
        (Sieve.overEquiv U R).pullback (pullback.snd x.π U.hom)
      have hRx : R_x ∈ (Scheme.fpqcTopology.over S) (pullback x.π U.hom) :=
        (Scheme.fpqcTopology.over S).pullback_stable _ hRU
      have hsh_xE := (hsub.isSheaf_of_isRepresentable (yoneda.obj x.E)).isSheafFor R_x.arrows
        (by simpa using hRx)
      apply hsh_xE.isSeparatedFor.ext
      intro Z g hg
      let a_g := g ≫ pullback.snd x.π U.hom
      let f_g : Over.mk (a_g ≫ U.hom) ⟶ U := Over.homMk a_g rfl
      have hfg : R f_g := (Sieve.overEquiv_iff R a_g).1 hg
      let lg : Z ⟶ pullback x.π (a_g ≫ U.hom) :=
        pullback.lift (g ≫ pullback.fst x.π U.hom) (𝟙 _) (by
          rw [Category.assoc, pullback.condition, Category.id_comp, Category.assoc])
      have hlg : lg ≫ pullback.map x.π (a_g ≫ U.hom) x.π U.hom (𝟙 x.E) f_g.left (𝟙 T)
          (by simp) (by simp [f_g]) = g := by
        apply pullback.hom_ext <;> simp [lg, f_g, a_g]
      let sf : pullback x.π (a_g ≫ U.hom) ⟶ pullback y.π (a_g ≫ U.hom) := (s f_g hfg).u
      let sfi : pullback y.π (a_g ≫ U.hom) ⟶ pullback x.π (a_g ≫ U.hom) := (s_inv f_g hfg).u
      have hmap_u : pullback.map x.π (a_g ≫ U.hom) x.π U.hom (𝟙 x.E) f_g.left (𝟙 T)
          (by simp) (by simp [f_g]) ≫ u =
          sf ≫ pullback.map y.π (a_g ≫ U.hom) y.π U.hom (𝟙 y.E) f_g.left (𝟙 T)
            (by simp) (by simp [f_g]) := by
        apply pullback.hom_ext
        · rw [Category.assoc (pullback.map _ _ _ _ _ _ _ _ _),
            Category.assoc sf, pullback.lift_fst, Category.comp_id (pullback.fst _ _)]
          exact hu_res f_g hfg
        · rw [Category.assoc (pullback.map _ _ _ _ _ _ _ _ _), hu_snd, pullback.lift_snd,
            Category.assoc sf, pullback.lift_snd]
          have ho : sf ≫ pullback.snd y.π (a_g ≫ U.hom) = pullback.snd x.π (a_g ≫ U.hom) :=
            (s f_g hfg).overT
          rw [← Category.assoc sf, ho]
      change g ≫ (u ≫ v) ≫ pullback.fst x.π U.hom = g ≫ 𝟙 _ ≫ pullback.fst x.π U.hom
      rw [← hlg, Category.assoc lg, ← Category.assoc (pullback.map _ _ _ _ _ _ _ _ _) (u ≫ v),
        ← Category.assoc (pullback.map _ _ _ _ _ _ _ _ _) u v, hmap_u,
        Category.assoc sf, Category.assoc sf]
      have hvr : pullback.map y.π (a_g ≫ U.hom) y.π U.hom (𝟙 y.E) f_g.left (𝟙 T)
          (by simp) (by simp [f_g]) ≫ v ≫ pullback.fst x.π U.hom =
          sfi ≫ pullback.fst x.π (a_g ≫ U.hom) := hv_res f_g hfg
      rw [Category.assoc (pullback.map _ _ _ _ _ _ _ _ _) v, hvr]
      have hcomp_uv : sf ≫ sfi = 𝟙 _ :=
        congrArg QuotientStackHom.u
          (@Groupoid.comp_inv _ (quotientStackGroupoid G P _) _ _ (s f_g hfg))
      rw [← Category.assoc sf sfi, hcomp_uv, Category.id_comp (pullback.fst _ _),
        Category.id_comp (pullback.fst _ _), hlg]
      dsimp only [lg]
      exact pullback.lift_fst _ _ _
    · simp [hu_snd, hv_snd]
  have hvu : v ≫ u = 𝟙 _ := by
    apply pullback.hom_ext
    · let R_y : Sieve (pullback y.π U.hom) :=
        (Sieve.overEquiv U R).pullback (pullback.snd y.π U.hom)
      have hRy : R_y ∈ (Scheme.fpqcTopology.over S) (pullback y.π U.hom) :=
        (Scheme.fpqcTopology.over S).pullback_stable _ hRU
      have hsh_yE := (hsub.isSheaf_of_isRepresentable (yoneda.obj y.E)).isSheafFor R_y.arrows
        (by simpa using hRy)
      apply hsh_yE.isSeparatedFor.ext
      intro Z g hg
      let a_g := g ≫ pullback.snd y.π U.hom
      let f_g : Over.mk (a_g ≫ U.hom) ⟶ U := Over.homMk a_g rfl
      have hfg : R f_g := (Sieve.overEquiv_iff R a_g).1 hg
      let lg : Z ⟶ pullback y.π (a_g ≫ U.hom) :=
        pullback.lift (g ≫ pullback.fst y.π U.hom) (𝟙 _) (by
          rw [Category.assoc, pullback.condition, Category.id_comp, Category.assoc])
      have hlg : lg ≫ pullback.map y.π (a_g ≫ U.hom) y.π U.hom (𝟙 y.E) f_g.left (𝟙 T)
          (by simp) (by simp [f_g]) = g := by
        apply pullback.hom_ext <;> simp [lg, f_g, a_g]
      let sfi : pullback y.π (a_g ≫ U.hom) ⟶ pullback x.π (a_g ≫ U.hom) := (s_inv f_g hfg).u
      let sf : pullback x.π (a_g ≫ U.hom) ⟶ pullback y.π (a_g ≫ U.hom) := (s f_g hfg).u
      have hmap_v : pullback.map y.π (a_g ≫ U.hom) y.π U.hom (𝟙 y.E) f_g.left (𝟙 T)
          (by simp) (by simp [f_g]) ≫ v =
          sfi ≫ pullback.map x.π (a_g ≫ U.hom) x.π U.hom (𝟙 x.E) f_g.left (𝟙 T)
            (by simp) (by simp [f_g]) := by
        apply pullback.hom_ext
        · rw [Category.assoc (pullback.map _ _ _ _ _ _ _ _ _),
            Category.assoc sfi, pullback.lift_fst, Category.comp_id (pullback.fst _ _)]
          exact hv_res f_g hfg
        · rw [Category.assoc (pullback.map _ _ _ _ _ _ _ _ _), hv_snd, pullback.lift_snd,
            Category.assoc sfi, pullback.lift_snd]
          have ho : sfi ≫ pullback.snd x.π (a_g ≫ U.hom) =
              pullback.snd y.π (a_g ≫ U.hom) := (s_inv f_g hfg).overT
          rw [← Category.assoc sfi, ho]
      change g ≫ (v ≫ u) ≫ pullback.fst y.π U.hom = g ≫ 𝟙 _ ≫ pullback.fst y.π U.hom
      rw [← hlg, Category.assoc lg, ← Category.assoc (pullback.map _ _ _ _ _ _ _ _ _) (v ≫ u),
        ← Category.assoc (pullback.map _ _ _ _ _ _ _ _ _) v u, hmap_v,
        Category.assoc sfi, Category.assoc sfi]
      have hur : pullback.map x.π (a_g ≫ U.hom) x.π U.hom (𝟙 x.E) f_g.left (𝟙 T)
          (by simp) (by simp [f_g]) ≫ u ≫ pullback.fst y.π U.hom =
          sf ≫ pullback.fst y.π (a_g ≫ U.hom) := hu_res f_g hfg
      rw [Category.assoc (pullback.map _ _ _ _ _ _ _ _ _) u, hur]
      have hcomp_vu : sfi ≫ sf = 𝟙 _ :=
        congrArg QuotientStackHom.u
          (@Groupoid.inv_comp _ (quotientStackGroupoid G P _) _ _ (s f_g hfg))
      rw [← Category.assoc sfi sf, hcomp_vu, Category.id_comp (pullback.fst _ _),
        Category.id_comp (pullback.fst _ _), hlg]
      dsimp only [lg]
      exact pullback.lift_fst _ _ _
    · simp [hu_snd, hv_snd]
  let uHom : pullbackObj U.hom x ⟶ pullbackObj U.hom y :=
    { u := u
      overT := hu_snd
      isIso := ⟨⟨v, huv, hvu⟩⟩
      equivariant := hu_mod
      commutes := hu_eps }
  refine ⟨uHom, ?_, ?_⟩
  · intro W f hf
    apply QuotientStackHom.ext
    apply pullback.hom_ext
    · change (((quotientSlice G P).presheafHom x y).map f.op uHom).u ≫ pullback.fst y.π W.hom =
        (s f hf).u ≫ pullback.fst y.π W.hom
      rw [hmap_fst f uHom]
      exact hu_res f hf
    · change (((quotientSlice G P).presheafHom x y).map f.op uHom).u ≫ pullback.snd y.π W.hom =
        (s f hf).u ≫ pullback.snd y.π W.hom
      exact ((((quotientSlice G P).presheafHom x y).map f.op uHom).overT).trans (s f hf).overT.symm
  · intro u' hu'
    apply QuotientStackHom.ext
    apply pullback.hom_ext
    · let R_x : Sieve (pullback x.π U.hom) :=
        (Sieve.overEquiv U R).pullback (pullback.snd x.π U.hom)
      have hRx : R_x ∈ (Scheme.fpqcTopology.over S) (pullback x.π U.hom) :=
        (Scheme.fpqcTopology.over S).pullback_stable _ hRU
      have hsh_yE := (hsub.isSheaf_of_isRepresentable (yoneda.obj y.E)).isSheafFor R_x.arrows
        (by simpa using hRx)
      apply hsh_yE.isSeparatedFor.ext
      intro Z g hg
      let a_g := g ≫ pullback.snd x.π U.hom
      let f_g : Over.mk (a_g ≫ U.hom) ⟶ U := Over.homMk a_g rfl
      have hfg : R f_g := (Sieve.overEquiv_iff R a_g).1 hg
      let lg : Z ⟶ pullback x.π (a_g ≫ U.hom) :=
        pullback.lift (g ≫ pullback.fst x.π U.hom) (𝟙 _) (by
          rw [Category.assoc, pullback.condition, Category.id_comp, Category.assoc])
      have hlg : lg ≫ pullback.map x.π (a_g ≫ U.hom) x.π U.hom (𝟙 x.E) f_g.left (𝟙 T)
          (by simp) (by simp [f_g]) = g := by
        apply pullback.hom_ext <;> simp [lg, f_g, a_g]
      change g ≫ u'.u ≫ pullback.fst y.π U.hom = g ≫ u ≫ pullback.fst y.π U.hom
      have hur : pullback.map x.π (a_g ≫ U.hom) x.π U.hom (𝟙 x.E) f_g.left (𝟙 T)
          (by simp) (by simp [f_g]) ≫ u ≫ pullback.fst y.π U.hom =
          (s f_g hfg).u ≫ pullback.fst y.π (a_g ≫ U.hom) := hu_res f_g hfg
      have hmf : (((quotientSlice G P).presheafHom x y).map f_g.op u').u ≫
          pullback.fst y.π (a_g ≫ U.hom) =
          pullback.map x.π (a_g ≫ U.hom) x.π U.hom (𝟙 x.E) f_g.left (𝟙 T)
            (by simp) (by simp [f_g]) ≫ u'.u ≫ pullback.fst y.π U.hom := hmap_fst f_g u'
      have hu'fg : ((quotientSlice G P).presheafHom x y).map f_g.op u' = s f_g hfg := hu' f_g hfg
      rw [← hlg, Category.assoc lg, Category.assoc lg, hur, ← hu'fg, ← hmf]
    · change u'.u ≫ pullback.snd y.π U.hom = u ≫ pullback.snd y.π U.hom
      exact u'.overT.trans hu_snd.symm

end HodgeAtoms.Stack
