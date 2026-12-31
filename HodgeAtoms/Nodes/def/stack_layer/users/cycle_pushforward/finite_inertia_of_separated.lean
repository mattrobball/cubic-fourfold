module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.etale_local_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# Separated finite-type Deligne–Mumford stacks have finite inertia

New-layer restatement (stacks over any separated base scheme `S`, any universe `u`) of the old
`coarse_dm_finite_inertia_of_separated` (stated there over `Spec ℂ`). The base is asked to be
separated, as `Spec ℂ` is: finite inertia speaks of `Isom_T(a, b)` for all objects `a`, `b` over
`T`, also with different structure maps to `S`, and these lie over the locus where the two
structure maps agree, a closed subscheme of `T` when `S` is separated.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A Deligne–Mumford stack `X`, separated and of finite type over a separated scheme `S`, has
finite inertia. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.finite_inertia_of_separated"]
theorem finiteInertia_of_separated {S : Scheme.{u}} [S.IsSeparated] (X : StackOver S)
    (hDM : dmFiniteTypeProperStacks.IsDeligneMumfordStack X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    HasFiniteInertia X.X.toSchPseudofunctor := by
  classical
  let _ := hFT
  -- Prove the finiteness for every pair `a, b` (finite diagonal); finite inertia is `b = a`.
  suffices H : ∀ (T : Scheme.{u}) (a b : (schemeStack T).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor)
      (R : SpaceRep a b), MorphismProperty.presheaf @IsFinite R.isomToBase from
    fun T a R => H T a a R
  intro T a b R
  let mk : ∀ {P : SchemePresheaf.{u}} {d : Scheme.{u}ᵒᵖ}, P.obj d →
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨d⟩ := fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
  -- Helper: structure map of `c(w)` equals `w ≫ structure map of c(id_T)`.
  have h_str_map : ∀ (c : StackInGroupoids.Hom (schemeStack T) X.X) {W : Scheme.{u}} (w : W ⟶ T),
      X.str ((c.app (.mk (op W))).toFunctor.obj (mk (P := yoneda.obj T) w)) =
        w ≫ X.str ((c.app (.mk (op T))).toFunctor.obj (mk (P := yoneda.obj T) (𝟙 T))) := by
    intro c W w
    have hpt : pt (yoneda.obj T) (T := W) (mk (P := yoneda.obj T) w) =
        pt (yoneda.obj T) (T := W)
          (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).map w.op.toLoc).toFunctor.obj
            (mk (P := yoneda.obj T) (𝟙 T))) :=
      (Category.comp_id w).symm.trans (pt_map (yoneda.obj T) w (mk (P := yoneda.obj T) (𝟙 T))).symm
    let h1 : mk (P := yoneda.obj T) w ⟶
        ((schemeStack T).toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
          (mk (P := yoneda.obj T) (𝟙 T)) :=
      homOfEq (yoneda.obj T) (T := W) hpt
    let h2 : (c.app (.mk (op W))).toFunctor.obj (mk (P := yoneda.obj T) w) ⟶
        (X.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
          ((c.app (.mk (op T))).toFunctor.obj (mk (P := yoneda.obj T) (𝟙 T))) :=
      (c.app (.mk (op W))).toFunctor.map h1 ≫
        (c.naturality w.op.toLoc).hom.toNatTrans.app (mk (P := yoneda.obj T) (𝟙 T))
    let h3 : (X.toBase.app (.mk (op W))).toFunctor.obj
          ((c.app (.mk (op W))).toFunctor.obj (mk (P := yoneda.obj T) w)) ⟶
        ((schemeStack S).toSchPseudofunctor.map w.op.toLoc).toFunctor.obj
          ((X.toBase.app (.mk (op T))).toFunctor.obj
            ((c.app (.mk (op T))).toFunctor.obj (mk (P := yoneda.obj T) (𝟙 T)))) :=
      (X.toBase.app (.mk (op W))).toFunctor.map h2 ≫
        (X.toBase.naturality w.op.toLoc).hom.toNatTrans.app
          ((c.app (.mk (op T))).toFunctor.obj (mk (P := yoneda.obj T) (𝟙 T)))
    exact (hom_eq (yoneda.obj S) h3).trans (pt_map (yoneda.obj S) w _)
  -- Step 1: Equalizer of the two structure maps `s_a, s_b : T ⟶ S`.
  let s_a : T ⟶ S := X.str ((a.app (.mk (op T))).toFunctor.obj (mk (P := yoneda.obj T) (𝟙 T)))
  let s_b : T ⟶ S := X.str ((b.app (.mk (op T))).toFunctor.obj (mk (P := yoneda.obj T) (𝟙 T)))
  let E : Scheme.{u} := equalizer s_a s_b
  let ι : E ⟶ T := equalizer.ι s_a s_b
  have hι_closed : IsClosedImmersion ι := inferInstance
  have hι_finite : IsFinite ι := inferInstance
  let st : (schemeStack E).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)
  let a_E : StackInGroupoids.Hom (schemeStack E) X.X := st ≫ a
  let b_E : StackInGroupoids.Hom (schemeStack E) X.X := st ≫ b
  -- Step 2: `a_E` and `b_E` have equal structure maps to `S`.
  have h_str_eq :
      X.str ((a_E.app (.mk (op E))).toFunctor.obj (mk (P := yoneda.obj E) (𝟙 E))) =
      X.str ((b_E.app (.mk (op E))).toFunctor.obj (mk (P := yoneda.obj E) (𝟙 E))) := by
    have haE : X.str ((a_E.app (.mk (op E))).toFunctor.obj (mk (P := yoneda.obj E) (𝟙 E))) =
        ι ≫ s_a := by
      have h := h_str_map a (𝟙 E ≫ ι)
      rw [Category.id_comp] at h
      exact h
    have hbE : X.str ((b_E.app (.mk (op E))).toFunctor.obj (mk (P := yoneda.obj E) (𝟙 E))) =
        ι ≫ s_b := by
      have h := h_str_map b (𝟙 E ≫ ι)
      rw [Category.id_comp] at h
      exact h
    rw [haE, hbE]
    exact equalizer.condition s_a s_b
  -- Step 3: Obtain a representation `R_E : SpaceRep a_E b_E` and compare `R.isomSpace ≅ R_E.isomSpace`.
  obtain ⟨R_E, _⟩ := (hDM.isAlgebraicStack.diagonal E a_E).2.2 E b_E
  have h_isom_iso : ∃ e : R.isomSpace ≅ R_E.isomSpace,
      e.inv ≫ R.isomToBase = R_E.isomToBase ≫ yoneda.map ι := by
    have h_twoFibre_iso : ∀ {F G H : SchPseudofunctor.{u}} (f : F ⟶ G) (g : H ⟶ G)
        {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d')
        (x : CategoricalPullback (f.app ⟨d⟩).toFunctor (g.app ⟨d⟩).toFunctor),
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f g u).obj x).iso.hom =
          (f.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
            (G.map u.toLoc).toFunctor.map x.iso.hom ≫
            (g.naturality u.toLoc).inv.toNatTrans.app x.snd := by
      intro F G H f g d d' u x
      rfl
    let C : ∀ d : Scheme.{u}ᵒᵖ,
        CategoricalPullback (a_E.app ⟨d⟩).toFunctor (b_E.app ⟨d⟩).toFunctor ⥤
          CategoricalPullback (a.app ⟨d⟩).toFunctor (b.app ⟨d⟩).toFunctor := fun d =>
      { obj := fun x => ⟨(st.app ⟨d⟩).toFunctor.obj x.fst, (st.app ⟨d⟩).toFunctor.obj x.snd, x.iso⟩
        map := fun m => ⟨(st.app ⟨d⟩).toFunctor.map m.fst, (st.app ⟨d⟩).toFunctor.map m.snd, m.w⟩ }
    have hc : ∀ {d d' : Scheme.{u}ᵒᵖ} (u : d ⟶ d'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a_E b_E u ⋙ C d' ≅ C d ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u := by
      intro d d' u
      have subT : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj (.mk (op d'.unop))}
          (p q : M ⟶ N), p = q := fun p q => Subsingleton.elim p q
      refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (st.naturality u.toLoc)).app x.fst)
        ((Cat.Hom.toNatIso (st.naturality u.toLoc)).app x.snd) ?_) ?_
      · have Ha := Pseudofunctor.StrongTrans.comp_naturality_hom_app st a u.toLoc x.fst
        have Hb := Pseudofunctor.StrongTrans.comp_naturality_hom_app st b u.toLoc x.snd
        have keyB : (b.naturality u.toLoc).inv.toNatTrans.app ((st.app ⟨d⟩).toFunctor.obj x.snd) =
            (b_E.naturality u.toLoc).inv.toNatTrans.app x.snd ≫
              (b.app ⟨d'⟩).toFunctor.map ((st.naturality u.toLoc).hom.toNatTrans.app x.snd) := by
          let IA := (Cat.Hom.toNatIso (b_E.naturality u.toLoc)).app x.snd
          let IB := (Cat.Hom.toNatIso (b.naturality u.toLoc)).app ((st.app ⟨d⟩).toFunctor.obj x.snd)
          show IB.inv = IA.inv ≫
            (b.app ⟨d'⟩).toFunctor.map ((st.naturality u.toLoc).hom.toNatTrans.app x.snd)
          exact ((Iso.inv_comp_eq IA).mpr ((Iso.eq_comp_inv IB).mpr Hb.symm)).symm
        change (a.app ⟨d'⟩).toFunctor.map ((st.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj ((C d).obj x)).iso.hom =
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a_E b_E u).obj x).iso.hom ≫
            (b.app ⟨d'⟩).toFunctor.map ((st.naturality u.toLoc).hom.toNatTrans.app x.snd)
        rw [h_twoFibre_iso a b u ((C d).obj x), h_twoFibre_iso a_E b_E u x]
        change (a.app ⟨d'⟩).toFunctor.map ((st.naturality u.toLoc).hom.toNatTrans.app x.fst) ≫
            (a.naturality u.toLoc).hom.toNatTrans.app ((st.app ⟨d⟩).toFunctor.obj x.fst) ≫
            (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom ≫
            (b.naturality u.toLoc).inv.toNatTrans.app ((st.app ⟨d⟩).toFunctor.obj x.snd) =
          ((a_E.naturality u.toLoc).hom.toNatTrans.app x.fst ≫
            (X.X.toSchPseudofunctor.map u.toLoc).toFunctor.map x.iso.hom ≫
            (b_E.naturality u.toLoc).inv.toNatTrans.app x.snd) ≫
            (b.app ⟨d'⟩).toFunctor.map ((st.naturality u.toLoc).hom.toNatTrans.app x.snd)
        rw [← Category.assoc ((a.app ⟨d'⟩).toFunctor.map _), ← Ha, keyB]
        exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm
      · intro x x' m
        apply CategoricalPullback.hom_ext <;> exact subT _ _
    have hR : ∀ d, (R.equiv d).IsEquivalence := R.isEquivalence
    have hRE : ∀ d, (R_E.equiv d).IsEquivalence := R_E.isEquivalence
    let E_R (d : Scheme.{u}ᵒᵖ) := (R.equiv d).asEquivalence
    let E_RE (d : Scheme.{u}ᵒᵖ) := (R_E.equiv d).asEquivalence
    let k₀ (d : Scheme.{u}ᵒᵖ) (x : R_E.space.obj d) :=
      (E_R d).inverse.obj ((C d).obj ((R_E.equiv d).obj (mk x)))
    let k : R_E.space ⟶ R.space :=
      { app := fun d => TypeCat.ofHom fun x => pt R.space (T := d.unop) (k₀ d x)
        naturality := by
          intro d d' u
          ext x
          let i₁ := (R.naturality u).app (k₀ d x)
          let i₂ := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).mapIso
            ((E_R d).counitIso.app ((C d).obj ((R_E.equiv d).obj (mk x))))
          let i₃ := ((hc u).app ((R_E.equiv d).obj (mk x))).symm
          let i₄ := (C d').mapIso ((R_E.naturality u).app (mk x)).symm
          let i₅ := ((E_R d').counitIso.app
            ((C d').obj ((R_E.equiv d').obj (mk (R_E.space.map u x))))).symm
          exact ((hom_eq R.space ((R.equiv d').preimage
            (i₁ ≪≫ i₂ ≪≫ i₃ ≪≫ i₄ ≪≫ i₅).hom)).symm.trans (pt_map R.space u.unop _)) }
    have hk_src : k ≫ R.toSource = R_E.toSource ≫ yoneda.map ι := by
      ext d x
      exact hom_eq (yoneda.obj T)
        ((E_R d).counitIso.app ((C d).obj ((R_E.equiv d).obj (mk x)))).hom.fst
    have hk_base : k ≫ R.toBase = R_E.toBase ≫ yoneda.map ι := by
      ext d x
      exact hom_eq (yoneda.obj T)
        ((E_R d).counitIso.app ((C d).obj ((R_E.equiv d).obj (mk x)))).hom.snd
    have hbwd_cond : (equalizer.ι R_E.toSource R_E.toBase ≫ k) ≫ R.toSource =
        (equalizer.ι R_E.toSource R_E.toBase ≫ k) ≫ R.toBase := by
      rw [Category.assoc, hk_src, Category.assoc, hk_base,
        ← Category.assoc, equalizer.condition R_E.toSource R_E.toBase, Category.assoc]
    let bwd : R_E.isomSpace ⟶ R.isomSpace :=
      equalizer.lift (equalizer.ι R_E.toSource R_E.toBase ≫ k) hbwd_cond
    have hbwd_base : bwd ≫ R.isomToBase = R_E.isomToBase ≫ yoneda.map ι := by
      change equalizer.lift (equalizer.ι R_E.toSource R_E.toBase ≫ k) hbwd_cond ≫
          (equalizer.ι R.toSource R.toBase ≫ R.toBase) =
        (equalizer.ι R_E.toSource R_E.toBase ≫ R_E.toBase) ≫ yoneda.map ι
      rw [← Category.assoc, equalizer.lift_ι, Category.assoc, hk_base, Category.assoc]
    have hbwd_iso : IsIso bwd := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      rw [isIso_iff_bijective]
      constructor
      · -- Injectivity of `bwd.app d`.
        intro y₁ y₂ hy
        have hι_RE_inj : Function.Injective ((equalizer.ι R_E.toSource R_E.toBase).app d) :=
          (mono_iff_injective _).1 inferInstance
        apply hι_RE_inj
        set x₁ := (equalizer.ι R_E.toSource R_E.toBase).app d y₁
        set x₂ := (equalizer.ι R_E.toSource R_E.toBase).app d y₂
        have hk_eq : k.app d x₁ = k.app d x₂ := by
          have h1 := congr_app (equalizer.lift_ι (equalizer.ι R_E.toSource R_E.toBase ≫ k) hbwd_cond) d
          have h2 := congrArg ((equalizer.ι R.toSource R.toBase).app d) hy
          have h1' : ∀ y : R_E.isomSpace.obj d,
              ((equalizer.ι R.toSource R.toBase).app d) (bwd.app d y) =
              k.app d ((equalizer.ι R_E.toSource R_E.toBase).app d y) := fun y =>
            congrArg (fun φ => φ y) h1
          exact (h1' y₁).symm.trans (h2.trans (h1' y₂))
        change pt R.space (T := d.unop) (k₀ d x₁) = pt R.space (T := d.unop) (k₀ d x₂) at hk_eq
        let m := ((E_R d).counitIso.app ((C d).obj ((R_E.equiv d).obj (mk x₁)))).inv ≫
          (R.equiv d).map (homOfEq R.space hk_eq) ≫
          ((E_R d).counitIso.app ((C d).obj ((R_E.equiv d).obj (mk x₂)))).hom
        have hfst_T : pt (yoneda.obj E) ((R_E.equiv d).obj (mk x₁)).fst ≫ ι =
            pt (yoneda.obj E) ((R_E.equiv d).obj (mk x₂)).fst ≫ ι :=
          hom_eq (yoneda.obj T) m.fst
        have hsnd_T : pt (yoneda.obj E) ((R_E.equiv d).obj (mk x₁)).snd ≫ ι =
            pt (yoneda.obj E) ((R_E.equiv d).obj (mk x₂)).snd ≫ ι :=
          hom_eq (yoneda.obj T) m.snd
        have hfst_E : pt (yoneda.obj E) ((R_E.equiv d).obj (mk x₁)).fst =
            pt (yoneda.obj E) ((R_E.equiv d).obj (mk x₂)).fst :=
          (cancel_mono ι).1 hfst_T
        have hsnd_E : pt (yoneda.obj E) ((R_E.equiv d).obj (mk x₁)).snd =
            pt (yoneda.obj E) ((R_E.equiv d).obj (mk x₂)).snd :=
          (cancel_mono ι).1 hsnd_T
        have subT : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj (.mk (op d.unop))}
            (p q : M ⟶ N), p = q := fun p q => Subsingleton.elim p q
        let n : (R_E.equiv d).obj (mk x₁) ⟶ (R_E.equiv d).obj (mk x₂) :=
          { fst := homOfEq (yoneda.obj E) (T := d.unop) hfst_E
            snd := homOfEq (yoneda.obj E) (T := d.unop) hsnd_E
            w := by
              have hmf : (st.app ⟨d⟩).toFunctor.map (homOfEq (yoneda.obj E) (T := d.unop) hfst_E) =
                  m.fst := subT _ _
              have hms : (st.app ⟨d⟩).toFunctor.map (homOfEq (yoneda.obj E) (T := d.unop) hsnd_E) =
                  m.snd := subT _ _
              change (a.app ⟨d⟩).toFunctor.map ((st.app ⟨d⟩).toFunctor.map _) ≫ _ =
                _ ≫ (b.app ⟨d⟩).toFunctor.map ((st.app ⟨d⟩).toFunctor.map _)
              rw [hmf, hms]
              exact m.w }
        exact hom_eq R_E.space ((R_E.equiv d).preimage n)
      · -- Surjectivity of `bwd.app d`.
        intro z
        let r : R.space.obj d := (equalizer.ι R.toSource R.toBase).app d z
        have hr_eq : R.toSource.app d r = R.toBase.app d r := by
          have hc := congr_app (equalizer.condition R.toSource R.toBase) d
          exact congrArg (fun φ => φ z) hc
        let w : d.unop ⟶ T := R.toBase.app d r
        let c₀ := (R.equiv d).obj (mk r)
        have hwfst : pt (yoneda.obj T) c₀.fst = w := hr_eq
        have hwsnd : pt (yoneda.obj T) c₀.snd = w := rfl
        have hw_str : w ≫ s_a = w ≫ s_b := by
          have hfst_mk : c₀.fst = mk (P := yoneda.obj T) w := by
            cases h : c₀.fst with
            | up x =>
              cases x with
              | mk f =>
                rw [h] at hwfst
                exact congrArg (mk (P := yoneda.obj T)) hwfst
          have hsnd_mk : c₀.snd = mk (P := yoneda.obj T) w := by
            cases h : c₀.snd with
            | up x =>
              cases x with
              | mk f =>
                rw [h] at hwsnd
                exact congrArg (mk (P := yoneda.obj T)) hwsnd
          have ha_w : X.str ((a.app ⟨d⟩).toFunctor.obj c₀.fst) = w ≫ s_a := by
            rw [hfst_mk]
            exact h_str_map a w
          have hb_w : X.str ((b.app ⟨d⟩).toFunctor.obj c₀.snd) = w ≫ s_b := by
            rw [hsnd_mk]
            exact h_str_map b w
          rw [← ha_w, ← hb_w]
          exact hom_eq (yoneda.obj S) ((X.toBase.app ⟨d⟩).toFunctor.map c₀.iso.hom)
        let u : d.unop ⟶ E := equalizer.lift w hw_str
        have huι : u ≫ ι = w := equalizer.lift_ι w hw_str
        have subT : ∀ {M N : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj (.mk (op d.unop))}
            (p q : M ⟶ N), p = q := fun p q => Subsingleton.elim p q
        let ifst : (st.app ⟨d⟩).toFunctor.obj (mk (P := yoneda.obj E) u) ≅ c₀.fst :=
          { hom := homOfEq (yoneda.obj T) (T := d.unop) (huι.trans hwfst.symm)
            inv := homOfEq (yoneda.obj T) (T := d.unop) (hwfst.trans huι.symm)
            hom_inv_id := subT _ _
            inv_hom_id := subT _ _ }
        let isnd : c₀.snd ≅ (st.app ⟨d⟩).toFunctor.obj (mk (P := yoneda.obj E) u) :=
          { hom := homOfEq (yoneda.obj T) (T := d.unop) (hwsnd.trans huι.symm)
            inv := homOfEq (yoneda.obj T) (T := d.unop) (huι.trans hwsnd.symm)
            hom_inv_id := subT _ _
            inv_hom_id := subT _ _ }
        let cE : CategoricalPullback (a_E.app ⟨d⟩).toFunctor (b_E.app ⟨d⟩).toFunctor :=
          ⟨mk (P := yoneda.obj E) u, mk (P := yoneda.obj E) u,
            (a.app ⟨d⟩).toFunctor.mapIso ifst ≪≫ c₀.iso ≪≫ (b.app ⟨d⟩).toFunctor.mapIso isnd⟩
        let x' := (E_RE d).inverse.obj cE
        let x : R_E.space.obj d := pt R_E.space (T := d.unop) x'
        let iE := (E_RE d).counitIso.app cE
        have hx_src : R_E.toSource.app d x = u := hom_eq (yoneda.obj E) iE.hom.fst
        have hx_base : R_E.toBase.app d x = u := hom_eq (yoneda.obj E) iE.hom.snd
        -- Lift `x` into `R_E.isomSpace.obj d` using the pointwise equalizer limit.
        let coneE : Fork (R_E.toSource.app d) (R_E.toBase.app d) :=
          Fork.ofι (TypeCat.ofHom (fun _ : PUnit.{u + 1} => x)) (by
            ext _; exact hx_src.trans hx_base.symm)
        let hlimE := isLimitForkMapOfIsLimit ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj d) _
          (equalizerIsEqualizer R_E.toSource R_E.toBase)
        let y : R_E.isomSpace.obj d := (hlimE.lift coneE) PUnit.unit
        have hy_ι : (equalizer.ι R_E.toSource R_E.toBase).app d y = x := by
          have h := hlimE.fac coneE WalkingParallelPair.zero
          exact congrArg (fun φ => φ PUnit.unit) h
        refine ⟨y, ?_⟩
        have hι_R_inj : Function.Injective ((equalizer.ι R.toSource R.toBase).app d) :=
          (mono_iff_injective _).1 inferInstance
        apply hι_R_inj
        have h1 := congr_app (equalizer.lift_ι (equalizer.ι R_E.toSource R_E.toBase ≫ k) hbwd_cond) d
        have hbwd_y : (equalizer.ι R.toSource R.toBase).app d (bwd.app d y) = k.app d x := by
          have h1' : (equalizer.ι R.toSource R.toBase).app d (bwd.app d y) =
              k.app d ((equalizer.ι R_E.toSource R_E.toBase).app d y) :=
            congrArg (fun φ => φ y) h1
          exact h1'.trans (congrArg (k.app d) hy_ι)
        rw [hbwd_y]
        let back : (C d).obj cE ⟶ c₀ :=
          { fst := ifst.hom
            snd := isnd.inv
            w := by
              change (a.app ⟨d⟩).toFunctor.map ifst.hom ≫ c₀.iso.hom =
                ((a.app ⟨d⟩).toFunctor.map ifst.hom ≫ c₀.iso.hom ≫
                  (b.app ⟨d⟩).toFunctor.map isnd.hom) ≫ (b.app ⟨d⟩).toFunctor.map isnd.inv
              rw [Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, isnd.hom_inv_id,
                CategoryTheory.Functor.map_id, Category.comp_id] }
        let m := ((E_R d).counitIso.app ((C d).obj ((R_E.equiv d).obj x'))).hom ≫
          (C d).map iE.hom ≫ back
        exact hom_eq R.space ((R.equiv d).preimage m)
    exact ⟨(asIso bwd).symm, hbwd_base⟩
  obtain ⟨e, he⟩ := h_isom_iso
  -- Step 4: `R_E.isomToBase` is proper (by `hSep`) and unramified (by `dm_etale_atlas_criterion`).
  have hProp : IsProperHom R_E.isomToBase := hSep.2 E a_E b_E h_str_eq R_E
  have hUnram : ∃ π : EtalePresentation R_E.isomSpace,
      FormallyUnramified (yoneda.preimage (π.a ≫ R_E.isomToBase)) ∧
        LocallyOfFiniteType (yoneda.preimage (π.a ≫ R_E.isomToBase)) :=
    (dm_etale_atlas_criterion X.X hDM.isAlgebraicStack).mpr hDM E a_E b_E R_E
  -- Step 5: `R_E.isomSpace` is an algebraic space.
  have hAlgSpace : IsAlgebraicSpace R_E.isomSpace := by
    refine ⟨?_, ?_, ?_⟩
    · -- `R_E.isomSpace = equalizer R_E.toSource R_E.toBase` is an fppf sheaf.
      let F_sh : Sheaf Scheme.fppfTopology (Type u) := ⟨R_E.space, R_E.isAlgebraicSpace.isSheaf⟩
      let E_sh : Sheaf Scheme.fppfTopology (Type u) := ⟨yoneda.obj E, (IsAlgebraicSpace.yoneda_obj E).isSheaf⟩
      let D : WalkingParallelPair ⥤ Sheaf Scheme.fppfTopology (Type u) :=
        parallelPair (⟨R_E.toSource⟩ : F_sh ⟶ E_sh) (⟨R_E.toBase⟩ : F_sh ⟶ E_sh)
      let eD : parallelPair R_E.toSource R_E.toBase ≅ D ⋙ sheafToPresheaf Scheme.fppfTopology (Type u) :=
        parallelPairIsoMk (Iso.refl _) (Iso.refl _) (by simp [D]) (by simp [D])
      exact Sheaf.isSheaf_of_isLimit D
        ((Cone.postcompose eD.hom).obj (limit.cone (parallelPair R_E.toSource R_E.toBase)))
        ((IsLimit.postcomposeHomEquiv eD _).symm (limit.isLimit _))
    · -- `RepresentableDiagonal R_E.isomSpace`, via the monomorphism `equalizer.ι`.
      rw [representableDiagonal_iff]
      intro U g
      let m : R_E.isomSpace ⟶ R_E.space := equalizer.ι R_E.toSource R_E.toBase
      have hm_mono : Mono m := inferInstanceAs (Mono (equalizer.ι R_E.toSource R_E.toBase))
      have hm_rep : yoneda.relativelyRepresentable (g ≫ m) :=
        R_E.isAlgebraicSpace.representableDiagonal.relativelyRepresentable (g ≫ m)
      intro W h
      obtain ⟨P, snd, fst, hpb⟩ := hm_rep (h ≫ m)
      have hfac : fst ≫ g = yoneda.map snd ≫ h :=
        (cancel_mono m).1 (by rw [Category.assoc, Category.assoc]; exact hpb.w)
      refine ⟨P, snd, fst, IsPullback.of_isLimit
        (PullbackCone.isLimitAux' (PullbackCone.mk fst (yoneda.map snd) hfac) fun s => ?_)⟩
      have hms : s.fst ≫ g ≫ m = s.snd ≫ h ≫ m := by
        rw [← Category.assoc, s.condition, Category.assoc]
      refine ⟨hpb.lift s.fst s.snd hms, hpb.lift_fst _ _ _, hpb.lift_snd _ _ _, fun hl₁ hl₂ => ?_⟩
      exact hpb.hom_ext (hl₁.trans (hpb.lift_fst _ _ _).symm) (hl₂.trans (hpb.lift_snd _ _ _).symm)
    · obtain ⟨π, _, _⟩ := hUnram
      exact ⟨π.U, π.a, π.isEtaleAtlas⟩
  -- Step 6: Apply the three child lemmas to show `R_E.isomSpace` is representable by a finite `E`-scheme.
  have hLocFinPres := FiniteInertiaOfSeparated.etale_local_finite_presentation
    hAlgSpace R_E.isomToBase hProp hUnram
  have hLocFinScheme : ∀ x : E, ∃ (V : Scheme.{u}) (v : V ⟶ E),
      IsAffine V ∧ Etale v ∧ x ∈ Set.range v ∧
        ∃ (Z : Scheme.{u}) (f : Z ⟶ V)
          (iso : yoneda.obj Z ≅ pullback R_E.isomToBase (yoneda.map v)),
          IsFinite f ∧ iso.hom ≫ pullback.snd R_E.isomToBase (yoneda.map v) = yoneda.map f := by
    intro x
    obtain ⟨V, v, hV, hv, hx, hFinV⟩ := hLocFinPres x
    have hAlgV : IsAlgebraicSpace (pullback R_E.isomToBase (yoneda.map v)) := by
      refine ⟨?_, ?_, ?_⟩
      · let F_sh : Sheaf Scheme.fppfTopology (Type u) := ⟨R_E.isomSpace, hAlgSpace.isSheaf⟩
        let V_sh : Sheaf Scheme.fppfTopology (Type u) := ⟨yoneda.obj V, (IsAlgebraicSpace.yoneda_obj V).isSheaf⟩
        let E_sh : Sheaf Scheme.fppfTopology (Type u) := ⟨yoneda.obj E, (IsAlgebraicSpace.yoneda_obj E).isSheaf⟩
        let D : WalkingCospan ⥤ Sheaf Scheme.fppfTopology (Type u) :=
          cospan (⟨R_E.isomToBase⟩ : F_sh ⟶ E_sh) (⟨yoneda.map v⟩ : V_sh ⟶ E_sh)
        let eD : cospan R_E.isomToBase (yoneda.map v) ≅
            D ⋙ sheafToPresheaf Scheme.fppfTopology (Type u) :=
          cospanIsoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [D]) (by simp [D])
        exact Sheaf.isSheaf_of_isLimit D
          ((Cone.postcompose eD.hom).obj (limit.cone (cospan R_E.isomToBase (yoneda.map v))))
          ((IsLimit.postcomposeHomEquiv eD _).symm (limit.isLimit _))
      · rw [representableDiagonal_iff]
        intro U g W h
        let g₁ := g ≫ pullback.fst R_E.isomToBase (yoneda.map v)
        let h₁ := h ≫ pullback.fst R_E.isomToBase (yoneda.map v)
        let g₂ := yoneda.preimage (g ≫ pullback.snd R_E.isomToBase (yoneda.map v))
        let h₂ := yoneda.preimage (h ≫ pullback.snd R_E.isomToBase (yoneda.map v))
        obtain ⟨P₁, b₁, a₁_y, hpb₁⟩ :=
          hAlgSpace.representableDiagonal.relativelyRepresentable g₁ h₁
        let a₁ : P₁ ⟶ U := yoneda.preimage a₁_y
        have ha₁ : yoneda.map a₁ = a₁_y := yoneda.map_preimage a₁_y
        let P₂ := pullback g₂ h₂
        let φ₁ : P₁ ⟶ U ⨯ W := prod.lift a₁ b₁
        let φ₂ : P₂ ⟶ U ⨯ W := prod.lift (pullback.fst g₂ h₂) (pullback.snd g₂ h₂)
        let P := pullback φ₁ φ₂
        let pU : P ⟶ U := pullback.fst φ₁ φ₂ ≫ a₁
        let pW : P ⟶ W := pullback.fst φ₁ φ₂ ≫ b₁
        have hpU₂ : pU = pullback.snd φ₁ φ₂ ≫ pullback.fst g₂ h₂ := by
          have := congrArg (· ≫ prod.fst) (pullback.condition (f := φ₁) (g := φ₂))
          simpa [pU, φ₁, φ₂, Category.assoc] using this
        have hpW₂ : pW = pullback.snd φ₁ φ₂ ≫ pullback.snd g₂ h₂ := by
          have := congrArg (· ≫ prod.snd) (pullback.condition (f := φ₁) (g := φ₂))
          simpa [pW, φ₁, φ₂, Category.assoc] using this
        have hw : yoneda.map pU ≫ g = yoneda.map pW ≫ h := by
          apply pullback.hom_ext
          · simp only [pU, pW, Functor.map_comp, Category.assoc, ha₁]
            exact congrArg (yoneda.map (pullback.fst φ₁ φ₂) ≫ ·) hpb₁.w
          · rw [hpU₂, hpW₂]
            have hg₂ : g ≫ pullback.snd R_E.isomToBase (yoneda.map v) = yoneda.map g₂ :=
              (yoneda.map_preimage _).symm
            have hh₂ : h ≫ pullback.snd R_E.isomToBase (yoneda.map v) = yoneda.map h₂ :=
              (yoneda.map_preimage _).symm
            rw [Category.assoc, hg₂, Category.assoc, hh₂,
              ← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc,
              pullback.condition]
        refine ⟨P, pW, yoneda.map pU, IsPullback.of_isLimit
          (PullbackCone.isLimitAux' (PullbackCone.mk (yoneda.map pU) (yoneda.map pW) hw) fun s => ?_)⟩
        have hs₁ : s.fst ≫ g₁ = s.snd ≫ h₁ := by
          simp only [g₁, h₁, ← Category.assoc, s.condition]
        have hs₂ : s.fst ≫ yoneda.map g₂ = s.snd ≫ yoneda.map h₂ := by
          have hg₂ : g ≫ pullback.snd R_E.isomToBase (yoneda.map v) = yoneda.map g₂ :=
            (yoneda.map_preimage _).symm
          have hh₂ : h ≫ pullback.snd R_E.isomToBase (yoneda.map v) = yoneda.map h₂ :=
            (yoneda.map_preimage _).symm
          rw [← hg₂, ← hh₂, ← Category.assoc, s.condition, Category.assoc]
        let l₁ : s.pt ⟶ yoneda.obj P₁ := hpb₁.lift s.fst s.snd hs₁
        let l₂ : s.pt ⟶ yoneda.obj P₂ :=
          pullback.lift s.fst s.snd hs₂ ≫ (Limits.PreservesPullback.iso yoneda g₂ h₂).inv
        have hl₁₂ : l₁ ≫ yoneda.map φ₁ = l₂ ≫ yoneda.map φ₂ := by
          apply (cancel_mono (Limits.PreservesLimitPair.iso yoneda U W).hom).1
          apply prod.hom_ext
          · simp only [Category.assoc, Limits.PreservesLimitPair.iso_hom, prodComparison_fst,
              ← CategoryTheory.Functor.map_comp, φ₁, φ₂, prod.lift_fst, l₁, l₂,
              Limits.PreservesPullback.iso_inv_fst, pullback.lift_fst, ha₁, hpb₁.lift_fst]
          · simp only [Category.assoc, Limits.PreservesLimitPair.iso_hom, prodComparison_snd,
              ← CategoryTheory.Functor.map_comp, φ₁, φ₂, prod.lift_snd, l₁, l₂,
              Limits.PreservesPullback.iso_inv_snd, pullback.lift_snd, hpb₁.lift_snd]
        let l : s.pt ⟶ yoneda.obj P :=
          pullback.lift l₁ l₂ hl₁₂ ≫ (Limits.PreservesPullback.iso yoneda φ₁ φ₂).inv
        refine ⟨l, ?_, ?_, ?_⟩
        · simp [l, pU, l₁, ha₁, hpb₁.lift_fst]
        · simp [l, pW, l₁, hpb₁.lift_snd]
        · intro m hm₁ hm₂
          apply (cancel_mono (Limits.PreservesPullback.iso yoneda φ₁ φ₂).hom).1
          apply pullback.hom_ext
          · apply hpb₁.hom_ext
            · simpa [l, pU, l₁, ha₁, Category.assoc] using hm₁
            · simpa [l, pW, l₁, Category.assoc] using hm₂
          · apply (cancel_mono (Limits.PreservesPullback.iso yoneda g₂ h₂).hom).1
            apply pullback.hom_ext
            · simpa [l, hpU₂, l₂, Category.assoc] using hm₁
            · simpa [l, hpW₂, l₂, Category.assoc] using hm₂
      · obtain ⟨πV, _⟩ := hFinV
        exact ⟨πV.U, πV.a, πV.isEtaleAtlas⟩
    have hSepV : IsSeparatedHom (pullback.snd R_E.isomToBase (yoneda.map v)) := by
      let q := R_E.isomToBase
      let s := yoneda.map v
      let p := pullback.snd q s
      let mapPP : pullback p p ⟶ pullback q q :=
        pullback.lift (pullback.fst p p ≫ pullback.fst q s)
          (pullback.snd p p ≫ pullback.fst q s) (by
            rw [Category.assoc, pullback.condition, Category.assoc, pullback.condition,
              ← Category.assoc, pullback.condition, Category.assoc])
      have hcomm_pb : pullback.fst q s ≫ pullback.diagonal q = pullback.diagonal p ≫ mapPP := by
        apply pullback.hom_ext
        · simp [mapPP, Category.assoc]
        · simp [mapPP, Category.assoc]
      have hpb : IsPullback (pullback.fst q s) (pullback.diagonal p) (pullback.diagonal q) mapPP := by
        refine IsPullback.of_isLimit
          (PullbackCone.isLimitAux' (PullbackCone.mk (pullback.fst q s) (pullback.diagonal p) hcomm_pb)
            fun c => ?_)
        have hc₁ : c.snd ≫ pullback.fst p p ≫ pullback.fst q s = c.fst := by
          have := congrArg (· ≫ pullback.fst q q) c.condition.symm
          simpa [mapPP, Category.assoc] using this
        have hc₂ : c.snd ≫ pullback.snd p p ≫ pullback.fst q s = c.fst := by
          have := congrArg (· ≫ pullback.snd q q) c.condition.symm
          simpa [mapPP, Category.assoc] using this
        refine ⟨c.snd ≫ pullback.fst p p, hc₁, ?_, ?_⟩
        · dsimp only [PullbackCone.mk_snd]
          apply pullback.hom_ext
          · simp [Category.assoc]
          · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
            apply pullback.hom_ext
            · simpa only [Category.assoc] using hc₁.trans hc₂.symm
            · simpa only [Category.assoc] using congrArg (c.snd ≫ ·) (pullback.condition (f := p) (g := p))
        · intro l _ hl₂
          dsimp only [PullbackCone.mk_snd] at hl₂
          have := congrArg (· ≫ pullback.fst p p) hl₂
          simpa [Category.assoc] using this
      have hq_sep : MorphismProperty.presheaf @IsClosedImmersion.{u} (pullback.diagonal q) := hProp.1
      refine ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hq_sep.rep, ?_⟩
      intro W P' g fst' snd' hpb'
      exact hq_sep.property (g ≫ mapPP) (fst' ≫ pullback.fst q s) snd' (hpb'.paste_horiz hpb)
    obtain ⟨Z, f, iso, hf, hcomm⟩ :=
      FiniteInertiaOfSeparated.finite_scheme_of_separated_finite_presentation
        hAlgV (pullback.snd R_E.isomToBase (yoneda.map v)) hSepV hFinV
    exact ⟨V, v, hV, hv, hx, Z, f, iso, hf, hcomm⟩
  obtain ⟨Z, f, iso, hf, hcomm⟩ :=
    FiniteInertiaOfSeparated.finite_scheme_of_etale_local_finite_scheme
      hAlgSpace R_E.isomToBase hLocFinScheme
  -- Step 7: Transport the finite presentation from `R_E.isomSpace` to `R.isomSpace` via `e` and `ι`.
  have hcomp : (iso.hom ≫ e.inv) ≫ R.isomToBase = yoneda.map (f ≫ ι) := by
    rw [Category.assoc, he, ← Category.assoc, hcomm, Functor.map_comp]
  have hq : R.isomToBase = (e.hom ≫ iso.inv) ≫ yoneda.map (f ≫ ι) := by
    rw [← hcomp]; simp
  rw [hq]
  have : (MorphismProperty.presheaf @IsFinite).RespectsIso :=
    (MorphismProperty.relative_isStableUnderBaseChange _).respectsIso
  exact MorphismProperty.RespectsIso.precomp _ (e.hom ≫ iso.inv) _
    (MorphismProperty.relative_map (MorphismProperty.comp_mem (@IsFinite) f ι hf hι_finite))

end HodgeAtoms.Stack
