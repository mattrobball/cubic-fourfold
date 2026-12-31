module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
public import Mathlib.AlgebraicGeometry.Artinian
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

open Classical in
/-- Scheme-representable finite base changes are stable under composition. -/
@[blueprint "finite_representable_comp"]
theorem IsRepresentableWith.finite_comp {A B C : SchPseudofunctor.{u}}
    (f : A.StrongTrans B) (g : B.StrongTrans C)
    (hf : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (V : Scheme.{u}) (e : yoneda.obj V ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q))) f)
    (hg : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (V : Scheme.{u}) (e : yoneda.obj V ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q))) g) :
    IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (V : Scheme.{u}) (e : yoneda.obj V ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q))) (f.vcomp g) := by
  refine ⟨hf.1, hg.2.1, ?_⟩
  intro T t
  obtain ⟨Rg, Z, eg, hfinG⟩ := hg.2.2 T t
  have : IsFinite (yoneda.preimage (eg.hom ≫ Rg.toBase)) := hfinG
  let x₀ : Rg.space.obj (op Z) := eg.hom.app (op Z) (𝟙 Z)
  let c₀ := Rg.objOf x₀
  let w := pointTrans B Z c₀.fst
  obtain ⟨Rf, V, ef, hfin⟩ := hf.2.2 Z w
  have : IsFinite (yoneda.preimage (ef.hom ≫ Rf.toBase)) := hfin
  have heg_map : ∀ (b : Scheme.{u}ᵒᵖ) (s : b.unop ⟶ Z),
      Rg.space.map (show op Z ⟶ b from s.op) x₀ = eg.hom.app b s := by
    intro b s
    let v : op Z ⟶ b := s.op
    have hnat := congrArg (fun φ => (ConcreteCategory.hom φ) (𝟙 Z)) (eg.hom.naturality v)
    simpa [x₀, v] using hnat.symm
  have hpoint_restrict : ∀ (b : Scheme.{u}ᵒᵖ) (s : b.unop ⟶ Z),
      Rg.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (show op Z ⟶ b from s.op)).obj c₀) = eg.hom.app b s := by
    intro b s
    let v : op Z ⟶ b := s.op
    exact (Rg.pointOf_restrict v c₀).trans
      ((congrArg (Rg.space.map v) (Rg.pointOf_objOf x₀)).trans (heg_map b s))
  have hiso : ∀ (b : Scheme.{u}ᵒᵖ)
      {c₁ c₂ : Limits.CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor}
      (k : c₁ ⟶ c₂), IsIso k := by
    intro b c₁ c₂ k
    have : IsGroupoid (A.obj ⟨b⟩) := hf.1 b.unop
    have : IsIso k.fst := IsGroupoid.all_isIso k.fst
    obtain ⟨a₁, ⟨⟨s₁⟩⟩, i₁⟩ := c₁
    obtain ⟨a₂, ⟨⟨s₂⟩⟩, i₂⟩ := c₂
    obtain rfl : s₁ = s₂ := hom_eq (yoneda.obj T) (T := b.unop) k.snd
    have hk₂ : k.snd = 𝟙 _ := by rcases k.snd with ⟨⟨_⟩⟩; rfl
    let e : (⟨a₁, ⟨⟨s₁⟩⟩, i₁⟩ : Limits.CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor) ≅ ⟨a₂, ⟨⟨s₁⟩⟩, i₂⟩ :=
      Limits.CategoricalPullback.mkIso (asIso k.fst) (Iso.refl _) (by
        rw [Iso.refl_hom, ← hk₂]
        exact k.w)
    have hke : k = e.hom := by
      apply Limits.CategoricalPullback.hom_ext
      · rfl
      · exact hk₂
    rw [hke]
    exact e.isIso_hom
  have hexists_lift : ∀ (b : Scheme.{u}ᵒᵖ)
      (c : Limits.CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      ∃ (s : b.unop ⟶ Z),
        Nonempty ((compFibreToBase f g t b).obj c ≅
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (show op Z ⟶ b from s.op)).obj c₀) := by
    intro b c
    let y : Rg.space.obj b := Rg.pointOf ((compFibreToBase f g t b).obj c)
    let s : b.unop ⟶ Z := eg.inv.app b y
    refine ⟨s, Rg.pointOf_eq_iff.1 ?_⟩
    rw [hpoint_restrict b s]
    simp [s, y]
  have hthin : ∀ (b : Scheme.{u}ᵒᵖ)
      (c₁ c₂ : Limits.CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Subsingleton (c₁ ⟶ c₂) := by
    intro b c₁ c₂
    refine ⟨fun k₁ k₂ => ?_⟩
    have hbase : (compFibreToBase f g t b).map k₁ = (compFibreToBase f g t b).map k₂ :=
      (Rg.subsingleton_hom b _ _).elim _ _
    have hf_eq : (f.app ⟨b⟩).toFunctor.map k₁.fst = (f.app ⟨b⟩).toFunctor.map k₂.fst :=
      congrArg Limits.CategoricalPullback.Hom.fst hbase
    obtain ⟨s, ⟨e⟩⟩ := hexists_lift b c₂
    let d : Limits.CategoricalPullback (f.app ⟨b⟩).toFunctor (w.app ⟨b⟩).toFunctor :=
      ⟨c₂.fst, (show ULift.{u + 1} (Discrete (b.unop ⟶ Z)) from ⟨⟨s⟩⟩),
        (Limits.CategoricalPullback.π₁ _ _).mapIso e⟩
    have hfst : k₁.fst = k₂.fst := Rf.map_injective_of_groupoid hf.1 d k₁.fst k₂.fst hf_eq
    apply Limits.CategoricalPullback.hom_ext
    · exact hfst
    · obtain ⟨_, ⟨⟨s₁⟩⟩, _⟩ := c₁
      obtain ⟨_, ⟨⟨s₂⟩⟩, _⟩ := c₂
      obtain rfl : s₁ = s₂ := hom_eq (yoneda.obj T) (T := b.unop) k₁.snd
      rcases k₁.snd with ⟨⟨_⟩⟩
      rcases k₂.snd with ⟨⟨_⟩⟩
      rfl
  have hR : ∃ R : SpaceRep (f.vcomp g) t,
      ∃ (e : yoneda.obj V ≅ R.space),
        yoneda.preimage (e.hom ≫ R.toBase) =
          yoneda.preimage (ef.hom ≫ Rf.toBase) ≫ yoneda.preimage (eg.hom ≫ Rg.toBase) := by
    let E : ∀ b : Scheme.{u}ᵒᵖ, (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Rf.space).obj ⟨b⟩ ⥤
        Limits.CategoricalPullback ((f.vcomp g).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := fun b =>
      { obj := fun x => baseChangeToComp f g t c₀ ((Rf.equiv b).obj x)
        map := fun {x y} k => eqToHom (congrArg
          (fun z => baseChangeToComp f g t c₀ ((Rf.equiv b).obj z))
          (pt_injective (hom_eq Rf.space (T := b.unop) k)))
        map_id := fun _ => (hthin b _ _).elim _ _
        map_comp := fun _ _ => (hthin b _ _).elim _ _ }
    let R : SpaceRep (f.vcomp g) t :=
      { space := Rf.space
        isAlgebraicSpace := Rf.isAlgebraicSpace
        equiv := E
        isEquivalence := fun b => by
          refine
            { faithful := ⟨fun {x y} k₁ k₂ _ => by
                obtain ⟨⟨px⟩⟩ := x; obtain ⟨⟨py⟩⟩ := y
                rcases k₁ with ⟨⟨_⟩⟩; rcases k₂ with ⟨⟨_⟩⟩; rfl⟩
              full := ⟨fun {x y} k => ?_⟩
              essSurj := ⟨fun c => ?_⟩ }
          · have : IsIso k := hiso b k
            let ek : baseChangeToComp f g t c₀ ((Rf.equiv b).obj x) ≅
                baseChangeToComp f g t c₀ ((Rf.equiv b).obj y) := asIso k
            let d := (Rf.equiv b).obj x
            let d' := (Rf.equiv b).obj y
            let s := pt (yoneda.obj Z) (T := b.unop) d.snd
            let s' := pt (yoneda.obj Z) (T := b.unop) d'.snd
            have e₁ := (compFibreToBase_baseChangeToComp c₀ d).some
            have e₂ := (compFibreToBase_baseChangeToComp c₀ d').some
            have ebase : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (show op Z ⟶ b from s.op)).obj c₀ ≅
                (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t (show op Z ⟶ b from s'.op)).obj c₀ :=
              e₁.symm ≪≫ (compFibreToBase f g t b).mapIso ek ≪≫ e₂
            have hpt : eg.hom.app b s = eg.hom.app b s' := by
              rw [← hpoint_restrict b s, ← hpoint_restrict b s']
              exact Rg.pointOf_eq_iff.2 ⟨ebase⟩
            have hs : s = s' := by
              have := congrArg (eg.inv.app b) hpt
              have hl := congrArg (fun φ => (ConcreteCategory.hom φ) s) (congrArg (fun η => η.app b) eg.hom_inv_id)
              have hr := congrArg (fun φ => (ConcreteCategory.hom φ) s') (congrArg (fun η => η.app b) eg.hom_inv_id)
              simpa [hl, hr] using this
            have hd : Nonempty (d ≅ d') := baseChangeToComp_reflect Rg hf.2.1 c₀ hs ek
            have hxy : x = y := by
              have hptf : Rf.pointOf d = Rf.pointOf d' := Rf.pointOf_eq_iff.2 hd
              have hx : Rf.pointOf d = pt Rf.space (T := b.unop) x := by
                obtain ⟨⟨px⟩⟩ := x
                exact Rf.pointOf_objOf px
              have hy : Rf.pointOf d' = pt Rf.space (T := b.unop) y := by
                obtain ⟨⟨py⟩⟩ := y
                exact Rf.pointOf_objOf py
              exact pt_injective (hx.symm.trans (hptf.trans hy))
            subst hxy
            exact ⟨𝟙 x, (hthin b _ _).elim _ _⟩
          · obtain ⟨s, ⟨e⟩⟩ := hexists_lift b c
            obtain ⟨d, _, ⟨hd⟩⟩ := exists_baseChangeToComp_iso c₀ c s e
            let px : Rf.space.obj b := Rf.pointOf d
            have hdx : Nonempty ((Rf.equiv b).obj (show ULift.{u + 1} (Discrete (Rf.space.obj b))
                from ⟨⟨px⟩⟩) ≅ d) :=
              Rf.pointOf_eq_iff.1 (Rf.pointOf_objOf px)
            have hbc : Nonempty ((E b).obj (show ULift.{u + 1} (Discrete (Rf.space.obj b))
                from ⟨⟨px⟩⟩) ≅ baseChangeToComp f g t c₀ d) :=
              baseChangeToComp_iso c₀ hdx.some
            exact ⟨(show ULift.{u + 1} (Discrete (Rf.space.obj b)) from ⟨⟨px⟩⟩),
              ⟨hbc.some ≪≫ hd⟩⟩
        naturality := fun {b b'} v =>
          NatIso.ofComponents (fun x =>
            (baseChangeToComp_iso c₀ ((Rf.naturality v).app x)).some ≪≫
              (baseChangeToComp_restrict f g t c₀ v ((Rf.equiv b).obj x)).some)
            (fun _ => (hthin b' _ _).elim _ _) }
    refine ⟨R, ef, ?_⟩
    have htoBase : R.toBase = Rf.toBase ≫ eg.hom ≫ Rg.toBase := by
      ext b x
      let s : b.unop ⟶ Z := Rf.toBase.app b x
      let v : op Z ⟶ b := s.op
      change pt (yoneda.obj T) (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj c₀).snd) =
        Rg.toBase.app b (eg.hom.app b s)
      rw [← heg_map b s]
      have h1 : pt (yoneda.obj T) (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} g t v).obj c₀).snd) =
          s ≫ Rg.toBase.app (op Z) x₀ :=
        pt_map (yoneda.obj T) s c₀.snd
      have h2 : Rg.toBase.app b (Rg.space.map v x₀) = s ≫ Rg.toBase.app (op Z) x₀ := by
        simp [v]
      exact h1.trans h2.symm
    apply yoneda.map_injective
    simp only [yoneda.map_preimage, yoneda.map_comp, htoBase, Category.assoc]
  obtain ⟨R, e, heq⟩ := hR
  exact ⟨R, V, e, by rw [heq]; infer_instance⟩

end HodgeAtoms.Stack
