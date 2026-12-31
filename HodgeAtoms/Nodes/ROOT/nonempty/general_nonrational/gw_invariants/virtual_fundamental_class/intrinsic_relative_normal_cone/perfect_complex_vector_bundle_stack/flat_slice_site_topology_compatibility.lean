module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.InducedTopology
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.groupoid_grothendieck_slice_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The induced fppf topology on the slice at a point of a groupoid-valued total category is the
slice of the total category's induced topology. -/
@[blueprint "flat_slice_site_topology_compatibility"]
theorem flatSlice_siteTopology_compatibility
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (U : F.CoGrothendieck) :
    let p := Over.post (X := U) (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward U.base
    p.inducedTopology (Scheme.fppfTopology.over U.base.left) = site.siteTopology.over U := by
  dsimp only
  let a : Over U ⥤ Over U.base := Over.post (X := U) (Pseudofunctor.CoGrothendieck.forget F)
  let b : Over U.base ⥤ Over U.base.left := Over.iteratedSliceForward U.base
  let p : Over U ⥤ Over U.base.left := a ⋙ b
  have ha : a.IsEquivalence := groupoidGrothendieckSlice_isEquivalence F U
  have hb : b.IsEquivalence := (Over.iteratedSliceEquiv U.base).isEquivalence_functor
  have hp : p.IsEquivalence := by
    haveI := ha
    haveI := hb
    infer_instance
  have hforget_cont : (Pseudofunctor.CoGrothendieck.forget F).IsContinuous
      ((Pseudofunctor.CoGrothendieck.forget F).restrictedTopology (Scheme.fppfTopology.over S)) (Scheme.fppfTopology.over S) := by
    let G := Pseudofunctor.CoGrothendieck.forget F
    have hfactor : ∀ {W Y Z : F.CoGrothendieck} (a' : W ⟶ Z) (g : Y ⟶ Z)
        (f : W.base ⟶ Y.base) (h : f ≫ g.base = a'.base),
        ∃ b' : W ⟶ Y, b'.base = f ∧ b' ≫ g = a' := by
      intro W Y Z a' g f h
      let := ‹∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)› W.base
      let k := (F.map f.op.toLoc).toFunctor.map g.fiber
      let t := (F.mapComp g.base.op.toLoc f.op.toLoc).hom.toNatTrans.app Z.fiber
      have e : (F.map a'.base.op.toLoc).toFunctor.obj Z.fiber =
          (F.map (f ≫ g.base).op.toLoc).toFunctor.obj Z.fiber := by rw [h]
      let b' : W ⟶ Y := ⟨f, a'.fiber ≫ eqToHom e ≫ t ≫ inv k⟩
      refine ⟨b', rfl, ?_⟩
      apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ h
      dsimp [b', k, t]
      simp
    have hpp : ∀ {Y Z : F.CoGrothendieck} (a' : Y ⟶ Z) (T : Sieve Z),
        (T.pullback a').functorPushforward G =
          (T.functorPushforward G).pullback a'.base := by
      intro Y Z a' T
      apply le_antisymm
      · rintro T' f ⟨W, b', c, hb', rfl⟩
        refine ⟨W, b' ≫ a', c, hb', ?_⟩
        change (c ≫ b'.base) ≫ a'.base = c ≫ (b'.base ≫ a'.base)
        exact Category.assoc _ _ _
      · rintro T' f ⟨V, g, c, hg, he⟩
        let W : F.CoGrothendieck :=
          ⟨T', (F.map f.op.toLoc).toFunctor.obj Y.fiber⟩
        let b' : W ⟶ Y := ⟨f, 𝟙 _⟩
        obtain ⟨d, hd, hdg⟩ := hfactor (b' ≫ a') g c he.symm
        refine ⟨W, b', 𝟙 T', ?_, by change f = 𝟙 T' ≫ f; simp only [Category.id_comp]⟩
        change T (b' ≫ a')
        rw [← hdg]
        exact T.downward_closed hg d
    have hcomp : CompatiblePreserving (Scheme.fppfTopology.over S) G := by
      constructor
      intro P Z R x hx Y₁ Y₂ T f₁ f₂ g₁ g₂ hg₁ hg₂ he
      let W : F.CoGrothendieck :=
        ⟨T, (F.map f₁.op.toLoc).toFunctor.obj Y₁.fiber⟩
      let b₁ : W ⟶ Y₁ := ⟨f₁, 𝟙 _⟩
      obtain ⟨b₂, hb₂, hb⟩ := hfactor (b₁ ≫ g₁) g₂ f₂ he.symm
      have hh := hx b₁ b₂ hg₁ hg₂ hb.symm
      change P.obj.map b₁.base.op (x g₁ hg₁) = P.obj.map b₂.base.op (x g₂ hg₂) at hh
      dsimp [W, b₁] at hh
      rw [hb₂] at hh
      exact hh
    constructor
    intro P
    change Presieve.IsSheaf (Precoverage.comap G (Scheme.fppfTopology.over S).toPrecoverage).toGrothendieck (G.op ⋙ P.obj)
    rw [Precoverage.isSheaf_toGrothendieck_iff]
    intro Z Y a' R hR
    have hcover : ((Sieve.generate R).pullback a').functorPushforward G ∈ (Scheme.fppfTopology.over S) Y.base := by
      rw [hpp]
      apply (Scheme.fppfTopology.over S).pullback_stable
      show Sieve.functorPushforward G (Sieve.generate R) ∈ (Scheme.fppfTopology.over S) (G.obj Z)
      simpa only [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
        Sieve.generate_map_eq_functorPushforward, G, Pseudofunctor.CoGrothendieck.forget_obj] using hR
    intro x hx
    have H := (isSheaf_iff_isSheaf_of_type _ _).mp P.property _ hcover
    refine ⟨H.amalgamate (x.functorPushforward G) (hx.functorPushforward hcomp), ?_, ?_⟩
    · intro V f hf
      exact (H.isAmalgamation (hx.functorPushforward hcomp) (G.map f) _).trans
        (hcomp.apply_map P hx hf)
    · intro y hy
      apply H.isSeparatedFor.ext
      rintro T f ⟨V, g, c, hg, rfl⟩
      have hm := H.isAmalgamation (hx.functorPushforward hcomp) (G.map g)
        (Presieve.image_mem_functorPushforward G _ hg)
      rw [hcomp.apply_map P hx hg] at hm
      have hh := congrArg (P.obj.map c.op) ((hy g hg).trans hm.symm)
      change P.obj.map c.op (P.obj.map (G.map g).op y) = _ at hh
      change P.obj.map (c ≫ G.map g).op y = _
      have h_eq : ∀ (z : (G.op ⋙ P.obj).obj (op Y)), P.obj.map (c ≫ G.map g).op z = P.obj.map c.op (P.obj.map (G.map g).op z) := by
        intro z
        simp
      have hh2 : P.obj.map (c ≫ G.map g).op y = P.obj.map c.op (P.obj.map (G.map g).op y) := h_eq y
      have hh3 : P.obj.map (c ≫ G.map g).op (H.amalgamate (Presieve.FamilyOfElements.functorPushforward G x) (hx.functorPushforward hcomp)) = P.obj.map c.op (P.obj.map (G.map g).op (H.amalgamate (Presieve.FamilyOfElements.functorPushforward G x) (hx.functorPushforward hcomp))) := h_eq _
      exact hh2.trans (hh.trans hh3.symm)
  have hforget_eq : (Pseudofunctor.CoGrothendieck.forget F).restrictedTopology (Scheme.fppfTopology.over S) = (Pseudofunctor.CoGrothendieck.forget F).inducedTopology (Scheme.fppfTopology.over S) := by
    haveI := hforget_cont
    exact Functor.restrictedTopology_eq_inducedTopology
  have hforget_char : ∀ (Y : F.CoGrothendieck) (T : Sieve Y), T ∈ (Pseudofunctor.CoGrothendieck.forget F).inducedTopology (Scheme.fppfTopology.over S) Y ↔ T.functorPushforward (Pseudofunctor.CoGrothendieck.forget F) ∈ (Scheme.fppfTopology.over S) Y.base := by
    intro Y T
    constructor
    · intro hT
      haveI : (Pseudofunctor.CoGrothendieck.forget F).IsContinuous ((Pseudofunctor.CoGrothendieck.forget F).inducedTopology (Scheme.fppfTopology.over S)) (Scheme.fppfTopology.over S) := inferInstance
      have hcp : CoverPreserving ((Pseudofunctor.CoGrothendieck.forget F).inducedTopology (Scheme.fppfTopology.over S)) (Scheme.fppfTopology.over S) (Pseudofunctor.CoGrothendieck.forget F) := CoverPreserving.of_isContinuous _ _ _
      have := hcp.cover_preserve hT
      exact this
    · intro hT
      have h1 : T ∈ (Pseudofunctor.CoGrothendieck.forget F).restrictedTopology (Scheme.fppfTopology.over S) Y := Functor.mem_restrictedTopology_of_functorPushforward_mem hT
      rw [hforget_eq] at h1
      exact h1
  have hb_dense : b.IsDenseSubsite ((Scheme.fppfTopology.over S).over U.base) (Scheme.fppfTopology.over U.base.left) := CategoryTheory.Equivalence.isDenseSubsite_functor_of_isCocontinuous ((Scheme.fppfTopology.over S).over U.base) (Scheme.fppfTopology.over U.base.left) (Over.iteratedSliceEquiv U.base)
  have hb_eq : ((Scheme.fppfTopology.over S).over U.base) = b.inducedTopology (Scheme.fppfTopology.over U.base.left) := by
    ext Y T
    haveI := hb_dense
    haveI : b.IsCoverDense (Scheme.fppfTopology.over U.base.left) := inferInstanceAs ((Over.iteratedSliceEquiv U.base).functor.IsCoverDense (Scheme.fppfTopology.over U.base.left))
    haveI : b.Full := inferInstanceAs ((Over.iteratedSliceEquiv U.base).functor.Full)
    haveI : b.Faithful := inferInstanceAs ((Over.iteratedSliceEquiv U.base).functor.Faithful)
    rw [CategoryTheory.Functor.mem_inducedTopology_iff_of_isCoverDense]
    exact (CategoryTheory.Functor.functorPushforward_mem_iff ((Scheme.fppfTopology.over S).over U.base) (Scheme.fppfTopology.over U.base.left) b).symm
  have ha_eq : a.inducedTopology ((Scheme.fppfTopology.over S).over U.base) = site.siteTopology.over U := by
    haveI := ha
    ext Y T
    have ha_mem : T ∈ a.inducedTopology ((Scheme.fppfTopology.over S).over U.base) Y ↔ T.functorPushforward a ∈ ((Scheme.fppfTopology.over S).over U.base) (a.obj Y) := CategoryTheory.Functor.mem_inducedTopology_iff_of_isCoverDense a ((Scheme.fppfTopology.over S).over U.base) T
    rw [ha_mem]
    have hmid : T.functorPushforward a ∈ ((Scheme.fppfTopology.over S).over U.base) (a.obj Y) ↔ (T.functorPushforward a).functorPushforward (Over.forget U.base) ∈ (Scheme.fppfTopology.over S) ((Over.forget U.base).obj (a.obj Y)) := GrothendieckTopology.mem_over_iff ((Scheme.fppfTopology.over S)) (T.functorPushforward a)
    rw [hmid]
    have hcomp : (T.functorPushforward a).functorPushforward (Over.forget U.base) = T.functorPushforward (a ⋙ Over.forget U.base) := (Sieve.functorPushforward_comp a (Over.forget U.base) T).symm
    rw [hcomp]
    have hpush : T.functorPushforward (a ⋙ Over.forget U.base) = (T.functorPushforward (Over.forget U)).functorPushforward (Pseudofunctor.CoGrothendieck.forget F) := by
      have h1 : T.functorPushforward (a ⋙ Over.forget U.base) = T.functorPushforward (Over.forget U ⋙ Pseudofunctor.CoGrothendieck.forget F) := rfl
      rw [h1, Sieve.functorPushforward_comp]
    rw [hpush]
    have hsite : site.siteTopology = (Pseudofunctor.CoGrothendieck.forget F).inducedTopology (Scheme.fppfTopology.over S) := site.siteTopology_eq
    rw [hsite, GrothendieckTopology.mem_over_iff]
    exact (hforget_char Y.left (T.functorPushforward (Over.forget U))).symm
  have hp_eq : p.inducedTopology (Scheme.fppfTopology.over U.base.left) = a.inducedTopology ((Scheme.fppfTopology.over S).over U.base) := by
    haveI := ha
    haveI := hb
    haveI := hp
    haveI : b.IsCoverDense (Scheme.fppfTopology.over U.base.left) := inferInstanceAs ((Over.iteratedSliceEquiv U.base).functor.IsCoverDense (Scheme.fppfTopology.over U.base.left))
    haveI : b.Full := inferInstanceAs ((Over.iteratedSliceEquiv U.base).functor.Full)
    haveI : b.Faithful := inferInstanceAs ((Over.iteratedSliceEquiv U.base).functor.Faithful)
    ext Y T
    have hp_mem : T ∈ p.inducedTopology (Scheme.fppfTopology.over U.base.left) Y ↔ T.functorPushforward p ∈ (Scheme.fppfTopology.over U.base.left) (p.obj Y) := CategoryTheory.Functor.mem_inducedTopology_iff_of_isCoverDense p (Scheme.fppfTopology.over U.base.left) T
    have ha_mem : T ∈ a.inducedTopology ((Scheme.fppfTopology.over S).over U.base) Y ↔ T.functorPushforward a ∈ ((Scheme.fppfTopology.over S).over U.base) (a.obj Y) := CategoryTheory.Functor.mem_inducedTopology_iff_of_isCoverDense a ((Scheme.fppfTopology.over S).over U.base) T
    rw [hp_mem, ha_mem]
    have hcomp : T.functorPushforward p = (T.functorPushforward a).functorPushforward b := Sieve.functorPushforward_comp a b T
    rw [hcomp]
    have hb_mem : (T.functorPushforward a) ∈ b.inducedTopology (Scheme.fppfTopology.over U.base.left) (a.obj Y) ↔ (T.functorPushforward a).functorPushforward b ∈ (Scheme.fppfTopology.over U.base.left) (b.obj (a.obj Y)) := CategoryTheory.Functor.mem_inducedTopology_iff_of_isCoverDense b (Scheme.fppfTopology.over U.base.left) (T.functorPushforward a)
    rw [← hb_eq] at hb_mem
    exact hb_mem.symm
  have hfinal : p.inducedTopology (Scheme.fppfTopology.over U.base.left) = site.siteTopology.over U := by
    rw [hp_eq, ha_eq]
  exact hfinal

end HodgeAtoms.Stack
