module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
import Mathlib.CategoryTheory.Sites.InducedTopology
import Mathlib.CategoryTheory.Bicategory.Grothendieck

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- A sieve on the total category covers for the big fppf site topology exactly when its
image in schemes over `S` covers for the fppf topology over `S`. Step of
`big_flat_small_chart_continuous`. -/
@[blueprint "big_flat_small_site_top_fppf_char"]
theorem bigFlatSmallSiteTopFppfChar
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (site : @StackBigFlatSite S F (fun T => hF (op T))) :
    ∀ (Y : Pseudofunctor.CoGrothendieck F) (T : Sieve Y),
      T ∈ site.siteTopology Y ↔
        T.functorPushforward (Pseudofunctor.CoGrothendieck.forget F) ∈
          (Scheme.fppfTopology.over S) Y.base := by
  have hforget_cont : (Pseudofunctor.CoGrothendieck.forget F).IsContinuous
      ((Pseudofunctor.CoGrothendieck.forget F).restrictedTopology
        (Scheme.fppfTopology.over S)) (Scheme.fppfTopology.over S) := by
    let G := Pseudofunctor.CoGrothendieck.forget F
    have hfactor : ∀ {W Y Z : Pseudofunctor.CoGrothendieck F} (a' : W ⟶ Z) (g : Y ⟶ Z)
        (f : W.base ⟶ Y.base) (h : f ≫ g.base = a'.base),
        ∃ b' : W ⟶ Y, b'.base = f ∧ b' ≫ g = a' := by
      intro W Y Z a' g f h
      let := hF (op W.base)
      let k := (F.map f.op.toLoc).toFunctor.map g.fiber
      let t := (F.mapComp g.base.op.toLoc f.op.toLoc).hom.toNatTrans.app Z.fiber
      have e : (F.map a'.base.op.toLoc).toFunctor.obj Z.fiber =
          (F.map (f ≫ g.base).op.toLoc).toFunctor.obj Z.fiber := by rw [h]
      let b' : W ⟶ Y := ⟨f, a'.fiber ≫ eqToHom e ≫ t ≫ inv k⟩
      refine ⟨b', rfl, ?_⟩
      apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ h
      dsimp [b', k, t]
      simp
    have hpp : ∀ {Y Z : Pseudofunctor.CoGrothendieck F} (a' : Y ⟶ Z) (T : Sieve Z),
        (T.pullback a').functorPushforward G =
          (T.functorPushforward G).pullback a'.base := by
      intro Y Z a' T
      apply le_antisymm
      · rintro T' f ⟨W, b', c, hb', rfl⟩
        refine ⟨W, b' ≫ a', c, hb', ?_⟩
        change (c ≫ b'.base) ≫ a'.base = c ≫ (b'.base ≫ a'.base)
        exact Category.assoc _ _ _
      · rintro T' f ⟨V, g, c, hg, he⟩
        let W : Pseudofunctor.CoGrothendieck F :=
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
      let W : Pseudofunctor.CoGrothendieck F :=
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
  intro Y T
  constructor
  · intro hT
    haveI : (Pseudofunctor.CoGrothendieck.forget F).IsContinuous ((Pseudofunctor.CoGrothendieck.forget F).inducedTopology (Scheme.fppfTopology.over S)) (Scheme.fppfTopology.over S) := inferInstance
    have hcp : CoverPreserving ((Pseudofunctor.CoGrothendieck.forget F).inducedTopology (Scheme.fppfTopology.over S)) (Scheme.fppfTopology.over S) (Pseudofunctor.CoGrothendieck.forget F) := CoverPreserving.of_isContinuous _ _ _
    have hsite : site.siteTopology =
        (Pseudofunctor.CoGrothendieck.forget F).inducedTopology (Scheme.fppfTopology.over S) :=
      site.siteTopology_eq
    rw [hsite] at hT
    have := hcp.cover_preserve hT
    exact this
  · intro hT
    have h1 : T ∈ (Pseudofunctor.CoGrothendieck.forget F).restrictedTopology (Scheme.fppfTopology.over S) Y := Functor.mem_restrictedTopology_of_functorPushforward_mem hT
    rw [hforget_eq] at h1
    have hsite : site.siteTopology =
        (Pseudofunctor.CoGrothendieck.forget F).inducedTopology (Scheme.fppfTopology.over S) :=
      site.siteTopology_eq
    rw [hsite]
    exact h1

end HodgeAtoms.Stack
