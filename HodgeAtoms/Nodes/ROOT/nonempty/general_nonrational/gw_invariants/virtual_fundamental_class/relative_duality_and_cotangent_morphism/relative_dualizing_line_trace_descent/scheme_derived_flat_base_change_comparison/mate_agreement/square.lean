module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Mates
import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.SourceChangeCoherence.ChainComp

public section

open CategoryTheory

namespace HodgeAtoms.SchemeEtaleZariski

/-- A diagram chase: two composition squares and a middle square paste to one square. -/
theorem comp_square_chase {D : Type*} [Category D] {A B E F G H I K M : D}
    {p : A ⟶ B} {q : B ⟶ E} {j₁ : E ⟶ F} {je : F ⟶ G} {j₂ : G ⟶ H} {jz : E ⟶ H}
    {t₁ : A ⟶ I} {n₁ : I ⟶ F} {θ : I ⟶ K} {n₂ : K ⟶ G} {t₂ : K ⟶ M} {rs : M ⟶ H}
    {e : A ⟶ M}
    (h₁ : t₁ ≫ n₁ = p ≫ q ≫ j₁) (hw : θ ≫ n₂ = n₁ ≫ je) (h₂ : n₂ ≫ j₂ = t₂ ≫ rs)
    (hz : jz = j₁ ≫ je ≫ j₂) (he : t₁ ≫ θ ≫ t₂ = e) :
    p ≫ q ≫ jz = e ≫ rs := by
  subst hz he
  have h₁' : p ≫ q ≫ j₁ ≫ je ≫ j₂ = (t₁ ≫ n₁) ≫ je ≫ j₂ := by
    rw [h₁]; simp only [Category.assoc]
  rw [h₁', Category.assoc, ← Category.assoc n₁, ← hw, Category.assoc, h₂]
  simp only [Category.assoc]

/-- An identity of natural isomorphisms `a ≪≫ b ≪≫ c.symm = e`, read at one object. -/
theorem iso_trans_trans_symm_app {A B : Type*} [Category A] [Category B] {F G H K : A ⥤ B}
    (a : F ≅ G) (b : G ≅ H) (c : K ≅ H) (e : F ≅ K) (h : a ≪≫ b ≪≫ c.symm = e) (X : A) :
    a.hom.app X ≫ b.hom.app X ≫ c.inv.app X = e.hom.app X := by
  subst h
  rfl

/-- The image under a functor of an identity `e = a ≪≫ b ≪≫ c.symm`, read at one object. -/
theorem map_iso_trans_trans_symm_app {A B D : Type*} [Category A] [Category B] [Category D]
    {F G H K : A ⥤ B} (J : B ⥤ D)
    (a : F ≅ G) (b : G ≅ H) (c : K ≅ H) (e : F ≅ K) (h : a ≪≫ b ≪≫ c.symm = e) (X : A) :
    J.map (e.hom.app X) = J.map (a.hom.app X) ≫ J.map (b.hom.app X) ≫ J.map (c.inv.app X) := by
  rw [← iso_trans_trans_symm_app a b c e h X, J.map_comp, J.map_comp]

/-- A cube of whiskered natural transformations commutes once it commutes at every object. -/
theorem whiskered_cube_of_app {A B C D E₀ F₀ G₀ H₀ : Type*} [Category A] [Category B]
    [Category C] [Category D] [Category E₀] [Category F₀] [Category G₀] [Category H₀]
    {JS : A ⥤ B} {GE : B ⥤ C} {FE' : C ⥤ D} {G : A ⥤ E₀} {F' : E₀ ⥤ F₀} {JS' : E₀ ⥤ C}
    {JC' : F₀ ⥤ D} {F : A ⥤ G₀} {G' : G₀ ⥤ F₀} {FE : B ⥤ H₀} {GE' : H₀ ⥤ D} {JC : G₀ ⥤ H₀}
    (a : JS ⋙ GE ⟶ G ⋙ JS') (b : JS' ⋙ FE' ⟶ F' ⋙ JC') (Z : G ⋙ F' ⟶ F ⋙ G')
    (E : GE ⋙ FE' ⟶ FE ⋙ GE') (c : JS ⋙ FE ⟶ F ⋙ JC) (d : JC ⋙ GE' ⟶ G' ⋙ JC')
    (h : ∀ Y, FE'.map (a.app Y) ≫ b.app (G.obj Y) ≫ JC'.map (Z.app Y) =
      E.app (JS.obj Y) ≫ GE'.map (c.app Y) ≫ d.app (F.obj Y)) :
    (Functor.whiskerRight a FE' ≫
      ((Functor.whiskerLeft G b ≫ Functor.whiskerRight Z JC') ≫
        Functor.whiskerLeft F (𝟙 (G' ⋙ JC'))) : (JS ⋙ GE) ⋙ FE' ⟶ F ⋙ G' ⋙ JC') =
    (Functor.whiskerRight (𝟙 (JS ⋙ GE)) FE' ≫
      ((Functor.whiskerLeft JS E ≫ Functor.whiskerRight c GE') ≫
        Functor.whiskerLeft F d) : (JS ⋙ GE) ⋙ FE' ⟶ F ⋙ G' ⋙ JC') := by
  refine NatTrans.ext (funext fun Y => ?_)
  have hL : FE'.map (a.app Y) ≫ (b.app (G.obj Y) ≫ JC'.map (Z.app Y)) ≫
        𝟙 (JC'.obj ((F ⋙ G').obj Y)) =
      FE'.map (a.app Y) ≫ b.app (G.obj Y) ≫ JC'.map (Z.app Y) :=
    congrArg (fun m => FE'.map (a.app Y) ≫ m) (Category.comp_id _)
  have hR : FE'.map (𝟙 (GE.obj (JS.obj Y))) ≫
        (E.app (JS.obj Y) ≫ GE'.map (c.app Y)) ≫ d.app (F.obj Y) =
      E.app (JS.obj Y) ≫ GE'.map (c.app Y) ≫ d.app (F.obj Y) :=
    (congrArg (fun m => m ≫ (E.app (JS.obj Y) ≫ GE'.map (c.app Y)) ≫ d.app (F.obj Y))
      (FE'.map_id (GE.obj (JS.obj Y)))).trans
      ((Category.id_comp _).trans (Category.assoc _ _ _))
  exact hL.trans ((h Y).trans hR.symm)

/-- Four comparison squares over a pullback cube, whose composites agree with the comparisons
of the two diagonals, give a commuting square of mates at every object. -/
theorem mate_square_of_comparisons {A B C D E₀ F₀ G₀ H₀ : Type*} [Category A] [Category B]
    [Category C] [Category D] [Category E₀] [Category F₀] [Category G₀] [Category H₀]
    {JS : A ⥤ B} {GE : B ⥤ C} {FE' : C ⥤ D} {G : A ⥤ E₀} {F' : E₀ ⥤ F₀} {JS' : E₀ ⥤ C}
    {JC' : F₀ ⥤ D} {F : A ⥤ G₀} {G' : G₀ ⥤ F₀} {FE : B ⥤ H₀} {GE' : H₀ ⥤ D} {JC : G₀ ⥤ H₀}
    {L₁ L₂ : A ⥤ F₀} {E₁ E₂ : B ⥤ D}
    {RF : G₀ ⥤ A} {RF' : F₀ ⥤ E₀} {RFE : H₀ ⥤ B} {RFE' : D ⥤ C}
    (adjF : F ⊣ RF) (adjF' : F' ⊣ RF') (adjFE : FE ⊣ RFE) (adjFE' : FE' ⊣ RFE')
    (a : JS ⋙ GE ⟶ G ⋙ JS') (b : JS' ⋙ FE' ⟶ F' ⋙ JC')
    (c : JS ⋙ FE ⟶ F ⋙ JC) (d : JC ⋙ GE' ⟶ G' ⋙ JC')
    (n₁ : JS ⋙ E₁ ⟶ L₁ ⋙ JC') (n₂ : JS ⋙ E₂ ⟶ L₂ ⋙ JC')
    (t₁ : GE ⋙ FE' ≅ E₁) (θ : E₁ ≅ E₂) (t₂ : FE ⋙ GE' ≅ E₂)
    (p₁ : G ⋙ F' ≅ L₁) (π : L₁ ≅ L₂) (p₂ : F ⋙ G' ≅ L₂)
    (Z : G ⋙ F' ≅ F ⋙ G') (hZ : p₁ ≪≫ π ≪≫ p₂.symm = Z)
    (E : GE ⋙ FE' ≅ FE ⋙ GE') (hE : t₁ ≪≫ θ ≪≫ t₂.symm = E)
    (h₁ : ∀ Y, t₁.hom.app (JS.obj Y) ≫ n₁.app Y =
      FE'.map (a.app Y) ≫ b.app (G.obj Y) ≫ JC'.map (p₁.hom.app Y))
    (hθ : ∀ Y, θ.hom.app (JS.obj Y) ≫ n₂.app Y = n₁.app Y ≫ JC'.map (π.hom.app Y))
    (h₂ : ∀ Y, n₂.app Y ≫ JC'.map (p₂.inv.app Y) =
      t₂.inv.app (JS.obj Y) ≫ GE'.map (c.app Y) ≫ d.app (F.obj Y)) (K : G₀) :
    a.app (RF.obj K) ≫ JS'.map ((mateEquiv adjF adjF' Z.hom).app K) ≫
        (mateEquiv adjF' adjFE' b).app (G'.obj K) =
      GE.map ((mateEquiv adjF adjFE c).app K) ≫
        (mateEquiv adjFE adjFE' E.hom).app (JC.obj K) ≫ RFE'.map (d.app K) := by
  have hCube := whiskered_cube_of_app a b Z.hom E.hom c d (fun Y =>
    comp_square_chase (h₁ Y) (hθ Y) (h₂ Y) (map_iso_trans_trans_symm_app JC' p₁ π p₂ Z hZ Y)
      (iso_trans_trans_symm_app t₁ θ t₂ E hE (JS.obj Y)))
  have hM := congr_app (congrArg (mateEquiv adjF adjFE') hCube) K
  have hL := congr_app (Stacks.AlgebraicGeometry.mateEquiv_vpaste adjF adjF' adjFE'
    Z.hom b a (𝟙 (G' ⋙ JC'))) K
  have hR := congr_app (Stacks.AlgebraicGeometry.mateEquiv_vpaste adjF adjFE adjFE'
    c E.hom (𝟙 (JS ⋙ GE)) d) K
  have h : a.app (RF.obj K) ≫ (JS'.map ((mateEquiv adjF adjF' Z.hom).app K) ≫
        (mateEquiv adjF' adjFE' b).app (G'.obj K)) ≫ RFE'.map (𝟙 (JC'.obj (G'.obj K))) =
      𝟙 (GE.obj (JS.obj (RF.obj K))) ≫ (GE.map ((mateEquiv adjF adjFE c).app K) ≫
        (mateEquiv adjFE adjFE' E.hom).app (JC.obj K)) ≫ RFE'.map (d.app K) :=
    hL.symm.trans (hM.trans hR)
  have hl : (JS'.map ((mateEquiv adjF adjF' Z.hom).app K) ≫
        (mateEquiv adjF' adjFE' b).app (G'.obj K)) ≫ RFE'.map (𝟙 (JC'.obj (G'.obj K))) =
      JS'.map ((mateEquiv adjF adjF' Z.hom).app K) ≫
        (mateEquiv adjF' adjFE' b).app (G'.obj K) :=
    (congrArg (fun m => (JS'.map ((mateEquiv adjF adjF' Z.hom).app K) ≫
      (mateEquiv adjF' adjFE' b).app (G'.obj K)) ≫ m)
        (RFE'.map_id (JC'.obj (G'.obj K)))).trans (Category.comp_id _)
  have hr : 𝟙 (GE.obj (JS.obj (RF.obj K))) ≫ (GE.map ((mateEquiv adjF adjFE c).app K) ≫
        (mateEquiv adjFE adjFE' E.hom).app (JC.obj K)) ≫ RFE'.map (d.app K) =
      GE.map ((mateEquiv adjF adjFE c).app K) ≫
        (mateEquiv adjFE adjFE' E.hom).app (JC.obj K) ≫ RFE'.map (d.app K) :=
    (Category.id_comp _).trans (Category.assoc _ _ _)
  exact (congrArg (fun m => a.app (RF.obj K) ≫ m) hl).symm.trans (h.trans hr)

end HodgeAtoms.SchemeEtaleZariski
