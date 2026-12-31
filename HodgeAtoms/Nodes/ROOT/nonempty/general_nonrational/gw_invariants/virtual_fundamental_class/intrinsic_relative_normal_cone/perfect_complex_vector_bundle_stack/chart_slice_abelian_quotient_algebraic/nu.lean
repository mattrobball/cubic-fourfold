module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.site_p
public import Mathlib.CategoryTheory.Comma.Over.Basic

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe v u

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
    {W : Scheme.{0}} (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩)

/-- The fibre identification chosen for each `t : Over W`, from the fibre data `hθfiber`. -/
private theorem skel_nu_e
    (θ : Over W ⥤ Over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
    (hθfiber : ∀ (t : Over W),
      ∃ (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
        Nonempty ((e ▸ (AsSmall.down.obj (θ.obj t).left).fiber) ≅
          (F.map (Quiver.Hom.op (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)).toLoc).toFunctor.obj yW)) :
    ∀ (t : Over W), (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW) :=
  fun t => Classical.choose (hθfiber t)

/-- The object `(θ ⋙ skelP F U).obj t` is `Over.mk` of the base identification. -/
private theorem skel_nu_hμleft
    (θ : Over W ⥤ Over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
    (hθfiber : ∀ (t : Over W),
      ∃ (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
        Nonempty ((e ▸ (AsSmall.down.obj (θ.obj t).left).fiber) ≅
          (F.map (Quiver.Hom.op (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)).toLoc).toFunctor.obj yW))
    (hθmu : ∀ (t : Over W)
        (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
      ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map (θ.obj t).hom =
        eqToHom e ≫ (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW))
    (t : Over W) :
    (((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _) ⋙
        Pseudofunctor.CoGrothendieck.forget F).map (θ.obj t).hom).left =
      eqToHom (congrArg (fun o => o.left) (skel_nu_e cW yW θ hθfiber t)) ≫ t.hom := by
  have h := congrArg Over.Hom.left (hθmu t (skel_nu_e cW yW θ hθfiber t))
  simp only [Over.comp_left, Over.eqToHom_left, Over.homMk_left] at h
  exact h

/-- The object `(θ ⋙ skelP F U).obj t` is `Over.mk` of the composed identification. -/
private theorem skel_nu_hobj
    (θ : Over W ⥤ Over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
    (hθfiber : ∀ (t : Over W),
      ∃ (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
        Nonempty ((e ▸ (AsSmall.down.obj (θ.obj t).left).fiber) ≅
          (F.map (Quiver.Hom.op (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)).toLoc).toFunctor.obj yW))
    (hθmu : ∀ (t : Over W)
        (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
      ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map (θ.obj t).hom =
        eqToHom e ≫ (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW))
    (t : Over W) :
    (θ ⋙ skelP F (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).obj t =
      (Over.mk (eqToHom (congrArg (fun o => o.left) (skel_nu_e cW yW θ hθfiber t)) ≫ t.hom) :
        Over W) :=
  congrArg Over.mk (skel_nu_hμleft cW yW θ hθfiber hθmu t)

/-- The component iso of `skel_nu`: transport along the fibre identification. -/
private noncomputable def skel_nu_compIso
    (θ : Over W ⥤ Over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
    (hθfiber : ∀ (t : Over W),
      ∃ (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
        Nonempty ((e ▸ (AsSmall.down.obj (θ.obj t).left).fiber) ≅
          (F.map (Quiver.Hom.op (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)).toLoc).toFunctor.obj yW))
    (hθmu : ∀ (t : Over W)
        (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
      ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map (θ.obj t).hom =
        eqToHom e ≫ (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW))
    (t : Over W) :
    (θ ⋙ skelP F (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).obj t ≅ t :=
  eqToIso (skel_nu_hobj cW yW θ hθfiber hθmu t) ≪≫
    Over.isoMk (eqToIso (congrArg (fun o => o.left) (skel_nu_e cW yW θ hθfiber t))) rfl

/-- The two identifications of the base of `(θ ⋙ skelP F U).obj t` agree. -/
private theorem skel_nu_keyArg
    (θ : Over W ⥤ Over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
    (hθbase : ((θ ⋙ Over.forget (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))) ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F) = Over.map cW)
    (hθfiber : ∀ (t : Over W),
      ∃ (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
        Nonempty ((e ▸ (AsSmall.down.obj (θ.obj t).left).fiber) ≅
          (F.map (Quiver.Hom.op (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)).toLoc).toFunctor.obj yW))
    (X' : Over W) :
    congrArg (fun o => o.left) (Functor.congr_obj hθbase X') =
      congrArg (fun o => o.left) (skel_nu_e cW yW θ hθfiber X') :=
  congrArg (congrArg (fun o => o.left))
    (proof_irrel (Functor.congr_obj hθbase X') (skel_nu_e cW yW θ hθfiber X'))

/-- Unwrapping `.left` of `eqToHom` keeps the base identification as a path. -/
private theorem skel_nu_leftEqToHom
    {a b : Over W} (h : a = b) :
    (eqToHom h).left = eqToHom (congrArg (fun o => o.left) h) := by
  subst h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The square for `skel_nu_compIso` commutes: `skel_nu` is a natural isomorphism. -/
private theorem skel_nu_naturality
    (θ : Over W ⥤ Over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
    (hθbase : ((θ ⋙ Over.forget (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))) ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F) = Over.map cW)
    (hθfiber : ∀ (t : Over W),
      ∃ (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
        Nonempty ((e ▸ (AsSmall.down.obj (θ.obj t).left).fiber) ≅
          (F.map (Quiver.Hom.op (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)).toLoc).toFunctor.obj yW))
    (hθmu : ∀ (t : Over W)
        (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
      ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map (θ.obj t).hom =
        eqToHom e ≫ (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)) :
    ∀ {t t' : Over W} (f : t ⟶ t'),
      (θ ⋙ skelP F (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).map f ≫
          (skel_nu_compIso cW yW θ hθfiber hθmu t').hom =
        (skel_nu_compIso cW yW θ hθfiber hθmu t).hom ≫ f := by
  intro t t' f
  apply Over.OverMorphism.ext
  simp only [Over.comp_left]
  let G : AsSmall.{1} F.CoGrothendieck ⥤ Over S :=
    (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _) ⋙ Pseudofunctor.CoGrothendieck.forget F
  have hfl : ∀ {t t' : Over W} (f : t ⟶ t'),
      ((θ ⋙ skelP F (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).map f).left =
        (G.map (θ.map f).left).left := @fun _ _ f => rfl
  have hθbaseMapLeft : ∀ {X' X : Over W} (φ : X' ⟶ X),
      (G.map (θ.map φ).left).left =
        eqToHom (congrArg (fun o => o.left) (Functor.congr_obj hθbase X')) ≫ φ.left ≫
          eqToHom (congrArg (fun o => o.left) (Functor.congr_obj hθbase X)).symm := by
    intro X' X φ
    have h := congrArg Over.Hom.left (Functor.congr_hom hθbase φ)
    simp only [Over.comp_left, Over.eqToHom_left, Over.map_map_left] at h
    exact h
  have hkey' : ∀ X' : Over W,
      eqToHom (congrArg (fun o => o.left) (Functor.congr_obj hθbase X')) =
        eqToHom (congrArg (fun o => o.left) (skel_nu_e cW yW θ hθfiber X')) :=
    fun X' => congrArg eqToHom (skel_nu_keyArg cW yW θ hθbase hθfiber X')
  have hkeySymm : ∀ X' : Over W,
      eqToHom ((congrArg (fun o => o.left) (Functor.congr_obj hθbase X')).symm) =
        eqToHom ((congrArg (fun o => o.left) (skel_nu_e cW yW θ hθfiber X')).symm) :=
    fun X' => congrArg eqToHom (congrArg Eq.symm (skel_nu_keyArg cW yW θ hθbase hθfiber X'))
  have hcomp : ∀ X : Over W, skel_nu_compIso cW yW θ hθfiber hθmu X =
      eqToIso (skel_nu_hobj cW yW θ hθfiber hθmu X) ≪≫
        Over.isoMk (eqToIso (congrArg (fun o => o.left) (skel_nu_e cW yW θ hθfiber X))) rfl :=
    fun _ => rfl
  have hcancel : ∀ X : Over W,
      eqToHom ((congrArg (fun o => o.left) (skel_nu_e cW yW θ hθfiber X)).symm) ≫
          eqToHom ((congrArg (fun o => o.left) (skel_nu_hobj cW yW θ hθfiber hθmu X)).trans
            (congrArg (fun o => o.left) (skel_nu_e cW yW θ hθfiber X))) =
        𝟙 X.left := by
    intro X
    rw [eqToHom_trans]
    have hh : (congrArg (fun o => o.left) (skel_nu_e cW yW θ hθfiber X)).symm.trans
        ((congrArg (fun o => o.left) (skel_nu_hobj cW yW θ hθfiber hθmu X)).trans
          (congrArg (fun o => o.left) (skel_nu_e cW yW θ hθfiber X))) = rfl :=
      proof_irrel _ _
    rw [hh]
    exact eqToHom_refl _ rfl
  simp only [hcomp t', hcomp t, Iso.trans_hom, eqToIso.hom, skel_nu_leftEqToHom,
    Over.comp_left, Over.isoMk_hom_left, eqToHom_trans]
  rw [hfl f, hθbaseMapLeft f, hkey' t, hkeySymm t']
  simp only [Category.assoc]
  simp only [hcancel t']
  erw [Category.comp_id]

/-- The natural isomorphism between the θ-pullback of the chart functor and the identity on
schemes over `W`, from the fibre data of the chart. -/
@[blueprint "csa_nu"]
noncomputable def skel_nu
    (θ : Over W ⥤ Over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
    (hθbase : ((θ ⋙ Over.forget (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))) ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F) = Over.map cW)
    (hθfiber : ∀ (t : Over W),
      ∃ (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
        Nonempty ((e ▸ (AsSmall.down.obj (θ.obj t).left).fiber) ≅
          (F.map (Quiver.Hom.op (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)).toLoc).toFunctor.obj yW))
    (hθmu : ∀ (t : Over W)
        (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
      ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map (θ.obj t).hom =
        eqToHom e ≫ (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)) :
    θ ⋙ skelP F (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)) ≅ 𝟭 (Over W) :=
  NatIso.ofComponents (skel_nu_compIso cW yW θ hθfiber hθmu) (skel_nu_naturality cW yW θ hθbase hθfiber hθmu)

end HodgeAtoms.Stack
