module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import StacksFrontier.Deformation.ToposThickening.Helpers.ObstructionDescentKey

/-! # The classifying map of a torsor on its own total space

On the total space of a torsor the classifying map of the torsor becomes the map to `BG` given by
the trivial torsor. -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option backward.isDefEq.respectTransparency false

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- Two objects of a fibre of a slice extension are isomorphic when their images in the total
category are joined by an arrow over the identity. -/
private theorem nonempty_iso_of_total (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hF : ∀ U, IsGroupoid ((sliceExtension F).obj U)) {T : Scheme.{u}}
    (y y' : (sliceExtension F).obj ⟨op T⟩)
    (e : (sliceExtensionTotalComparison F).obj ⟨T, y⟩ ⟶
      (sliceExtensionTotalComparison F).obj ⟨T, y'⟩)
    (he : ∃ h, (totalProj F).map e = eqToHom h) : Nonempty (y ≅ y') := by
  obtain ⟨a, ha⟩ := y
  obtain ⟨b, hb⟩ := y'
  obtain ⟨h, he⟩ := he
  have hl : (totalProj F).IsHomLift (𝟙 T) e := IsHomLift.of_fac' _ _ _ ha hb (by
    rw [Category.id_comp, eqToHom_trans]
    exact he)
  let m : (show (sliceExtension F).obj ⟨op T⟩ from ⟨a, ha⟩) ⟶ ⟨b, hb⟩ := ⟨e, hl⟩
  have := hF ⟨op T⟩
  have : IsIso m := IsGroupoid.all_isIso m
  exact ⟨asIso m⟩

private theorem eqToHom_comp₃ {E C : Type*} [Category* E] [Category* C] {π : E ⥤ C} {a b c d : E}
    {f : a ⟶ b} {g : b ⟶ c} {k : c ⟶ d} (hf : ∃ h, π.map f = eqToHom h)
    (hg : ∃ h, π.map g = eqToHom h) (hk : ∃ h, π.map k = eqToHom h) :
    ∃ h, π.map (f ≫ g ≫ k) = eqToHom h := by
  obtain ⟨h₁, hf⟩ := hf
  obtain ⟨h₂, hg⟩ := hg
  obtain ⟨h₃, hk⟩ := hk
  exact ⟨h₁.trans (h₂.trans h₃), by
    rw [π.map_comp, π.map_comp, hf, hg, hk, eqToHom_trans, eqToHom_trans]⟩

variable (G : Grp (Over S))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

omit [IsAffineHom G.X.hom] in
/-- A torsor with an arrow to a torsor `P` whose base lifts to the total space of `P` is trivial. -/
private theorem trivial_of_lift {B : Over S} (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (x : Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S))))
    (m : x ⟶ ⟨B, P⟩) (s : x.base ⟶ P.E) (hs : s ≫ P.π = m.base) :
    ∃ e : (trivialTorsorFunctor G).obj x.base ≅ x,
      ∃ h, (Pseudofunctor.CoGrothendieck.forget _).map e.hom = eqToHom h := by
  obtain ⟨U, Q⟩ := x
  obtain ⟨f, φ⟩ := m
  let ψ : QuotientStackHom Q (QuotientStack.pullbackObj f P) := φ
  have := ψ.isIso
  let r : U ⟶ pullback P.π f := pullback.lift s (𝟙 U) (hs.trans (Category.id_comp f).symm)
  refine trivialTorsorFunctor_iso_of_section G Q (r ≫ inv ψ.u) ?_
  refine (Category.assoc _ _ _).trans ?_
  rw [← ψ.overT, IsIso.inv_hom_id_assoc]
  exact pullback.lift_snd _ _ _

/-- The values of the two maps to `BG` at the identity point of the total space. -/
private theorem fibre_iso {B : Over S} (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (c : StackInGroupoids.Hom (schemeStack B.left) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (hc : Nonempty ((c.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
      (show (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op B.left⟩ from
        SliceExtension.mk B.hom P)))
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (ht : ∀ (T : Scheme.{u}) (x : T ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
            ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h)
    (p₁ : P.E.left ⟶ B.left) (h₁ : p₁ = P.π.left) (p₂ : P.E.left ⟶ S) (h₂ : p₂ = P.E.hom) :
    Nonempty ((c.app ⟨op P.E.left⟩).toFunctor.obj ⟨⟨p₁⟩⟩ ≅
      (t.app ⟨op P.E.left⟩).toFunctor.obj ⟨⟨p₂⟩⟩) := by
  subst h₁ h₂
  obtain ⟨i⟩ := hc
  obtain ⟨e₁, k₁, he₁⟩ := ht P.E.left P.E.hom
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  let cH := sliceExtensionTotalComparison H
  let a₀ : (schemeStack B.left).toSchPseudofunctor.CoGrothendieck := ⟨P.E.left, ⟨⟨P.π.left⟩⟩⟩
  let a₁ : (schemeStack B.left).toSchPseudofunctor.CoGrothendieck := ⟨B.left, ⟨⟨𝟙 B.left⟩⟩⟩
  let j : a₀ ⟶ a₁ := ⟨P.π.left, ⟨(Category.comp_id P.π.left).symm⟩⟩
  let x := cH.obj ⟨P.E.left, (c.app ⟨op P.E.left⟩).toFunctor.obj ⟨⟨P.π.left⟩⟩⟩
  let n : (⟨P.E.left, (c.app ⟨op P.E.left⟩).toFunctor.obj ⟨⟨P.π.left⟩⟩⟩ :
        (sliceExtension H).CoGrothendieck) ⟶ ⟨B.left, SliceExtension.mk B.hom P⟩ :=
    (Pseudofunctor.CoGrothendieck.map c).map j ≫
      (Pseudofunctor.CoGrothendieck.ι (sliceExtension H) B.left).map i.hom
  have hn : n.base = P.π.left := Category.comp_id _
  let m : x ⟶ ⟨B, P⟩ := cH.map n
  have hx : x.base.left = P.E.left := Functor.congr_obj (totalComparison_forget H)
    ⟨P.E.left, (c.app ⟨op P.E.left⟩).toFunctor.obj ⟨⟨P.π.left⟩⟩⟩
  have hm : m.base.left = eqToHom hx ≫ P.π.left := by
    have h := Functor.congr_hom (totalComparison_forget H) n
    refine Eq.trans h ?_
    refine congrArg (eqToHom hx ≫ ·) ?_
    exact (Category.comp_id _).trans hn
  let s : x.base ≅ P.E := Over.isoMk (eqToIso hx) (by
    have h := Over.w m.base
    rw [hm, Category.assoc] at h
    exact (congrArg (eqToHom hx ≫ ·) (Over.w P.π).symm).trans h)
  have hs : s.hom ≫ P.π = m.base := Over.OverMorphism.ext hm.symm
  obtain ⟨e₂, k₂, he₂⟩ := trivial_of_lift G P x m s.hom hs
  refine nonempty_iso_of_total H (fun U => (quotientStackOver G.X (Over.mk (𝟙 S))).X.isGroupoid U.as.unop)
    _ _ (e₂.inv ≫ (trivialTorsorFunctor G).map s.hom ≫ e₁.inv) ?_
  have h₂ : ∃ h, (totalProj H).map e₂.hom = eqToHom h :=
    ⟨congrArg (Over.forget S).obj k₂, (congrArg (Over.forget S).map he₂).trans (eqToHom_map _ k₂)⟩
  have h₃ : ∃ h, (totalProj H).map ((trivialTorsorFunctor G).map s.hom) = eqToHom h := by
    have hT := congrArg (· ⋙ Over.forget S) (trivialTorsorFunctor_forget G)
    refine ⟨(Functor.congr_obj hT x.base).trans (hx.trans (Functor.congr_obj hT P.E).symm), ?_⟩
    have h := Functor.congr_hom hT s.hom
    refine h.trans ?_
    have h' : (𝟭 (Over S) ⋙ Over.forget S).map s.hom = eqToHom hx := rfl
    rw [h']
    simp only [eqToHom_trans]
  have hinv₂ : ∃ h, (totalProj H).map e₂.inv = eqToHom h := by
    obtain ⟨h, hh⟩ := h₂
    exact ⟨h.symm, Stacks.SheafOfModules.map_inv_eq_of_map_hom_eq _ e₂ (eqToIso h) hh⟩
  have hinv₁ : ∃ h, (totalProj H).map e₁.inv = eqToHom h :=
    ⟨k₁.symm, Stacks.SheafOfModules.map_inv_eq_of_map_hom_eq _ e₁ (eqToIso k₁) he₁⟩
  exact eqToHom_comp₃ hinv₂ h₃ hinv₁

/-- On the total space of a torsor `P` over `B`, the classifying map of `P` is isomorphic to the
map to `BG` that sends every point of `S` to the trivial torsor. -/
@[blueprint "torsor_classifying_comparison"]
theorem torsor_classifyingMap_total_iso {B : Over S}
    (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (c : StackInGroupoids.Hom (schemeStack B.left) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (hc : Nonempty ((c.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
      (show (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op B.left⟩ from
        SliceExtension.mk B.hom P)))
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X)
    (ht : ∀ (T : Scheme.{u}) (x : T ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice G.X (Over.mk (𝟙 S)))).obj
            ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice G.X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) :
    Nonempty (@Iso ((schemeStack P.E.left).toSchPseudofunctor ⟶
        (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap P.π.left).vcomp c) ((schemeStackMap P.E.hom).vcomp t)) := by
  obtain ⟨i⟩ := fibre_iso G P c hc t ht (𝟙 _ ≫ P.π.left) (Category.id_comp _)
    (𝟙 _ ≫ P.E.hom) (Category.id_comp _)
  exact ⟨(StackInGroupoids.yonedaEquiv P.E.left
    (quotientStackOver G.X (Over.mk (𝟙 S))).X).functor.preimageIso i⟩

end HodgeAtoms.Stack
