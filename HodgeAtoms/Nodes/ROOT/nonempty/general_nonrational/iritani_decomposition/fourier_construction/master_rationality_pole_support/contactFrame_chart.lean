module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_torsor_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_tensor_frame_of_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_jet_commutes
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_chart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactFrame_transition
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Stack

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
open Scheme.Modules
theorem contactFrame_transition_exists {X Z R V W U : Scheme.{0}}
    (f : R ⟶ X) (s : U ⟶ R) (t : W ⟶ V) (u : V ⟶ Z)
    {a b : W ⟶ U} {p q : V ⟶ R} {x y : Z ⟶ X}
    (ha : t ≫ p = a ≫ s) (hb : t ≫ q = b ≫ s) (hp : u ≫ x = p ≫ f) (hq : u ≫ y = q ≫ f)
    {M : X.Modules} (j : (pullback x).obj M ≅ (pullback y).obj M)
    {N : U.Modules} {P : W.Modules} (F : U ⟶ X) (he : F = s ≫ f)
    (e : N ≅ (pullback F).obj M)
    (ra : (pullback a).obj N ≅ P) (rb : (pullback b).obj N ≅ P)
    (g h : W ⟶ X) (l : P ≅ (pullback g).obj M) (r : P ≅ (pullback h).obj M)
    (hl : ∃ h₁ : a ≫ F = g, ra.hom ≫ l.hom = (pullback a).map e.hom ≫
      (pullbackComp a F).hom.app M ≫ (pullbackCongr h₁).hom.app M)
    (hr : ∃ h₂ : b ≫ F = h, rb.hom ≫ r.hom = (pullback b).map e.hom ≫
      (pullbackComp b F).hom.app M ≫ (pullbackCongr h₂).hom.app M)
    (v : W ⟶ Z) (hv : t ≫ u = v)
    (hc : ∃ (hx : v ≫ x = g) (hy : v ≫ y = h),
      l.hom ≫ (pullbackCongr hx.symm).hom.app M ≫
      (pullbackComp v x).inv.app M ≫ (pullback v).map j.hom ≫
      (pullbackComp v y).hom.app M ≫ (pullbackCongr hy).hom.app M = r.hom) :
    let d := (pullbackComp s f).app M ≪≫ (pullbackCongr he.symm).app M ≪≫ e.symm
    (pullback a).map d.hom ≫ ra.hom = (contactAlongMark s t ha hb (contactAlongMark f u hp hq j)).hom ≫
      (pullback b).map d.hom ≫ rb.hom := by
  subst v
  obtain ⟨h₁, hl⟩ := hl
  obtain ⟨h₂, hr⟩ := hr
  obtain ⟨hx, hy, hc⟩ := hc
  exact contactFrame_transition f s t u ha hb hp hq j F he e ra rb g h l r h₁ h₂ hl hr hx hy hc

theorem contactFrame_chart {Q : StackInGroupoids.{0}}
    {S₀ : Scheme.{0}} (G : Grp (Over S₀)) (X : Over S₀) [act : ModObj G.X X]
    (L : InvertibleSheaf X.left)
    (lin : @CoherentLinearizationGeneral S₀ G.X inferInstance X.left X.hom act L.obj)
    (R : Q.toSchPseudofunctor.CoGrothendieck ⥤
      (quotientSlice G.X (Over.mk (𝟙 S₀))).CoGrothendieck)
    (χ : R ⋙ totalProj _ ≅ Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor) (ev : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      {s : (R.obj x).base ⟶ ((torsorTotalSpace G).obj (R.obj x)).X //
        s ≫ (torsorTotalProjection G).app (R.obj x) = 𝟙 _} → ((R.obj x).base ⟶ X))
    (B : StackFiniteLocallyFreeModule Q)
    (hB : ContactTorsorLine (Q := Q) G X L lin R χ ev B)
    :
    letI : ModObj G.X (Over.mk X.hom) := act
    let E := torsorTotalSpace G ⋙ Mod.forget (D := Over S₀) G.X
    let Sec := fun x : Q.toSchPseudofunctor.CoGrothendieck =>
      {s : (R.obj x).base ⟶ ((torsorTotalSpace G).obj (R.obj x)).X //
        s ≫ (torsorTotalProjection G).app (R.obj x) = 𝟙 _}
    let x := (ModObj.smul (M := G.X) (X := X)).left
    let z := (CartesianMonoidalCategory.snd G.X X).left
    ∀ (y : Q.toSchPseudofunctor.CoGrothendieck) (r : Sec y)
      {C : Scheme.{0}} (s : y.base ⟶ C) (f : C ⟶ X.left),
      χ.inv.app y ≫ (ev y r).left = s ≫ f →
    ∃ d : (pullback s).obj ((pullback f).obj L.obj) ≅ (B.pullback y).obj,
      ∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b : w ⟶ y)
        (l m : Sec w) (g : (R.obj w).base ⟶ G.X),
      l.val ≫ E.map (R.map a) = (R.map a).base ≫ r.val →
      m.val ≫ E.map (R.map b) = (R.map b).base ≫ r.val →
      g • m.val = l.val →
      ∀ (V : Scheme.{0}) (t : w.base ⟶ V) (p q : V ⟶ C)
        (ha : t ≫ p = a.base ≫ s) (hb : t ≫ q = b.base ≫ s)
        (u : V ⟶ (G.X ⊗ X).left) (hp : u ≫ x = p ≫ f) (hq : u ≫ z = q ≫ f),
        t ≫ u = χ.inv.app w ≫ (CartesianMonoidalCategory.lift g (ev w m)).left →
        (pullback a.base).map d.hom ≫ (contactTransIso B a).hom =
          (contactAlongMark s t ha hb (contactAlongMark f u hp hq lin.pullbackIso)).hom ≫
            (pullback b.base).map d.hom ≫ (contactTransIso B b).hom := by
  intro E Sec x z y r C s f he
  let _ : ModObj G.X (Over.mk X.hom) := act
  obtain ⟨e, et, eg⟩ := (contactTorsorLine_iff G X L lin R χ ev B).mp hB
  refine ⟨(pullbackComp s f).app L.obj ≪≫ (pullbackCongr he.symm).app L.obj ≪≫
    (e y r).symm, ?_⟩
  intro w a b l m g hl hm hg V t p q ha hb u hp hq hu
  let φ := fun x (s : Sec x) => χ.inv.app x ≫ (ev x s).left
  refine contactFrame_transition_exists (M := L.obj) (N := (B.pullback y).obj) (P := (B.pullback w).obj)
    (x := x) (y := z) f s t u ha hb hp hq lin.pullbackIso (φ y r) he (e y r)
    (contactTransIso B a) (contactTransIso B b) (φ w l) (φ w m) (e w l) (e w m)
    ?_ ?_ _ hu (eg w m l g hg)
  · obtain ⟨h, hh⟩ := et a l r hl
    exact ⟨h, contactFrame_trans_aligned B a (e w l) _ hh⟩
  · obtain ⟨h, hh⟩ := et b m r hm
    exact ⟨h, contactFrame_trans_aligned B b (e w m) _ hh⟩

end HodgeAtoms
