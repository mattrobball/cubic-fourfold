module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_section_chart_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_chart_from_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_chart_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_chart_translate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_unit_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cocone_gauge

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open MonoidalCategory
open TauCeti.AlgebraicGeometry MarkedCurveSections Limits
theorem contact_section_geometry {S : Scheme.{0}} (T : Grp (Over S)) (X : Over S) [ModObj T.X X]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) F}
    {Y : Type*} [Category* Y] {n : ℕ}
    (W : Y ⥤ StackActionQuotientTotal T A)
    (B : Y ⥤ (markedCurveStack n).CoGrothendieck)
    (χ : ∀ y, (W.obj y).base.base.left ≅ (B.obj y).base) :
    let R := fun y : Y => (W.obj y).base.base ⟶ ((torsorTotalSpace T).obj (W.obj y).base).X
    ∀ (z : ∀ y, R y → MarkedMapObject X.hom (W.obj y).base.base.hom n),
      ContactSectionCharts T X W B χ z →
    ∀ (y : Y) (r : R y), r ≫ (W.obj y).base.fiber.π = 𝟙 _ →
      ∀ (h : (W.obj y).base.base.left = (B.obj y).base), (χ y).hom = eqToHom h →
      ∀ (P : PointedPrestableFamily (B.obj y).base n) (f : P.total ⟶ X.left),
        HEq P (z y r).of.obj.curve →
        HEq f ((z y r).of.obj.map ≫ pullback.fst X.hom (W.obj y).base.base.hom) →
    ∃ e : (familyOf (B.obj y).fiber).space.left.obj ≅ yoneda.obj P.total,
      e.hom ≫ yoneda.map P.toBase = (familyOf (B.obj y).fiber).space.hom.hom ∧
      (∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf (B.obj y).fiber).marking j).hom) ∧
      ∀ (w : Y) (a b : w ⟶ y) (D : PointedPrestableFamily (B.obj w).base n)
        (l : (familyOf (B.obj w).fiber).space.left.obj ≅ yoneda.obj D.total),
        l.hom ≫ yoneda.map D.toBase = (familyOf (B.obj w).fiber).space.hom.hom →
        ∀ (φ ψ : D.total ⟶ P.total),
        l.hom ≫ yoneda.map φ = (contact_spaces n).map (B.map a) ≫ e.hom →
        l.hom ≫ yoneda.map ψ = (contact_spaces n).map (B.map b) ≫ e.hom →
        let E := (torsorTotalSpace T).obj (W.obj w).base
        letI := E.mod
        ∃ (s t : R w) (g : (W.obj w).base.base ⟶ T.X),
          s ≫ (W.obj w).base.fiber.π = 𝟙 _ ∧ t ≫ (W.obj w).base.fiber.π = 𝟙 _ ∧
          s ≫ ((torsorTotalSpace T).map (W.map a).base).hom = (W.map a).base.base ≫ r ∧
          t ≫ ((torsorTotalSpace T).map (W.map b).base).hom = (W.map b).base.base ≫ r ∧
          g • t = s ∧
          ∃ u : D.total ⟶ (T.X ⊗ X).left,
            u ≫ (CartesianMonoidalCategory.fst T.X X).left = D.toBase ≫ (χ w).inv ≫ g.left ∧
            u ≫ (ModObj.smul (M := T.X) (X := X)).left = φ ≫ f ∧
            u ≫ (CartesianMonoidalCategory.snd T.X X).left = ψ ≫ f := by
  intro R z hc y r hr h hχ P f hP hf
  obtain ⟨i,hi,ht,hn⟩ := hc
  have hb := hi y r hr
  have hm := ht y r hr
  rw [hχ] at hb hm
  obtain ⟨e,eb,em,ep⟩ := contact_chart_from_map h (z y r).of.obj.curve
    ((z y r).of.obj.map ≫ pullback.fst X.hom (W.obj y).base.base.hom) P f hP hf
    (familyOf (B.obj y).fiber).space.hom.hom
    (fun j => ((familyOf (B.obj y).fiber).marking j).hom) (i y r hr) hb hm
  refine ⟨e,eb,em,?_⟩
  intro w a b D l hl φ ψ hφ hψ E
  obtain ⟨s,hs,ha⟩ := contact_aligned_section T (W.map a).base r hr
  obtain ⟨t,ht',hb'⟩ := contact_aligned_section T (W.map b).base r hr
  obtain ⟨g,p,q,hg,hp,hq⟩ := contact_cocone_gauge T (W.obj w).base.fiber.π
    ((torsorTotalSpace T).map (W.map a).base) ((torsorTotalSpace T).map (W.map b).base)
    (W.map a).base.base (W.map b).base.base r s t hs ht' ha hb'
  refine ⟨s,t,g,hs,ht',ha,hb',hg,?_⟩
  obtain ⟨p₁,m₁,h₁,_,hf₁,hm₁⟩ := hn a r hr s hs 1 p hp
  obtain ⟨p₂,m₂,h₂,hs₂,hf₂,hm₂⟩ := hn b r hr s hs g q hq
  obtain ⟨k,hk,hp'⟩ := contact_chart_pull (χ w) (z w s).of.obj.curve D _
    (i w s hs) l (hi w s hs) hl
  have he₁ := ep φ (k ≫ p₁) (hp' (i y r hr) e _ p₁ φ h₁ hφ)
  have he₂ := ep ψ (k ≫ p₂) (hp' (i y r hr) e _ p₂ ψ h₂ hψ)
  obtain ⟨u,hu,hv,hw⟩ := contact_chart_translate T X g k m₁ m₂ (hm₁.trans hm₂.symm)
  refine ⟨u,?_,?_,?_⟩
  · rw [hu, ← Category.assoc m₂, hs₂, ← Category.assoc, hk, Category.assoc]
  · rw [hv, hf₁, he₁, Category.assoc]
  · rw [hw, hf₂, he₂, Category.assoc]

end HodgeAtoms.Stack
