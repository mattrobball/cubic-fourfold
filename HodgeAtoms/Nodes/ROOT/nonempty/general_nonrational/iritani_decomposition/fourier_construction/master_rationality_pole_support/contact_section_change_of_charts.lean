module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_family_over_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_section_geometry
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.chart_arrow

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.AlgebraicGeometry MarkedCurveSections
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
theorem contact_section_change_of_charts
    (X : Over S) [ModObj (T).X X] (n : ℕ)
    (F : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) F.val) :
    let H := stackActionQuotientSlicePresentation T F A
    let W := sliceExtensionTotalComparison H.1 ⋙ H.2.val.functor
    ∀ b : sliceExtension H.1 ⟶ markedCurveStack (n+1),
    let B := Pseudofunctor.CoGrothendieck.map b
    let χ := actionQuotientUnderlyingTestMarking T F A
    ∀ Z : ∀ y, ((W.obj y).base.base ⟶ ((torsorTotalSpace T).obj (W.obj y).base).X) →
      MarkedMapObject X.hom (W.obj y).base.base.hom (n+1),
    ContactSectionCharts T X W B χ.val.app Z →
    ∀ y : (sliceExtension H.1).CoGrothendieck,
      let v := W.obj y
      ∀ (r : v.base.base ⟶ ((torsorTotalSpace T).obj v.base).X), r ≫ v.base.fiber.π = 𝟙 _ →
      let z := Z y r
      ∀ (P : PointedPrestableFamily y.base (n+1)) (f : P.total ⟶ X.left),
        HEq P z.of.obj.curve →
        HEq f (z.of.obj.map ≫ Limits.pullback.fst X.hom v.base.base.hom) →
    ∃ e : (familyOf (B.obj y).fiber).space.left.obj ≅ yoneda.obj P.total,
      e.hom ≫ yoneda.map P.toBase = (familyOf (B.obj y).fiber).space.hom.hom ∧
      (∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf (B.obj y).fiber).marking j).hom) ∧
      ∀ (w : (sliceExtension H.1).CoGrothendieck) (a b' : w ⟶ y)
        (R : PointedPrestableFamily w.base (n+1))
        (l : (familyOf (B.obj w).fiber).space.left.obj ≅ yoneda.obj R.total),
        l.hom ≫ yoneda.map R.toBase = (familyOf (B.obj w).fiber).space.hom.hom →
        ∀ (φ ψ : R.total ⟶ P.total),
        l.hom ≫ yoneda.map φ = (familyHom (B.map a).fiber).left.hom ≫
          Limits.pullback.fst (familyOf (B.obj y).fiber).space.hom.hom
            (AlgSpace.ofScheme.map a.base).hom ≫ e.hom →
        l.hom ≫ yoneda.map ψ = (familyHom (B.map b').fiber).left.hom ≫
          Limits.pullback.fst (familyOf (B.obj y).fiber).space.hom.hom
            (AlgSpace.ofScheme.map b'.base).hom ≫ e.hom →
        ContactSectionChange X F A y r w a b' R.total (R.marking (Fin.last n))
          (φ ≫ f) (ψ ≫ f) := by
  intro H W b B χ Z charts y v r hr z P f hP hf
  let t := (sliceExtensionTotalComparison H.1).obj y
  have h : v.base.base.left = y.base :=
    (congrArg Over.left (Functor.congr_obj H.2.property t)).trans y.fiber.2
  obtain ⟨e,eb,em,hn⟩ := contact_section_geometry T X W B χ.val.app Z charts
    y r hr h (χ.property y) P f hP hf
  refine ⟨e, eb, em, ?_⟩
  intro w a b' R l hl φ ψ hφ hψ
  obtain ⟨s,t',g,hs,ht,ha,hb,hg,u,hu,hv,hw⟩ :=
    hn w a b' R l hl φ ψ ((Category.assoc _ _ _).trans hφ.symm).symm
      ((Category.assoc _ _ _).trans hψ.symm).symm
  exact ⟨s,t',g,hs,ht,ha,hb,hg,R.toBase,u,R.marking_comp_toBase _,hu,hv,hw⟩


end HodgeAtoms.Stack
