module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.fppf_cover_of_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.stack_points_preimage_image_of_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces

open Limits

local notation "M" => Pseudofunctor.CoGrothendieck.map

/-- A smooth presentation of the overlap gives a cover after base change
along any family over the second chart landing pointwise in the first. -/
theorem chart_cover_of_span {Q : StackInGroupoids.{0}} {U B : Scheme.{0}}
    (j : StackInGroupoids.Hom (schemeStack U) Q)
    (t : StackInGroupoids.Hom (schemeStack B) Q)
    (R : SpaceRep j t) (π : EtalePresentation R.space)
    (hπ : Smooth (yoneda.preimage (π.a ≫ R.toBase)))
    (z : Q.toSchPseudofunctor.CoGrothendieck)
    (a : z ⟶ (M t).obj ⟨B, ULift.up (Discrete.mk (𝟙 B))⟩)
    (h : ∀ s : z.base, StackPoints.ofScheme t (a.base s) ∈ Set.range (StackPoints.ofScheme j)) :
    ∃ (w : Q.toSchPseudofunctor.CoGrothendieck) (p : w ⟶ z)
      (_ : w ⟶ (M j).obj ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩), Smooth p.base ∧ Surjective p.base := by
  let q : π.U ⟶ B := yoneda.preimage (π.a ≫ R.toBase)
  let P := pullback a.base q
  let f : P ⟶ z.base := pullback.fst a.base q
  let g : P ⟶ π.U := pullback.snd a.base q
  have hf : Smooth f := MorphismProperty.of_isPullback (P := @Smooth)
    (IsPullback.of_hasPullback a.base q).flip hπ
  have hsur : Surjective f := by
    have he := StackPoints.preimage_image_of_presentation j t R π Set.univ
    simp only [Set.image_univ, Set.preimage_univ] at he
    constructor
    intro s
    have hx : a.base s ∈ StackPoints.ofScheme t ⁻¹' Set.range (StackPoints.ofScheme j) := h s
    rw [he] at hx
    obtain ⟨l, hl⟩ := hx
    obtain ⟨r, hr, -⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := a.base) (g := q) s l hl.symm
    exact ⟨r, hr⟩
  let d := R.objOf (yonedaEquiv π.a)
  have hq : ULift.up (Discrete.mk q) = d.snd := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj B) (op π.U)).injective
    rw [← R.toBase_app]
    have e : (yoneda.map q).app (op π.U) (𝟙 π.U) = q := Category.id_comp q
    unfold q at e
    rw [yoneda.map_preimage] at e
    exact e.symm
  let v := (M t).obj ⟨π.U, ULift.up (Discrete.mk q)⟩
  obtain ⟨l, hl⟩ := exists_schemeStack_arrow q (𝟙 B) q (Category.comp_id _)
  let m := (M t).map l
  have hv : Nonempty (v ⟶ (M j).obj ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩) := by
    let e := (t.app ⟨op π.U⟩).toFunctor.map (eqToHom hq) ≫ d.iso.inv
    have ha : Nonempty ((⟨π.U, d.fst⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck) ⟶
        ⟨U, ULift.up (Discrete.mk (𝟙 U))⟩) := by
      generalize d.fst = x
      rcases x with ⟨⟨r⟩⟩
      obtain ⟨l', -⟩ := exists_schemeStack_arrow r (𝟙 U) r (Category.comp_id _)
      exact ⟨l'⟩
    obtain ⟨l'⟩ := ha
    exact ⟨(Pseudofunctor.CoGrothendieck.ι Q.toSchPseudofunctor π.U).map e ≫ (M j).map l'⟩
  let w : Q.toSchPseudofunctor.CoGrothendieck :=
    ⟨P, (Q.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z.fiber⟩
  let p : w ⟶ z := ⟨f, 𝟙 _⟩
  obtain ⟨b, -, -⟩ := StackBigFlatSite.factor_over Q.toSchPseudofunctor Q.isGroupoid
    (p ≫ a) m g (by
      change g ≫ l.base = f ≫ a.base
      rw [hl]
      exact (pullback.condition (f := a.base) (g := q)).symm)
  exact ⟨w, p, b ≫ hv.some, hf, hsur⟩

end HodgeAtoms.Stack
