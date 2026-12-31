module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_cartesian_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_cartesian_theta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_cartesian_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_cartesian_local
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback.is_sheaf

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
universe u

/-- A map of glued families that is cartesian on both pieces is cartesian. -/
theorem OneNodeCurveGlued.isPullback_total {T T' : Scheme.{u}} (t : T ⟶ T') {n₁ n₂ k : ℕ}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {A₁ : MarkedCurveFamily T n₁}
    {A₂ : MarkedCurveFamily T n₂} {A : MarkedCurveFamily T k} {A₁' : MarkedCurveFamily T' n₁}
    {A₂' : MarkedCurveFamily T' n₂} {A' : MarkedCurveFamily T' k}
    (G : OneNodeCurveGlued i₁ i₂ e A₁ A₂ A) (G' : OneNodeCurveGlued i₁ i₂ e A₁' A₂' A')
    (θ₁ : A₁.space.left.obj ⟶ A₁'.space.left.obj) (θ₂ : A₂.space.left.obj ⟶ A₂'.space.left.obj) (θ : A.space.left.obj ⟶ A'.space.left.obj)
    (h₁ : IsPullback θ₁ A₁.space.hom.hom A₁'.space.hom.hom (yoneda.map t))
    (h₂ : IsPullback θ₂ A₂.space.hom.hom A₂'.space.hom.hom (yoneda.map t))
    (m₁ : (A₁.marking i₁).hom ≫ θ₁ = yoneda.map t ≫ (A₁'.marking i₁).hom)
    (m₂ : (A₂.marking i₂).hom ≫ θ₂ = yoneda.map t ≫ (A₂'.marking i₂).hom)
    (h : θ ≫ A'.space.hom.hom = A.space.hom.hom ≫ yoneda.map t)
    (hl : G.left.left.hom ≫ θ = θ₁ ≫ G'.left.left.hom)
    (hr : G.right.left.hom ≫ θ = θ₂ ≫ G'.right.left.hom) :
    IsPullback θ A.space.hom.hom A'.space.hom.hom (yoneda.map t) := by
  obtain ⟨𝒰, h𝒰⟩ := G.etaleLocally
  obtain ⟨𝒰', h𝒰'⟩ := G'.etaleLocally
  have hT : ∀ S : Scheme.{u}, Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj S) := fun S =>
    (isSheaf_iff_isSheaf_of_type _ _).2
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj S))
  refine isPullback_of_isIso_lift h (isIso_of_isIso_charts
    (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.isSheaf A.space.left.property)
    (isSheaf_pullback _ _ _ (TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.isSheaf A'.space.left.property)
      (hT T) (hT T')) (pullback.lift_snd _ _ _) _ (cover_comp_fppf t 𝒰 𝒰')
    (fun {W} w => pullback.lift (pullback.fst _ _ ≫ pullback.lift θ A.space.hom.hom h) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.lift_snd, pullback.condition]))
    (fun w => pullback.lift_fst _ _ _) (fun w => pullback.lift_snd _ _ _) ?_)
  intro W w p g hg
  have hw : (g ≫ pullback.fst (𝒰.f p.1 ≫ t) (𝒰'.f p.2)) ≫ 𝒰.f p.1 = w := (Category.assoc _ _ _).trans hg
  subst hw
  have hv : ((g ≫ pullback.fst (𝒰.f p.1 ≫ t) (𝒰'.f p.2)) ≫ 𝒰.f p.1) ≫ t =
      (g ≫ pullback.snd (𝒰.f p.1 ≫ t) (𝒰'.f p.2)) ≫ 𝒰'.f p.2 := by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc]
  obtain ⟨P₁, P₂, P, c₁, c₂, c, a, b, hch, hpo, ha, hb, ha2, hb2⟩ := h𝒰 p.1
  obtain ⟨P₁', P₂', P', c₁', c₂', c', a', b', hch', hpo', ha', hb', ha2', hb2'⟩ := h𝒰' p.2
  obtain ⟨d₁, d₂, d, q₁, q₂, hd₁, hd₂, hd, hq, hq₁, hq₂, hr₁, hr₂⟩ :=
    chart_isPushout_pullback (𝒰.f p.1) P₁ P₂ P c₁ c₂ c hch.1 hch.2.1 hch.2.2 a b hpo ha ha2 hb hb2
      (g ≫ pullback.fst (𝒰.f p.1 ≫ t) (𝒰'.f p.2))
  obtain ⟨d₁', d₂', d', q₁', q₂', hd₁', hd₂', hd', hq', hq₁', hq₂', hr₁', hr₂'⟩ :=
    chart_isPushout_pullback (𝒰'.f p.2) P₁' P₂' P' c₁' c₂' c' hch'.1 hch'.2.1 hch'.2.2 a' b' hpo' ha' ha2'
      hb' hb2' (g ≫ pullback.snd (𝒰.f p.1 ≫ t) (𝒰'.f p.2))
  obtain ⟨-, -, eθ, χ, -, -, -, -, -, -, -, hχ₁, hχ₂, hχ⟩ :=
    chart_theta_isIso t _ _ hv h₁ h₂ m₁ m₂ h hl hr _ _ _ _ _ _ d₁ d₂ d d₁' d₂' d' hd₁ hd₂ hd hd₁' hd₂' hd'
      q₁ q₂ q₁' q₂' hq hq' hq₁ hq₂ hq₁' hq₂' hr₁ hr₂ hr₁' hr₂'
  obtain ⟨ε, hε₁, hε₂⟩ := exists_iso_pullback_pullback t _ _ hv A'.space.hom.hom
  exact pullback_lift_isIso_of_chart_iso t _ _ hv (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) _
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) ε hε₁ hε₂ d d' eθ χ hχ₁ hχ₂ hχ

end HodgeAtoms
