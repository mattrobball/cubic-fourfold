module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_points
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_transport_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.chart_points
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x

/-- The pullback of a section chart along the base of a point carries the specified section to that point. -/
theorem qrrSchemeSectionPoint {X S Z : Scheme.{0}} (p : X ⟶ S) (inc : Z ⟶ X)
    {M U V : StackInGroupoids.{0}} {K : CoGrothendieck M.toSchPseudofunctor ⥤ Scheme.{0}}
    {b : ∀ z, K.obj z ⟶ z.base}
    {h : ∀ {z w} (f : z ⟶ w), IsPullback (K.map f) (b z) (b w) f.base}
    {π : StackInGroupoids.Hom V M} (A : SectionStack K b h π)
    {f : StackInGroupoids.Hom U M} {x : StackInGroupoids.Hom (schemeStack X) U}
    {y : StackInGroupoids.Hom (schemeStack S) M}
    (sq : IsTwoCartesian x (schemeStackMap p) f y)
    (k : StackInGroupoids.Hom U V) (hk : k.IsFiberwiseEquiv)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := U.toSchPseudofunctor)
      (G := M.toSchPseudofunctor)) (k.vcomp π) f)
    (m : M.toSchPseudofunctor.obj ⟨op Z⟩) (r : Z ⟶ K.obj ⟨Z,m⟩)
    (v : V.toSchPseudofunctor.obj ⟨op Z⟩)
    (θ : m ≅ val(π,Z,v))
    (hr : r ≫ K.map ((CoGrothendieck.ι _ Z).map θ.hom) = (A.point ⟨Z,v⟩).1)
    (hu : v ≅ val(k,Z,val(x,Z,⟨⟨inc⟩⟩))) :
    ∃ a : K.obj ⟨Z,m⟩ ⟶ X, IsPullback a (b ⟨Z,m⟩) p (inc ≫ p) ∧ r ≫ a = inc := by
  obtain ⟨B,hB⟩ := A.transportEquiv (p := f) k hk ⟨e.symm⟩
  let w := val(x,Z,⟨⟨inc⟩⟩)
  obtain ⟨α,hα⟩ := hB Z w
  obtain ⟨δ,hδ⟩ := exists_schemePointObject_arrow_of_iso x w inc ⟨Iso.refl _⟩
  obtain ⟨c,hc,ht⟩ := sq.exists_terminal_arrow
  let ψ := (B.point (schemePointObject x)).1 ≫ K.map c
  have hψ : IsIso ψ := B.isIso_point_of_isTerminal c ht
  have hb : ψ ≫ b (schemePointObject y) = p := by
    unfold ψ
    rw [Category.assoc, (h c).w, ← Category.assoc, (B.point _).2, Category.id_comp, hc]
  let ι := CoGrothendieck.ι M.toSchPseudofunctor Z
  let τ := (π.app ⟨op Z⟩).toFunctor.mapIso hu
  let γ := ι.map θ.hom ≫ ι.map τ.hom ≫ ι.map α.inv ≫ (CoGrothendieck.map f).map δ ≫ c
  have hg : γ.base = inc ≫ p := by
    change 𝟙 Z ≫ 𝟙 Z ≫ 𝟙 Z ≫ δ.base ≫ c.base = _
    rw [hδ,hc,Category.id_comp,Category.id_comp,Category.id_comp]
  have paste {D E : Scheme.{0}} (a : D ⟶ E) (d : D ⟶ Z) (q : E ⟶ S)
      (i : X ⟶ E) [IsIso i] (hi : i ≫ q = p) (pb : IsPullback a d q (inc ≫ p)) :
      IsPullback (a ≫ inv i) d p (inc ≫ p) := by
    have invsq : IsPullback (inv i) q p (𝟙 S) :=
      IsPullback.of_horiz_isIso ⟨by rw [← hi, IsIso.inv_hom_id_assoc, Category.comp_id]⟩
    simpa only [Category.comp_id] using pb.paste_horiz invsq
  refine ⟨K.map γ ≫ inv ψ, ?_, ?_⟩
  · have pb := h γ
    rw [hg] at pb
    exact paste _ _ _ ψ hb pb
  · have ha : (A.point ⟨Z,val(k,Z,w)⟩).1 ≫ K.map (ι.map α.inv) = (B.point ⟨Z,w⟩).1 := by
      rw [← hα]
      let j := K.mapIso (ι.mapIso α)
      exact (Category.assoc _ j.hom j.inv).trans
        ((congrArg (_ ≫ ·) j.hom_inv_id).trans (Category.comp_id _))
    have hτ : (A.point ⟨Z,v⟩).1 ≫ K.map (ι.map τ.hom) = (A.point ⟨Z,val(k,Z,w)⟩).1 :=
      A.point_vertical hu.hom
    have eq : r ≫ K.map γ = inc ≫ ψ := by
      unfold γ
      simp only [K.map_comp, ← Category.assoc]
      rw [hr, hτ, ha, B.point_comp δ, hδ, Category.assoc]
    rw [← Category.assoc, eq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end HodgeAtoms
