module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.chart_points
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x

theorem nodalSingularTransport {D Z : StackInGroupoids.{0}} {ν : StackInGroupoids.Hom D Z}
    {X Y U V : Scheme.{0}} {p : X ⟶ U} {q : Y ⟶ V}
    {a : StackInGroupoids.Hom (schemeStack X) D} {b : StackInGroupoids.Hom (schemeStack Y) D}
    {u : StackInGroupoids.Hom (schemeStack U) Z} {v : StackInGroupoids.Hom (schemeStack V) Z}
    (sq : IsTwoCartesian a (schemeStackMap p) ν u) (sq' : IsTwoCartesian b (schemeStackMap q) ν v)
    [LocallyOfFinitePresentation p] [LocallyOfFinitePresentation q] [Flat q]
    (s : U ⟶ X) (hs : s ≫ p = 𝟙 U) (t : U ⟶ Y)
    (e : Nonempty (val(a,U,⟨⟨s⟩⟩) ≅ val(b,U,⟨⟨t⟩⟩))) (x : U)
    (h : s x ∉ p.smoothLocus) : t x ∉ q.smoothLocus := by
  obtain ⟨c, rfl, hc⟩ := sq.exists_terminal_arrow
  obtain ⟨d, rfl, hd⟩ := sq'.exists_terminal_arrow
  let o := val(a,U,⟨⟨s⟩⟩)
  obtain ⟨α, hα⟩ := exists_schemePointObject_arrow_of_iso a o s ⟨Iso.refl _⟩
  obtain ⟨β, hβ⟩ := exists_schemePointObject_arrow_of_iso b o t e
  let F := CoGrothendieck.map ν
  let z : D.toSchPseudofunctor.CoGrothendieck := ⟨U, o⟩
  let w : F.obj z ⟶ schemePointObject u := F.map α ≫ c
  have hw : w.base = 𝟙 U := by
    change α.base ≫ c.base = _
    rw [hα, hs]
  have : IsIso w := by
    obtain ⟨φ,hφ⟩ := exists_ι_map_of_base_eq_id w hw
    have : IsIso φ := (Z.isGroupoid U).all_isIso φ
    rw [← hφ]
    infer_instance
  let r := inv w ≫ F.map β ≫ d
  obtain ⟨μ,hμ,_⟩ := (terminal_arrow_iff d).mp hd (schemePointObject a) (c ≫ r)
  have pb := isPullback_of_terminal_arrows d hd c hc r μ hμ.symm
  have hab : α ≫ μ = β := by
    obtain ⟨_,_,hu⟩ := (terminal_arrow_iff d).mp hd z (F.map β ≫ d)
    refine (hu _ ?_).trans (hu _ rfl).symm
    change F.map (α ≫ μ) ≫ d = _
    rw [Functor.map_comp, Category.assoc]
    change F.map α ≫ (CoGrothendieck.map ν).map μ ≫ d = _
    rw [hμ, ← Category.assoc]
    exact IsIso.hom_inv_id_assoc w _
  have he : s ≫ μ.base = t := by
    rw [← hα, ← hβ]
    exact congrArg (fun m => m.base) hab
  rw [Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback pb (.inl inferInstance)] at h
  rw [← he]
  exact h

end HodgeAtoms.Stack
