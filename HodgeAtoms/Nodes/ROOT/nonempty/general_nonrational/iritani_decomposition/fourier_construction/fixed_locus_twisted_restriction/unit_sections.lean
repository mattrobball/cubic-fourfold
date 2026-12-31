module
public import HodgeAtoms.Nodes.Concepts.presheaf_polynomial_tower_resolution

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.free_sections
import Mathlib.CategoryTheory.Adjunction.Unique
public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe w
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "vars(" A ")" =>
  (Arrow.leftFunc ⋙ forgetFunctor A).prod' (Arrow.rightFunc ⋙ forgetFunctor A)
local notation "pair(" R ")" =>
  (Arrow.leftFunc ⋙ Under.forget R ⋙ forget CommRingCat).prod'
    (Arrow.rightFunc ⋙ Under.forget R ⋙ forget CommRingCat)
local notation "atPair(" i ")" =>
  (((evaluation _ (Type _)).obj i).prod ((evaluation _ (Type _)).obj i))

/-- For any left adjoint presenting the tower, its unit still detects
equality of maps out of a free stage after evaluation on the site. -/
theorem bigJFixed_unit_sections {C : Type w} [SmallCategory C]
    (A : Cᵒᵖ ⥤ CommRingCat.{w})
    {L : (Cᵒᵖ ⥤ Type w) × (Cᵒᵖ ⥤ Type w) ⥤ Arrow (Under A)} (a : L ⊣ vars(A))
    (E : (Cᵒᵖ ⥤ Type w) × (Cᵒᵖ ⥤ Type w)) (i : Cᵒᵖ) :
    let F := (Under.post (X := A) ((evaluation _ _).obj i)).mapArrow
    let W := pair(A.obj i)
    ∀ {T : Arrow (Under (A.obj i))} {f g : F.obj (L.obj E) ⟶ T},
      atPair(i).map (a.unit.app E) ≫ W.map f = atPair(i).map (a.unit.app E) ≫ W.map g →
      f = g := by
  intro F W T f g h
  obtain ⟨L₀,b,_,free⟩ := bigJFixed_free_sections A
  let e := (b.leftAdjointUniq a).app E
  apply (cancel_epi (F.map e.hom)).mp
  have hu : atPair(i).map (b.unit.app E) ≫ W.map (F.map e.hom) =
      atPair(i).map (a.unit.app E) := by
    have t := congrArg (atPair(i).map) (b.unit_leftAdjointUniq_hom_app a E)
    rw [Functor.map_comp] at t
    exact t
  have he : atPair(i).map (b.unit.app E) ≫ W.map (F.map e.hom ≫ f) =
      atPair(i).map (b.unit.app E) ≫ W.map (F.map e.hom ≫ g) := by
    rw [W.map_comp, W.map_comp, ← Category.assoc, hu, ← Category.assoc, hu, h]
  let m := atPair(i).map (b.unit.app E) ≫ W.map (F.map e.hom ≫ g)
  exact (free E i T m.1 m.2).unique
    ⟨fun x => congrArg (fun k => k.1 x) he, fun x => congrArg (fun k => k.2 x) he⟩
    ⟨fun _ => rfl, fun _ => rfl⟩

end HodgeAtoms.Stack
