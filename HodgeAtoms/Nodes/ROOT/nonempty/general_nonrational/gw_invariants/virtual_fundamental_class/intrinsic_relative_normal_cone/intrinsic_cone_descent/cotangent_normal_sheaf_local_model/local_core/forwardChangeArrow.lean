module

public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion

public section
open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (map ι)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

universe v u w w'

set_option backward.isDefEq.respectTransparency false in
/-- Every point of a represented stack has an arrow to its universal point. -/
theorem exists_toUniversalPoint {U T : Scheme.{0}}
    (t : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩) :
    Nonempty ((⟨T, t⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨U, ⟨⟨𝟙 U⟩⟩⟩) := by
  obtain ⟨⟨t⟩⟩ := t
  exact ⟨⟨t, eqToHom (by
    change (ULift.up (Discrete.mk t) : ULift (Discrete (T ⟶ U))) =
      ULift.up (Discrete.mk (t ≫ 𝟙 U))
    rw [Category.comp_id])⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The arrow to the universal point lies over the scheme map represented by the point. -/
theorem toUniversalPoint_base {U T : Scheme.{0}}
    (t : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩)
    (f : (⟨T, t⟩ : (schemeStack U).toSchPseudofunctor.CoGrothendieck) ⟶ ⟨U, ⟨⟨𝟙 U⟩⟩⟩) :
    f.base = t.down.as := by
  have h : t.down.as = f.base ≫ 𝟙 U := f.fiber.eq
  rw [h]
  exact (Category.comp_id _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The two ways to compare a point over a change of charts with the universal
point of the larger chart agree. -/
theorem chartForward_changeArrow {C : Type u} [Category.{v} C]
    {X Y Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w'}}
    (y : Y ⟶ X) (z : Z ⟶ X) (k : Z ⟶ Y) (cell : z ≅ k ≫ y)
    {T : C} {a c : X.obj ⟨op T⟩} {s : Y.obj ⟨op T⟩} {t : Z.obj ⟨op T⟩}
    (p : a ⟶ (y.app ⟨op T⟩).toFunctor.obj s) (p' : c ≅ (z.app ⟨op T⟩).toFunctor.obj t)
    (σ : s ⟶ (k.app ⟨op T⟩).toFunctor.obj t)
    {V : C} (t₀ : Z.obj ⟨op V⟩) (f' : (⟨T, t⟩ : Z.CoGrothendieck) ⟶ ⟨V, t₀⟩)
    {yU : Y.CoGrothendieck} (b₀ : (map k).obj ⟨V, t₀⟩ ⟶ yU) :
    (ι X T).map p ≫ (map y).map ((ι Y T).map σ ≫ (map k).map f' ≫ b₀) =
      (ι X T).map (p ≫ (y.app ⟨op T⟩).toFunctor.map σ ≫
        (cell.inv.as.app ⟨op T⟩).toNatTrans.app t ≫ p'.inv) ≫
      ((ι X T).map p'.hom ≫ (map z).map f') ≫
        (ι X V).map ((cell.hom.as.app ⟨op V⟩).toNatTrans.app t₀) ≫ (map y).map b₀ := by
  have hσ : (map y).map ((ι Y T).map σ) = (ι X T).map ((y.app ⟨op T⟩).toFunctor.map σ) :=
    coGrothendieck_map_ι_map y T σ
  have hc : (map z).map f' ≫ (ι X V).map ((cell.hom.as.app ⟨op V⟩).toNatTrans.app t₀) =
      (ι X T).map ((cell.hom.as.app ⟨op T⟩).toNatTrans.app t) ≫ (map y).map ((map k).map f') := by
    have h := (coGrothendieckMapIso cell).hom.naturality f'
    simp only [coGrothendieckMapIso_hom_app] at h
    have hm : (map (k ≫ y)).map f' = (map y).map ((map k).map f') := by
      have := (Pseudofunctor.CoGrothendieck.mapCompIso k y).hom.naturality f'
      simp only [Pseudofunctor.CoGrothendieck.mapCompIso, NatIso.ofComponents_hom_app,
        eqToIso.hom, eqToHom_refl] at this
      erw [Category.comp_id, Category.id_comp] at this
      exact this
    rw [hm] at h
    exact h
  have hi : (cell.inv.as.app ⟨op T⟩).toNatTrans.app t ≫
      (cell.hom.as.app ⟨op T⟩).toNatTrans.app t = 𝟙 _ :=
    congrArg (fun q => (q.as.app ⟨op T⟩).toNatTrans.app t) cell.inv_hom_id
  rw [Functor.map_comp, Functor.map_comp, hσ, Category.assoc ((ι X T).map p'.hom),
    ← Category.assoc ((map z).map f'), hc, Category.assoc]
  simp only [← Functor.map_comp_assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rw [hi]
  erw [Category.comp_id]

end HodgeAtoms.Stack.CotangentLocal
