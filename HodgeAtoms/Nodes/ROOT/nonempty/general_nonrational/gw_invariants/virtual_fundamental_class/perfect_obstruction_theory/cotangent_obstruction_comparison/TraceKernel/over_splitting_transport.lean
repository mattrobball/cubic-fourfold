module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.over_splitting

public section
open CategoryTheory
namespace HodgeAtoms.Stack
universe w

/-- The section given by extension of scalars, with its values read through
another right adjoint `D` of `L` and an isomorphism of `D` with restriction of
scalars. -/
theorem overSplitting_of_rightAdjointIso
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {B R : Sheaf J RingCat.{w}} (α : B ⟶ R)
    {L : SheafOfModules.{w} B ⥤ SheafOfModules.{w} R}
    {D : SheafOfModules.{w} R ⥤ SheafOfModules.{w} B} (adj : L ⊣ D)
    (i : SheafOfModules.restrictScalars.{w} α ≅ D)
    {X N : SheafOfModules.{w} B} (p : X ⟶ N) {U Y : SheafOfModules.{w} R}
    (b : L.obj X ⟶ U) (q : U ⟶ Y) (e : L.obj N ≅ Y) (hb : b ≫ q = L.map p ≫ e.hom)
    (V : C) (l : N.over V ⟶ X.over V) (hl : l ≫ p.over V = 𝟙 _) :
    ∃ t : Y.over V ⟶ U.over V, t ≫ q.over V = 𝟙 _ ∧
      ∀ (T : (Over V)ᵒᵖ) (x : N.val.obj ((Over.forget V).op.obj T)),
        (t.val.app T).hom
          (((i.inv.app Y).val.app ((Over.forget V).op.obj T)).hom
            ((((adj.homEquiv _ _) e.hom).val.app ((Over.forget V).op.obj T)).hom x)) =
        ((i.inv.app U).val.app ((Over.forget V).op.obj T)).hom
          ((((adj.homEquiv _ _) b).val.app ((Over.forget V).op.obj T)).hom
            ((l.val.app T).hom x)) := by
  obtain ⟨t, ht, hv⟩ := overSplitting_of_adjunction α (adj.ofNatIsoRight i.symm)
    p b q e hb V l hl
  have h : ∀ {M : SheafOfModules.{w} B} {Z : SheafOfModules.{w} R} (f : L.obj M ⟶ Z),
      ((adj.ofNatIsoRight i.symm).homEquiv _ _) f = (adj.homEquiv _ _) f ≫ i.inv.app Z := by
    intro M Z f
    rw [Adjunction.homEquiv_unit, Adjunction.ofNatIsoRight_unit, Adjunction.homEquiv_unit]
    simp
  refine ⟨t, ht, fun T x => ?_⟩
  have := hv T x
  rw [h, h] at this
  exact this

end HodgeAtoms.Stack
