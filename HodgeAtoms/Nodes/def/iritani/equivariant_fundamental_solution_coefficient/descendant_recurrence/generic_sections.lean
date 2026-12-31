module
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.unit_section_zero
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.generic_fibres
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.FiniteTypeSubobjects

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry MonoidalCategory
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- On a reduced test scheme, sections agree if their restrictions to generic residue fields agree. -/
theorem stackSection_eq_of_generic_residues {Q : StackInGroupoids.{0}}
    (L : StackFiniteLocallyFreeModule Q) (w : Q.toSchPseudofunctor.CoGrothendieck)
    [IsReduced w.base] (l r : L.carrier.val.obj (op w))
    (h : ∀ x ∈ genericPoints w.base,
      ∀ (z : Q.toSchPseudofunctor.obj ⟨op (Spec (w.base.residueField x))⟩)
        (a : (⟨Spec (w.base.residueField x),z⟩ : Q.toSchPseudofunctor.CoGrothendieck) ⟶ w),
        a.base = w.base.fromSpecResidueField x →
          L.carrier.val.map a.op l = L.carrier.val.map a.op r) : l = r := by
  obtain ⟨m,hm⟩ := (sectionOfUnitHom'_bijective L w).surjective (l - r)
  have hqc : (𝟙_ w.base.Modules).IsQuasicoherent :=
    (Stacks.AlgebraicGeometry.unit_isQuasicoherent_and_isFiniteType (X := w.base)).1
  have hzero : m = 0 := by
    refine hom_eq_zero_of_generic_fibres (L.pullback w) (M := 𝟙_ w.base.Modules) m ?_
    intro x hx
    let f := w.base.fromSpecResidueField x
    let z := (Q.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w.fiber
    let Z : Q.toSchPseudofunctor.CoGrothendieck := ⟨Spec (w.base.residueField x),z⟩
    let a : Z ⟶ w := ⟨f,𝟙 _⟩
    have h0 : L.carrier.val.map a.op (sectionOfUnitHom' L w m) = 0 := by
      rw [hm,map_sub,sub_eq_zero]
      exact h x hx z a rfl
    exact sectionOfUnitHom_pullback_eq_zero L a m h0
  apply sub_eq_zero.mp
  rw [← hm,hzero,sectionOfUnitHom'_def,Scheme.Modules.unitHomEquivTop_zero,map_zero,map_zero]

end HodgeAtoms.Stack
