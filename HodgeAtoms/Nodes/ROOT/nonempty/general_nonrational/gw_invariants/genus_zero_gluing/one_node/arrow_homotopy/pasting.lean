module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Ps" => StackInGroupoids.toSchPseudofunctor

/-- Pullback of arrows to relative cotangent complexes composes. Let `a`, `a'`, `a''` be arrows to the
cotangent complexes of three maps in two adjacent squares. If `a` pulls back to `a'` and `a'` to `a''`, up to
isomorphisms of their sources, then `a` pulls back to `a''` over the composite square. -/
theorem cotangentArrow_paste
    {X B X' B' X'' B'' : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'} {hX'' : IsDeligneMumford X''}
    {hB : IsAlgebraicStack B} {hB' : IsAlgebraicStack B'} {hB'' : IsAlgebraicStack B''}
    {p : Ps X ⟶ Ps B} {p' : Ps X' ⟶ Ps B'} {p'' : Ps X'' ⟶ Ps B''}
    {P : RelativeDmCotangentPresentation p} {P' : RelativeDmCotangentPresentation p'}
    {P'' : RelativeDmCotangentPresentation p''}
    {M : DerivedCategory (DifferentialStackModules X)}
    {M' : DerivedCategory (DifferentialStackModules X')}
    {M'' : DerivedCategory (DifferentialStackModules X'')}
    {a : M ⟶ P.cotangentObject hX hB} {a' : M' ⟶ P'.cotangentObject hX' hB'}
    {a'' : M'' ⟶ P''.cotangentObject hX'' hB''}
    {g : Ps X' ⟶ Ps X} {i : Ps B' ⟶ Ps B} {g' : Ps X'' ⟶ Ps X'} {i' : Ps B'' ⟶ Ps B'}
    {e : g ≫ p ≅ p' ≫ i} {e' : g' ≫ p' ≅ p'' ≫ i'}
    (h : ∃ c : (dmStackDerivedPullback g hX hX').obj M ≅ M', c.hom ≫ a' =
      (dmStackDerivedPullback g hX hX').map a ≫
        (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e P P').val)
    (h' : ∃ c : (dmStackDerivedPullback g' hX' hX'').obj M' ≅ M'', c.hom ≫ a'' =
      (dmStackDerivedPullback g' hX' hX'').map a' ≫
        (RelativeDmCotangentDescent hX' hX'' hB' hB'' p' p'' g' i' e' P' P'').val) :
    ∃ c : (dmStackDerivedPullback (g' ≫ g) hX hX'').obj M ≅ M'', c.hom ≫ a'' =
      (dmStackDerivedPullback (g' ≫ g) hX hX'').map a ≫
        (RelativeDmCotangentDescent hX hX'' hB hB'' p p'' (g' ≫ g) (i' ≫ i)
          (α_ g' g p ≪≫ Bicategory.whiskerLeftIso g' e ≪≫ (α_ g' p' i).symm ≪≫
            Bicategory.whiskerRightIso e' i ≪≫ α_ p'' i' i) P P'').val := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  have hp := (relativeDmCotangent_pasting hX hX' hX'' hB hB' hB'' g i g' i' e e' P P' P'').2.1
  let L := dmDerivedPullbackCompIso g g' hX hX' hX''
  refine ⟨L.app _ ≪≫ (dmStackDerivedPullback g' hX' hX'').mapIso c ≪≫ c', ?_⟩
  have hn := L.hom.naturality a
  refine Eq.trans ?_ (congrArg (_ ≫ ·) hp).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) hn).symm
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc, Functor.comp_map]
  refine congrArg (L.hom.app _ ≫ ·) ?_
  refine (congrArg (_ ≫ ·) hc').trans ?_
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hc]

end HodgeAtoms.Stack
