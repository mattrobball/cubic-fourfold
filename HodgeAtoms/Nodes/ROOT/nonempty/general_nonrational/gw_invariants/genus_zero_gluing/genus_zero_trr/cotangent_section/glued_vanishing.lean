module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.other_side
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_sections

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

/-- In a gluing with the first mark on the left and the next two marks on the right,
the third value of the normalized pole vanishes over the whole test scheme. -/
theorem OneNodeCutGluing.crossVanishing
    {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ s : ℕ}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin (s + 3)}
    {Q : StackOver (Spec (.of ℂ))} {x : StackOver.Hom Q M(Y,n₁,β₁)}
    {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,(s + 3),β)}
    (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    (a : {t // t ≠ i₁}) (b c : {t // t ≠ i₂})
    (ha : e (.inl a) = 0) (hb : e (.inr b) = 1) (hc : e (.inr c) = 2)
    (z : Q.X.toSchPseudofunctor.CoGrothendieck) :
    HodgeAtoms.crossVanishing (stableMapPointedFamily ((Pseudofunctor.CoGrothendieck.map g.left).obj z)) := by
  obtain ⟨L, R, ⟨_, r⟩, _, po, mL, mR⟩ := G.curve_maps
  let A := stableMapPointedFamily ((Pseudofunctor.CoGrothendieck.map x.left).obj z)
  let B := stableMapPointedFamily ((Pseudofunctor.CoGrothendieck.map y.left).obj z)
  let C := stableMapPointedFamily ((Pseudofunctor.CoGrothendieck.map g.left).obj z)
  have l : A.marking a.1 ≫ L.app z = C.marking 0 := by
    rw [← ha]
    exact mL a z
  have u : B.marking b.1 ≫ R.app z = C.marking 1 := by
    rw [← hb]
    exact mR b z
  have v : B.marking c.1 ≫ R.app z = C.marking 2 := by
    rw [← hc]
    exact mR c z
  have off : ∀ q, R.app z q ∉ Set.range (C.marking 0) := by
    rintro q ⟨t, ht⟩
    rw [← l, Scheme.Hom.comp_apply] at ht
    have sq : IsPushout (A.marking i₁) (B.marking i₂) (L.app z) (R.app z) := po z
    exact Set.disjoint_left.mp (A.pairwise_disjoint_range a.2) ⟨t,rfl⟩
      ((range_of_isPushout sq _).mp ⟨q, ht.symm⟩)
  have h10 : (1 : Fin (s + 3)) ≠ 0 := by
    rw [← ha, ← hb]
    exact fun h => Sum.inr_ne_inl (e.injective h)
  have h20 : (2 : Fin (s + 3)) ≠ 0 := by
    rw [← ha, ← hc]
    exact fun h => Sum.inr_ne_inl (e.injective h)
  refine (crossVanishing_iff C h20).mpr ?_
  intro t
  obtain ⟨D, ht, ⟨F⟩⟩ := exists_normalPole C (stableMapPointedFamily_genusZero _) h10 t
  exact ⟨D, ht, F, F.on_other_side h10 h20 B (stableMapPointedFamily_genusZero _) (R.app z)
    (r z) off b.1 c.1 u v⟩

end HodgeAtoms
