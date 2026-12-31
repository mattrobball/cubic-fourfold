module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.cycle_pushforward_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Proper Chow pushforward of a morphism 2-isomorphic to a composite equals the composite pushforward. -/
@[blueprint "chow_proper_pushforward_comp_iso"]
theorem chowProperPushforward_comp_eq_of_iso {K : Type u} [Field K]
    {A B D : StackOver (Spec (CommRingCat.of K))}
    (hA : IsDeligneMumford A.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack A ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack A)
    (hB : IsDeligneMumford B.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack B ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack B)
    (hD : IsDeligneMumford D.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack D ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack D)
    (f : StackOver.Hom A B) (g : StackOver.Hom B D) (h : StackOver.Hom A D)
    (hf : IsProperMorphismDMStacks hA hB f) (hg : IsProperMorphismDMStacks hB hD g)
    (hh : IsProperMorphismDMStacks hA hD h)
    (hiso : Nonempty (((show A.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor from f.left) ≫
        (show B.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from g.left)) ≅
      (show A.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from h.left)))
    (k : ℤ) :
    chowProperPushforward K k hA hD h hh =
      (chowProperPushforward K k hB hD g hg).comp (chowProperPushforward K k hA hB f hf) := by
  have hcomp : IsProperMorphismDMStacks hA hD (show A.toOver ⟶ D.toOver from f ≫ g) :=
    dmStackProperComposition hA hB hD f g hf hg
  have hidD : IsProperMorphismDMStacks hD hD (𝟙 (StackOver.toOver D)) :=
    dmStackProperIdentity D hD
  have hcycleComp : cyclePushforward hA hD (show A.toOver ⟶ D.toOver from f ≫ g) hcomp k =
      (cyclePushforward hB hD g hg k).comp (cyclePushforward hA hB f hf k) :=
    (properCyclePushforwardFunctoriality A hA k).2 B D hB hD f g hf hg hcomp
  have hcycleId : cyclePushforward hD hD (𝟙 (StackOver.toOver D)) hidD k = LinearMap.id :=
    (properCyclePushforwardFunctoriality D hD k).1 hidD
  have hisoId : Nonempty (((show A.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor from f.left) ≫
      (show B.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from g.left)) ≅
    ((show A.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from h.left) ≫
      𝟙 D.X.toSchPseudofunctor)) := by
    obtain ⟨e⟩ := hiso
    exact ⟨e.trans (Bicategory.rightUnitor (show A.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor from h.left)).symm⟩
  have hbase := cyclePushforward_comp_eq_of_iso hA hB hD hD f g h (𝟙 (StackOver.toOver D)) hf hg hh hidD hisoId k
  have hcycleEq : cyclePushforward hA hD (show A.toOver ⟶ D.toOver from f ≫ g) hcomp k =
      cyclePushforward hA hD h hh k := by
    rw [hcycleComp, hbase, hcycleId]
    simp
  have hquotEq : (rationalEquivalenceSubspace K A hA k).mapQ (rationalEquivalenceSubspace K D hD k)
        (cyclePushforward hA hD (show A.toOver ⟶ D.toOver from f ≫ g) hcomp k)
        (Submodule.map_le_iff_le_comap.mp (cyclePushforward_preservesRationalEquivalence K k hA hD (show A.toOver ⟶ D.toOver from f ≫ g) hcomp)) =
      (rationalEquivalenceSubspace K A hA k).mapQ (rationalEquivalenceSubspace K D hD k)
        (cyclePushforward hA hD h hh k)
        (Submodule.map_le_iff_le_comap.mp (cyclePushforward_preservesRationalEquivalence K k hA hD h hh)) := by
    apply (rationalEquivalenceSubspace K A hA k).quot_hom_ext
    intro α
    change (rationalEquivalenceSubspace K D hD k).mkQ
        (cyclePushforward hA hD (show A.toOver ⟶ D.toOver from f ≫ g) hcomp k α) =
      (rationalEquivalenceSubspace K D hD k).mkQ (cyclePushforward hA hD h hh k α)
    rw [hcycleEq]
  have hchowEq : chowProperPushforward K k hA hD h hh =
      chowProperPushforward K k hA hD (show A.toOver ⟶ D.toOver from f ≫ g) hcomp := by
    apply LinearMap.ext
    intro x
    simp [chowProperPushforward, hquotEq, LinearMap.comp_apply]
  rw [hchowEq]
  exact (chowProperPushforward_comp K k hA hB hD f g hf hg).2

end HodgeAtoms.Stack
