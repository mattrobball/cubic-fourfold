module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.line_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.cross_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.local_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.intro.api
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}

/-- On the stack of stable maps the first cotangent line admits a section
vanishing exactly at families with local normalized pole value zero. -/
theorem exists_crossSection {s : ℕ} (hM : IsDeligneMumford M(Y,(s + 3),β).X)
    (W : StableMapMarkedCotangentPresentation Y (s + 3) β hM) :
    ∃ (E : StackFiniteLocallyFreeModule M(Y,(s + 3),β).X)
      (u : Functor.sections (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)),
      (∀ (x : M(Y,(s + 3),β).X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = 1) ∧
      Nonempty (stackFiniteLocallyFree_toEtale E ≅ stableMapPsiPowerCotangentModule Y (s + 3) β hM W 0) ∧
      ∀ (T : Scheme.{0}) (x : M(Y,(s + 3),β).X.toSchPseudofunctor.obj ⟨op T⟩),
        u.1 (op ⟨T, x⟩) = (0 : E.carrier.val.obj (op ⟨T, x⟩)) ↔
          crossVanishing (stableMapPointedFamily (Y := Y) (β := β) (CoGrothendieck.mk T x)) := by
  have hij : (1 : Fin (s + 3)) ≠ 0 := by
    intro e
    have h : 1 % (s + 3) = 0 % (s + 3) := congrArg Fin.val e
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h
    contradiction
  have hk : (2 : Fin (s + 3)) ≠ 0 := by
    intro e
    have h : 2 % (s + 3) = 0 % (s + 3) := congrArg Fin.val e
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h
    contradiction
  obtain ⟨f,test⟩ := exists_crossDifferential W hij hk
  have := W.isInvertible_cotangent 0
  obtain ⟨E,u,hE,iso,zero⟩ := exists_bundle_section_of_etale_map hM
    (stackSectionCotangentModule hM W.hU W.π (W.σ 0)) f
  refine ⟨E,u,hE,by rw [stableMapPsiPowerCotangentModule_def]; exact iso,fun T x => (zero T x).trans ?_⟩
  exact crossVanishing_local_test hM f hk test T x
end HodgeAtoms
