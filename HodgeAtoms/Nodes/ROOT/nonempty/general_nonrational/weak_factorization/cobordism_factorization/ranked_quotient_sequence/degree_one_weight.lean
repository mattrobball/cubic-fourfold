module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.sym_weight_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_monomial_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.summand_square_symmetric_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_quotient_projective.symmetric_weight_sections
import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped MonObj

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))

/-- On an affine open of a scheme with trivial torus action, a section of a linearized sheaf is
a sum of weight sections: each satisfies the character equation of the linearization and defines
a degree one symmetric coordinate of the same weight. -/
@[blueprint "HodgeAtoms.exists_finset_sum_degreeOne_weight"]
theorem exists_finset_sum_degreeOne_weight {R : Type} [CommRing R] {X : Scheme.{0}}
    (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)] (E : X.Modules) [E.IsQuasicoherent]
    (L : CoherentLinearizationGeneral (G := G[R]) p E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (W : X.affineOpens) (σ : Γ(E, W.1)) :
    ∃ (t : Finset ℤ) (v : ℤ → Γ(E, W.1)), σ = ∑ b ∈ t, v b ∧ ∀ b ∈ t,
      sectionCharacterEquation
        ((Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)))
        ((Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
        E _ L.pullbackIso.hom (𝟙 _) W.1
        (((G[R] ⊗ Over.mk p).left).presheaf.map
          ((((Over.forget (S[R])).map (snd (G[R]) (Over.mk p))) ⁻¹ᵁ W.1).leTop.op)
          (((Over.forget (S[R])).map (fst (G[R]) (Over.mk p))).appTop
            (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ b)))
        (v b) ∧
      (gradedSymmetricAlgebraXOneIso ⟨E, inferInstance⟩).inv.app W.1 (v b) ∈
        symmetricCoordinateWeight p ⟨E, inferInstance⟩ L W.1 1
          (rankOneTorusCharacterOnOpen (𝟙 (G[R]).left) ⊤ b) := by
  let Wd := CharacterWeightDecomposition.ofLinearization p E L haq
  let sι := SymmetricAlgebra.ι Γ(X, W.1) Γ(E, W.1)
  obtain ⟨t, Tw, hsum, hTw, -⟩ := exists_weightMonomial_decomposition p E L haq Wd ⟨W.1, W.2⟩
    (n := 1) (x := sι σ) (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule _ _ _)
  let M (w : ℤ) : X.Modules := (Wd.summand w).toSheafOfModules
  let j (w : ℤ) : M w ⟶ E := (Wd.summand w).ι
  have h1 (w : ℤ) : ∃ s : Γ(M w, W.1), Tw w = sι ((j w).app W.1 s) := by
    refine Submodule.span_induction
      (p := fun x _ => ∃ s : Γ(M w, W.1), x = sι ((j w).app W.1 s)) ?_ ?_ ?_ ?_
      ((weightMonomialSpan_eq_span p E L haq Wd ⟨W.1, W.2⟩ 1 w).le (hTw w))
    · rintro x ⟨l, hl, hw, rfl⟩
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hl
      obtain ⟨b, s⟩ := c
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hw
      subst hw
      exact ⟨s, List.prod_singleton⟩
    · exact ⟨0, by rw [map_zero, map_zero]⟩
    · rintro x y _ _ ⟨s, rfl⟩ ⟨s', rfl⟩
      exact ⟨s + s', by rw [map_add, map_add]⟩
    · rintro r x _ ⟨s, rfl⟩
      exact ⟨r • s, by rw [Scheme.Modules.Hom.app_smul, _root_.map_smul]⟩
  choose s hs using h1
  refine ⟨t, fun w => (j w).app W.1 (s w), ?_, fun b _ =>
    ⟨summand_sectionCharacterEquation_gen p E L haq Wd b ⟨W.1, W.2⟩ (s b),
      summand_mem_symmetricCoordinateWeight_one p E L haq Wd ⟨W.1, W.2⟩ b (s b)⟩⟩
  apply SymmetricAlgebra.ι_injective Γ(X, W.1) Γ(E, W.1)
  refine hsum.trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun w _ => hs w

end HodgeAtoms
