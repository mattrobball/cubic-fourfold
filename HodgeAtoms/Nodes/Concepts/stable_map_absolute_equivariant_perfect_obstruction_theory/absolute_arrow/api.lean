module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import all HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
/-- Extract a witness together with its absolute arrow, retaining the universal
square on which the marking and the relative theory were chosen. -/
theorem stableMapAbsoluteArrow_of_marking
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hS : IsAlgebraicStack (schemeStack (Spec (.of ℂ))))
    {W : Type*}
    (E : W → RelativePerfectObstructionTheory (stableMapDMRealization Y n β).toBase hM hS)
    (h : stableMapUniversalSquareWith Y n β (some (fun {_B _C} g q =>
      let M := stableMapDMRealization Y n β
      let transport {f f' : StackInGroupoids.Hom M.X (schemeStack (Spec (.of ℂ)))}
          (eqn : f = f') (P : RelativeDmCotangentPresentation f) :
          (eqn ▸ P : RelativeDmCotangentPresentation f').cotangentObject hM hS =
            P.cotangentObject hM hS := by cases eqn; rfl
      ∃ (D : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3)
          M g q (TauCeti.Stack.twoFiberProduct.fst g q) (TauCeti.Stack.twoFiberProduct.snd g q)
          (twoFibreProductComm g q)
          (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β g q h F))
        (hf : M.toBase = g.vcomp D.b)
        (pF : RelativeDmCotangentPresentation M.toBase)
        (trans : StackCotangentTransitivityForComposite g D.b D.hM D.hB hS
          D.pot.presentation (hf ▸ pF))
        (abs : StableMapAbsoluteObstructionTheory g D.b M.toBase hf D.hM D.hB hS D.pot pF trans)
        (w : W) (marked : (E w).presentation = pF)
        (j : DerivedCategory.Q.obj (E w).resolution ≅ abs.homotopyFiber.fiber),
        HEq D.b (sliceToBase (prestableCurveStack n (Spec (.of ℂ)))) ∧
        (E w).morphism ≫ eqToHom (congrArg (fun A : RelativeDmCotangentPresentation M.toBase =>
          A.cotangentObject hM hS) marked) = j.hom ≫ abs.morphism ≫ eqToHom (transport hf pF)))) :
    ∃ w : W, IsStableMapAbsoluteObstructionArrow Y n β
      (M := stableMapDMRealization Y n β) hM hS (E w) := by
  rw [stableMapUniversalSquareWith_eq] at h
  obtain ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, b, ib, ip, iq,
    hiM, hiB, hiC, hDM, hB, hC, hFaith, hRepP, hRepQ, hFamily, hComp, hprop⟩ := h
  obtain ⟨D, hf, pF, trans, abs, w, marked, j, hb, hj⟩ := hprop
  subst pF
  rw [eqToHom_refl, Category.comp_id] at hj
  refine ⟨w, rfl, ?_⟩
  dsimp only [Eq.mp]
  rw [stableMapUniversalSquareWith_eq]
  exact ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, b, ib, ip, iq,
    hiM, hiB, hiC, hDM, hB, hC, hFaith, hRepP, hRepQ, hFamily, hComp,
    D, hf, trans, abs, j, hb, hj⟩

end HodgeAtoms
