module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
import all HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory


set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
theorem seidelAbsoluteTheory
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hS : IsAlgebraicStack (schemeStack (Spec (.of ℂ))))
    (E : RelativePerfectObstructionTheory (stableMapDMRealization Y n β).toBase hM hS)
    (hArrow : IsStableMapAbsoluteObstructionArrow Y n β hM hS E) :
    ∃ (T : PrestableTheory Y n β)
      (hf : (stableMapDMRealization Y n β).toBase = T.p.vcomp T.theory.b)
      (trans : StackCotangentTransitivityForComposite T.p T.theory.b hM T.theory.hB hS
        T.theory.pot.presentation (hf ▸ E.presentation))
      (abs : StableMapAbsoluteObstructionTheory T.p T.theory.b (stableMapDMRealization Y n β).toBase
        hf hM T.theory.hB hS T.theory.pot E.presentation trans)
      (j : DerivedCategory.Q.obj E.resolution ≅ abs.homotopyFiber.fiber),
      let tr : (hf ▸ E.presentation : RelativeDmCotangentPresentation
          (T.p.vcomp T.theory.b)).cotangentObject hM hS =
          E.presentation.cotangentObject hM hS := by
        exact (fun {f f' : StackInGroupoids.Hom (stableMapDMRealization Y n β).X (schemeStack (Spec (.of ℂ)))}
          (e : f = f') (P : RelativeDmCotangentPresentation f) =>
            show (e ▸ P : RelativeDmCotangentPresentation f').cotangentObject hM hS =
              P.cotangentObject hM hS from by cases e; rfl) hf E.presentation
      E.morphism = j.hom ≫ abs.morphism ≫ eqToHom tr := by
  unfold IsStableMapAbsoluteObstructionArrow at hArrow
  obtain ⟨e, h⟩ := hArrow
  rw [show e = rfl from rfl] at h
  change stableMapUniversalSquareWith Y n β (some _) at h
  rw [stableMapUniversalSquareWith_eq] at h
  rcases h with ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, b, ib, ip, iq, hData⟩
  rcases hData with ⟨hiM, hiB, hiC, hDM, hB, hC, hFaith, hRepP, hRepQ, hFamily, hComp, hP⟩
  obtain ⟨D,hf,trans,abs,j,_,hm⟩ := hP
  let T : PrestableTheory Y n β := {
    B := (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X
    C := (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
    p := p
    q := q
    theory := D
    universal := by
      intro U hU
      rw [stableMapUniversalSquareWith_eq]
      exact ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, b, ib, ip, iq,
        hiM, hiB, hiC, hDM, hB, hC, hFaith, hRepP, hRepQ, hFamily, hComp, hU⟩ }
  exact ⟨T,hf,trans,abs,j,hm⟩
end HodgeAtoms
