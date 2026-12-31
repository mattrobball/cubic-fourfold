module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_prestable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_localization.api
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- A geometric point supplies a marked prestable model with an equivariant
universal map for the original rank-one torus. -/
theorem bigJFixed_middle_model (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] (k : ℕ)
    (Δ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hx : Nonempty (GeometricPoint (stableMapDMRealization Y k Δ).X)) :
    let M := stableMapDMRealization Y k Δ
    ∃ (P : PrestableTheory Y k Δ) (p' : St M.X ⟶ St P.B)
      (ψ : (show St M.X ⟶ St P.B from P.p) ≅ p')
      (actM : DmStackGroupAction (G := (T).X) M.X M.toBase)
      (hi : actM.smul.vcomp p' = (groupSchemeActionProjectionPseudofunctor (T).X M).vcomp p')
      (K₀ : TwoFiberProductActionPackage (M := M) (B := P.B) (C := P.C) P.p p' P.q ψ actM hi),
      Nonempty (EquivariantDmStackMorphism (twoFibreProductStack P.p P.q) (schemeStack Y.scheme)
        ((TauCeti.Stack.twoFiberProduct.fst.{1,0} P.p P.q).vcomp M.toBase)
        (schemeStackMap Y.structureMap) P.theory.F K₀.action (schemeTargetAction T Y.over).choose) := by
  intro M
  let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  obtain ⟨actS, _, m, E, _, _, hn, _⟩ := bigJFixed_natural_theory Y k Δ hx
  obtain ⟨P,_,_,_,_,_,_,_,_,⟨p',ψ,hi,K₀,mF,_⟩,_⟩ :=
    bigJFixed_marked_prestable Y hT k Δ E hn
  exact ⟨P,p',ψ,_,hi,K₀,⟨mF⟩⟩

end HodgeAtoms.Stack
