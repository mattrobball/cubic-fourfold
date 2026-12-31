module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.monomials
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.adjoint
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusProjectionFormula.api
public noncomputable section

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

/-- Composing a coproduct presentation with a projection isomorphism identifies
adjuncts of a normalized family with the summand inclusions. -/
theorem dmOrbitMonomialCofan {C D : Type*} [Category* C] [Category* D]
    {P : C ⥤ D} {R : D ⥤ C} (adj : P ⊣ R) {H K W : C} {I : Type}
    [HasCoproduct (fun _ : ULift.{1} I => H)] (t : I → (P.obj H ⟶ P.obj H))
    (a : H ⟶ K) (b : I → (K ⟶ W))
    (g : R.obj (P.obj H) ≅ W)
    (hc : ∃ e : (∐ fun _ : ULift.{1} I => H) ≅ W, ∀ i : I,
      Sigma.ι (fun _ : ULift.{1} I => H) ⟨i⟩ ≫ e.hom = a ≫ b i)
    (hm : ∀ i, a ≫ b i ≫ g.inv = adj.homEquiv H (P.obj H) (t i)) :
    ∃ e : (∐ fun _ : ULift.{1} I => H) ≅ R.obj (P.obj H), ∀ i : I,
      Sigma.ι (fun _ : ULift.{1} I => H) ⟨i⟩ ≫ e.hom = adj.homEquiv H (P.obj H) (t i) := by
  obtain ⟨e,he⟩ := hc
  refine ⟨e ≪≫ g.symm, fun i => ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, he, Category.assoc, hm]

set_option backward.isDefEq.respectTransparency true in
/-- Independence and expansion under a finite support hypothesis for the standard torus
projection. The source need not be quasi-coherent. -/
theorem dmOrbitStandardProjection {S : Scheme.{0}} (r : ℕ) (X : StackOver S)
    (hX : IsDeligneMumford X.X) (B H : DifferentialStackModules X.X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) H) :
    let T := splitTorusOver S (ULift.{0} (Fin r))
    let p := groupSchemeActionProjectionPseudofunctor T.X X
    let hp := groupSchemeActionProduct_isDeligneMumford T X hX
    let P := dmModulePullback p hX hp
    let I : Type := TauCeti.SplitTorus.characterGroup (Fin r)
    let t := fun i : TauCeti.SplitTorus.characterGroup (Fin r) =>
      (λ_ (P.obj H)).inv ≫ (splitTorusMonomialMultiplication X i ▷ P.obj H) ≫ (λ_ (P.obj H)).hom
    (∀ (s : Finset I) (w : I → (B ⟶ H)),
      (∑ i ∈ s, P.map (w i) ≫ t i) = 0 → ∀ i ∈ s, w i = 0) ∧
    (∀ [DecidableEq (ULift.{1} I)],
      (∀ f : B ⟶ ∐ fun _ : ULift.{1} I => H, ∃ s : Finset (ULift.{1} I),
        f = ∑ i ∈ s, (f ≫ Sigma.π (fun _ : ULift.{1} I => H) i) ≫
          Sigma.ι (fun _ : ULift.{1} I => H) i) →
      ∀ x : P.obj B ⟶ P.obj H, ∃ (s : Finset I) (w : I → (B ⟶ H)),
        x = ∑ i ∈ s, P.map (w i) ≫ t i) := by
  classical
  intro T p hp P I t
  have : P.Additive := dmModulePullback_additive p hX hp
  let R := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hp)
  let adj : P ⊣ R := dmModulePullbackAdj p hX hp
  let g : R.obj (P.obj H) ≅ groupAlgebraSheaf X.X r ⊗ H :=
    @StackProjectionFormulaData.moduleProjectionIso (groupSchemeActionProduct T.X X).X
      X.X p hX hp (groupAlgebraSheaf X.X r) (splitTorusProjectionFormula r X hX) H hH
  have hm : ∀ i : I, (λ_ H).inv ≫ (groupAlgebraCoordIncl X.X r i ▷ H) ≫ g.inv =
      adj.homEquiv H (P.obj H) (t i) := by
    dsimp only [I,g,adj,P,R,p,hp,T,t]
    have hh := splitTorus_hmon r X hX H hH
    with_reducible exact hh
  have hc := dmOrbitMonomialCofan (P:=P) (R:=R) adj (H:=H) (I:=I) t (λ_ H).inv
    (fun i => groupAlgebraCoordIncl X.X r i ▷ H) g (dmOrbitTensorCofan r X.X H) hm
  exact ⟨dmOrbitAdjointIndependent (P:=P) (R:=R) adj t hc.choose hc.choose_spec B,
    by intro dec; exact dmOrbitAdjointExpansion (P:=P) (R:=R) (B:=B) adj t hc.choose hc.choose_spec⟩

end HodgeAtoms
