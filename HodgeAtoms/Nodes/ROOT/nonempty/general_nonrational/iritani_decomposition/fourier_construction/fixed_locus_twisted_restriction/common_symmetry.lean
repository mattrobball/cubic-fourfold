module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.common_isogeny
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.compare.api
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- After a further isogeny of the ambient torus, its action on any test
scheme agrees with a section of each independently restricted branch action. -/
theorem bigJFixed_common_symmetry {S : Scheme.{0}} {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) (Y : Over S) [ModObj T.X Y]
    (a : T ⟶ T) (ha : TauCeti.GroupScheme.IsIsogeny a)
    {n : ℕ} (b : Fin n → (T ⟶ T)) (hb : ∀ j, TauCeti.GroupScheme.IsIsogeny (b j)) :
    let A := fun ρ : T ⟶ T =>
      letI := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y
      TargetPresheafAction.ofModObj T Y
    ∃ c : T ⟶ T, TauCeti.GroupScheme.IsIsogeny c ∧
      ∀ j, ∃ d : T ⟶ T, TauCeti.GroupScheme.IsIsogeny d ∧
        ∀ (U : Over S) (g : U ⟶ T.X),
          ((A a).act U (g ≫ c.hom.hom)).hom = ((A (b j)).act U (g ≫ d.hom.hom)).hom := by
  intro A
  let r : Fin (n+1) → (T ⟶ T) := Fin.cons (α := fun _ : Fin (n+1) => T ⟶ T) a b
  have hr : ∀ j, TauCeti.GroupScheme.IsIsogeny (r j) := Fin.cases ha hb
  obtain ⟨l,_,hl⟩ := hT.exists_common_isogeny (U := fun _ => T) (fun _ => hT) r hr
  obtain ⟨c,hc,ec⟩ := hl 0
  refine ⟨c,hc,fun j => ?_⟩
  obtain ⟨d,hd,ed⟩ := hl j.succ
  refine ⟨d,hd,fun U g => ?_⟩
  have eq : c ≫ a = d ≫ b j := ec.trans ed.symm
  have aux (p q : T ⟶ T) :
      ((A q).act U (g ≫ p.hom.hom)).hom =
        ((TargetPresheafAction.ofModObj T Y).act U (g ≫ (p ≫ q).hom.hom)).hom := by
    refine (TargetPresheafAction.ofModObj_act_scalarRestriction_hom T T q Y U (g ≫ p.hom.hom)).trans ?_
    change ((TargetPresheafAction.ofModObj T Y).act U ((g ≫ p.hom.hom) ≫ q.hom.hom)).hom = _
    rw [Category.assoc]
    rfl
  rw [aux,aux,eq]
end HodgeAtoms
