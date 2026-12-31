module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_difference.child2
import HodgeAtoms.Nodes.def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_differenceChild3
import HodgeAtoms.Nodes.def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_differenceChild4
public import TauCeti.AlgebraicGeometry.Modules.Skyscraper

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace HodgeAtoms

universe u

set_option maxHeartbeats 1000000 in
/-- The ordered difference of two residue evaluations transported back along the canonical
residue-field isomorphisms, with target the residue-field skyscraper at their image. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_difference.child6"]
noncomputable def nodalNormalizationBranchDifferenceComponent
    (Y D : Scheme.{u}) (f : Y ⟶ D) (q : D) (y₀ y₁ : Y)
    (hy₀ : f y₀ = q) (hy₁ : f y₁ = q)
    (h₀ : Function.Bijective
      (((D.residueFieldCongr hy₀).inv ≫ f.residueFieldMap y₀).hom))
    (h₁ : Function.Bijective
      (((D.residueFieldCongr hy₁).inv ≫ f.residueFieldMap y₁).hom)) :
    ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)) ⟶
      D.skyscraperResidueField q := by
  classical
  let source : D.Modules :=
    (Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)
  let e₀ : D.residueField q ≃+* Y.residueField y₀ :=
    RingEquiv.ofBijective (((D.residueFieldCongr hy₀).inv ≫ f.residueFieldMap y₀).hom) h₀
  let e₁ : D.residueField q ≃+* Y.residueField y₁ :=
    RingEquiv.ofBijective (((D.residueFieldCongr hy₁).inv ≫ f.residueFieldMap y₁).hom) h₁
  let forget := Scheme.Modules.toPresheafOfModules D
  let M := forget.obj source
  let N := forget.obj (D.skyscraperResidueField q)
  let app (U : D.Opensᵒᵖ) : M.obj U ⟶ N.obj U := by
    let V := U.unop
    by_cases hq : q ∈ V
    · let value (s : M.presheaf.obj U) : D.residueField q :=
        nodalNormalizationBranchDifferenceValue D Y f q y₀ y₁ hy₀ hy₁
          e₀ e₁ hq s
      let lmap : M.obj U ⟶ N.obj U :=
        (ModuleCat.homEquiv (M := M.obj U) (N := N.obj U)).symm
        { toFun := fun s => (D.skyscraperResidueFieldEquiv q hq).symm (value s)
          map_add' := by
            intro s t
            change (D.skyscraperResidueFieldEquiv q hq).symm (value (s + t)) =
              (D.skyscraperResidueFieldEquiv q hq).symm (value s) +
                (D.skyscraperResidueFieldEquiv q hq).symm (value t)
            rw [← (D.skyscraperResidueFieldEquiv q hq).symm.map_add]
            exact congrArg (D.skyscraperResidueFieldEquiv q hq).symm
              (nodalNormalizationBranchDifferenceValue_add
                D Y f q y₀ y₁ hy₀ hy₁ e₀ e₁ hq s t)
          map_smul' := by
            intro a s
            apply (D.skyscraperResidueFieldEquiv q hq).injective
            let a' : Γ(D, V) := a
            change (D.skyscraperResidueFieldEquiv q hq)
                ((D.skyscraperResidueFieldEquiv q hq).symm (value (a • s))) =
              (D.skyscraperResidueFieldEquiv q hq)
                (a' • (D.skyscraperResidueFieldEquiv q hq).symm (value s))
            rw [D.skyscraperResidueFieldEquiv_smul q hq a',
              AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
            exact nodalNormalizationBranchDifferenceValue_smul D Y f q y₀ y₁
                hy₀ hy₁ e₀ e₁ (fun _ => rfl) (fun _ => rfl) hq a' s }
      exact lmap
    · exact 0
  let presheafHom : M ⟶ N := PresheafOfModules.Hom.mk (R := D.ringCatSheaf.obj) app (by
    intro U V i
    ext s
    change ((ModuleCat.restrictScalars ((D.ringCatSheaf.obj).map i).hom).map (app V))
        (M.map i s) = (N.map i) ((app U) s)
    rw [ModuleCat.restrictScalars.map_apply]
    let i' : V.unop ⟶ U.unop := i.unop
    by_cases hq : q ∈ V.unop
    · have hqU : q ∈ U.unop := i'.le hq
      have hi : i'.op = i := by simp [i']
      have hm : M.map i s = source.presheaf.map i'.op s := by
        rw [← hi]
        rfl
      have hn (x : N.obj U) : N.map i x =
          (D.skyscraperResidueField q).presheaf.map i'.op x := by
        rw [← hi]
        rfl
      rw [hm, hn]
      simp only [app, dite_eq_left hq, dite_eq_left hqU]
      change (D.skyscraperResidueFieldEquiv q hq).symm
          (nodalNormalizationBranchDifferenceValue D Y f q y₀ y₁
            hy₀ hy₁ e₀ e₁ hq (source.presheaf.map i'.op s)) =
        (D.skyscraperResidueField q).presheaf.map i'.op
          ((D.skyscraperResidueFieldEquiv q hqU).symm
            (nodalNormalizationBranchDifferenceValue D Y f q y₀ y₁
              hy₀ hy₁ e₀ e₁ hqU s))
      exact nodalNormalizationBranchDifferenceValue_restrict D Y f q y₀ y₁
        hy₀ hy₁ e₀ e₁ i' hq s
    · exact (D.subsingleton_skyscraperResidueField q hq).elim _ _)
  exact (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := D)).preimage presheafHom

end HodgeAtoms
