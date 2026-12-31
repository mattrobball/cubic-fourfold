module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_differenceChild1
public import TauCeti.AlgebraicGeometry.Modules.Skyscraper

@[expose] public section

open AlgebraicGeometry Opposite

noncomputable section

/-- Restriction of a normalization section commutes with evaluating the two branches and taking
their residue-field difference. -/
@[blueprint "def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_nodal_branch_difference.child3"]
theorem nodalNormalizationBranchDifferenceValue_restrict
    (D Dtilde : Scheme) (nu : Dtilde ⟶ D) (q : D)
    (r₀ r₁ : Dtilde) (hr₀ : nu r₀ = q) (hr₁ : nu r₁ = q)
    (e₀ : D.residueField q ≃+* Dtilde.residueField r₀)
    (e₁ : D.residueField q ≃+* Dtilde.residueField r₁)
    {U V : D.Opens} (i : U ⟶ V) (hq : q ∈ U)
    (s : Γ((Scheme.Modules.pushforward nu).obj
      (SheafOfModules.unit Dtilde.ringCatSheaf), V)) :
    (Scheme.skyscraperResidueFieldEquiv q hq).symm
        (nodalNormalizationBranchDifferenceValue D Dtilde nu q r₀ r₁ hr₀ hr₁ e₀ e₁ hq
          (((Scheme.Modules.pushforward nu).obj
            (SheafOfModules.unit Dtilde.ringCatSheaf)).presheaf.map i.op s)) =
      (Scheme.skyscraperResidueField q).presheaf.map i.op
        ((Scheme.skyscraperResidueFieldEquiv q (i.le hq)).symm
          (nodalNormalizationBranchDifferenceValue D Dtilde nu q r₀ r₁ hr₀ hr₁ e₀ e₁
            (i.le hq) s)) := by
  have hr₀U : r₀ ∈ nu ⁻¹ᵁ U := by
    change nu r₀ ∈ U
    rw [hr₀]
    exact hq
  have hr₁U : r₁ ∈ nu ⁻¹ᵁ U := by
    change nu r₁ ∈ U
    rw [hr₁]
    exact hq
  change Dtilde.presheaf.obj
    (op ((TopologicalSpace.Opens.map nu.base).obj V)) at s
  have h₀ : Dtilde.evaluation (nu ⁻¹ᵁ U) r₀ hr₀U
      (((Scheme.Modules.pushforward nu).obj
        (SheafOfModules.unit Dtilde.ringCatSheaf)).presheaf.map i.op s) =
    Dtilde.evaluation (nu ⁻¹ᵁ V) r₀
      (((TopologicalSpace.Opens.map nu.base).map i).le hr₀U) s := by
    change Dtilde.evaluation (nu ⁻¹ᵁ U) r₀ hr₀U
        (Dtilde.presheaf.map ((TopologicalSpace.Opens.map nu.base).map i).op s) =
      Dtilde.evaluation (nu ⁻¹ᵁ V) r₀
        (((TopologicalSpace.Opens.map nu.base).map i).le hr₀U) s
    rw [AlgebraicGeometry.Scheme.evaluation, AlgebraicGeometry.Scheme.evaluation]
    rw [← CategoryTheory.ConcreteCategory.comp_apply, TopCat.Presheaf.germ_res_assoc]
  have h₁ : Dtilde.evaluation (nu ⁻¹ᵁ U) r₁ hr₁U
      (((Scheme.Modules.pushforward nu).obj
        (SheafOfModules.unit Dtilde.ringCatSheaf)).presheaf.map i.op s) =
    Dtilde.evaluation (nu ⁻¹ᵁ V) r₁
      (((TopologicalSpace.Opens.map nu.base).map i).le hr₁U) s := by
    change Dtilde.evaluation (nu ⁻¹ᵁ U) r₁ hr₁U
        (Dtilde.presheaf.map ((TopologicalSpace.Opens.map nu.base).map i).op s) =
      Dtilde.evaluation (nu ⁻¹ᵁ V) r₁
        (((TopologicalSpace.Opens.map nu.base).map i).le hr₁U) s
    rw [AlgebraicGeometry.Scheme.evaluation, AlgebraicGeometry.Scheme.evaluation]
    rw [← CategoryTheory.ConcreteCategory.comp_apply, TopCat.Presheaf.germ_res_assoc]
  simp only [nodalNormalizationBranchDifferenceValue]
  rw [h₀, h₁]
  apply (D.skyscraperResidueFieldEquiv q hq).injective
  rw [D.skyscraperResidueFieldEquiv_map q i hq]
  simp

end
