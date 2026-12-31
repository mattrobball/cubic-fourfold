module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.restrictShift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.exactSingle

public section

open CategoryTheory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The shift by one twice does not depend on the way the degrees in the middle are written. -/
theorem shiftedSingleMap_twice {A : Type u} [CommRing A] {M N : ModuleCat.{u} A}
    {a b a₁ a₂ b₁ b₂ a' b' : ℤ} (ha₁ : 1 + a₁ = a) (hb₁ : 1 + b₁ = b) (ha₁' : 1 + a' = a₁)
    (hb₁' : 1 + b' = b₁) (ha₂ : 1 + a₂ = a) (hb₂ : 1 + b₂ = b) (ha₂' : 1 + a' = a₂)
    (hb₂' : 1 + b' = b₂)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) a).obj M ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) b).obj N) :
    shiftedSingleMap ha₁' hb₁' (shiftedSingleMap ha₁ hb₁ σ) =
      shiftedSingleMap ha₂' hb₂' (shiftedSingleMap ha₂ hb₂ σ) := by
  obtain rfl : a₁ = a₂ := by omega
  obtain rfl : b₁ = b₂ := by omega
  rfl

/-- The shift by one of the composite of a map over a quotient ring and a shifted map. -/
theorem shiftedSingleMap_snoc_chain {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    {M M' N : ModuleCat.{u} A} {P P' : ModuleCat.{u} B} (β : M ⟶ (ModuleCat.restrictScalars.{u} φ).obj P)
    (γ : (ModuleCat.restrictScalars.{u} φ).obj P' ⟶ M') {a b c d d' a' b' c' : ℤ}
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} B) a).obj P ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} B) b).obj P')
    (τ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) a).obj M' ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) c).obj N)
    (h₁ : 1 + b = a) (h₂ : 1 + d = c) (h₃ : 1 + a' = a) (h₄ : 1 + d' = d) (h₅ : 1 + b' = b)
    (h₆ : 1 + c' = c) (h₇ : 1 + b' = a') (h₈ : 1 + d' = c') (h₉ : 1 + a' = a) (h₁₀ : 1 + b' = b) :
    shiftedSingleMap h₃ h₄ ((DerivedCategory.singleFunctor (ModuleCat.{u} A) a).map β ≫
        (((ModuleCat.restrictScalars.{u} φ).mapDerivedCategorySingleFunctor a).inv.app P ≫
          (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.map σ ≫
          ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategorySingleFunctor b).hom.app P') ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) b).map γ ≫ shiftedSingleMap h₁ h₂ τ) =
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) a').map β ≫
        ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategorySingleFunctor a').inv.app P ≫
          (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.map (shiftedSingleMap h₉ h₁₀ σ) ≫
          ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategorySingleFunctor b').hom.app P' ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) b').map γ ≫
        shiftedSingleMap h₇ h₈ (shiftedSingleMap h₃ h₆ τ) := by
  rw [shiftedSingleMap_comp _ h₃, shiftedSingleMap_comp _ h₅, shiftedSingleMap_comp _ h₅,
    shiftedSingleMap_single, shiftedSingleMap_single, ← shiftedSingleMap_restrictScalars,
    shiftedSingleMap_twice h₁ h₂ h₅ h₄ h₃ h₆ h₇ h₈]
  simp only [Category.assoc]

/-- The composite of a map over a quotient ring and a shifted map, on maps of complexes. -/
theorem Q_map_snoc_chain {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    {M M' N : ModuleCat.{u} A} {P P' : ModuleCat.{u} B} {a b c d : ℤ}
    {K K' : CochainComplex (ModuleCat.{u} A) ℤ} {L : CochainComplex (ModuleCat.{u} B) ℤ}
    (x : K ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) a).obj M)
    (y : L ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} B) a).obj P)
    (q : L ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} B) b).obj P')
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} B) a).obj P ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} B) b).obj P')
    (hσ : DerivedCategory.Q.map y ≫ σ = DerivedCategory.Q.map q)
    (z : K' ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) a).obj M')
    (w : K' ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) c).obj N)
    (τ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) a).obj M' ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) c).obj N)
    (hτ : DerivedCategory.Q.map z ≫ τ = DerivedCategory.Q.map w)
    (π : K ⟶ ((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj L)
    (δ : K ⟶ K'⟦(1 : ℤ)⟧)
    (β : M ⟶ (ModuleCat.restrictScalars.{u} φ).obj P)
    (γ : (ModuleCat.restrictScalars.{u} φ).obj P' ⟶ M')
    (hπ : π ≫ ((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).map y ≫
        (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.restrictScalars.{u} φ)
          (ComplexShape.up ℤ) a).hom.app P =
      x ≫ (CochainComplex.singleFunctor (ModuleCat.{u} A) a).map β)
    (h₁ : 1 + b = a) (h₂ : 1 + d = c) (h₁' : 1 + b = a) (h₂' : 1 + d = c)
    (hπ' : π ≫ ((ModuleCat.restrictScalars.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).map q ≫
        (HomologicalComplex.singleMapHomologicalComplex (ModuleCat.restrictScalars.{u} φ)
          (ComplexShape.up ℤ) b).hom.app P' ≫
        (CochainComplex.singleFunctor (ModuleCat.{u} A) b).map γ =
      δ ≫ z⟦(1 : ℤ)⟧' ≫
        ((CochainComplex.singleFunctors (ModuleCat.{u} A)).shiftIso 1 b a h₁).hom.app M') :
    DerivedCategory.Q.map x ≫ ((DerivedCategory.singleFunctor (ModuleCat.{u} A) a).map β ≫
        (((ModuleCat.restrictScalars.{u} φ).mapDerivedCategorySingleFunctor a).inv.app P ≫
          (ModuleCat.restrictScalars.{u} φ).mapDerivedCategory.map σ ≫
          ((ModuleCat.restrictScalars.{u} φ).mapDerivedCategorySingleFunctor b).hom.app P') ≫
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) b).map γ ≫ shiftedSingleMap h₁' h₂' τ) =
      DerivedCategory.Q.map (δ ≫ w⟦(1 : ℤ)⟧' ≫
        ((CochainComplex.singleFunctors (ModuleCat.{u} A)).shiftIso 1 d c h₂).hom.app N) := by
  have h1 := mapDerivedCategory_single_comp (ModuleCat.restrictScalars.{u} φ) y q σ hσ
  have h2 := Q_map_shift_comp_shiftedSingleMap h₁ h₂ K' z w τ hτ
  have eβ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) a).map β =
    DerivedCategory.Q.map ((CochainComplex.singleFunctor (ModuleCat.{u} A) a).map β) := rfl
  have eγ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) b).map γ =
    DerivedCategory.Q.map ((CochainComplex.singleFunctor (ModuleCat.{u} A) b).map γ) := rfl
  have s1 : DerivedCategory.Q.map x ≫ (DerivedCategory.singleFunctor (ModuleCat.{u} A) a).map β =
      DerivedCategory.Q.map π ≫ DerivedCategory.Q.map (_ ≫ _) :=
    (congrArg (DerivedCategory.Q.map x ≫ ·) eβ).trans (((DerivedCategory.Q.map_comp _ _).symm.trans
      (congrArg DerivedCategory.Q.map hπ.symm)).trans (DerivedCategory.Q.map_comp _ _))
  have s2 : DerivedCategory.Q.map π ≫ DerivedCategory.Q.map (_ ≫ _) ≫
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) b).map γ =
      DerivedCategory.Q.map δ ≫ DerivedCategory.Q.map (_ ≫ _) :=
    (congrArg (fun t => DerivedCategory.Q.map π ≫ DerivedCategory.Q.map _ ≫ t) eγ).trans
      (((congrArg (DerivedCategory.Q.map π ≫ ·) (DerivedCategory.Q.map_comp _ _).symm).trans
        (DerivedCategory.Q.map_comp _ _).symm).trans ((congrArg DerivedCategory.Q.map
          ((congrArg (π ≫ ·) (Category.assoc _ _ _)).trans hπ')).trans (DerivedCategory.Q.map_comp _ _)))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) s1).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (DerivedCategory.Q.map π ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1))).trans ?_)
  refine ((congrArg (DerivedCategory.Q.map π ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) s2))).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (DerivedCategory.Q.map δ ≫ ·) h2).trans
    (DerivedCategory.Q.map_comp _ _).symm)

end HodgeAtoms
