module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility

/-!
# The top homology of a derived pullback

The comparison of the top homology of a derived pullback with the pullback of the top homology is
natural, and it turns the pullback of a map to a single module sheaf into the pullback of the map
on homology.
-/

public section

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {A : Sheaf J CommRingCat.{w}} {B : Sheaf K CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf A))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

section Formal

variable {M : Type*} [Category M] [Abelian M] [HasDerivedCategory M]

/-- The value on homology of a map to a single object is natural in the single object. -/
theorem homologyToSingleAddEquiv_comp_single {L : DerivedCategory M} (n : ℤ) (hL : L.IsLE n)
    {N N' : M} (d : L ⟶ (DerivedCategory.singleFunctor M n).obj N) (c : N ⟶ N') :
    homologyToSingleAddEquiv L n hL N' (d ≫ (DerivedCategory.singleFunctor M n).map c) =
      homologyToSingleAddEquiv L n hL N d ≫ c := by
  rw [homologyToSingleAddEquiv_apply, homologyToSingleAddEquiv_apply, Functor.map_comp,
    Category.assoc, Category.assoc]
  exact congrArg (fun z => (DerivedCategory.homologyFunctor M n).map d ≫ z)
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso M n).hom.naturality c)

/-- A map to a single object is the canonical map to the top homology followed by its value. -/
theorem homologyToSingleAddEquiv_symm_id_comp {L : DerivedCategory M} (n : ℤ) (hL : L.IsLE n)
    {N : M} (d : L ⟶ (DerivedCategory.singleFunctor M n).obj N) :
    (homologyToSingleAddEquiv L n hL _).symm (𝟙 _) ≫
        (DerivedCategory.singleFunctor M n).map (homologyToSingleAddEquiv L n hL N d) = d := by
  apply (homologyToSingleAddEquiv L n hL N).injective
  rw [homologyToSingleAddEquiv_comp_single, AddEquiv.apply_symm_apply, Category.id_comp]

variable {M₁ M₂ M₃ : Type*} [Category M₁] [Category M₂] [Category M₃] [Abelian M₁] [Abelian M₂]
  [Abelian M₃] [HasDerivedCategory M₁] [HasDerivedCategory M₂] [HasDerivedCategory M₃]

open HomologicalComplex in
/-- The comparisons of single objects for two functors and for their composite agree when the
comparisons on complexes do. -/
theorem derivedSingleCochainComparison_composition (F : M₁ ⥤ M₂) (G : M₂ ⥤ M₃) (H : M₁ ⥤ M₃)
    [F.Additive] [G.Additive] [H.Additive] (LF : DerivedCategory M₁ ⥤ DerivedCategory M₂)
    (LG : DerivedCategory M₂ ⥤ DerivedCategory M₃) (LH : DerivedCategory M₁ ⥤ DerivedCategory M₃)
    (α : DerivedCategory.Q ⋙ LF ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (β : DerivedCategory.Q ⋙ LG ⟶ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (η : DerivedCategory.Q ⋙ LH ⟶ H.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (c : LH ⟶ LF ⋙ LG) (m : H ≅ F ⋙ G)
    (hc : ∀ X : CochainComplex M₁ ℤ, c.app (DerivedCategory.Q.obj X) ≫ LG.map (α.app X) ≫
        β.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) =
      η.app X ≫ DerivedCategory.Q.map
        ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app X)) (n : ℤ) (N : M₁) :
    c.app ((DerivedCategory.singleFunctor M₁ n).obj N) ≫
        LG.map (derivedSingleCochainComparison F LF α n N) ≫
        derivedSingleCochainComparison G LG β n (F.obj N) =
      derivedSingleCochainComparison H LH η n N ≫
        (DerivedCategory.singleFunctor M₃ n).map (m.hom.app N) := by
  rw [derivedSingleCochainComparison_eq_public, derivedSingleCochainComparison_eq_public,
    derivedSingleCochainComparison_eq_public]
  let S := (CochainComplex.singleFunctor M₁ n).obj N
  let sF := (singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app N
  let sG := (singleMapHomologicalComplex G (ComplexShape.up ℤ) n).hom.app (F.obj N)
  let sH := (singleMapHomologicalComplex H (ComplexShape.up ℤ) n).hom.app N
  have hs : (NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app S ≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map sF ≫ sG =
      sH ≫ (single M₃ (ComplexShape.up ℤ) n).map (m.hom.app N) := by
    apply HomologicalComplex.to_single_hom_ext
    simp [S, sF, sG, sH]
    rw [single_map_f_self, Iso.inv_hom_id_assoc]
    have h := congrArg (fun z => z ≫ (singleObjXSelf (ComplexShape.up ℤ) n (G.obj (F.obj N))).inv)
      (m.hom.naturality (singleObjXSelf (ComplexShape.up ℤ) n N).hom)
    simp only [Functor.comp_map, Category.assoc] at h
    exact h.symm
  have hβ : LG.map (DerivedCategory.Q.map sF) ≫
        β.app ((single M₂ (ComplexShape.up ℤ) n).obj (F.obj N)) =
      β.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S) ≫
        DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map sF) :=
    β.naturality sF
  calc _ = (c.app (DerivedCategory.Q.obj S) ≫ LG.map (α.app S) ≫
          β.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj S)) ≫
          DerivedCategory.Q.map ((G.mapHomologicalComplex (ComplexShape.up ℤ)).map sF) ≫
          DerivedCategory.Q.map sG := by
        refine (congrArg (fun z => c.app (DerivedCategory.Q.obj S) ≫ z ≫
          β.app ((single M₂ (ComplexShape.up ℤ) n).obj (F.obj N)) ≫ DerivedCategory.Q.map sG)
          (CategoryTheory.Functor.map_comp LG (α.app S) (DerivedCategory.Q.map sF))).trans ?_
        have h := congrArg (fun z => c.app (DerivedCategory.Q.obj S) ≫ LG.map (α.app S) ≫ z ≫
          DerivedCategory.Q.map sG) hβ
        simp only [Category.assoc] at h ⊢
        exact h
    _ = η.app S ≫ DerivedCategory.Q.map ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app
          S ≫ (G.mapHomologicalComplex (ComplexShape.up ℤ)).map sF ≫ sG) := by
        rw [hc S, Category.assoc]
        exact congrArg (fun z => η.app S ≫ z) (by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp])
    _ = _ := by
        rw [hs, CategoryTheory.Functor.map_comp]
        exact (Category.assoc _ _ _).symm

open HomologicalComplex in
/-- The comparisons of single objects for two functors related by an isomorphism agree when the
comparisons on complexes do. -/
theorem derivedSingleCochainComparison_iso (F F' : M₁ ⥤ M₂) [F.Additive] [F'.Additive]
    (L L' : DerivedCategory M₁ ⥤ DerivedCategory M₂)
    (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (α' : DerivedCategory.Q ⋙ L' ⟶ F'.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (c : L ⟶ L') (m : F ≅ F')
    (hc : ∀ X : CochainComplex M₁ ℤ, c.app (DerivedCategory.Q.obj X) ≫ α'.app X =
      α.app X ≫ DerivedCategory.Q.map
        ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app X)) (n : ℤ) (N : M₁) :
    c.app ((DerivedCategory.singleFunctor M₁ n).obj N) ≫
        derivedSingleCochainComparison F' L' α' n N =
      derivedSingleCochainComparison F L α n N ≫
        (DerivedCategory.singleFunctor M₂ n).map (m.hom.app N) := by
  rw [derivedSingleCochainComparison_eq_public, derivedSingleCochainComparison_eq_public]
  let S := (CochainComplex.singleFunctor M₁ n).obj N
  let sF := (singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app N
  let sF' := (singleMapHomologicalComplex F' (ComplexShape.up ℤ) n).hom.app N
  have hs : (NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app S ≫ sF' =
      sF ≫ (single M₂ (ComplexShape.up ℤ) n).map (m.hom.app N) := by
    apply HomologicalComplex.to_single_hom_ext
    simp [S, sF, sF']
    rw [single_map_f_self, Iso.inv_hom_id_assoc]
    have h := congrArg (fun z => z ≫ (singleObjXSelf (ComplexShape.up ℤ) n (F'.obj N)).inv)
      (m.hom.naturality (singleObjXSelf (ComplexShape.up ℤ) n N).hom)
    simp only [Category.assoc] at h
    exact h.symm
  calc _ = (c.app (DerivedCategory.Q.obj S) ≫ α'.app S) ≫ DerivedCategory.Q.map sF' :=
        (Category.assoc _ _ _).symm
    _ = α.app S ≫ DerivedCategory.Q.map ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app
          S ≫ sF') := by
        rw [hc S, Category.assoc]
        exact congrArg (fun z => α.app S ≫ z) (CategoryTheory.Functor.map_comp _ _ _).symm
    _ = _ := by
        rw [hs, CategoryTheory.Functor.map_comp]
        exact (Category.assoc _ _ _).symm

/-- The formal step for the comparison with a composite. -/
private theorem composite_paste {V : Type*} [Category V] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : V}
    (c : X₀ ⟶ X₁) (m : X₁ ⟶ X₃) (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (z : X₃ ⟶ X₄) (q : X₀ ⟶ X₅)
    (c' : X₅ ⟶ X₂) (s : X₅ ⟶ X₆) (t : X₆ ⟶ X₄) (hm : m = a ≫ b)
    (h₂ : (q ≫ c') ≫ b ≫ z = (c ≫ a) ≫ b ≫ z) (h₃ : q ≫ c' ≫ b ≫ z = q ≫ s ≫ t) :
    c ≫ m ≫ z = (q ≫ s) ≫ t := by
  subst hm
  simp only [Category.assoc] at h₂ ⊢
  rw [← h₂, h₃]

end Formal

/-- The comparison of the pullback of a single module sheaf is natural in the sheaf. -/
theorem singleComparison_naturality (f : Sheaf.RingedToposMorphism A B) (n : ℤ)
    {N N' : SheafOfModules.{w} (ringCatSheaf A)} (c : N ⟶ N') :
    (ringedToposTotalLeftPullback A B f).map ((DerivedCategory.singleFunctor _ n).map c) ≫
        ringedToposSinglePullbackComparison f n N' =
      ringedToposSinglePullbackComparison f n N ≫
        (DerivedCategory.singleFunctor _ n).map ((modulePullback A B f).map c) := by
  letI : (modulePullback A B f).Additive := (modulePullback_preserves_kflat_and_quasi_iso A B f).choose
  exact derivedSingleCochainComparison_naturality_public (modulePullback A B f)
    (ringedToposTotalLeftPullback A B f) (ringedToposPullbackCochainComparison A B f) n c

/-- The value on the top homology of the pullback of a map `d` to a single module sheaf is the
pullback of the value of `d`. -/
theorem homologyToSingleAddEquiv_pullback (f : Sheaf.RingedToposMorphism A B)
    {L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf A))} (n : ℤ) (hL : L.IsLE n)
    (hF : ((ringedToposTotalLeftPullback A B f).obj L).IsLE n)
    {N : SheafOfModules.{w} (ringCatSheaf A)} (d : L ⟶ (DerivedCategory.singleFunctor _ n).obj N) :
    homologyToSingleAddEquiv ((ringedToposTotalLeftPullback A B f).obj L) n hF _
        ((ringedToposTotalLeftPullback A B f).map d ≫ ringedToposSinglePullbackComparison f n N) =
      (derivedPullbackTopHomologyIso f L n hL).hom ≫
        (modulePullback A B f).map (homologyToSingleAddEquiv L n hL N d) := by
  have h₁ : (ringedToposTotalLeftPullback A B f).map d ≫ ringedToposSinglePullbackComparison f n N =
      ((ringedToposTotalLeftPullback A B f).map ((homologyToSingleAddEquiv L n hL _).symm (𝟙 _)) ≫
        ringedToposSinglePullbackComparison f n _) ≫ (DerivedCategory.singleFunctor _ n).map
          ((modulePullback A B f).map (homologyToSingleAddEquiv L n hL N d)) := by
    conv_lhs => rw [← homologyToSingleAddEquiv_symm_id_comp n hL d]
    rw [CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg _ (singleComparison_naturality f n _)
  rw [h₁, homologyToSingleAddEquiv_comp_single]
  exact congrArg (fun z => z ≫ (modulePullback A B f).map (homologyToSingleAddEquiv L n hL N d))
    ((derivedPullbackTopHomologyIso_def f L n hL).trans
      (derivedPullbackTopHomologyMap_def f L n hL hF)).symm

/-- The comparison of the top homology of a derived pullback is natural. -/
theorem derivedPullbackTopHomologyIso_naturality (f : Sheaf.RingedToposMorphism A B)
    {L L' : DerivedCategory (SheafOfModules.{w} (ringCatSheaf A))} (φ : L ⟶ L') (n : ℤ)
    (hL : L.IsLE n) (hL' : L'.IsLE n) :
    (DerivedCategory.homologyFunctor _ n).map ((ringedToposTotalLeftPullback A B f).map φ) ≫
        (derivedPullbackTopHomologyIso f L' n hL').hom =
      (derivedPullbackTopHomologyIso f L n hL).hom ≫
        (modulePullback A B f).map ((DerivedCategory.homologyFunctor _ n).map φ) := by
  have hF := (derivedPullbackTopHomology_isIso f L n hL).choose
  have hF' := (derivedPullbackTopHomology_isIso f L' n hL').choose
  have h₁ := homologyToSingleAddEquiv_pullback f n hL' hF'
    ((homologyToSingleAddEquiv L' n hL' _).symm (𝟙 _))
  rw [AddEquiv.apply_symm_apply, CategoryTheory.Functor.map_id, Category.comp_id] at h₁
  have h₂ := homologyToSingleAddEquiv_pullback f n hL hF
    (φ ≫ (homologyToSingleAddEquiv L' n hL' _).symm (𝟙 _))
  rw [homologyToSingleAddEquiv_comp hL' hL, AddEquiv.apply_symm_apply, Category.comp_id,
    CategoryTheory.Functor.map_comp, Category.assoc,
    homologyToSingleAddEquiv_comp hF' hF, h₁] at h₂
  exact h₂

/-- The comparison of the top homology of derived pullbacks is compatible with composition. -/
theorem derivedPullbackTopHomologyIso_composition {E₀ : Type w} [SmallCategory.{w} E₀]
    {H : GrothendieckTopology E₀} {E : Sheaf H CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf E))]
    (f : Sheaf.RingedToposMorphism A B) (g : Sheaf.RingedToposMorphism B E)
    {L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf A))} (n : ℤ) (hL : L.IsLE n)
    (hF : ((ringedToposTotalLeftPullback A B f).obj L).IsLE n) :
    letI : (modulePullback A B f).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso A B f).choose
    letI : ((modulePullback A B f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso A B f).choose_spec.2
    letI : (modulePullback B E g).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso B E g).choose
    letI : ((modulePullback B E g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso B E g).choose_spec.2
    letI : (modulePullback A E (RingedToposMorphism.comp f g)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso A E (RingedToposMorphism.comp f g)).choose
    letI : ((modulePullback A E (RingedToposMorphism.comp f g)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso A E (RingedToposMorphism.comp f g)).choose_spec.2
    (DerivedCategory.homologyFunctor _ n).map
          ((totalPullbackCompositionComparison f g).hom.app L) ≫
        (derivedPullbackTopHomologyIso g _ n hF).hom ≫
        (modulePullback B E g).map (derivedPullbackTopHomologyIso f L n hL).hom =
      (derivedPullbackTopHomologyIso (RingedToposMorphism.comp f g) L n hL).hom ≫
        (modulePullbackCompIso f g).hom.app ((DerivedCategory.homologyFunctor _ n).obj L) := by
  letI : (modulePullback A B f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso A B f).choose
  letI : ((modulePullback A B f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso A B f).choose_spec.2
  letI : (modulePullback B E g).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso B E g).choose
  letI : ((modulePullback B E g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso B E g).choose_spec.2
  letI : (modulePullback A E (RingedToposMorphism.comp f g)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso A E (RingedToposMorphism.comp f g)).choose
  letI : ((modulePullback A E (RingedToposMorphism.comp f g)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso A E (RingedToposMorphism.comp f g)).choose_spec.2
  let V := (DerivedCategory.homologyFunctor _ n).obj L
  let q := (homologyToSingleAddEquiv L n hL V).symm (𝟙 V)
  have hG := (derivedPullbackTopHomology_isIso g _ n hF).choose
  have hFG := (derivedPullbackTopHomology_isIso (RingedToposMorphism.comp f g) L n hL).choose
  have e₁ : (derivedPullbackTopHomologyIso f L n hL).hom =
      homologyToSingleAddEquiv _ n hF _ ((ringedToposTotalLeftPullback A B f).map q ≫
        ringedToposSinglePullbackComparison f n V) :=
    (derivedPullbackTopHomologyIso_def f L n hL).trans (derivedPullbackTopHomologyMap_def f L n hL hF)
  have e₂ : (derivedPullbackTopHomologyIso (RingedToposMorphism.comp f g) L n hL).hom =
      homologyToSingleAddEquiv _ n hFG _
        ((ringedToposTotalLeftPullback A E (RingedToposMorphism.comp f g)).map q ≫
          ringedToposSinglePullbackComparison (RingedToposMorphism.comp f g) n V) :=
    (derivedPullbackTopHomologyIso_def _ L n hL).trans (derivedPullbackTopHomologyMap_def _ L n hL hFG)
  have hs := derivedSingleCochainComparison_composition (modulePullback A B f) (modulePullback B E g)
    (modulePullback A E (RingedToposMorphism.comp f g)) _ _ _
    (ringedToposPullbackCochainComparison A B f) (ringedToposPullbackCochainComparison B E g)
    (ringedToposPullbackCochainComparison A E (RingedToposMorphism.comp f g))
    (totalPullbackCompositionComparison f g).hom (modulePullbackCompIso f g)
    (ringedToposCochainComparison_comp f g) n V
  have hn := (totalPullbackCompositionComparison f g).hom.naturality q
  rw [e₁, e₂]
  refine (congrArg (fun z => (DerivedCategory.homologyFunctor _ n).map
    ((totalPullbackCompositionComparison f g).hom.app L) ≫ z)
      (homologyToSingleAddEquiv_pullback g n hF hG _).symm).trans
    (Eq.trans ?_ (homologyToSingleAddEquiv_comp_single n hFG _ _))
  refine (homologyToSingleAddEquiv_comp hG hFG _ _ _).symm.trans
    (congrArg (homologyToSingleAddEquiv _ n hFG _) ?_)
  have h₂ := congrArg (fun z => z ≫ (ringedToposTotalLeftPullback B E g).map
    (ringedToposSinglePullbackComparison f n V) ≫ ringedToposSinglePullbackComparison g n _) hn
  have h₃ := congrArg (fun z =>
    (ringedToposTotalLeftPullback A E (RingedToposMorphism.comp f g)).map q ≫ z) hs
  exact composite_paste _ _ _ _ _ _ _ _ _ (CategoryTheory.Functor.map_comp _ _ _) h₂ h₃

/-- The comparison of the top homology of derived pullbacks is compatible with isomorphisms of
morphisms of ringed topoi. -/
theorem derivedPullbackTopHomologyIso_twoIso {f f' : Sheaf.RingedToposMorphism A B}
    (a : RingedToposMorphism.Iso f f')
    {L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf A))} (n : ℤ) (hL : L.IsLE n) :
    letI : (modulePullback A B f).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso A B f).choose
    letI : ((modulePullback A B f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso A B f).choose_spec.2
    letI : (modulePullback A B f').Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso A B f').choose
    letI : ((modulePullback A B f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso A B f').choose_spec.2
    (DerivedCategory.homologyFunctor _ n).map
          ((totalPullbackTwoMorphismComparison a).hom.app L) ≫
        (derivedPullbackTopHomologyIso f' L n hL).hom =
      (derivedPullbackTopHomologyIso f L n hL).hom ≫
        (modulePullbackTwoIso a).hom.app ((DerivedCategory.homologyFunctor _ n).obj L) := by
  letI : (modulePullback A B f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso A B f).choose
  letI : ((modulePullback A B f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso A B f).choose_spec.2
  letI : (modulePullback A B f').Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso A B f').choose
  letI : ((modulePullback A B f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso A B f').choose_spec.2
  let V := (DerivedCategory.homologyFunctor _ n).obj L
  let q := (homologyToSingleAddEquiv L n hL V).symm (𝟙 V)
  have hF := (derivedPullbackTopHomology_isIso f L n hL).choose
  have hF' := (derivedPullbackTopHomology_isIso f' L n hL).choose
  have hs := derivedSingleCochainComparison_iso (modulePullback A B f) (modulePullback A B f') _ _
    (ringedToposPullbackCochainComparison A B f) (ringedToposPullbackCochainComparison A B f')
    (totalPullbackTwoMorphismComparison a).hom (modulePullbackTwoIso.{w} a)
    (ringedToposCochainComparison_twoIso a) n V
  have hn := (totalPullbackTwoMorphismComparison a).hom.naturality q
  rw [(derivedPullbackTopHomologyIso_def f L n hL).trans (derivedPullbackTopHomologyMap_def f L n hL hF),
    (derivedPullbackTopHomologyIso_def f' L n hL).trans
      (derivedPullbackTopHomologyMap_def f' L n hL hF'), ← homologyToSingleAddEquiv_comp_single]
  refine (homologyToSingleAddEquiv_comp hF' hF _ _ _).symm.trans
    (congrArg (homologyToSingleAddEquiv _ n hF _) ?_)
  have h₂ := congrArg (fun z => z ≫ ringedToposSinglePullbackComparison f' n V) hn
  have h₃ := congrArg (fun z => (ringedToposTotalLeftPullback A B f).map q ≫ z) hs
  exact (Category.assoc _ _ _).symm.trans (h₂.symm.trans
    ((Category.assoc _ _ _).trans (h₃.trans (Category.assoc _ _ _).symm)))

end HodgeAtoms.Stack
