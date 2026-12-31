module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.smooth_derived_restriction_two_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_derived_restriction_composition_public.smoothDerivedRestrictionComposition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.totalPullbackTwoMorphismComparison_cochain_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.totalPullbackCompositionComparison_cochain_app
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.restriction_composition_mate
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.restriction_composition_direct_image
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.restriction_complex_comp

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local irreducible] Sheaf.modulePullback
  Sheaf.RingedToposMorphism.comp

/-- Smooth derived restriction respects composition up to the associator of stack maps. -/
theorem smoothDerivedRestrictionComposition_assoc {W P X Z : StackInGroupoids.{u}}
    (g : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (f : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
    (hfq : IsRepresentableWith (HoldsViaSome @Smooth) (f ≫ q))
    (hgfq : IsRepresentableWith (HoldsViaSome @Smooth) (g ≫ (f ≫ q)))
    (hgf_q : IsRepresentableWith (HoldsViaSome @Smooth) ((g ≫ f) ≫ q))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hW : IsDeligneMumford W)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules P)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules W)] :
    Functor.whiskerLeft (smoothAtlasDerivedRestriction q hq hX)
        (dmDerivedPullbackCompIso f g hX hP hW).hom ≫
      Functor.whiskerRight (smoothDerivedRestrictionComposition f q hq hfq hX hP)
        (dmStackDerivedPullback g hP hW) ≫
      smoothDerivedRestrictionComposition g (f ≫ q) hfq hgfq hP hW ≫
      (smoothDerivedRestrictionTwoIso hgf_q hgfq hW (Bicategory.associator g f q)).hom =
    smoothDerivedRestrictionComposition (g ≫ f) q hq hgf_q hX hW := by
  -- Paste the comparison squares before specializing to the derived categories.
  have chase {D E V : Type (u + 2)} [Category.{u + 1} D] [Category.{u + 1} E]
      [Category.{u+1} V] (L : E ⥤ D) (Q : V ⥤ D)
      ⦃P T S H I K : V⦄ ⦃v : P ⟶ T⦄ ⦃y : T ⟶ S⦄ ⦃w : S ⟶ H⦄
      ⦃h : H ⟶ I⦄ ⦃k : I ⟶ K⦄ ⦃n : P ⟶ K⦄
      (hm : v ≫ y ≫ w ≫ h ≫ k = n)
      ⦃R : D⦄ ⦃C U : E⦄ ⦃s : R ⟶ L.obj C⦄ ⦃c : C ⟶ U⦄
      ⦃p : L.obj U ⟶ Q.obj S⦄ ⦃t : R ⟶ Q.obj T⦄
      (hc : s ≫ L.map c ≫ p = t ≫ Q.map y)
      ⦃O : D⦄ ⦃r : O ⟶ R⦄ ⦃m : O ⟶ Q.obj P⦄
      (ht : r ≫ t = m ≫ Q.map v)
      ⦃A : D⦄ ⦃B : E⦄ ⦃a : A ⟶ L.obj B⦄ ⦃b : B ⟶ C⦄
      ⦃l : A ⟶ O⦄ ⦃o : O ⟶ L.obj C⦄
      (hn : a ≫ L.map b = l ≫ o) (ho : o = r ≫ s)
      ⦃F G : E⦄ ⦃x₁ : B ⟶ G⦄ ⦃d : U ⟶ F⦄ ⦃e : F ⟶ G⦄
      (h₁ : x₁ = b ≫ c ≫ d ≫ e)
      ⦃J : D⦄ ⦃x₂ : L.obj G ⟶ J⦄ ⦃f : G ⟶ F⦄ ⦃g : L.obj F ⟶ Q.obj H⦄
      ⦃i : Q.obj I ⟶ J⦄ (h₂ : x₂ = L.map f ≫ g ≫ Q.map h ≫ i)
      ⦃N : D⦄ ⦃x₃ : J ⟶ N⦄ ⦃j : J ⟶ Q.obj I⦄ ⦃z : Q.obj K ⟶ N⦄
      (h₃ : x₃ = j ≫ Q.map k ≫ z) ⦃x₄ : A ⟶ N⦄ (h₄ : x₄ = l ≫ m ≫ Q.map n ≫ z)
      (he : e ≫ f = 𝟙 F) (hi : i ≫ j = 𝟙 (Q.obj I))
      (hg : L.map d ≫ g = p ≫ Q.map w) :
      a ≫ L.map x₁ ≫ x₂ ≫ x₃ = x₄ := by
    rw [h₁, h₂, h₃, h₄]
    have he' : L.map e ≫ L.map f = 𝟙 _ := by rw [← L.map_comp, he, L.map_id]
    simp only [L.map_comp, Category.assoc]
    rw [reassoc_of% he', reassoc_of% hi, reassoc_of% hn, ho, Category.assoc,
      reassoc_of% hg, reassoc_of% hc, reassoc_of% ht, ← hm]
    simp only [Q.map_comp, Category.assoc]
  -- Evaluate the transformations on complexes via the localization functor.
  let M := SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth)
  let _ := HasDerivedCategory.standard M
  let F := (smoothAtlasModuleRestriction q hq hX).choose
  let G := (smoothAtlasModuleRestriction (f ≫ q) hfq hP).choose
  let _ : F.Additive := (smoothAtlasModuleRestriction q hq hX).choose_spec.1
  let _ : Limits.PreservesFiniteLimits F := (smoothAtlasModuleRestriction q hq hX).choose_spec.2.1
  let _ : Limits.PreservesFiniteColimits F := (smoothAtlasModuleRestriction q hq hX).choose_spec.2.2.1
  let _ : G.Additive := (smoothAtlasModuleRestriction (f ≫ q) hfq hP).choose_spec.1
  let _ : (smoothAtlasModuleRestriction (g ≫ (f ≫ q)) hgfq hW).choose.Additive :=
    (smoothAtlasModuleRestriction (g ≫ (f ≫ q)) hgfq hW).choose_spec.1
  let _ : (smoothAtlasModuleRestriction ((g ≫ f) ≫ q) hgf_q hW).choose.Additive :=
    (smoothAtlasModuleRestriction ((g ≫ f) ≫ q) hgf_q hW).choose_spec.1
  let φ := inducedEtaleRingedToposMorphism f hX hP
  let ψ := inducedEtaleRingedToposMorphism g hP hW
  let χ := inducedEtaleRingedToposMorphism (g.vcomp f) hX hW
  let τ := etaleRingedToposCompositionIso f g hX hP hW
  let c := ComplexShape.up ℤ
  let _ : (Sheaf.modulePullback _ _ φ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  let _ : Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback _ _ φ).mapHomotopyCategory c ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ c) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose_spec.2
  let _ : (Sheaf.modulePullback _ _ ψ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ ψ).choose
  let _ : Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback _ _ ψ).mapHomotopyCategory c ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ c) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ ψ).choose_spec.2
  let _ : (Sheaf.modulePullback _ _ χ).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ χ).choose
  let _ : Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback _ _ χ).mapHomotopyCategory c ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ c) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ χ).choose_spec.2
  let _ : (Sheaf.modulePullback _ _ (φ.comp ψ)).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ (φ.comp ψ)).choose
  let _ : Functor.HasLeftDerivedFunctor
      ((Sheaf.modulePullback _ _ (φ.comp ψ)).mapHomotopyCategory c ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ c) :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ (φ.comp ψ)).choose_spec.2
  have hd := smoothRestrictionComposition_directImage g f q hq hfq hgfq hgf_q hX hP hW
  have hmod := smoothRestrictionComposition_mate g f q hq hfq hgfq hgf_q hX hP hW
    hd
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso M c)
  intro C
  let X₀ := (F.mapHomologicalComplex c).obj C
  have hc := totalPullbackCompositionComparison_cochain_app φ ψ X₀
  have ht := totalPullbackTwoMorphismComparison_cochain_app τ X₀
  have hn := ((dmDerivedPullbackCompIso f g hX hP hW).hom.naturality
    (F.mapDerivedCategoryFactors.hom.app C)).symm
  have h₁ := smoothDerivedRestrictionComposition_app_Q f q hq hfq hX hP C
  have h₂ := smoothDerivedRestrictionComposition_app_Q g (f ≫ q) hfq hgfq hP hW C
  have h₃ := smoothDerivedRestrictionTwoIso_hom_app_Q hgf_q hgfq hW (Bicategory.associator g f q) C
  have h₄ := smoothDerivedRestrictionComposition_app_Q (g ≫ f) q hq hgf_q hX hW C
  dsimp only at h₁ h₂ h₃ h₄
  have splitApp {A B : Type (u+2)} [Category.{u+1} A] [Category.{u+1} B]
      {U V W : A ⥤ B} {a : U ≅ W} {b : U ≅ V} {d : V ≅ W}
      (h : a = b ≪≫ d) (X : A) : a.hom.app X = b.hom.app X ≫ d.hom.app X := by
    rw [h, Iso.trans_hom, NatTrans.comp_app]
  have ho := splitApp (dmDerivedPullbackCompIso_eq f g hX hP hW)
    ((DerivedCategory.Q (C := DifferentialStackModules X)).obj X₀)
  let H := (smoothAtlasModuleRestriction (g ≫ (f ≫ q)) hgfq hW).choose
  let N := (smoothAtlasModuleRestriction ((g ≫ f) ≫ q) hgf_q hW).choose
  dsimp only at hmod
  let RX := structureSheafCommRing X.toSchPseudofunctor
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let RW := structureSheafCommRing W.toSchPseudofunctor
  let L := Sheaf.modulePullback RX RP φ
  let K := Sheaf.modulePullback RP RW ψ
  let U := Sheaf.modulePullback RX RW χ
  let V := Sheaf.modulePullback RX RW (φ.comp ψ)
  have hm := mapHomologicalComplex_whisker_comp
    (L := L) (K := K) (U := U) (V := V)
    (F := F) (G := G) (H := H) (N := N)
    _ _ _ _ _ _ hmod c C
  dsimp only [Functor.comp_map] at hn
  let _ : Limits.PreservesFiniteLimits G := (smoothAtlasModuleRestriction (f ≫ q) hfq hP).choose_spec.2.1
  let _ : Limits.PreservesFiniteColimits G := (smoothAtlasModuleRestriction (f ≫ q) hfq hP).choose_spec.2.2.1
  let _ : Limits.PreservesFiniteLimits H := (smoothAtlasModuleRestriction (g ≫ (f ≫ q)) hgfq hW).choose_spec.2.1
  let _ : Limits.PreservesFiniteColimits H := (smoothAtlasModuleRestriction (g ≫ (f ≫ q)) hgfq hW).choose_spec.2.2.1
  have he := Iso.inv_hom_id_app G.mapDerivedCategoryFactors C
  have hi := Iso.inv_hom_id_app H.mapDerivedCategoryFactors C
  -- Feed the cochain identity and comparison laws to the chase in stages.
  have a₀ := chase (dmStackDerivedPullback g hP hW)
    (DerivedCategory.Q (C := DifferentialStackModules W)) hm
  have a₁ := a₀ hc
  have a₂ := a₁ ht
  have a₃ := a₂ hn ho
  have a₄ := a₃ h₁
  have a₅ := a₄ h₂
  have a₆ := a₅ h₃
  have a₇ := a₆ h₄
  have a₈ := a₇ he
  have answer := a₈ hi
  refine answer ?_
  exact (Sheaf.ringedToposPullbackCochainComparison RP RW ψ).naturality _

end HodgeAtoms.Stack
