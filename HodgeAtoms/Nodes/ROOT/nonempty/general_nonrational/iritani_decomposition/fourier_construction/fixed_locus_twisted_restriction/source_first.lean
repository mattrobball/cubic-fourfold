module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.endpoint_all
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.endpoint_first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.change_base_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.first_middle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "Str" a:arg => SimplicialSpaceEtaleSite.structureSheaf a

open RelativeDmCotangentPresentationMap
local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

open CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

open CategoryTheory.Pretriangulated DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
set_option cleanup.letToHave false in
/-- Choose the comparison and loop independently of the character.
Every compatible triple of spectral retracts then gives both distinguished triangles. -/
theorem bigJFixed_source_first {X Y E : StackInGroupoids.{0}} {S : Scheme.{0}}
    (h : St E ⟶ St (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack E)
    (hS : IsAlgebraicStack (schemeStack S)) (hs : IsSmoothOver ⟨E,h⟩)
    {f : St X ⟶ St E} {q : St Y ⟶ St E} {τ : St Y ⟶ St X}
    {z : St X ⟶ St (schemeStack S)} (hz : z = f.vcomp h)
    (R : RelativePerfectObstructionTheory f hX hB)
    (J : RelativeDmCotangentPresentation z)
    (U : StackCotangentTransitivityForComposite f h hX hB hS R.presentation (hz ▸ J))
    (A : StableMapAbsoluteObstructionTheory f h z hz hX hB hS R J U)
    (ha' : J.base = schemeStackSmoothAtlas S)
    {M : DerivedCategory (DifferentialStackModules X)}
    (hm : PerfectAmplitudeComplex X hX M)
    (e₀ : M ≅ A.homotopyFiber.fiber)
    (r₀ : M ⟶ J.cotangentObject hX hS)
    (hr₀ : HEq r₀ (e₀.hom ≫ A.morphism))
    {g₂ : St X ⟶ St X}
    (u₂ : g₂ ≫ f ≅ f ≫ 𝟙 (St E)) (c : τ ≫ f ≅ q ≫ 𝟙 (St E))
    (b : τ ≫ g₂ ≅ τ) (η : q ≅ q)
    (H : ∀ T x, cellAt u₂.hom T ((τ.app T).toFunctor.obj x) ≫ cellAt c.hom T x ≫
        cellAt η.hom T x = (f.app T).toFunctor.map (cellAt b.hom T x) ≫ cellAt c.hom T x) :
    let H₀ := dmStackDerivedPullback τ hX hY
    let K := J.cotangentObject hX hS
    let U₀ := H₀.obj M
    let V₀ := H₀.obj (DerivedCategory.Q.obj R.resolution)
    let r := H₀.map r₀
    let l := H₀.map R.morphism
    let a := H₀.map (e₀.hom ≫ A.homotopyFiber.inclusion)
    let b₀ := l ≫ H₀.map U.transitivity
    let t := (λ_ q) ≪≫ η ≪≫ (ρ_ q).symm
    let p := inducedEtaleRingedToposMorphism τ hX hY
    letI := unboundedTotalDirectImageCommShift p
    letI : H₀.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ p).derivedAdj.leftAdjointCommShift ℤ
    let S₀ := H₀.obj (U.pullback⟦(1 : ℤ)⟧)
    let j₀ := H₀.map (A.homotopyFiber.out ≫ e₀.inv⟦(1 : ℤ)⟧') ≫ (H₀.commShiftIso 1).hom.app M
    ∀ (u₀ : U₀ ⟶ U₀) (v₀ : V₀ ⟶ V₀) (k d : H₀.obj K ⟶ H₀.obj K),
    u₀ ≫ a = a ≫ v₀ → u₀ ≫ r = r ≫ k → d ≫ k = 𝟙 _ →
    (∀ u : g₂ ≫ z ≅ z ≫ 𝟙 _,
      (dmEtaleDerivedTriangleComparison g₂ τ τ b hX hX hY).inv.app K ≫
        H₀.map (RelativeDmCotangentDescent hX hX hS hS z z g₂ (𝟙 _) u J J).val = d) →
    (∀ D : RelativeDmCotangentPresentation q,
      let δ := (RelativeDmCotangentDescent hX hY hB hB f q τ (𝟙 _) c R.presentation D).val
      let v := (dmDerivedPullbackIdentityIso Y hY).inv.app (D.cotangentObject hY hB) ≫
        (RelativeDmCotangentDescent hY hY hB hB q q (𝟙 _) (𝟙 _) t D D).val
      v₀ ≫ l ≫ δ = (l ≫ δ) ≫ v) →
    Triangle.mk a b₀ j₀ ∈ distTriang _ ∧
    ∃ (D : RelativeDmCotangentPresentation q) (D' : RelativeDmCotangentPresentation (q ≫ h))
      (Z : StackCotangentTransitivityForComposite q h hY hB hS D D')
      (_hd : D'.base = schemeStackSmoothAtlas S)
      (y : Z.pullback ≅ Z.pullback)
      (e : H₀.obj U.pullback ≅ Z.pullback),
    let v := (dmDerivedPullbackIdentityIso Y hY).inv.app (D.cotangentObject hY hB) ≫
      (RelativeDmCotangentDescent hY hY hB hB q q (𝟙 _) (𝟙 _) t D D).val
    let g := relativeDmCotangentChangeBaseMap h _ Z.chartComparison hY hB hS
    let j := (H₀.commShiftIso 1).app U.pullback ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e
    let n := j.inv ≫ j₀ ≫ r⟦(1 : ℤ)⟧'
    (𝟙 _ ≫ g = g ≫ v ∧ v ≫ Z.transitivity = Z.transitivity ≫ y.hom⟦(1 : ℤ)⟧' ∧
      y.hom⟦(1 : ℤ)⟧' ≫ Z.middle = Z.middle ≫ (𝟙 _)⟦(1 : ℤ)⟧' ∧
      y.hom⟦(1 : ℤ)⟧' ≫ n ≫ d⟦(1 : ℤ)⟧' = n) ∧
    H₀.map U.transitivity ≫ j.hom =
      (RelativeDmCotangentDescent hX hY hB hB f q τ (𝟙 _) c R.presentation D).val ≫ Z.transitivity ∧
    (∃ w : τ ≫ z ≅ (q ≫ h) ≫ 𝟙 _,
      let Δ := (RelativeDmCotangentDescent hX hY hS hS z (q ≫ h) τ (𝟙 _) w J D').val
      let δ := (RelativeDmCotangentDescent hX hY hB hB f q τ (𝟙 _) c R.presentation D).val
      a ≫ l ≫ δ = (r ≫ Δ) ≫ g ∧
      j₀ ≫ (r ≫ Δ)⟦(1 : ℤ)⟧' = j.hom ≫ Z.middle) ∧
    ∀ (σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (St Y))) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (St Y))))
    {X₁ X₂ X₃ : DerivedCategory (DifferentialStackModules Y)}
    (P₁ : Retract X₁ U₀) (P₂ : Retract X₂ V₀) (P₃ : Retract X₃ (H₀.obj K)),
    bigJFixed_spectral_retract (u₀ - derivedUnitAction (Z := Y) σ U₀) P₁ →
    bigJFixed_spectral_retract (v₀ - derivedUnitAction (Z := Y) σ V₀) P₂ →
    bigJFixed_spectral_retract (k - derivedUnitAction (Z := Y) σ (H₀.obj K)) P₃ →
    let x := y.hom⟦(1 : ℤ)⟧' - derivedUnitAction (Z := Y) σ (Z.pullback⟦(1 : ℤ)⟧)
    ∃ (W : DerivedCategory (DifferentialStackModules Y)) (P : Retract W S₀)
      (Q : Retract W (Z.pullback⟦(1 : ℤ)⟧)),
      b₀ ≫ P.r ≫ P.i = P₂.r ≫ P₂.i ≫ b₀ ∧
      j₀ ≫ P₁.r⟦(1 : ℤ)⟧' ≫ P₁.i⟦(1 : ℤ)⟧' = P.r ≫ P.i ≫ j₀ ∧
      bigJFixed_spectral_retract ((x ≫ x) ≫ x ≫ x) Q ∧
      b₀ ≫ j.hom ≫ Q.r ≫ Q.i = P₂.r ≫ P₂.i ≫ b₀ ≫ j.hom ∧ IsIso (P.i ≫ j.hom ≫ Q.r) ∧
      a ≫ P₂.r ≫ P₂.i = P₁.r ≫ P₁.i ≫ a ∧
      r ≫ P₃.r ≫ P₃.i = P₁.r ≫ P₁.i ≫ r ∧
      Triangle.mk (P₁.i ≫ a ≫ P₂.r) (P₂.i ≫ b₀ ≫ P.r) (P.i ≫ j₀ ≫ P₁.r⟦(1 : ℤ)⟧') ∈ distTriang _ ∧
      ∃ δ, Triangle.mk (P₁.i ≫ a ≫ P₂.r) (P₂.i ≫ b₀ ≫ j.hom ≫ Q.r) δ ∈ distTriang _ := by
  subst z
  intro H₀ K U₀ V₀ r l a b₀ t p S₀ j₀ u₀ v₀ k d ha hk hd he hv
  let := unboundedTotalDirectImageCommShift p
  let : H₀.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ p).derivedAdj.leftAdjointCommShift ℤ
  let : H₀.Additive := dmStackDerivedPullback_additive τ hX hY
  let u := (α_ g₂ f h).symm ≪≫ whiskerRightIso u₂ h ≪≫ (α_ f (𝟙 _) h) ≪≫
    whiskerLeftIso f (λ_ h) ≪≫ (ρ_ (f ≫ h)).symm
  let w := (α_ τ f h).symm ≪≫ whiskerRightIso c h ≪≫ (α_ q (𝟙 _) h) ≪≫
    whiskerLeftIso q (λ_ h) ≪≫ (ρ_ (q ≫ h)).symm
  obtain ⟨full,hj,hr⟩ := bigJFixed_source_exact A e₀ r₀ (eq_of_heq hr₀) hm hY τ
  have ht := bigJFixed_source_amplitude hX hY τ
    (bigJFixed_domain_amplitude hX hB hS f h R.presentation J U hs)
  refine ⟨full, ?_⟩
  have hd' := (congrArg (· ≫ k) (he u)).trans hd
  obtain ⟨_, htri, _⟩ := HodgeAtoms.bigJFixed_source_triangle A e₀ r₀ (eq_of_heq hr₀)
  rw [← he u, hj]
  obtain ⟨D,D',Z,hd'',y,e,h4,htr,hfirst,hσ⟩ := bigJFixed_endpoint_first h hX hY hB hS hs U ha'
    u₂ c u w b η H full r l ht.1 ht.2 hr rfl hj u₀ v₀ k ha hk hd' hv
  refine ⟨D,D',Z,hd'',y,e,h4,htr,⟨w,?_,?_⟩,hσ⟩
  · have hcb := bigJFixed_change_base_descent hX hY hB hS h τ U.chartComparison
      Z.chartComparison c w
    have h1 := ((H₀.map_comp _ _).symm.trans (congrArg (fun m => H₀.map m) htri)).trans
      (H₀.map_comp _ _)
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (fun m => m ≫ _) h1.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (fun m => r ≫ m) hcb).trans
        (Category.assoc _ _ _).symm))))
  · exact bigJFixed_first_middle H₀ U.first Z.first U.middle_eq Z.middle_eq e.hom _ hfirst
      j₀ r hj

end HodgeAtoms.Stack
