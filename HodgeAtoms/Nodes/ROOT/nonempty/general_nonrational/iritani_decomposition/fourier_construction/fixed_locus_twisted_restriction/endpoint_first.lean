module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.parallel_path
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.parallel_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restrict_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_boundary
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_endpoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projector_all
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_first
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
Every compatible triple of spectral retracts then gives both distinguished triangles.
The comparison also intertwines the first maps of the two transitivity triangles. -/
theorem bigJFixed_endpoint_first {X Y E : StackInGroupoids.{0}} {S : Scheme.{0}}
    (h : St E ⟶ St (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack E)
    (hS : IsAlgebraicStack (schemeStack S)) (hs : IsSmoothOver ⟨E,h⟩)
    {f : St X ⟶ St E} {q : St Y ⟶ St E} {τ : St Y ⟶ St X}
    {A : RelativeDmCotangentPresentation f}
    {A' : RelativeDmCotangentPresentation (f.vcomp h)}
    (U : StackCotangentTransitivityForComposite f h hX hB hS A A')
    (ha' : A'.base = schemeStackSmoothAtlas S)
    {g₂ : St X ⟶ St X}
    (u₂ : g₂ ≫ f ≅ f ≫ 𝟙 (St E)) (c : τ ≫ f ≅ q ≫ 𝟙 (St E))
    (u : g₂ ≫ (f ≫ h) ≅ (f ≫ h) ≫ 𝟙 _) (w : τ ≫ (f ≫ h) ≅ (q ≫ h) ≫ 𝟙 _)
    (b : τ ≫ g₂ ≅ τ) (η : q ≅ q)
    (H : ∀ T x, cellAt u₂.hom T ((τ.app T).toFunctor.obj x) ≫ cellAt c.hom T x ≫
        cellAt η.hom T x = (f.app T).toFunctor.map (cellAt b.hom T x) ≫ cellAt c.hom T x)
    {U₀ V₀ : DerivedCategory (DifferentialStackModules Y)} :
    let H₀ := dmStackDerivedPullback τ hX hY
    let K := A'.cotangentObject hX hS
    let d := (dmEtaleDerivedTriangleComparison g₂ τ τ b hX hX hY).inv.app K ≫
      H₀.map (RelativeDmCotangentDescent hX hX hS hS (f ≫ h) (f ≫ h) g₂ (𝟙 _) u A' A').val
    let t := (λ_ q) ≪≫ η ≪≫ (ρ_ q).symm
    let p := inducedEtaleRingedToposMorphism τ hX hY
    letI := unboundedTotalDirectImageCommShift p
    letI : H₀.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ p).derivedAdj.leftAdjointCommShift ℤ
    let S₀ := H₀.obj (U.pullback⟦(1 : ℤ)⟧)
    ∀ {a : U₀ ⟶ V₀} {b₀ : V₀ ⟶ S₀} {j₀ : S₀ ⟶ U₀⟦(1 : ℤ)⟧}
      (_full : Triangle.mk a b₀ j₀ ∈ distTriang _)
      (r : U₀ ⟶ H₀.obj K) (l : V₀ ⟶ H₀.obj (A.cotangentObject hX hB)),
    S₀.IsGE (-1) → S₀.IsLE 0 →
    (∀ i : ℤ, 0 ≤ i → IsIso ((homologyFunctor (DifferentialStackModules Y) i).map r)) →
    b₀ = l ≫ H₀.map U.transitivity →
    j₀ ≫ r⟦(1 : ℤ)⟧' = H₀.map U.middle ≫ (H₀.commShiftIso 1).hom.app K →
    ∀ (u₀ : U₀ ⟶ U₀) (v₀ : V₀ ⟶ V₀) (k : H₀.obj K ⟶ H₀.obj K),
    u₀ ≫ a = a ≫ v₀ → u₀ ≫ r = r ≫ k → d ≫ k = 𝟙 _ →
    (∀ D : RelativeDmCotangentPresentation q,
      let δ := (RelativeDmCotangentDescent hX hY hB hB f q τ (𝟙 _) c A D).val
      let v := (dmDerivedPullbackIdentityIso Y hY).inv.app (D.cotangentObject hY hB) ≫
        (RelativeDmCotangentDescent hY hY hB hB q q (𝟙 _) (𝟙 _) t D D).val
      v₀ ≫ l ≫ δ = (l ≫ δ) ≫ v) →
    ∃ (D : RelativeDmCotangentPresentation q) (D' : RelativeDmCotangentPresentation (q ≫ h))
      (Z : StackCotangentTransitivityForComposite q h hY hB hS D D')
      (_hd : D'.base = schemeStackSmoothAtlas S)
      (y : Z.pullback ≅ Z.pullback)
      (e : H₀.obj U.pullback ≅ Z.pullback),
    let v := (dmDerivedPullbackIdentityIso Y hY).inv.app (D.cotangentObject hY hB) ≫
      (RelativeDmCotangentDescent hY hY hB hB q q (𝟙 _) (𝟙 _) t D D).val
    let g := relativeDmCotangentChangeBaseMap h _ Z.chartComparison hY hB hS
    let j := (H₀.commShiftIso 1).app U.pullback ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e
    let n := j.inv ≫ H₀.map U.middle ≫ (H₀.commShiftIso 1).hom.app K
    (𝟙 _ ≫ g = g ≫ v ∧ v ≫ Z.transitivity = Z.transitivity ≫ y.hom⟦(1 : ℤ)⟧' ∧
      y.hom⟦(1 : ℤ)⟧' ≫ Z.middle = Z.middle ≫ (𝟙 _)⟦(1 : ℤ)⟧' ∧
      y.hom⟦(1 : ℤ)⟧' ≫ n ≫ d⟦(1 : ℤ)⟧' = n) ∧
    H₀.map U.transitivity ≫ j.hom =
      (RelativeDmCotangentDescent hX hY hB hB f q τ (𝟙 _) c A D).val ≫ Z.transitivity ∧
    e.hom ≫ Z.first = H₀.map U.first ≫
      (RelativeDmCotangentDescent hX hY hS hS (f ≫ h) (q ≫ h) τ (𝟙 _) w A' D').val ∧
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
  intro H₀ K d t p S₀ a b₀ j₀ full r l hge hle hr hb hj u₀ v₀ k ha hk hd hv
  let := unboundedTotalDirectImageCommShift p
  let : H₀.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ p).derivedAdj.leftAdjointCommShift ℤ
  obtain ⟨D,D',Z,hd',y,e,he,hj',hf'⟩ := bigJFixed_tower_first h hX hY hB hS hs U ha' u₂ c u w b η H
  refine ⟨D,D',Z,hd',y,e,he,hj',hf',?_⟩
  let j := (H₀.commShiftIso 1).app U.pullback ≪≫ (shiftFunctor _ (1 : ℤ)).mapIso e
  let δ := (RelativeDmCotangentDescent hX hY hB hB f q τ (𝟙 _) c A D).val
  intro σ X₁ X₂ X₃ P₁ P₂ P₃ h₁ h₂ h₃
  refine bigJFixed_projector_all σ full r hge hle hr u₀ v₀ k d j (y.hom⟦(1 : ℤ)⟧')
    (l ≫ δ) Z.transitivity _ ha hk hd ?_ (hv D) he.2.1 ?_ P₁ P₂ P₃ h₁ h₂ h₃
  · rw [hb,Category.assoc,hj',Category.assoc]
  · rw [hj]
    exact he.2.2.2
end HodgeAtoms.Stack
