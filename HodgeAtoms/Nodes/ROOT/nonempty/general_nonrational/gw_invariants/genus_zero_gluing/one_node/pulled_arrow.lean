module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex.etale_dual.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_composite_test_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_composite
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_pullback
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] _root_.Child1
attribute [local irreducible] instCategoryDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
open CategoryTheory.MonoidalCategory CategoryTheory.Sheaf
attribute [local irreducible] modulePullback unboundedTotalDirectImage
set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "Modules" X => DifferentialStackModules X

/-- A presentation identified with the trace composite on fixed atlases gives a family
obstruction arrow. -/
theorem isMapObstructionArrow_of_iso
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    {M U B C : StackInGroupoids.{0}} (p : StackInGroupoids.Hom M B)
    (q : StackInGroupoids.Hom C B) (π : StackInGroupoids.Hom U M)
    (ρ : StackInGroupoids.Hom U C)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (ρ.vcomp q))
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom U (schemeStack Y))
    (eF : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      (F.vcomp (schemeStackMap y)) (ρ.vcomp h))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    (htr : IsNormalizedSchemeTraceFamily tr)
    (a : SmoothAtlas B.toSchPseudofunctor) (a' : SmoothAtlas C.toSchPseudofunctor)
    (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor)
    (hd : CotangentMorphismDescentOnSquare y p q π ρ e hM hU hB hC (SDM Y) (SDM S)
      hρ h F eF system hc) {D : DerivedCategory (Modules M)} :
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1
    let A := (DerivedCategory.singleFunctor (Modules U) 0).obj
      ((modulePullback _ _ (inducedEtaleRingedToposMorphism F (SDM Y) hU)).obj Ω)
    let traceData := (system.descent π hU hM hc).data
    let H := (DerivedCategory.singleFunctor (Modules U) (-1)).obj
      traceData.line
    let E := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj (A ⊗ H)
    let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hM hB a
    let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC a'
    let c := (RelativeDmCotangentDescent hM hU hB hC p ρ π q e I I').val
    ∀ (hbc : IsIso c) (hproj : IsIso ((canonicalProjectionMorphism
        (structureSheafCommRing M.toSchPseudofunctor) (structureSheafCommRing U.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism π hM hU)).1 H (I.cotangentObject hM hB))),
        let φ := @universalCotangentMorphismComposite U M π hU hM A H
          (I'.cotangentObject hU hC) (I.cotangentObject hM hB)
          (smoothTargetRelativeDifferential y (SDM Y) (SDM S)
            aS hU hC ρ hρ a' h F eF).val
          c hbc
          (@NodalTraceData.trace U M π hU hM tr traceData ≫
            (etaleDerivedTensorUnitIso M).inv)
          hproj
        ∀ (ψ : D ⟶ I.cotangentObject hM hB) (j : D ≅ E),
          PerfectAmplitudeComplex M hM E → j.hom ≫ φ = ψ ≫ 𝟙 _ →
          IsMapObstructionArrow y p q π ρ e hM hB h F I ψ := by
  intro Ω A traceData H E I I' c hbc hproj φ ψ j hp he
  have hs := (cotangentMorphismDescentOnSquare_iff ..).mp hd
  have hiso := EtaleSingleDualComparison.nonempty_iso_relativeMapObstructionComplex _ _ _ _ _ _ _ _
    hs.1
  exact (isMapObstructionArrow_iff y p q π ρ e hM hB h F I ψ).mpr
    ⟨hU, hC, hρ, eF, tr, system, hc, a, a', aS, htr,
      nodalTraceCompositeTestCompatibility π p hU hM hB hc system,
      (stableMapObstructionComplexWith_iff y p q π ρ e hM hU hB hC hρ h F eF
        system hc (fun condition => condition a a' aS)
        (fun _ J E' ξ => ∃ (hP : I = J) (k : D ≅ E'),
          k.hom ≫ ξ = ψ ≫ eqToHom (congrArg (fun R => R.cotangentObject hM hB) hP))).mpr
        ⟨hd, hiso, hp, hbc, hproj, rfl, j, he⟩⟩

/-- Composition of the source comparison and the comparison of pulled arrows. -/
theorem pullbackArrow_comp_iso {C D : Type*} [Category* C] [Category* D]
    (G : C ⥤ D) {X A K L : C} {B N : D} (φ : X ⟶ K) {f : A ⟶ L} {g : B ⟶ N}
    {u : K ⟶ L} {v : G.obj L ⟶ N} {w : G.obj K ⟶ N} {z : N ⟶ N}
    (e : X ≅ A) (ε : G.obj A ≅ B)
    (he : e.hom ≫ f = φ ≫ u) (hε : ε.hom ≫ g = G.map f ≫ v)
    (ht : G.map u ≫ v = w ≫ z) :
    (G.mapIso e ≪≫ ε).hom ≫ g = (G.map φ ≫ w) ≫ z := by
  rw [Iso.trans_hom, Category.assoc, hε, Functor.mapIso_hom, ← G.map_comp_assoc, he,
    G.map_comp, Category.assoc, ht, Category.assoc]

/-- A cartesian comparison of universal curves transports the obstruction arrow by
the cotangent comparison, provided the new square admits cotangent descent. -/
theorem isMapObstructionArrow_pullback {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    {M₁ M₂ B₁ B₂ C₁ C₂ U₁ U₂ : StackInGroupoids.{0}}
    (hM₁ : IsDeligneMumford M₁) (hM₂ : IsDeligneMumford M₂)
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (hB₁ : IsAlgebraicStack B₁) (hB₂ : IsAlgebraicStack B₂)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (p₁ : StackInGroupoids.Hom M₁ B₁) (q₁ : StackInGroupoids.Hom C₁ B₁)
    (π₁ : StackInGroupoids.Hom U₁ M₁) (ρ₁ : StackInGroupoids.Hom U₁ C₁)
    (e₁ : Cell(U₁, B₁; π₁ ≫ p₁, ρ₁ ≫ q₁))
    (p₂ : StackInGroupoids.Hom M₂ B₂) (q₂ : StackInGroupoids.Hom C₂ B₂)
    (π₂ : StackInGroupoids.Hom U₂ M₂) (ρ₂ : StackInGroupoids.Hom U₂ C₂)
    (e₂ : Cell(U₂, B₂; π₂ ≫ p₂, ρ₂ ≫ q₂))
    (τ : StackInGroupoids.Hom M₂ M₁) (θ : StackInGroupoids.Hom U₂ U₁)
    (i : StackInGroupoids.Hom B₂ B₁) (iC : StackInGroupoids.Hom C₂ C₁)
    (sq : TwoCartesianSquareAt (Y := U₂.toSchPseudofunctor) π₁ τ θ π₂)
    (c : Cell(M₂, B₁; τ ≫ p₁, p₂ ≫ i)) (eC : Cell(C₂, B₁; iC ≫ q₁, q₂ ≫ i))
    (eρ : Cell(U₂, C₁; θ ≫ ρ₁, ρ₂ ≫ iC))
    (hpt : ∀ T x,
      (p₁.app T).toFunctor.map (((cartesianSquareCell sq).hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (hρ₁ : IsRepresentableWith (fun _ _ _ => True) ρ₁)
    (hρ₂ : IsRepresentableWith (fun _ _ _ => True) ρ₂)
    (h₁ : StackInGroupoids.Hom C₁ (schemeStack S)) (F₁ : StackInGroupoids.Hom U₁ (schemeStack Y))
    (eF₁ : Cell(U₁, schemeStack S; F₁.vcomp (schemeStackMap y), ρ₁.vcomp h₁))
    (h₂ : StackInGroupoids.Hom C₂ (schemeStack S)) (F₂ : StackInGroupoids.Hom U₂ (schemeStack Y))
    (eF₂ : Cell(U₂, schemeStack S; F₂.vcomp (schemeStackMap y), ρ₂.vcomp h₂))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hh : Cell(C₂, schemeStack S; iC ≫ h₁, h₂)) (eTarget : Cell(U₂, schemeStack Y; θ ≫ F₁, F₂))
    (hc₁ : hasAffineNodalSchemeCharts π₁) (htr : IsNormalizedSchemeTraceFamily tr)
    (aB₁ : SmoothAtlas B₁.toSchPseudofunctor) (aC₁ : SmoothAtlas C₁.toSchPseudofunctor)
    (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor)
    (aB₂ : SmoothAtlas B₂.toSchPseudofunctor) (aC₂ : SmoothAtlas C₂.toSchPseudofunctor)
    (P : RelativeDmCotangentPresentation p₁) {E : DerivedCategory (DifferentialStackModules M₁)}
    (φ : E ⟶ P.cotangentObject hM₁ hB₁)
    (old : StableMapObstructionComplexWith y p₁ q₁ π₁ ρ₁ e₁ hM₁ hU₁ hB₁ hC₁ hρ₁ h₁ F₁ eF₁ system hc₁
      (fun condition => condition aB₁ aC₁ aS)
      (fun _ I E' ψ => ∃ (hP : P = I) (j : E ≅ E'),
        j.hom ≫ ψ = φ ≫ eqToHom (congrArg (fun R => R.cotangentObject hM₁ hB₁) hP)))
    (descent : ∀ hc₂, CotangentMorphismDescentOnSquare y p₂ q₂ π₂ ρ₂ e₂ hM₂ hU₂ hB₂ hC₂
      (SDM Y) (SDM S) hρ₂ h₂ F₂ eF₂ system hc₂) :
    let P₂ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p₂) hM₂ hB₂ aB₂
    IsMapObstructionArrow y p₂ q₂ π₂ ρ₂ e₂ hM₂ hB₂ h₂ F₂ P₂
      ((dmStackDerivedPullback τ hM₁ hM₂).map φ ≫
        (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i c P P₂).val) := by
  intro P₂
  exact
    let hOld := (stableMapObstructionComplexWith_iff ..).mp old
    let hDesc := hOld.1
    let hb := (cotangentMorphismDescentOnSquare_iff ..).mp hDesc
    hb.2.elim fun _ h => h.elim fun _ hbase =>
    ((universalCotangentMorphismBaseChange_iff ..).mp
      (hbase.2.1 aB₁ aC₁ aS) τ θ π₂ sq hM₂ hU₂).elim fun hc₂ _ =>
    let hY := SDM Y
    let hS := SDM S
    let hd' := descent hc₂
    let hnew := (cotangentMorphismDescentOnSquare_iff ..).mp hd'
    hOld.2.2.2.elim fun hbc₁ h => h.elim fun hproj₁ h =>
      h.elim fun hPres h => h.elim fun eE hφ =>
    hnew.2.elim fun bc h => h.elim fun proj _ =>
    let hbc₂ := bc aB₂ aC₂
    let hproj₂ := proj aB₂
    let hdiff := smoothTargetRelativeDifferential_square_iso y hY hS
      aS aS hU₁ hU₂ hC₁ hC₂
      ρ₁ hρ₁ ρ₂ hρ₂ aC₁ aC₂ h₁ h₂
      F₁ F₂ eF₁ eF₂ θ iC eρ hh eTarget
    (cotangentComposite_pullback_map y y
      hM₁ hM₂ hU₁ hU₂ hB₁ hB₂ hC₁ hC₂ p₁ q₁
      π₁ ρ₁ e₁
      p₂ q₂ π₂ ρ₂ e₂ τ θ i iC sq c
      eC eρ hpt hY hS hY hS hρ₁ hρ₂
      h₁ F₁ eF₁ h₂ F₂ eF₂ system
      hc₁ hc₂ hDesc aB₁ aC₁ aS aB₂ aC₂ aS
      hbc₁ hbc₂ hproj₁ hproj₂ hdiff).elim fun ε hε =>
    let G := dmStackDerivedPullback τ hM₁ hM₂
    let hp := perfectAmplitudeComplex_of_iso ε
      (perfectAmplitudeComplex_dmPullback τ hM₁ hM₂ hOld.2.2.1)
    let ht := relativeDmCotangentDescent_eqToHom hM₁ hM₂ hB₁ hB₂
      p₁ p₂ τ i c P _ P₂ P₂ hPres rfl
      (congrArg (fun P => P.cotangentObject hM₁ hB₁) hPres) rfl
    let j := (G.mapIso eE).trans ε
    let hcomp := pullbackArrow_comp_iso G φ eE ε hφ hε ht
    isMapObstructionArrow_of_iso y p₂ q₂ π₂ ρ₂ e₂ hM₂ hU₂ hB₂ hC₂ hρ₂ h₂ F₂ eF₂
      system hc₂ htr aB₂ aC₂ aS hd' (D := G.obj E) hbc₂ hproj₂
      (G.map φ ≫ (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i c P P₂).val)
      j hp hcomp

end HodgeAtoms.Stack
