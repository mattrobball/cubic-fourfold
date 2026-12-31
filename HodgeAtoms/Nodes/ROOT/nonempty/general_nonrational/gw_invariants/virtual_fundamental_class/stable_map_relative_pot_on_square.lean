module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.satisfies_stable_map_obstruction_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.satisfies_stable_map_obstruction_theory.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.universal_stable_map_tangent_index
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_presentation_of_derived_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.universal_stable_map_lift_genus_zero_fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

/-!
# The relative perfect obstruction theory on the stable-map square

The obstruction complex, the cotangent presentation and the obstruction morphism stay variables
throughout: writing out the universal cotangent morphism of the concrete square is far too costly.
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Pull a witness out of the extra condition at one atlas triple. -/
theorem exists_stableMapObstructionComplexWith_at_atlases
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    {M U B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M) (ρ : StackInGroupoids.Hom U C)
    (e : Cell(U, B; π.vcomp p, ρ.vcomp q))
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom U (schemeStack Y))
    (eF : Cell(U, schemeStack S; F.vcomp (schemeStackMap y), ρ.vcomp h))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π)
    {extra₁ : SmoothAtlas B.toSchPseudofunctor → ∀ (I : RelativeDmCotangentPresentation p)
        (E : DerivedCategory (Modules M)), (E ⟶ I.cotangentObject hM hB) → Prop}
    {W : Type*}
    {extra₂ : W → SmoothAtlas B.toSchPseudofunctor → ∀ (I : RelativeDmCotangentPresentation p)
        (E : DerivedCategory (Modules M)), (E ⟶ I.cotangentObject hM hB) → Prop}
    (hImp : ∀ (a : SmoothAtlas B.toSchPseudofunctor) (I : RelativeDmCotangentPresentation p)
      (E : DerivedCategory (Modules M)) (φ : E ⟶ I.cotangentObject hM hB),
      Nonempty (E ≅ relativeMapObstructionComplex F π (SDM Y) hU hM
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
          (SDM S) (SDM Y)).structureMap).1) →
      extra₁ a I E φ → ∃ w, extra₂ w a I E φ)
    (hObs : StableMapObstructionComplexWith y p q π ρ e hM hU hB hC hρ h F eF system hc
      (fun condition => ∀ a a' aS, condition a a' aS) extra₁)
    (a : SmoothAtlas B.toSchPseudofunctor) (a' : SmoothAtlas C.toSchPseudofunctor)
    (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor) :
    ∃ w, StableMapObstructionComplexWith y p q π ρ e hM hU hB hC hρ h F eF system hc
      (fun condition => condition a a' aS) (extra₂ w) := by
  have h1 := (stableMapObstructionComplexWith_iff y p q π ρ e hM hU hB hC hρ h F eF system hc
    (fun condition => ∀ a a' aS, condition a a' aS) _).mp hObs
  exact (h1.2.2.2 a a' aS).elim fun hbc h2 => h2.elim fun hproj hEx =>
    (hImp a _ _ _ h1.2.1 hEx).elim fun w hw =>
      ⟨w, (stableMapObstructionComplexWith_iff y p q π ρ e hM hU hB hC hρ h F eF system hc
        (fun condition => condition a a' aS) _).mpr
        ⟨h1.1, h1.2.1, h1.2.2.1, hbc, hproj, hw⟩⟩

/-- The obstruction theory from a two-term resolution of the dual, all objects abstract. -/
private theorem exists_relativePerfectObstructionTheory_of_two_term_dual {M B : StackInGroupoids.{0}} (p : StackInGroupoids.Hom M B)
    (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B)
    {A₀ A₁ : DifferentialStackModules M} (δ : A₀ ⟶ A₁)
    (hA₀ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) A₀)
    (hA₁ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[M])) A₁)
    (K : Der[M]) (eKD : K ≅ DerivedCategory.Q.obj
      (HomologicalComplex.double δ (show (ComplexShape.up ℤ).Rel 0 1 from by decide)))
    (I : RelativeDmCotangentPresentation p) (E : Der[M])
    (hE : letI := (derivedSheafMonoidalClosed (Ret[M])).some
      Nonempty (E ≅ (ihom K).obj (𝟙_ Der[M])))
    (φ : E ⟶ I.cotangentObject hM hB)
    (h0 : IsIso ((DerivedCategory.homologyFunctor (Modules M) 0).map φ))
    (h1 : Epi ((DerivedCategory.homologyFunctor (Modules M) (-1)).map φ)) :
    ∃ (pot : RelativePerfectObstructionTheory p hM hB) (hPres : pot.presentation = I)
      (eE : DerivedCategory.Q.obj pot.resolution ≅ E),
      eE.hom ≫ φ = pot.morphism ≫
        eqToHom (congrArg (fun P => P.cotangentObject hM hB) hPres) := by
  obtain ⟨e⟩ := derivedDualIso_twoTermComplex M δ hA₀ hA₁ K eKD
  obtain ⟨hz, hf⟩ := sheafCochainDual_double_bounds M δ hA₀ hA₁
  obtain ⟨eE⟩ := hE
  let e' := e.symm ≪≫ eE.symm
  refine ⟨{ presentation := I
            resolution := _
            boundedBelow := (CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi => hz i (Or.inl hi)
            boundedAbove := (CochainComplex.isStrictlyLE_iff _ _).mpr fun i hi => hz i (Or.inr hi)
            finiteLocallyFreeMinusOne := hf (-1) le_rfl (by omega)
            finiteLocallyFreeZero := hf 0 (by omega) le_rfl
            morphism := e'.hom ≫ φ
            isoH0 := by rw [Functor.map_comp]; infer_instance
            epiHMinus1 := by rw [Functor.map_comp]; infer_instance }, rfl, e', ?_⟩
  simp

/-- The obstruction theory on the stable-map square, for an abstract presentation `I`, object `E` and
morphism `φ`. -/
theorem exists_relativePerfectObstructionTheory_on_stableMap_square (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B) (q : StackInGroupoids.Hom C B)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hU : IsDeligneMumford (twoFibreProductStack p q)) (hB : IsAlgebraicStack B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (hc : hasAffineNodalSchemeCharts (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (I : RelativeDmCotangentPresentation p) (E : Der[(stableMapDMRealization Y n β).X])
    (φ : E ⟶ I.cotangentObject hM hB)
    (hE : Nonempty (E ≅ relativeMapObstructionComplex F
      (TauCeti.Stack.twoFiberProduct.fst p q : StackInGroupoids.Hom (twoFibreProductStack p q)
        (stableMapDMRealization Y n β).X) (SDM Y.scheme) hU hM
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap Y.structureMap)
        (SDM (Spec (.of ℂ))) (SDM Y.scheme)).structureMap).1))
    (h0 : IsIso ((DerivedCategory.homologyFunctor (Modules (stableMapDMRealization Y n β).X) 0).map φ))
    (h1 : Epi ((DerivedCategory.homologyFunctor (Modules (stableMapDMRealization Y n β).X) (-1)).map φ)) :
    ∃ (pot : RelativePerfectObstructionTheory p hM hB) (hPres : pot.presentation = I)
      (eE : DerivedCategory.Q.obj pot.resolution ≅ E),
      eE.hom ≫ φ = pot.morphism ≫
        eqToHom (congrArg (fun P => P.cotangentObject hM hB) hPres) := by
  have hGeo := nodalSchemeCharts_proper_flat_fp
    (TauCeti.Stack.twoFiberProduct.fst p q : StackInGroupoids.Hom (twoFibreProductStack p q)
      (stableMapDMRealization Y n β).X) hU hM hc
  have hFib := universalStableMapLift_genusZeroFibres Y n β p q hM hU h F hF hc
  have hT := universalStableMapTangentIndex Y n β p q hM hU (SDM Y.scheme) (SDM (Spec (.of ℂ)))
    hGeo.1 hGeo.2 F hFib
  exact hT.elim fun A₀ h2 => h2.elim fun A₁ h3 => h3.elim fun δ h4 =>
    h4.2.2.1.elim fun eK =>
      exists_relativePerfectObstructionTheory_of_two_term_dual p hM hB δ h4.1 h4.2.1 _ eK I E
        (hE.map fun e => e ≪≫ eqToIso (relativeMapObstructionComplex_eq F _ _ hU hM _)) φ h0 h1

/-- The data package on one square whose base maps are strict. -/
theorem nonempty_stableMapRelativePOTData_on_square (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}} (b : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ))))
    (d : ℤ) (hd : SmoothAlgebraicStackOfDimension (⟨B, b⟩ : StackOver (Spec (.of ℂ))) d)
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B) (q : StackInGroupoids.Hom C B)
    (hp : p.vcomp b = (stableMapDMRealization Y n β).toBase)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ)))) (hq : q.vcomp b = h)
    (b' : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (eF : Cell(twoFibreProductStack p q, schemeStack (Spec (.of ℂ));
      F.vcomp (schemeStackMap Y.structureMap),
      (TauCeti.Stack.twoFiberProduct.snd p q :
        StackInGroupoids.Hom (twoFibreProductStack p q) C).vcomp h))
    (hdiag : HasSeparatedUnramifiedDiagonal p)
    (hρ : IsRepresentableWith (fun _ _ _ => True)
      (TauCeti.Stack.twoFiberProduct.snd p q :
        StackInGroupoids.Hom (twoFibreProductStack p q) C))
    (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (hNorm : IsNormalizedSchemeTraceFamily tr)
    (hTr : nodalTraceOnCompositeSchemeTests (U := twoFibreProductStack p q)
      (TauCeti.Stack.twoFiberProduct.fst p q) p hU hM hc system)
    (hSat : SatisfiesStableMapObstructionTheory (moduli := stableMapDMRealization Y n β)
      Y.structureMap p q hM hU hB hC h b' F eF hdiag hρ tr system hc (fun _ _ _ _ => True)) :
    Nonempty (StableMapRelativePOTData (U := twoFibreProductStack p q) Y.structureMap d
      (stableMapDMRealization Y n β) p q
      (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
      (twoFibreProductComm p q)
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)) := by
  obtain ⟨a⟩ := hB.nonempty_smoothAtlas
  obtain ⟨a'⟩ := hC.nonempty_smoothAtlas
  obtain ⟨aS⟩ := (schemeStack_isDeligneMumford (Spec (.of ℂ))).isAlgebraicStack.nonempty_smoothAtlas
  have hS := (satisfiesStableMapObstructionTheory_iff (moduli := stableMapDMRealization Y n β)
    Y.structureMap p q hM hU hB hC h b' F eF hdiag hρ tr system hc (fun _ _ _ _ => True)).mp hSat
  have hW := exists_stableMapObstructionComplexWith_at_atlases Y.structureMap p q _ _ (twoFibreProductComm p q) hM hU hB hC hρ h F eF system hc
    (extra₂ := fun (pot : RelativePerfectObstructionTheory p hM hB) _ I E φ =>
      ∃ (hPres : pot.presentation = I) (eE : DerivedCategory.Q.obj pot.resolution ≅ E),
        eE.hom ≫ φ = pot.morphism ≫
          eqToHom (congrArg (fun P => P.cotangentObject hM hB) hPres))
    (fun _ I E φ hE hx => exists_relativePerfectObstructionTheory_on_stableMap_square Y n β p q hM hU hB h F hF hc I E φ hE hx.1 hx.2.1) hS a a' aS
  exact hW.elim fun pot hpot => ⟨{
    hM := hM
    hSep := (stableMapDMRealization_dm Y n β).2.1
    hFT := (stableMapDMRealization_dm Y n β).2.2
    hU := hU, hB := hB, hC := hC, h := h, b := b, F := F, eF := eF, hp := hdiag, hρ := hρ
    tr := tr, system := system, hc := hc, hB_dim := hd
    pOver := Over.homMk p hp, hpOver := rfl
    a := a, a' := a', aS := aS, pot := pot
    valid := ⟨hF, ⟨eqToIso hq⟩, ⟨eqToIso hp⟩, hNorm, hTr, hpot⟩ }⟩

/-- The data on one square whose base maps are strict, with the base field displayed:
the produced `StableMapRelativePOTData` has its `b` field equal to the argument `b`. -/
theorem stableMapRelativePOTData_on_square_b_eq (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}} (b : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ))))
    (d : ℤ) (hd : SmoothAlgebraicStackOfDimension (⟨B, b⟩ : StackOver (Spec (.of ℂ))) d)
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B) (q : StackInGroupoids.Hom C B)
    (hp : p.vcomp b = (stableMapDMRealization Y n β).toBase)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ)))) (hq : q.vcomp b = h)
    (b' : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (eF : Cell(twoFibreProductStack p q, schemeStack (Spec (.of ℂ));
      F.vcomp (schemeStackMap Y.structureMap),
      (TauCeti.Stack.twoFiberProduct.snd p q :
        StackInGroupoids.Hom (twoFibreProductStack p q) C).vcomp h))
    (hdiag : HasSeparatedUnramifiedDiagonal p)
    (hρ : IsRepresentableWith (fun _ _ _ => True)
      (TauCeti.Stack.twoFiberProduct.snd p q :
        StackInGroupoids.Hom (twoFibreProductStack p q) C))
    (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (hNorm : IsNormalizedSchemeTraceFamily tr)
    (hTr : nodalTraceOnCompositeSchemeTests (U := twoFibreProductStack p q)
      (TauCeti.Stack.twoFiberProduct.fst p q) p hU hM hc system)
    (hSat : SatisfiesStableMapObstructionTheory (moduli := stableMapDMRealization Y n β)
      Y.structureMap p q hM hU hB hC h b' F eF hdiag hρ tr system hc (fun _ _ _ _ => True)) :
    ∃ D : StableMapRelativePOTData (U := twoFibreProductStack p q) Y.structureMap d
        (stableMapDMRealization Y n β) p q
        (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
        (twoFibreProductComm p q)
        (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F),
      D.b = b := by
  obtain ⟨a⟩ := hB.nonempty_smoothAtlas
  obtain ⟨a'⟩ := hC.nonempty_smoothAtlas
  obtain ⟨aS⟩ := (schemeStack_isDeligneMumford (Spec (.of ℂ))).isAlgebraicStack.nonempty_smoothAtlas
  have hS := (satisfiesStableMapObstructionTheory_iff (moduli := stableMapDMRealization Y n β)
    Y.structureMap p q hM hU hB hC h b' F eF hdiag hρ tr system hc (fun _ _ _ _ => True)).mp hSat
  have hW := exists_stableMapObstructionComplexWith_at_atlases Y.structureMap p q _ _ (twoFibreProductComm p q) hM hU hB hC hρ h F eF system hc
    (extra₂ := fun (pot : RelativePerfectObstructionTheory p hM hB) _ I E φ =>
      ∃ (hPres : pot.presentation = I) (eE : DerivedCategory.Q.obj pot.resolution ≅ E),
        eE.hom ≫ φ = pot.morphism ≫
          eqToHom (congrArg (fun P => P.cotangentObject hM hB) hPres))
    (fun _ I E φ hE hx => exists_relativePerfectObstructionTheory_on_stableMap_square Y n β p q hM hU hB h F hF hc I E φ hE hx.1 hx.2.1) hS a a' aS
  exact hW.elim fun pot hpot => ⟨{
    hM := hM
    hSep := (stableMapDMRealization_dm Y n β).2.1
    hFT := (stableMapDMRealization_dm Y n β).2.2
    hU := hU, hB := hB, hC := hC, h := h, b := b, F := F, eF := eF, hp := hdiag, hρ := hρ
    tr := tr, system := system, hc := hc, hB_dim := hd
    pOver := Over.homMk p hp, hpOver := rfl
    a := a, a' := a', aS := aS, pot := pot
    valid := ⟨hF, ⟨eqToIso hq⟩, ⟨eqToIso hp⟩, hNorm, hTr, hpot⟩ }, rfl⟩

end HodgeAtoms.Stack
